import Canon.Lemmas.FoamCategories.ColouredKR.CrossingRegular
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingSteps

/-!
# The morphisms of the steps of a crossing

The map of rings of a step extends to a morphism of degree `1` of the factorizations, and the
composite of two such morphisms of two steps in a row is null-homotopic.

## Main results

* `FoamCat.exists_stepMorphism`: the morphism.
* `FoamCat.isNullHomotopic_comp_stepMorphism`: the composite.
-/

namespace FoamCat

variable {a b N : ℕ} {K : Type} [Field K] [CharZero K]

/-- The map of rings of a step of a positive or negative crossing. -/
noncomputable def stepMap (K : Type) [Field K] (positive : Bool) (t t' : CrossingState a b) :
    MvPolynomial (crossingWeb a b t).Var K →ₗ[K] MvPolynomial (crossingWeb a b t').Var K :=
  if positive then downMap K t t' else upMap K t t'

/-- The rows of a web of a crossing are exact away from the empty set. -/
theorem isExact_crossingWeb (t : CrossingState a b) :
    Koszul.IsExact ((crossingWeb a b t).rowRight K) := by
  refine CrossingRowMap.isExact (θ := RingHom.id _) ⟨fun s _ _ => Polynomial.map_id, ?_,
    Or.inl Polynomial.map_id⟩
  rw [Polynomial.map_id]
  exact CrossingRowMap.mem_coeffSub _ fun v h => h

/-- A morphism of a step: it does not lower sizes and is the map of rings at the empty set. -/
def IsStepMorphism (N : ℕ) (positive : Bool) (t t' : CrossingState a b)
    (f : (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K) : Prop :=
  MarkedWeb.IsMorphism N f 1 ∧ (∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x)) ∧
    ∀ x, f x ∅ = stepMap K positive t t' (x ∅)

/-- **Every step has a morphism.** -/
theorem exists_stepMorphism (N : ℕ) {positive : Bool} {t t' : CrossingState a b}
    (h : CrossingStep positive t t') :
    ∃ f : (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K,
      IsStepMorphism N positive t t' f := by
  have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  cases positive
  · change (t.1 : ℕ) + 1 = t'.1 at h
    refine MarkedWeb.exists_isMorphism_of_map (isExact_crossingWeb t')
      (sum_rowLeft_mul_rowRight_crossingWeb N t) (sum_rowLeft_mul_rowRight_crossingWeb N t') 1
      (upMap K t t') (upMap_boundaryInclusion t t') (fun p e hp => ?_) (fun p => upMap_mem h)
    convert isWeightedHomogeneous_upMap t t' hp using 1
    rw [shift_crossingWeb, shift_crossingWeb, ← h]
    push_cast
    ring
  · change (t'.1 : ℕ) + 1 = t.1 at h
    refine MarkedWeb.exists_isMorphism_of_map (isExact_crossingWeb t')
      (sum_rowLeft_mul_rowRight_crossingWeb N t) (sum_rowLeft_mul_rowRight_crossingWeb N t') 1
      (downMap K t t') (downMap_boundaryInclusion t t') (fun p e hp => ?_) (fun p => downMap_mem h)
    convert isWeightedHomogeneous_downMap t t' hp using 1
    rw [shift_crossingWeb, shift_crossingWeb, Nat.cast_sub hb, ← h]
    push_cast
    ring

omit [CharZero K] in
/-- A map that does not lower sizes keeps a least size. -/
theorem atLeast_map {P P' : Type*} [CommRing P] [CommRing P'] [Module K P] [Module K P']
    {m m' : ℕ} {g : (Finset (Fin m) →₀ P) →ₗ[K] (Finset (Fin m') →₀ P')}
    (hg : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (g x)) {i : ℕ}
    {y : Finset (Fin m) →₀ P} (hy : Koszul.AtLeast i y) : Koszul.AtLeast i (g y) :=
  fun S hS => by
  rw [← Koszul.sum_cardPart y, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l < i
  · rw [hy.cardPart_eq_zero hl, map_zero, Finsupp.zero_apply]
  · exact hg l _ (Koszul.inCard_cardPart l _) S (by omega)

/-- **Two steps in a row compose to a null-homotopic map.** -/
theorem isNullHomotopic_comp_stepMorphism {positive : Bool} {t t' t'' : CrossingState a b}
    (h : CrossingStep positive t t') (h' : CrossingStep positive t' t'')
    {f : (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K}
    {g : (crossingWeb a b t').Space K →ₗ[K] (crossingWeb a b t'').Space K}
    (hf : IsStepMorphism N positive t t' f) (hg : IsStepMorphism N positive t' t'' g) :
    MarkedWeb.IsNullHomotopic N (g ∘ₗ f) 2 := by
  obtain ⟨⟨hflin, hfhom, hfcomm⟩, hf', hf0⟩ := hf
  obtain ⟨⟨hglin, hghom, hgcomm⟩, hg', hg0⟩ := hg
  refine MarkedWeb.isNullHomotopic_of_mem (isExact_crossingWeb t'')
    (sum_rowLeft_mul_rowRight_crossingWeb N t) (sum_rowLeft_mul_rowRight_crossingWeb N t'')
    (fun q x => ?_) ?_ ?_ (fun i x hx => atLeast_map hg' (hf' i x hx)) (fun x _ => ?_)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hflin, hglin]
  · have h2 := hghom.comp hfhom
    rwa [add_zero, show (1 : ℤ) + 1 = 2 from rfl] at h2
  · rw [LinearMap.comp_assoc, hfcomm, ← LinearMap.comp_assoc, hgcomm, LinearMap.comp_assoc]
  · rw [LinearMap.comp_apply, hg0, hf0]
    cases positive
    · change (t.1 : ℕ) + 1 = t'.1 at h
      change (t'.1 : ℕ) + 1 = t''.1 at h'
      exact (upMap_upMap h h' (x ∅)).symm ▸ zero_mem _
    · change (t'.1 : ℕ) + 1 = t.1 at h
      change (t''.1 : ℕ) + 1 = t'.1 at h'
      exact (downMap_downMap h h' (x ∅)).symm ▸ zero_mem _

end FoamCat
