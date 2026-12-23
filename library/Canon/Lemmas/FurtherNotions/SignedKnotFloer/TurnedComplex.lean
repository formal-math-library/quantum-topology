/-
Lemmas only: complexes whose differentials are the transposed ones up to alternating signs.
-/
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.TransposedComplex
import Mathlib.Algebra.Ring.Int.Units

/-!
# Turned complexes

A differential on a free abelian group is turned into another one when, for a bijection of the basis
elements, its entries are the transposed ones, up to a sign of the source that alternates along the
differential.  So it is for the signed counts of discs of a Heegaard diagram and of the one with the
two families of circles interchanged.  Two complexes of finite rank that are turned into complexes
with isomorphic homology in every degree have isomorphic homology in every degree.

## Main results

* `FurtherNotions.SignedKnotFloer.IsTurned`: the relation.
* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_of_isTurned`: the homology.
-/

open Function Finsupp

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {ι α β α' β' : Type*} [AddCommGroup ι]

/-- The transposed maps of a complex graded by the basis elements form a complex. -/
theorem IsComplex.of_transpose {k : Type*} [CommRing k] [Fintype α] {N : α → ι} {e : ι}
    {d δ : (α →₀ k) →ₗ[k] (α →₀ k)} (hδ : ∀ x y, δ (single x 1) y = d (single y 1) x)
    (hd : IsComplex d (fun m => supported k k {x | N x = m}) e) :
    IsComplex δ (fun m => supported k k {x | N x = m}) (-e) where
  map_mem := by
    rintro _ m' rfl v hv
    refine (mem_supported' k _).2 fun x hx => ?_
    rw [← pairing_single x (δ v), pairing_comm, pairing_apply_of_transpose hδ]
    have hx' : d (single x 1) ∈ supported k k {y | N y = N x - e} :=
      hd.map_mem _ _ (sub_add_cancel _ _).symm _ (single_mem_supported k _ rfl)
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : N y = N x - e
    · rw [(mem_supported' k v).1 hv y fun h => hx ?_, zero_mul]
      have h' : N y = m' + -e := h
      exact add_right_cancel (((sub_eq_add_neg _ _).symm.trans hy.symm).trans h')
    · rw [(mem_supported' k _).1 hx' y hy, mul_zero]
  sq _ v _ := Finsupp.ext fun x => by
    rw [← pairing_single x (δ (δ v)), pairing_comm, pairing_apply_of_transpose hδ,
      pairing_apply_of_transpose hδ, hd.sq (N x) _ (single_mem_supported k _ rfl)]
    simp [pairing]

/-- The differential `d` is the transposed `D`, up to signs of the sources that alternate along the
differential. -/
structure IsTurned (e : α ≃ β) (s : α → ℤˣ) (d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ))
    (D : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) : Prop where
  apply : ∀ x y, d (single x 1) y = s x * D (single (e y) 1) (e x)
  alternating : ∀ x y, d (single x 1) y ≠ 0 → s y = -s x

/-- Being turned is symmetric. -/
theorem IsTurned.symm {e : α ≃ β} {s : α → ℤˣ} {d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)}
    {D : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} (h : IsTurned e s d D) :
    IsTurned e.symm (fun x => -s (e.symm x)) D d := by
  have hD : ∀ x y, D (single x 1) y = s (e.symm y) * d (single (e.symm y) 1) (e.symm x) :=
    fun x y => by
      rw [h.apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← mul_assoc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_mul]
  have hs : ∀ x y, D (single x 1) y ≠ 0 → s (e.symm x) = -s (e.symm y) := fun x y hne =>
    h.alternating _ _ fun h0 => hne (by rw [hD, h0, mul_zero])
  refine ⟨fun x y => ?_, fun x y hne => by rw [hs x y hne, neg_neg]⟩
  by_cases h0 : D (single x 1) y = 0
  · have h := hD x y
    rw [h0, eq_comm, mul_eq_zero] at h
    rw [h0, h.resolve_left (Units.ne_zero _), mul_zero]
  · rw [hD, hs x y h0, neg_neg]

/-- A turned differential has the homology of the transposed one. -/
theorem IsTurned.nonempty_linearEquiv {e : α ≃ β} {s : α → ℤˣ} {d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)}
    {D t : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} (h : IsTurned e s d D)
    (ht : ∀ x y, t (single x 1) y = D (single y 1) x) (S T : Set α) :
    Nonempty (supportedHomology d S T ≃ₗ[ℤ] supportedHomology t (e '' S) (e '' T)) := by
  -- the signs as a map `σ`; with them `d` and `r` agree before and, up to sign, after
  let σ : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) := linearCombination ℤ fun x => single x (s x : ℤ)
  have hσ : ∀ v x, σ v x = s x * v x := fun v x => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, mul_add]
    | single y b =>
      rcases eq_or_ne y x with rfl | hne
      · simp [σ, mul_comm]
      · simp [σ, hne]
  have hσσ : ∀ v, σ (σ v) = v := fun v => Finsupp.ext fun x => by
    rw [hσ, hσ, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have hσmem : ∀ v, v ∈ supported ℤ ℤ T → σ v ∈ supported ℤ ℤ T := fun v hv =>
    (mem_supported' ℤ _).2 fun x hx => by rw [hσ, (mem_supported' ℤ v).1 hv x hx, mul_zero]
  let r : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) := d ∘ₗ σ
  have hr : ∀ v, r v = -σ (d v) := fun v => by
    suffices h' : r = -(σ ∘ₗ d) from LinearMap.congr_fun h' v
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    have hx : σ (single x 1) = (s x : ℤ) • single x (1 : ℤ) := by simp [σ]
    change d (σ (single x 1)) y = -(σ (d (single x 1))) y
    rw [hx, map_smul, Finsupp.smul_apply, hσ, smul_eq_mul]
    by_cases h0 : d (single x 1) y = 0
    · simp [h0]
    · rw [h.alternating x y h0, Units.val_neg, neg_mul, neg_neg]
  have hker : LinearMap.ker r = LinearMap.ker d := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hr, neg_eq_zero]
    exact ⟨fun hv => by rw [← hσσ (d v), hv, map_zero], fun hv => by rw [hv, map_zero]⟩
  have hmap : (supported ℤ ℤ T).map r = (supported ℤ ℤ T).map d := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨σ w, hσmem w hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨σ w, hσmem w hw, congrArg d (hσσ w)⟩
  have h₁ : Nonempty (supportedHomology d S T ≃ₗ[ℤ] supportedHomology r S T) := by
    unfold supportedHomology Grid.cyclesModBoundaries
    rw [hker, hmap]
    exact ⟨LinearEquiv.refl _ _⟩
  have h₂ := Grid.nonempty_cyclesModBoundaries_map_equiv r t (lmapDomain ℤ ℤ e)
    (mapDomain_injective e.injective) (fun v => by
      suffices h' : t ∘ₗ lmapDomain ℤ ℤ e = lmapDomain ℤ ℤ e ∘ₗ r from LinearMap.congr_fun h' v
      refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y' => ?_)
      obtain ⟨y, rfl⟩ := e.surjective y'
      have hx : σ (single x 1) = (s x : ℤ) • single x (1 : ℤ) := by simp [σ]
      change t (mapDomain e (single x 1)) (e y) = mapDomain e (d (σ (single x 1))) (e y)
      rw [mapDomain_single, mapDomain_apply e.injective, ht, hx, map_smul, Finsupp.smul_apply,
        h.apply, smul_eq_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_mul]) (supported ℤ ℤ S) (supported ℤ ℤ T)
  rw [lmapDomain_supported, lmapDomain_supported] at h₂
  exact ⟨h₁.some.trans h₂.some⟩

/-- The basis elements of a degree, carried along by a bijection that changes its sign. -/
theorem image_setOf_eq {e : α ≃ β} {M : β → ι} {N : α → ι} (hN : ∀ x, N x = -M (e x)) (m : ι) :
    e '' {x | N x = m} = {y | M y = -m} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact neg_eq_iff_eq_neg.1 ((hN x).symm.trans hx)
  · intro hy
    exact ⟨e.symm y, (hN _).trans (neg_eq_iff_eq_neg.2 (by simpa using hy)), by simp⟩

/-- **Turned complexes.**  Two complexes of finite rank that are turned into complexes with
isomorphic homology in every degree have isomorphic homology in every degree. -/
theorem nonempty_supportedHomology_linearEquiv_of_isTurned [Finite β] [Finite β'] {e : α ≃ β}
    {e' : α' ≃ β'} {s : α → ℤˣ} {s' : α' → ℤˣ} {d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)}
    {D : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} {d' : (α' →₀ ℤ) →ₗ[ℤ] (α' →₀ ℤ)}
    {D' : (β' →₀ ℤ) →ₗ[ℤ] (β' →₀ ℤ)} (h : IsTurned e s d D) (h' : IsTurned e' s' d' D')
    {M : β → ι} {M' : β' → ι} {N : α → ι} {N' : α' → ι} (hN : ∀ x, N x = -M (e x))
    (hN' : ∀ x, N' x = -M' (e' x)) {c : ι}
    (hD : IsComplex D (fun m => supported ℤ ℤ {x | M x = m}) c)
    (hD' : IsComplex D' (fun m => supported ℤ ℤ {x | M' x = m}) c)
    (hiso : ∀ m, Nonempty (supportedHomology D {x | M x = m} {x | M x = m + c} ≃ₗ[ℤ]
      supportedHomology D' {x | M' x = m} {x | M' x = m + c})) (m : ι) :
    Nonempty (supportedHomology d {x | N x = m} {x | N x = m + c} ≃ₗ[ℤ]
      supportedHomology d' {x | N' x = m} {x | N' x = m + c}) := by
  have := Fintype.ofFinite β
  have := Fintype.ofFinite β'
  let t : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ) := linearCombination ℤ fun x =>
    equivFunOnFinite.symm fun y => D (single y 1) x
  let t' : (β' →₀ ℤ) →ₗ[ℤ] (β' →₀ ℤ) := linearCombination ℤ fun x =>
    equivFunOnFinite.symm fun y => D' (single y 1) x
  have ht : ∀ x y, t (single x 1) y = D (single y 1) x := fun x y => by simp [t]
  have ht' : ∀ x y, t' (single x 1) y = D' (single y 1) x := fun x y => by simp [t']
  have key := nonempty_supportedHomology_linearEquiv_of_transpose (e := -c) (d := t) (d' := t')
    (δ := D) (δ' := D') (T := fun m => {x | M x = m}) (T' := fun m => {x | M' x = m})
    (fun x y => (ht y x).symm) (fun x y => (ht' y x).symm) (by simpa using hD) (by simpa using hD')
    (hD.of_transpose ht) (hD'.of_transpose ht')
    (fun m => by rw [neg_neg]; exact hiso m) (-m)
  have h₁ := h.nonempty_linearEquiv ht {x | N x = m} {x | N x = m + c}
  have h₂ := h'.nonempty_linearEquiv ht' {x | N' x = m} {x | N' x = m + c}
  rw [image_setOf_eq hN, image_setOf_eq hN, neg_add] at h₁
  rw [image_setOf_eq hN', image_setOf_eq hN', neg_add] at h₂
  exact ⟨(h₁.some.trans key.some).trans h₂.some.symm⟩

end FurtherNotions.SignedKnotFloer

end
