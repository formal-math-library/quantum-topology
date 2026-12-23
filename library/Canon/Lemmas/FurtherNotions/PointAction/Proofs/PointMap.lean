/-
The skeins of a thickened surface act on the space of the surface with banded points.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointOperator
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SkeinValue

/-!
# The action of skeins on the space of a surface with banded points

Let `Σ` be a surface with banded points and `I` the union of their intervals.  The operators of the
framed links of `(Σ ∖ I) × ℝ` on the vector space of the surface with these points satisfy the
Kauffman bracket relations, so the skein module of `(Σ ∖ I) × ℝ` acts on this space.  The pairings
of the operators with test manifolds are the values of the invariant `θ_p` on skeins of closed
3-manifolds.

## Main definitions

* `FurtherNotions.PointAction.pointMap P`: the action.

## Main results

* `FurtherNotions.PointAction.pointMap_mk`: the class of a framed link acts by gluing.
* `FurtherNotions.PointAction.testValue_eq_skeinValue`: the pairings.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumAction (cylinder)
open Skein (SkeinModule FramedLink)

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

section Pairing

variable {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
  {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
  (hX : F.2.1.IsGluing (cylinder S) X j₁ j₂) {t : PointFilling.Test P}
  {Z : ExtendedBordismB F.1.1 t.1.1} {k₁ : X.toBordismB.carrier → Z.toBordismB.carrier}
  {k₂ : t.2.1.toBordismB.carrier → Z.toBordismB.carrier} (hZ : X.IsGluing t.2.1 Z k₁ k₂)
  {J : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier}
  (hJ : (J : Set Z.toBordismB.carrier) =
    k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' P.strands) ∪ k₂ '' t.2.2.1)
include hX hZ

/-- The thickened surface without the intervals of the banded points is embedded in the closed
3-manifold glued from a 3-manifold, the cylinder over the surface and a test manifold. -/
theorem embedding_offSqueeze :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ((k₁ ∘ j₂) ∘ offSqueeze P) ∧
      Injective ((k₁ ∘ j₂) ∘ offSqueeze P) ∧
      (offOrientation P).Preserves Z.toBordismB.orientation ((k₁ ∘ j₂) ∘ offSqueeze P) :=
  exists_framedLink_offSqueeze (hZ.1.contMDiff_left.comp hX.1.contMDiff_right)
    (hZ.1.injective_left.comp hX.1.injective_right) fun q => (hZ.1.preserves_left _).comp
      (hX.1.preserves_right q) (hZ.1.contMDiff_left.mdifferentiable (by simp) _)
      (hX.1.contMDiff_right.mdifferentiable (by simp) _)

include hJ

/-- The thickened surface without the intervals of the banded points misses the framed link made of
the tangles and of the straight strands. -/
theorem disjoint_range_offSqueeze :
    Disjoint (range ((k₁ ∘ j₂) ∘ offSqueeze P)) (J : Set Z.toBordismB.carrier) := by
  have := F.1.2
  rw [hJ, disjoint_left]
  rintro _ ⟨q, rfl⟩ (⟨_, ⟨w, -, rfl⟩ | ⟨w, hw, rfl⟩, he⟩ | ⟨w, -, he⟩)
  · obtain ⟨y, -, hy⟩ := (hX.1.eq_iff _ _).1 (hZ.1.injective_left he)
    exact offSqueeze_ne_inCollar P q y hy
  · obtain rfl := hX.1.injective_right (hZ.1.injective_left he)
    exact offSqueeze_snd_notMem P q (cableSet_subset_intervalSet P hw)
  · obtain ⟨y, hy, -⟩ := (hZ.1.eq_iff _ _).1 he.symm
    exact offSqueeze_ne_outCollar P q y
      (hX.1.injective_right (hy.trans (hX.1.outCollar_zero y).symm))

/-- **The pairings of the action.**  Let a 3-manifold with a tangle be glued with the cylinder and
with a test manifold to a closed 3-manifold `Z`, and let the straight strands join the two tangles
to a framed link `J` of `Z`.  With a framed link in the cylinder the value of the test is that of
the skein of `Z` made of this link and `J`. -/
theorem testValue_eq_skeinValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ}
    (hΦ : ∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K)))
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
    (hset : LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L ∪ P.strands)) :
    PointFilling.testValue p A t (⟨F.1, X, LX, hLX⟩ : PointFilling P) =
      Φ (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A
        ((k₁ ∘ j₂) ∘ offSqueeze P) J (SkeinModule.mk (offOrientation P) ℂ A L)) := by
  have := F.1.2
  have := t.1.2
  obtain ⟨hκ, hκi, hκo⟩ := embedding_offSqueeze hX hZ
  have hd := disjoint_range_offSqueeze hX hZ hJ
  rw [SkeinModule.unionRight_mk hκ hκi hκo hd]
  refine PointFilling.testValue_eq hp hA
    ⟨Z, _, k₁, k₂, hZ, (FramedLink.coe_map_union hκ hκi hκo L hd).trans ?_, hΦ _⟩
  subst hset
  rw [hJ]
  simp only [image_union, image_comp]
  ac_rfl

end Pairing

/-- The operator of a framed link of the thickened surface without the intervals of the banded
points. -/
def pointOperator (hp : 3 ≤ p) (hA : orderOf A = 2 * p) (P : BandedPoints S)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    Module.End ℂ (PointStateSpace p A P) :=
  (exists_pointOperator hp (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) P
    L).choose

variable (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

/-- The operator of a framed link on the vector of a 3-manifold with a tangle. -/
theorem pointOperator_mk {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (hX : F.2.1.IsGluing (cylinder S) X j₁ j₂)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
    (hset : LX = j₁ '' F.2.2.1 ∪ j₂ '' (offSqueeze P '' L ∪ P.strands)) :
    pointOperator hp hA P L (PointStateSpace.mk p A F) =
      PointStateSpace.mk p A ⟨F.1, X, LX, hLX⟩ :=
  (exists_pointOperator hp (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) P
    L).choose_spec F X LX hLX j₁ j₂ hX hset

/-- The skeins whose embeddings into closed 3-manifolds have the value zero, with every framed link
off them, act by zero. -/
theorem sum_smul_pointOperator_eq_zero_of_value {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (L : ι → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    (h : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (Z : ExtendedBordismB E E') (Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ),
      (∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K))) →
      ∀ c : QuantumRep.punctured (intervalSet P) × ℝ → Z.toBordismB.carrier,
        ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c → Injective c →
        (offOrientation P).Preserves Z.toBordismB.orientation c →
        ∀ J : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier,
          Disjoint (range c) (J : Set Z.toBordismB.carrier) →
          Φ (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A c J
            (∑ i ∈ s, a i • SkeinModule.mk (offOrientation P) ℂ A (L i))) = 0) :
    ∑ i ∈ s, a i • pointOperator hp hA P (L i) = 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  refine PointStateSpace.hom_ext fun F => ?_
  obtain ⟨j₁, j₂, hj, hjT, -, hjc⟩ := exists_isGluing_collar F
  let G : ι → PointFilling P := fun i => ⟨F.1, F.2.1, _, isTangle_collar hj hjc (L i)⟩
  have hG : ∀ i, pointOperator hp hA P (L i) (PointStateSpace.mk p A F) =
      PointStateSpace.mk p A (G i) := fun i =>
    pointOperator_mk hp hA hj (L i) _ (image_union_union j₂ (offSqueeze P '' L i) hjT)
  have h0 : PointStateSpace.mkLinear p A P (∑ i ∈ s, Finsupp.single (G i) (a i)) = 0 := by
    refine PointStateSpace.mkLinear_eq_zero_of_testEval hp hA' fun t => ?_
    have := F.1.2
    have := t.1.2
    obtain ⟨Z, k₁, k₂, hZ⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 t.2.1
    obtain ⟨J, hJ⟩ := F.2.2.2.exists_framedLink_union hZ.1 t.2.2.2
    obtain ⟨Φ, hΦ⟩ := exists_skeinValue hp hA' Z
    have hJ' := hJ.trans (by rw [hjT] : _ = k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' P.strands) ∪ k₂ '' t.2.2.1)
    obtain ⟨hκ, hκi, hκo⟩ := embedding_offSqueeze hj hZ
    have hv : ∀ i, PointFilling.testValue p A t (G i) = _ := fun i =>
      testValue_eq_skeinValue hj hZ hJ' hp hA' hΦ (L i) _
        (image_union_union j₂ (offSqueeze P '' L i) hjT)
    simp only [map_sum, PointFilling.testEval_single, hv]
    simpa using h _ _ Z Φ hΦ _ hκ hκi hκo J (disjoint_range_offSqueeze hj hZ hJ')
  simpa [hG] using h0

/-- The operators of framed links satisfy all relations of the skein module. -/
theorem sum_smul_pointOperator_eq_zero {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (L : ι → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    (h : ∑ i ∈ s, a i • SkeinModule.mk (offOrientation P) ℂ A (L i) = 0) :
    ∑ i ∈ s, a i • pointOperator hp hA P (L i) = 0 :=
  sum_smul_pointOperator_eq_zero_of_value hp hA s a L fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    rw [h, map_zero, map_zero]

/-- **The action of skeins.**  The skein module of the thickened surface without the intervals of
the banded points acts on the space of the surface with these points: the class of a framed link
acts by its operator. -/
def pointMap (P : BandedPoints S) : SkeinModule (offOrientation P) ℂ A →ₗ[ℂ]
    Module.End ℂ (PointStateSpace p A P) :=
  SkeinModule.lift (offOrientation P) ℂ A (pointOperator hp hA P)
    (fun L L' h => by
      have := sum_smul_pointOperator_eq_zero hp hA Finset.univ ![1, -1] ![L, L']
        (by simp [SkeinModule.mk_eq_of_isotopic _ _ _ h])
      simpa [← sub_eq_add_neg, sub_eq_zero] using this)
    (fun Lp L0 Li h => by
      have := sum_smul_pointOperator_eq_zero hp hA Finset.univ ![1, -(A : ℂ), -((A⁻¹ : ℂˣ) : ℂ)]
        ![Lp, L0, Li] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val, SkeinModule.mk_skeinTriple _ _ _ h]
          module)
      simp only [Fin.sum_univ_three, Matrix.cons_val] at this
      rw [← sub_eq_zero, ← this]
      module)
    (fun L L' h => by
      have := sum_smul_pointOperator_eq_zero hp hA Finset.univ
        ![1, (A : ℂ) * A + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)] ![L', L] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            SkeinModule.mk_trivialUnion _ _ _ h]
          module)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at this
      exact eq_neg_of_add_eq_zero_left this)

/-- The class of a framed link acts by the operator of the link. -/
theorem pointMap_mk
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    pointMap hp hA P (SkeinModule.mk (offOrientation P) ℂ A L) = pointOperator hp hA P L :=
  SkeinModule.lift_mk ..

/-- **Skeins that vanish in every closed 3-manifold act by zero.** -/
theorem pointMap_eq_zero_of_value {x : SkeinModule (offOrientation P) ℂ A}
    (h : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (Z : ExtendedBordismB E E') (Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ),
      (∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K))) →
      ∀ c : QuantumRep.punctured (intervalSet P) × ℝ → Z.toBordismB.carrier,
        ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c → Injective c →
        (offOrientation P).Preserves Z.toBordismB.orientation c →
        ∀ J : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier,
          Disjoint (range c) (J : Set Z.toBordismB.carrier) →
          Φ (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A c J x) = 0) :
    pointMap hp hA P x = 0 := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (SkeinModule.span_range_mk (offOrientation P) ℂ A ▸ Submodule.mem_top :
      x ∈ Submodule.span ℂ (range (SkeinModule.mk (offOrientation P) ℂ A)))
  simp only [Finsupp.sum, map_sum, map_smul, pointMap_mk]
  exact sum_smul_pointOperator_eq_zero_of_value hp hA a.support a id h

end FurtherNotions.PointAction
