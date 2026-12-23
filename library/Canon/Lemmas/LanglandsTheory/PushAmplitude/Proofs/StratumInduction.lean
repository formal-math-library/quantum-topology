import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Devissage
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ClosedSubsetChart
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Noetherian induction on the support of a crystal

Let a prestack in groupoids lie over a separated scheme of finite type over a field, let the
sheaves on a prestack over its de Rham prestack be detected by their values at field points, and
let a property of them hold for zero objects and be closed under extensions.  It holds for every
sheaf zero at the field points off a closed subset as soon as each non-empty closed part of the
subset meets some open subset in a piece such that the sheaves zero at the field points off that
piece, and vanishing at field points wherever the given one does, have the property.

## Main results

* `LanglandsTheory.forall_of_strata`: the induction on closed subsets;
* `LanglandsTheory.exists_quasiFinite_stratum`: the pieces may be taken quasi-finite over affine
  spaces of the dimension of the fibres;
* `LanglandsTheory.mem_pointsOver_id_iff`: points over a subset, on the scheme's own de Rham
  prestack.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  SSet DerivedGeometry InfinityCat InfinityFoundations AlgebraicGeometry TopologicalSpace Topology

noncomputable section

namespace LanglandsTheory

open Kashiwara DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
  DerivedGeometry.ClosedSupport

variable {k : Type u} [Field k] [CharZero k] {X₀ : Over (Spec (CommRingCat.of k))}
  {W : ClassicalPrestack k}
  (q : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).toBasedCategory)
  {U : Prestack k} (t : U ⟶ deRham W)

/-- The dg points of a prestack over `W_dR` whose image lies in a subset of the scheme. -/
def pointsOver (T : Set X₀.left) : Set ((dgPoints U : SSet.{u + 1}) _⦋0⦌) :=
  dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (pointsLandingIn q T))

omit [CharZero k] in
/-- Larger subsets have more points over them. -/
theorem pointsOver_mono {T T' : Set X₀.left} (h : T ⊆ T') :
    pointsOver q t T ⊆ pointsOver q t T' :=
  fun _ hy => Set.Subset.trans hy h

omit [CharZero k] in
/-- A point with image in two subsets has image in their intersection. -/
theorem mem_pointsOver_inter {T T' : Set X₀.left} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (h : y ∈ pointsOver q t T) (h' : y ∈ pointsOver q t T') : y ∈ pointsOver q t (T ∩ T') :=
  Set.subset_inter h h'

/-- A sheaf has zero values at the field points over a subset. -/
def ZeroAtFieldPoints (T : Set X₀.left) (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) : Prop :=
  ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌),
    (dgPoints.algebra U).app _ p = algebraVertex R → IsFieldAlgebra R → p ∈ pointsOver q t T →
      ∀ d a, ((valueTuple U M.as.as p).obj a).toDGModule.HomologyVanishes d

omit [CharZero k] in
/-- On the de Rham prestack of the scheme itself a dg point lies over a subset exactly when the
image of its classical point does. -/
theorem mem_pointsOver_id_iff {T : Set X₀.left}
    (y : (dgPoints (deRham (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X₀))) : SSet.{u + 1}) _⦋0⦌) :
    y ∈ pointsOver (BasedFunctor.id _) (𝟙 _) T ↔ pointRange (classicalPointAt y) ⊆ T :=
  Iff.rfl

section Induction

variable [HasShift (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh U : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)
  [IsSeparated X₀.hom] [LocallyOfFiniteType X₀.hom] [QuasiCompact X₀.hom]
  (P : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) → Prop) (hP₀ : ∀ Z, IsZero Z → P Z)
  (hP₂ : ∀ T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
    P T.obj₁ → P T.obj₃ → P T.obj₂)
  (hdetect : ∀ N : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}),
    ZeroAtFieldPoints q t Set.univ N → IsZero N)

include φ hdist hP₀ hP₂ hdetect

/-- **Noetherian induction on the support**: let every sheaf without values at field points be
zero and let a second property pass to sheaves that vanish at field points wherever a sheaf with
it does.  The first property holds for a sheaf with the second that is zero at the field points off
a closed subset, once every non-empty closed subset of that one meets an open subset in a piece
with the first property for the sheaves with the second that are zero at the field points off the
piece. -/
theorem forall_of_strata {Q : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) → Prop}
    (hQ : ∀ M N : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}),
      (∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra U).app _ p = algebraVertex R → IsFieldAlgebra R → ∀ d,
          (∀ a, ((valueTuple U M.as.as p).obj a).toDGModule.HomologyVanishes d) →
            ∀ a, ((valueTuple U N.as.as p).obj a).toDGModule.HomologyVanishes d) → Q M → Q N)
    {Z₀ : Set X₀.left} (hZ₀ : IsClosed Z₀)
    (hstratum : ∀ Z ⊆ Z₀, IsClosed Z → Z.Nonempty →
      ∃ V : Set X₀.left, IsOpen V ∧ (Z ∩ V).Nonempty ∧
        ∀ N : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}), Q N →
          ZeroAtFieldPoints q t (Z ∩ V)ᶜ N → P N)
    (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (hb : Q M)
    (hM : ZeroAtFieldPoints q t Z₀ᶜ M) : P M := by
  have : IsLocallyNoetherian X₀.left := LocallyOfFiniteType.isLocallyNoetherian X₀.hom
  have : CompactSpace X₀.left := QuasiCompact.compactSpace_of_compactSpace X₀.hom
  have : AlgebraicGeometry.IsNoetherian X₀.left := {}
  suffices key : ∀ Z : Closeds X₀.left, (Z : Set X₀.left) ⊆ Z₀ →
      ∀ M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}), Q M →
        ZeroAtFieldPoints q t (Z : Set X₀.left)ᶜ M → P M from
    key ⟨Z₀, hZ₀⟩ subset_rfl M hb hM
  intro Z
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
  intro hsub M hb hM
  by_cases hne : (Z : Set X₀.left).Nonempty
  · obtain ⟨V, hV, ⟨x, hxZ, hxV⟩, hP⟩ := hstratum Z hsub Z.isClosed hne
    let Z' : Closeds X₀.left := ⟨(Z : Set X₀.left) \ V, Z.isClosed.sdiff hV⟩
    have hlt : Z' < Z :=
      lt_of_le_of_ne (show (Z' : Set X₀.left) ⊆ Z from Set.sdiff_subset) fun h =>
        ((SetLike.ext_iff.1 h x).2 hxZ).2 hxV
    have hcut := cutOut_pointsLandingIn q (U := (Z' : Set X₀.left)ᶜ) Z'.isClosed.isOpen_compl
    rw [compl_compl] at hcut
    obtain ⟨T, hT, rfl, hN₀, hC₀, hN, hC⟩ := hcut.exists_triangle t φ hdist M
    refine hP₂ T hT
      (ih Z' hlt (Set.sdiff_subset.trans hsub) T.obj₁
        (hQ T.obj₂ T.obj₁ (fun R p hp hR d h => ?_) hb) fun _ p _ _ hy d => hN₀ p hy d)
      (hP T.obj₃ (hQ T.obj₂ T.obj₃ (fun R p hp hR d h => ?_) hb) fun R p hp hR hy d => ?_)
    · rcases hcut.mem_or_mem_of_isField t hp hR.1 with hpS | hpO
      · exact (hN p hpS d).2 h
      · exact hN₀ p hpO d
    · rcases hcut.mem_or_mem_of_isField t hp hR.1 with hpS | hpO
      · exact hC₀ p hpS d
      · exact (hC p hpO d).2 h
    · rcases hcut.mem_or_mem_of_isField t hp hR.1 with hpS | hpO
      · exact hC₀ p hpS d
      · refine (hC p hpO d).2 (hM R p hp hR ?_ d)
        exact pointsOver_mono q t
          (T := ((Z' : Set X₀.left)ᶜ ∩ ((Z : Set X₀.left) ∩ V)ᶜ))
          (fun x hx hxZ => hx.1 ⟨hxZ, fun h => hx.2 ⟨hxZ, h⟩⟩)
          (mem_pointsOver_inter q t hpO hy)
  · refine hP₀ M (hdetect M fun R p hp hR hy => hM R p hp hR ?_)
    rwa [Set.not_nonempty_iff_eq_empty.1 hne, Set.compl_empty]

end Induction

omit [CharZero k] in
/-- **Pieces quasi-finite over affine space**: a closed subset of the closure of a locally closed
subset with fibres of dimension at most `r` under a map out of the scheme meets, where it meets
the subset, an open subset in an affine integral piece inside the subset with a quasi-finite map to
`r`-dimensional affine space over the target. -/
theorem exists_quasiFinite_stratum [LocallyOfFiniteType X₀.hom] {Y : Scheme.{u}}
    (f : X₀.left ⟶ Y) [LocallyOfFiniteType f] {Z₀ : Set X₀.left} (hZ₀ : IsLocallyClosed Z₀) {r : ℕ}
    (hdim : ∀ y, topologicalKrullDim ↥(Z₀ ∩ f ⁻¹' {y}) ≤ r) {Z : Set X₀.left}
    (hsub : Z ⊆ closure Z₀) (hZ : IsClosed Z) (hne : (Z ∩ Z₀).Nonempty) :
    ∃ O : Set X₀.left, IsOpen O ∧ (Z ∩ O).Nonempty ∧
      ∃ (V : Scheme.{u}) (i : V ⟶ X₀.left) (ψ : V ⟶ 𝔸(ULift.{u} (Fin r); Y)),
        IsAffine V ∧ IsIntegral V ∧ IsImmersion i ∧ Set.range i = Z ∩ O ∧ Z ∩ O ⊆ Z₀ ∧
          LocallyQuasiFinite ψ ∧ ψ ≫ 𝔸(ULift.{u} (Fin r); Y) ↘ Y = i ≫ f := by
  have : IsLocallyNoetherian X₀.left := LocallyOfFiniteType.isLocallyNoetherian X₀.hom
  let V₀ : X₀.left.Opens := ⟨coborder Z₀, hZ₀.isOpen_coborder⟩
  let I := Scheme.IdealSheafData.vanishingIdeal (X := V₀.toScheme)
    ⟨V₀.ι ⁻¹' closure Z₀, isClosed_closure.preimage V₀.ι.continuous⟩
  let ι := I.subschemeι ≫ V₀.ι
  have hι : Set.range ι = Z₀ := by
    change Set.range (V₀.ι ∘ I.subschemeι) = Z₀
    rw [Set.range_comp, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact (Set.image_preimage_eq_inter_range.trans
      (congrArg (closure Z₀ ∩ ·) V₀.range_ι)).trans closure_inter_coborder
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian ι
  have hdim' : ∀ y, topologicalKrullDim ↥((ι ≫ f) ⁻¹' {y}) ≤ r := fun y => by
    refine le_trans ?_ (hdim y)
    refine IsInducing.topologicalKrullDim_le
      (f := fun p => ⟨ι p.1, hι.le ⟨p.1, rfl⟩, p.2⟩) ?_
    exact .of_comp (g := Subtype.val) ((ι.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (ι.isEmbedding.isInducing.comp .subtypeVal)
  have hne' : (ι ⁻¹' Z).Nonempty := by
    obtain ⟨z, hz, hz₀⟩ := hne
    obtain ⟨w, rfl⟩ := hι.ge hz₀
    exact ⟨w, hz⟩
  obtain ⟨V, j, ψ, hV, hint, hj, hjsub, hopen, hψ, hw⟩ :=
    exists_chart_of_isClosed (ι ≫ f) hdim' (hZ.preimage ι.continuous) hne'
  obtain ⟨O, hO, heq⟩ := isOpen_induced_iff.1 hopen
  obtain ⟨O', hO', rfl⟩ := ι.isEmbedding.isInducing.isOpen_iff.1 hO
  have hZO : Z ∩ (O' ∩ coborder Z₀) ⊆ Z₀ := fun x hx =>
    closure_inter_coborder.le ⟨hsub hx.1, hx.2.2⟩
  have hrange : Z ∩ (O' ∩ coborder Z₀) = Set.range (j ≫ ι) := by
    have h : ι ⁻¹' Z ∩ ι ⁻¹' O' = Set.range j := by
      have := (Subtype.preimage_val_eq_preimage_val_iff _ _ _).1 heq
      rwa [Set.inter_eq_right.2 hjsub] at this
    have hrj : Set.range (j ≫ ι) = ι '' Set.range j := by
      rw [← Set.range_comp]
      rfl
    rw [hrj, ← h, ← Set.preimage_inter, Set.image_preimage_eq_inter_range, hι]
    exact Set.Subset.antisymm (fun x hx => ⟨⟨hx.1, hx.2.1⟩, hZO hx⟩)
      fun x hx => ⟨hx.1.1, hx.1.2, subset_coborder hx.2⟩
  have : IsImmersion j := hj
  exact ⟨O' ∩ coborder Z₀, hO'.inter hZ₀.isOpen_coborder, hrange ▸ Set.range_nonempty _, V, j ≫ ι,
    ψ, hV, hint, inferInstance, hrange.symm, hZO, hψ, hw.trans (Category.assoc _ _ _).symm⟩

end LanglandsTheory

end
