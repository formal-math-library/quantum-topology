/-
The morphisms of the weighted bordism category of the proofs and the official extended bordisms.
-/
import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.BHMV.SumCopy
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Bordism.Category
import Canon.Lemmas.Links2.Proofs.ExtendedSurface.Surface
import Canon.Other.Proofs.TQFT.Weighted.MaslovExtension

/-!
# Morphisms of extended surfaces

A morphism of the category `Canon.ExtendedSurface` of the proofs is a class of official extended
bordisms, `BordismB.ExtendedBordismB`: a class of bordisms and a weight.  Gluing, mapping cylinders
and disjoint unions of extended bordisms give composites, `Canon.ExtendedSurface.ofDiffeomorph` and
`Canon.ExtendedSurface.sumHom`.

## Main statements

* `Published2.Links.ExtendedSurface.homMk`: the morphism of an extended bordism, with
  `homMk_surjective`, `homMk_eq_iff` and `homMk_comp`.
* `Published2.Links.ExtendedSurface.homMk_mappingCylinder`: mapping cylinders.
* `Published2.Links.ExtendedSurface.homMk_sum`: disjoint unions.
-/

open CategoryTheory Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ExtendedSurface

variable {M N P M' N' : BordismB.ExtendedSurface}

/-- The morphism of the category of the proofs which an official extended bordism represents: the
class of the bordism, with the weight. -/
def homMk (W : BordismB.ExtendedBordismB M N) : equiv M ⟶ equiv N :=
  W.toOtherWeighted.homMk

/-- Every morphism of the proofs is that of an official extended bordism. -/
theorem homMk_surjective : Function.Surjective (homMk (M := M) (N := N)) := fun f => by
  obtain ⟨W, hW⟩ := Canon.Bord.homMk_surjective f.bordism
  exact ⟨⟨BordismB.ofOther W, f.weight⟩, Canon.ExtendedSurface.hom_ext
    ((Canon.Bord.homMk_sound (BordismB.isEquivalent_toOther_ofOther W).symm).trans hW) rfl⟩

/-- Two official bordisms of surfaces are equivalent exactly when they are as bordisms of the
proofs. -/
theorem isEquivalent_toOther_iff {S T : BordismB.ClosedOrientedManifold 2}
    {W W' : BordismB S T} : W.toOther.IsEquivalent W'.toOther ↔ W.Equiv W' := by
  constructor
  · rintro ⟨φ, hφ, hin, hout⟩
    let θ := (W.toOtherDiffeomorph.trans φ).trans W'.toOtherDiffeomorph.symm
    refine ⟨θ, fun x => ?_, ?_, ?_⟩
    · have h := (Manifold.Orientation.preserves_toOther_iff
        (BordismB.OverCollarModel.orientation W.carrier W.orientation)
        (BordismB.OverCollarModel.orientation W'.carrier W'.orientation) φ).1 hφ (W.toOtherPoint x)
      have hθ : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ x := θ.mdifferentiable (by simp) x
      exact (Manifold.ModelChange.preservesAt_equiv_comp_iff (oX := W.orientation)
        (o := W'.orientation) (h := BordismB.chartAt_mem_collarHomeomorph_source W'.carrier)
        (BordismB.contMDiffOn_collarHomeomorph_symm 1)
        (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1) hθ).1
        ((Manifold.ModelChange.preservesAt_comp_equiv_symm_iff (o := W.orientation)
          (h := BordismB.chartAt_mem_collarHomeomorph_source W.carrier)
          (f := fun y => W'.toOtherPoint (θ y))
          (BordismB.contMDiffOn_collarHomeomorph_symm 1)
          (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1)
          ((W'.toOtherDiffeomorph.mdifferentiable (by simp) _).comp x hθ)).1 h)
    · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := 2) hin
      exact ⟨ε, hε, fun p hp => W'.toOtherPoint.injective (he p hp)⟩
    · obtain ⟨ε, hε, he⟩ := Unoriented.BordismB.exists_strip_of_eventually (m := 2) hout
      exact ⟨ε, hε, fun p hp => W'.toOtherPoint.injective (he p hp)⟩
  · rintro ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩
    refine ⟨(W.toOtherDiffeomorph.symm.trans ψ).trans W'.toOtherDiffeomorph, fun x => ?_,
      fun x => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := W.toOtherPoint.surjective x
      exact BordismB.IsGluing.preservesOrientationAt_toOtherPoint
        (ψ.mdifferentiable (by simp) _) (hψ x)
    · exact (Unoriented.BordismB.eventually_of_strip hε hin x).mono fun p hp =>
        congrArg W'.toOtherPoint hp
    · exact (Unoriented.BordismB.eventually_of_strip hδ hout y).mono fun p hp =>
        congrArg W'.toOtherPoint hp

/-- Two official extended bordisms give the same morphism exactly when they have the same weight
and their bordisms are equivalent. -/
theorem homMk_eq_iff {W W' : BordismB.ExtendedBordismB M N} :
    homMk W = homMk W' ↔ W.toBordismB.Equiv W'.toBordismB ∧ W.weight = W'.weight := by
  rw [← isEquivalent_toOther_iff]
  exact ⟨fun h => ⟨Canon.Bord.homMk_eq_iff.1 (congrArg Canon.ExtendedSurface.Hom.bordism h),
    congrArg Canon.ExtendedSurface.Hom.weight h⟩,
    fun h => Canon.ExtendedSurface.hom_ext (Canon.Bord.homMk_sound h.1) h.2⟩

/-- The morphism of a gluing of official extended bordisms is the composite. -/
theorem homMk_comp {W₁ : BordismB.ExtendedBordismB M N} {W₂ : BordismB.ExtendedBordismB N P}
    {X : BordismB.ExtendedBordismB M P} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    homMk W₁ ≫ homMk W₂ = homMk X := by
  obtain ⟨φ, hφ, hin, hout, -⟩ := h.1.exists_toOtherDiffeomorph
  exact Canon.ExtendedSurface.hom_ext (Canon.Bord.homMk_sound ⟨φ, hφ, hin, hout⟩)
    h.weight_eq_other.symm

/-- The morphism of the mapping cylinder of a diffeomorphism is the morphism which the proofs assign
to the diffeomorphism. -/
theorem homMk_mappingCylinder (f : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hf : M.surface.orientation.Preserves N.surface.orientation f) :
    homMk (BordismB.ExtendedBordismB.mappingCylinder f hf) =
      Canon.ExtendedSurface.ofDiffeomorph (S := equiv M) (T := equiv N) f
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hf) := by
  refine Canon.ExtendedSurface.hom_ext (Canon.Bord.homMk_sound ?_) rfl
  exact ⟨BordismB.mappingCylinderCopyDiffeomorph f hf,
    BordismB.isOrientationPreserving_mappingCylinderCopyDiffeomorph f hf,
    fun x => (BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
      BordismB.mappingCylinderCopyDiffeomorph_inCollar f hf p hp,
    fun x => (BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
      BordismB.mappingCylinderCopyDiffeomorph_outCollar f hf p hp⟩

/-- Two morphisms between equal extended surfaces are equal when their weights are and a
diffeomorphism that is the identity on the surfaces relates their bordisms. -/
theorem homMk_heq {S S' T T' : Canon.ExtendedSurface} (hS : S = S') (hT : T = T')
    {x : Canon.WeightedBordism S T} {y : Canon.WeightedBordism S' T'} (hw : x.weight = y.weight)
    (φ : x.bordism.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ y.bordism.carrier)
    (hφ : Canon.IsOrientationPreserving x.bordism.orientation y.bordism.orientation φ)
    {eS : S.surface.carrier → S'.surface.carrier} (heS : ∀ p, HEq (eS p) p)
    {eT : T.surface.carrier → T'.surface.carrier} (heT : ∀ p, HEq (eT p) p)
    (hin : ∀ q, φ (x.bordism.inCollar q) = y.bordism.inCollar (eS q.1, q.2))
    (hout : ∀ q, φ (x.bordism.outCollar q) = y.bordism.outCollar (eT q.1, q.2)) :
    HEq x.homMk y.homMk := by
  subst hS hT
  obtain rfl : eS = id := funext fun p => eq_of_heq (heS p)
  obtain rfl : eT = id := funext fun p => eq_of_heq (heT p)
  exact heq_of_eq (Canon.ExtendedSurface.hom_ext (Canon.Bord.homMk_sound
    ⟨φ, hφ, fun _ => .of_forall hin, fun _ => .of_forall hout⟩) hw)

/-- The morphism of a disjoint union of official extended bordisms is the disjoint union of the
morphisms, up to the equalities of `equiv_sum`. -/
theorem homMk_sum (W : BordismB.ExtendedBordismB M N) (W' : BordismB.ExtendedBordismB M' N') :
    homMk (W.sum W') = eqToHom (equiv_sum M M') ≫
      Canon.ExtendedSurface.sumHom (homMk W) (homMk W') ≫ eqToHom (equiv_sum N N').symm := by
  rw [conj_eqToHom_iff_heq _ _ (equiv_sum M M') (equiv_sum N N')]
  exact homMk_heq (x := (W.sum W').toOtherWeighted)
    (y := W.toOtherWeighted.sum W'.toOtherWeighted) (equiv_sum M M') (equiv_sum N N') rfl
    (W.toBordismB.sumCopyDiffeomorph W'.toBordismB)
    (W.toBordismB.isOrientationPreserving_sumCopyDiffeomorph W'.toBordismB)
    (eS := id) (fun _ => HEq.rfl) (eT := id) (fun _ => HEq.rfl)
    (W.toBordismB.sumCopyDiffeomorph_inCollar W'.toBordismB)
    (W.toBordismB.sumCopyDiffeomorph_outCollar W'.toBordismB)

end Published2.Links.ExtendedSurface

end
