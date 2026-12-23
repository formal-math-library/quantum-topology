/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Monoidal
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Plain
import Canon.Lemmas.ComplementaryLemmas.HQFT.CobordismBordism
import Canon.Lemmas.HQFT.GCobordism.Proofs.Monoidal
import Canon.Lemmas.HQFT.GluingBordism

/-!
# The bordisms under `G`-cobordisms

A `G`-cobordism without its map is a morphism of the bordism category.

## Main definitions and results

* `HQFT.GCob.forget E`: the functor from `Cob^G` to the bordism category that forgets the maps.
* `HQFT.GCob.forget_cyl`, `HQFT.GCob.tensor_forget`: mapping cylinders and disjoint unions.
-/

open scoped Manifold ContDiff
open Set CategoryTheory ComplementaryLemmas BordismB DefectTQFT

universe v w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {R S T U : HomotopyXManifold.{0} X x 2}

/-- The closed oriented surface under a homotopy X-surface. -/
abbrev HomotopyXManifold.surface (S : HomotopyXManifold.{0} X x 2) :
    BordismB.ClosedOrientedManifold 2 :=
  closedManifold S.toPointedClosedManifold

/-- An X-homeomorphism preserves the orientations of the closed surfaces. -/
theorem HomotopyXManifold.XHomeomorph.preserves (e : S.XHomeomorph T) :
    S.surface.orientation.Preserves T.surface.orientation e.toDiffeomorph :=
  (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 e.isPreserving

/-- The isomorphism of the bordism category that an X-homeomorphism gives. -/
def HomotopyXManifold.XHomeomorph.surfaceIso (e : S.XHomeomorph T) : S.surface ≅ T.surface :=
  ClosedOrientedManifold.isoOfDiffeo (M := S.surface) (N := T.surface) e.toDiffeomorph e.preserves

namespace GCobordism

/-- The bordism under a `G`-cobordism. -/
def bordism (M : GCobordism S T) : BordismB S.surface T.surface :=
  ((cobordismBordism M.space.toCobordism).relabelIn (M' := S.surface) M.source.toDiffeomorph
    M.source.preserves).relabelOut (N' := T.surface) M.target.toDiffeomorph.symm
      M.target.symm.preserves

/-- The incoming end of the bordism under a `G`-cobordism. -/
theorem bordism_inCollar (M : GCobordism S T) (s : S.M) :
    M.bordism.inCollar (Manifold.halfLineMk 0, s) = M.space.incl₀ (M.source.toDiffeomorph s) :=
  (exists_collars M.space.toCobordism).choose_spec.choose_spec.2.2.2.2.2.1 _

/-- The outgoing end of the bordism under a `G`-cobordism. -/
theorem bordism_outCollar (M : GCobordism S T) (t : T.M) :
    M.bordism.outCollar (Manifold.halfLineMk 0, t) = M.space.incl₁ (M.target.toDiffeomorph t) :=
  (exists_collars M.space.toCobordism).choose_spec.choose_spec.2.2.2.2.2.2 _

/-- A bordism that is diffeomorphic to a `G`-cobordism is the bordism under it. -/
theorem mk_eq_mk_bordism (M : GCobordism S T) {B : BordismB S.surface T.surface}
    (f : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.space.W)
    (hf : B.orientation.Preserves M.space.orientation.toOrientation f)
    (hs : ∀ s, f (B.inCollar (Manifold.halfLineMk 0, s)) =
      M.space.incl₀ (M.source.toDiffeomorph s))
    (ht : ∀ t, f (B.outCollar (Manifold.halfLineMk 0, t)) =
      M.space.incl₁ (M.target.toDiffeomorph t)) : BordismB.Hom.mk B = .mk M.bordism :=
  BordismB.Hom.mk_eq_mk (equiv_of_boundary f hf (fun s => (hs s).trans (M.bordism_inCollar s).symm)
    fun t => (ht t).trans (M.bordism_outCollar t).symm)

/-- Equivalent `G`-cobordisms have the same bordism. -/
theorem IsEquivalent.mk_bordism {M M' : GCobordism S T} (h : M.IsEquivalent M') :
    BordismB.Hom.mk M.bordism = .mk M'.bordism := by
  obtain ⟨f, -, ho, -, hs, ht⟩ := h
  exact M'.mk_eq_mk_bordism f ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 ho)
    (fun s => (congrArg f (M.bordism_inCollar s)).trans (hs s))
    fun t => (congrArg f (M.bordism_outCollar t)).trans (ht t)

/-- The bordism under a gluing is the composite of the bordisms. -/
theorem IsGluing.mk_bordism {M : GCobordism S T} {N : GCobordism T U} {P : GCobordism S U}
    (h : M.IsGluing N P) :
    (BordismB.Hom.mk M.bordism).comp (.mk N.bordism) = .mk P.bordism := by
  obtain ⟨W₀, W₁, W, f, D, a, b, b', c, a', c', rfl, rfl, rfl, hb, ha, hc⟩ := h.exists_ofX
  obtain ⟨j₀, j₁, hj, -⟩ := ShortProofs.SurgeryHQFT.exists_bordismGluing D (K := ∅) isClosed_empty
    (empty_disjoint _)
  let A := (SurgeryHQFT.cobordismBordism W₀).relabelIn (M' := S.surface) a.toDiffeomorph
    a.preserves
  let B := (ShortProofs.SurgeryHQFT.attachedBordism f).relabelOut (N' := U.surface)
    c.toDiffeomorph.symm c.symm.preserves
  let p : S.surface ⟶ W₀.xBase₁.toHomotopy.surface := BordismB.Hom.mk A
  let q : W₀.xBase₁.toHomotopy.surface ⟶ U.surface := BordismB.Hom.mk B
  have hM : BordismB.Hom.mk (ofX W₀ a b).bordism = p ≫ b.surfaceIso.inv := by
    refine Eq.trans ?_
      (BordismB.Hom.mk_comp_ofDiffeo (P := T.surface) A b.toDiffeomorph.symm b.symm.preserves).symm
    exact (mk_eq_mk_bordism _ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      (fun s => SurgeryHQFT.cobordismBordism_inCollar W₀ _)
      fun t => SurgeryHQFT.cobordismBordism_outCollar W₀ _).symm
  have hN : BordismB.Hom.mk (ofX W₁ b' c).bordism = b.surfaceIso.hom ≫ q := by
    refine Eq.trans ?_
      (BordismB.Hom.ofDiffeo_comp_mk (M' := T.surface) B b.toDiffeomorph b.preserves).symm
    exact (mk_eq_mk_bordism _ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      (fun t => (SurgeryHQFT.cobordismBordism_inCollar W₁ _).trans (congrArg W₁.incl₀ (hb t)))
      fun u => SurgeryHQFT.cobordismBordism_outCollar W₁ _).symm
  refine (congrArg₂ BordismB.Hom.comp hM hN).trans ?_
  change (p ≫ b.surfaceIso.inv) ≫ b.surfaceIso.hom ≫ q = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  refine (BordismB.Hom.mk_comp_mk_eq_of_isGluing ((hj.relabelIn (M' := S.surface) a.toDiffeomorph
    a.preserves).relabelOut (P' := U.surface) c.toDiffeomorph.symm c.symm.preserves)).trans ?_
  exact mk_eq_mk_bordism _ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    (fun s => (SurgeryHQFT.cobordismBordism_inCollar W _).trans (congrArg W.incl₀ (ha s)))
    fun u => (SurgeryHQFT.cobordismBordism_outCollar W _).trans (congrArg W.incl₁ (hc u))

end GCobordism

namespace GCob

variable {E : PointedEilenbergMacLaneOne G X x}

/-- The bordism under a mapping cylinder. -/
theorem mk_bordism_mappingCylinder (e : S.XHomeomorph T) :
    BordismB.Hom.mk (mappingCylinder e).bordism = e.surfaceIso.hom := by
  let B := (BordismB.cylinder T.surface).relabelIn (M' := S.surface) e.toDiffeomorph e.preserves
  have h : e.surfaceIso.hom = BordismB.Hom.mk B := (Category.comp_id _).symm.trans
    (BordismB.Hom.ofDiffeo_comp_mk (M' := S.surface) (BordismB.cylinder T.surface) e.toDiffeomorph
      e.preserves)
  rw [h]
  let C := SurgeryHQFT.cobordismBordism T.strict.cylinderCobordism
  have ho : C.orientation.Preserves (BordismB.cylinder T.surface).orientation
      (Diffeomorph.refl (𝓡∂ (2 + 1)) C.carrier ∞) :=
    ShortProofs.SurgeryHQFT.preserves_id_cylinderCobordism T.strict
  exact (GCobordism.mk_eq_mk_bordism _ (Diffeomorph.refl (𝓡∂ (2 + 1)) B.carrier ∞)
    ho.diffeomorph_symm
    (fun s => InstantonFloer.OrientedCylinder.inEnd_cylinder T.surface _)
    fun t => InstantonFloer.OrientedCylinder.outEnd_cylinder T.surface _).symm

variable {S' T' : HomotopyXManifold.{0} X x 2}

/-- The orientation of the surface under a disjoint union. -/
theorem orientation_sum (S T : HomotopyXManifold.{0} X x 2) :
    (S.surface.sum T.surface).orientation = (S.sum T).surface.orientation :=
  Manifold.Orientation.ext (by rintro (m | m) <;> rfl)

/-- The identity of a disjoint union preserves the orientations of the closed surfaces. -/
theorem preserves_sum (S T : HomotopyXManifold.{0} X x 2) :
    (S.surface.sum T.surface).orientation.Preserves (S.sum T).surface.orientation
      (Diffeomorph.refl (𝓡 2) (S.M ⊕ T.M) ∞) :=
  orientation_sum S T ▸ Manifold.Orientation.Preserves.id _

/-- The surface under a disjoint union is the disjoint union of the surfaces. -/
def surfaceSum (S T : HomotopyXManifold.{0} X x 2) :
    S.surface.sum T.surface ≅ (S.sum T).surface :=
  ClosedOrientedManifold.isoOfDiffeo (M := S.surface.sum T.surface) (N := (S.sum T).surface)
    (Diffeomorph.refl _ _ _) (preserves_sum S T)

/-- The bordism under a disjoint union. -/
theorem tensor_mk_bordism (M : GCobordism S T) (M' : GCobordism S' T') :
    ((BordismB.Hom.mk M.bordism).tensor (.mk M'.bordism)).comp (surfaceSum T T').hom =
      (surfaceSum S S').hom.comp (.mk (M.sum M').bordism) := by
  refine BordismB.Hom.mk_comp_ofDiffeo_eq (W := M.bordism.sum M'.bordism)
    (W' := (M.sum M').bordism) (M' := (S.sum S').surface) (N' := (T.sum T').surface)
    (equiv_of_boundary (Diffeomorph.refl _ _ _) ?_ ?_ ?_)
  · have h : (M.bordism.sum M'.bordism).orientation = (M.sum M').bordism.orientation :=
      Manifold.Orientation.ext (by rintro (m | m) <;> rfl)
    exact h ▸ Manifold.Orientation.Preserves.id _
  · rintro (s | s)
    · exact (congrArg Sum.inl (M.bordism_inCollar s)).trans
        ((M.sum M').bordism_inCollar (.inl s)).symm
    · exact (congrArg Sum.inr (M'.bordism_inCollar s)).trans
        ((M.sum M').bordism_inCollar (.inr s)).symm
  · rintro (t | t)
    · exact (congrArg Sum.inl (M.bordism_outCollar t)).trans
        ((M.sum M').bordism_outCollar (.inl t)).symm
    · exact (congrArg Sum.inr (M'.bordism_outCollar t)).trans
        ((M.sum M').bordism_outCollar (.inr t)).symm

variable (E) in
/-- **The functor that forgets the maps**, from the category `Cob^G` to the bordism category. -/
def forget : GCob E ⥤ BordismB.ClosedOrientedManifold 2 where
  obj S := HomotopyXManifold.surface S
  map := Quotient.lift (fun M => BordismB.Hom.mk M.bordism) fun _ _ h => h.mk_bordism
  map_id S := mk_bordism_mappingCylinder (.refl S)
  map_comp := by
    rintro S T U ⟨M⟩ ⟨N⟩
    obtain ⟨P, hP⟩ := M.exists_isGluing N
    exact (congrArg _ (hom_comp_hom (E := E) hP)).trans hP.mk_bordism.symm

/-- The functor that forgets the maps, on mapping cylinders. -/
theorem forget_cyl (e : S.XHomeomorph T) : (forget E).map (cyl e) = e.surfaceIso.hom :=
  mk_bordism_mappingCylinder e

/-- The functor that forgets the maps, on disjoint unions. -/
theorem tensor_forget (p : (of S : GCob E) ⟶ of T) (q : (of S' : GCob E) ⟶ of T') :
    (BordismB.Hom.tensor ((forget E).map p) ((forget E).map q)).comp (surfaceSum T T').hom =
      (surfaceSum S S').hom.comp ((forget E).map (union p q)) := by
  obtain ⟨M, rfl⟩ := exists_hom p
  obtain ⟨M', rfl⟩ := exists_hom q
  exact tensor_mk_bordism M M'

end GCob

end HQFT

end
