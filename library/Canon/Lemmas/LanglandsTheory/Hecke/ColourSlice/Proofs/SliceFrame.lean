import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.OutputNodes
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.SliceParams
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget

/-!
# The frames of the chains in the slice of a transport to the output

Let `v` be a chain over the output of an operation.  A chain over the operation with a map of `v`
to its image is framed in the first bundle of `v`: uniquely so that the frames agree on the image.
Frames are natural, and the first and the last cut have the lattices of those of `v`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.sliceFrame`: the frame of a point of the slice.

## Main results

* `LanglandsTheory.Hecke.sliceFrame_map`, `LanglandsTheory.Hecke.sliceFrame_label`
* `LanglandsTheory.Hecke.sliceFrame_push`: naturality.
* `LanglandsTheory.Hecke.cutLattice_start`, `LanglandsTheory.Hecke.cutLattice_end`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend
open FactorisationOperation (Label colour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Push

variable {I : Type u} [Fintype I] {b : FrameBase X H I}
  {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {n : ℕ} {e : Fin n → Fin n → H}

/-- Images along equal morphisms are equal. -/
theorem push_congr {F G : A ⟶ B} (h : F = G)
    (hl : Function.Surjective (FactorisationOperation.labelMap F.operation))
    (hl' : Function.Surjective (FactorisationOperation.labelMap G.operation))
    (hB : (colour B.operation).isHecke = true) (f : Frame b A) :
    f.push F hl hB = f.push G hl' hB := by
  subst h
  rfl

/-- Lattices along a morphism to the image along one that changes only names. -/
theorem pushLattice_cutLattice_of_eq (hc : FDComod.IsComatrix (k := k) e) {W : ChainPoint.{u, u + 1}
    X (hopfGroup k H)} (g : Frame b A) (G : A ⟶ C)
    (hlG : Function.Surjective (FactorisationOperation.labelMap G.operation)) (f : Frame b W)
    (F : W ⟶ C) (hlF : Function.Surjective (FactorisationOperation.labelMap F.operation))
    (hC : (colour C.operation).isHecke = true) (hm : IsIso F.map)
    (h : f.push F hlF hC = g.push G hlG hC) (V : InputSet A.operation) (U : InputSet W.operation)
    (U' : InputSet C.operation)
    (hV : fullNode g.isHecke V ∅ ≤ (fullNode hC U' ∅).lift G.operation)
    (hU : fullNode f.isHecke U ∅ ≤ (fullNode hC U' ∅).lift F.operation)
    (hφ : (G.map ≫ inv F.map).hom.comp g.map.hom = f.map.hom) :
    pushLattice b.affine hφ (g.cutLattice e V) = f.cutLattice e U := by
  have key : ∀ (fC gC : Frame b C), fC = gC → ∀ (hF : F.map.hom.comp f.map.hom = fC.map.hom)
      (hG : G.map.hom.comp g.map.hom = gC.map.hom),
      pushLattice b.affine hF (f.cutLattice e U) = fC.cutLattice e U' →
      pushLattice b.affine hG (g.cutLattice e V) = gC.cutLattice e U' →
      pushLattice b.affine hφ (g.cutLattice e V) = f.cutLattice e U := by
    rintro fC _ rfl hF hG h₁ h₂
    have hback : (inv F.map).hom.comp fC.map.hom = f.map.hom := by
      rw [← hF]
      exact congrArg (fun m : W.algebra ⟶ W.algebra => m.hom.comp f.map.hom)
        (IsIso.hom_inv_id F.map)
    have e₁ : pushLattice b.affine hback (fC.cutLattice e U') = f.cutLattice e U := by
      rw [← h₁]
      exact (pushLattice_comp hF hback (g := F.map.hom) (g' := (inv F.map).hom)
        (g'' := AlgHom.id k W.algebra) (AlgHom.id_comp _)
        (congrArg CommAlgCat.Hom.hom (IsIso.hom_inv_id F.map)) _).trans
        (pushLattice_id rfl _ _)
    rw [← e₁, ← h₂]
    exact (pushLattice_comp hG hback (g := G.map.hom) (g' := (inv F.map).hom)
      (g'' := (G.map ≫ inv F.map).hom) hφ rfl _).symm
  exact key _ _ h rfl rfl (f.pushLattice_cutLattice e hc F hlF hC U U' hU)
    (g.pushLattice_cutLattice e hc G hlG hC V U' hV)

end Push

variable (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ : FactorisationOperation.{u + 1}} (hρ : (colour ρ).isHecke = true)
  (v : ChainFibre k H X (outputPart ρ))

/-- The slice under `v` of the transport to the output. -/
abbrev OutputSlice : ClassicalPrestack k :=
  sliceTotal (V := operationFibre (chainBase k H X) hC hC' (outputPart ρ))
    (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- An output of a Hecke colour. -/
theorem isHecke_of_eq {σ : FactorisationOperation.{u + 1}} (e : σ = ρ)
    (h : (colour ρ).isHecke = true) : (colour σ).isHecke = true :=
  e ▸ h

omit [IsAlgClosed k] in
include hρ in
/-- The output of `v` is of a Hecke colour. -/
theorem isHecke_output : (colour v.1.operation).isHecke = true :=
  isHecke_of_eq (ρ := outputPart ρ) v.2 hρ

/-- The parameters of the frames: the first bundle of `v`. -/
abbrev outputBase : FrameBase X H (ULift.{u} (Label v.1.operation)) :=
  startBase v.1 (isHecke_output hρ v)

variable {hC hC' v}
variable (y : (OutputSlice hC hC' v).obj)

/-- The map to the image of a point. -/
abbrev sliceImageHom : y.1.1 ⟶ (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).1 :=
  transportHom (chainBase k H X) hC (toOutputPart ρ) y.1

/-- The map from `v` to the image of a point. -/
abbrev slicePointHom : v.1 ⟶ (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).1 :=
  y.2.1

omit [IsAlgClosed k] in
/-- The map to the image changes names onto the output. -/
theorem sliceImageHom_facts :
    FactorisationOperation.inputsBelow (sliceImageHom y).operation =
        FactorisationOperation.heckeInputs y.1.1.operation ∧
      Function.Bijective (FactorisationOperation.labelMap (sliceImageHom y).operation) ∧
        ∀ j, FactorisationOperation.labelMap (sliceImageHom y).operation
          (labelsAt (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).2 j) =
            labelsAt y.1.2 j :=
  outputMap_facts y.1.2 (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).2
    (congrArg Prod.fst (map_transportHom (chainBase k H X) hC (toOutputPart ρ) y.1))

omit [IsAlgClosed k] in
/-- The map to the image is an isomorphism of algebras. -/
theorem isIso_sliceImageHom_map : IsIso (sliceImageHom y).map := by
  rw [show (sliceImageHom y).map = _ from
    congrArg Prod.snd (map_transportHom (chainBase k H X) hC (toOutputPart ρ) y.1)]
  infer_instance

omit [IsAlgClosed k] in
/-- The map from `v` changes names only. -/
theorem slicePointHom_facts :
    FactorisationOperation.inputsBelow (slicePointHom y).operation =
        FactorisationOperation.heckeInputs v.1.operation ∧
      Function.Bijective (FactorisationOperation.labelMap (slicePointHom y).operation) ∧
        ∀ j, FactorisationOperation.labelMap (slicePointHom y).operation
          (labelsAt (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).2 j) =
            labelsAt v.2 j :=
  let h := identityMap_facts (o := (slicePointHom y).operation) v.2
    (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).2
    (fiber_map_fst (chainBase k H X) y.2)
  ⟨h.1, h.2.1, h.2.2.1⟩

omit [IsAlgClosed k] in
include hρ in
/-- The image of a point is over a Hecke colour. -/
theorem isHecke_image :
    (colour (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).1.operation).isHecke = true :=
  isHecke_of_eq (ρ := outputPart ρ) (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).2 hρ

/-- The frame of the image of a point. -/
abbrev imageFrame : Frame (outputBase hρ v)
    (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).1 :=
  (startFrame v.1 (isHecke_output hρ v)).push (slicePointHom y) (slicePointHom_facts y).2.1.2
    (isHecke_image hρ y)

theorem existsUnique_sliceFrame : ∃! f : Frame (outputBase hρ v) y.1.1,
    f.push (sliceImageHom y) (sliceImageHom_facts y).2.1.2 (isHecke_image hρ y) = imageFrame hρ y :=
  Frame.existsUnique_push_eq (sliceImageHom y) (sliceImageHom_facts y).2.1.2 (isHecke_image hρ y)
    (sliceImageHom_facts y).2.1 (isIso_sliceImageHom_map y) (isHecke_of_eq y.1.2 hρ) _

/-- **The frame of a point of the slice.** -/
def sliceFrame : Frame (outputBase hρ v) y.1.1 :=
  (existsUnique_sliceFrame hρ y).choose

theorem sliceFrame_push_sliceImageHom :
    (sliceFrame hρ y).push (sliceImageHom y) (sliceImageHom_facts y).2.1.2 (isHecke_image hρ y) =
      imageFrame hρ y :=
  (existsUnique_sliceFrame hρ y).choose_spec.1

/-- **Its map of parameters is that of the slice.** -/
theorem sliceFrame_map :
    (sliceFrame hρ y).map = sliceParam (chainBase k H X) hC hC' (toOutputPart ρ) v y := by
  have h : (sliceFrame hρ y).map ≫ (sliceImageHom y).map = 𝟙 v.1.algebra ≫ (slicePointHom y).map :=
    congrArg Frame.map (sliceFrame_push_sliceImageHom hρ y)
  have e : (sliceImageHom y).map =
      eqToHom (transportObj_snd (chainBase k H X) hC (toOutputPart ρ) y.1) :=
    congrArg Prod.snd (map_transportHom (chainBase k H X) hC (toOutputPart ρ) y.1)
  rw [e, Category.id_comp] at h
  show _ = (slicePointHom y).map ≫ eqToHom _
  rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **Its labels are those of `v`.** -/
theorem sliceFrame_label (j : Label ρ) :
    (sliceFrame hρ y).label (labelsAt y.1.2 j) = ULift.up (labelsAt v.2 j) := by
  have h := congrFun (congrArg Frame.label (sliceFrame_push_sliceImageHom hρ y))
    (labelsAt (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).2 j)
  rw [Frame.push_label, Frame.push_label, Function.comp_apply, Function.comp_apply,
    (sliceImageHom_facts y).2.2 j, (slicePointHom_facts y).2.2 j, startFrame_label] at h
  exact h

variable {y}
variable {y' : (OutputSlice hC hC' v).obj} (φ : y ⟶ y')

omit [IsAlgClosed k] in
/-- A morphism of the slice changes names only. -/
theorem sliceHom_facts :
    Function.Bijective (FactorisationOperation.labelMap (φ.1.1 : y.1.1 ⟶ y'.1.1).operation) ∧
      ∀ U : InputSet ρ, fullNode (isHecke_of_eq y.1.2 hρ) (inputsAt y.1.2 U) ∅ ≤
        (fullNode (isHecke_of_eq y'.1.2 hρ) (inputsAt y'.1.2 U) ∅).lift
          (φ.1.1 : y.1.1 ⟶ y'.1.1).operation :=
  let h := identityMap_facts (o := (φ.1.1 : y.1.1 ⟶ y'.1.1).operation) y.1.2 y'.1.2
    (fiber_map_fst (chainBase k H X) φ.1)
  ⟨h.2.1, fun U => h.2.2.2 _ _ U⟩

/-- **Frames are natural.** -/
theorem sliceFrame_push :
    (sliceFrame hρ y).push φ.1.1 (sliceHom_facts hρ φ).1.2 (isHecke_of_eq y'.1.2 hρ) =
      sliceFrame hρ y' := by
  let t := sliceImageHom y
  let t' := sliceImageHom y'
  let Fφ : (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).1 ⟶
      (transportObj (chainBase k H X) hC (toOutputPart ρ) y'.1).1 :=
    ((operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)).map φ.1).1
  have nat : (φ.1.1 : y.1.1 ⟶ y'.1.1) ≫ t' = t ≫ Fφ :=
    ((existsUnique_transportMap (chainBase k H X) hC hC' (toOutputPart ρ) φ.1).choose_spec.1.2).symm
  have hm : slicePointHom y ≫ Fφ = slicePointHom y' := congrArg Subtype.val φ.2
  have hlF : Function.Bijective (FactorisationOperation.labelMap Fφ.operation) :=
    (identityMap_facts (o := Fφ.operation)
      (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).2
      (transportObj (chainBase k H X) hC (toOutputPart ρ) y'.1).2
      (fiber_map_fst (chainBase k H X)
        ((operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)).map φ.1))).2.1
  have hsurj : ∀ {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (F : A ⟶ B) (G : B ⟶ C),
      Function.Surjective (FactorisationOperation.labelMap F.operation) →
      Function.Surjective (FactorisationOperation.labelMap G.operation) →
      Function.Surjective (FactorisationOperation.labelMap (F ≫ G).operation) :=
    fun F G hF hG j => by
    obtain ⟨i, rfl⟩ := hF j
    obtain ⟨l, rfl⟩ := hG i
    exact ⟨l, FactorisationOperation.labelMap_comp G.operation l⟩
  refine (existsUnique_sliceFrame hρ y').choose_spec.2 _ ?_
  show Frame.push _ _ _ _ = (startFrame v.1 (isHecke_output hρ v)).push (slicePointHom y') _ _
  rw [← Frame.push_comp _ _ _ _ _ _ (hsurj _ _ (sliceHom_facts hρ φ).1.2
      (sliceImageHom_facts y').2.1.2),
    push_congr nat _ (hsurj t Fφ (sliceImageHom_facts y).2.1.2 hlF.2),
    Frame.push_comp t (sliceImageHom_facts y).2.1.2 (isHecke_image hρ y) Fφ hlF.2 _ _,
    sliceFrame_push_sliceImageHom, imageFrame,
    ← Frame.push_comp (slicePointHom y) _ _ Fφ hlF.2 _
      (hsurj _ Fφ (slicePointHom_facts y).2.1.2 hlF.2),
    push_congr hm _ (slicePointHom_facts y').2.1.2]

section Ends

variable {n : ℕ} {e : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) e)
  (y : (OutputSlice hC hC' v).obj)

include hc in
/-- The lattices of cuts that the map to the image matches with cuts of `v`. -/
theorem cutLattice_of_end (V : InputSet v.1.operation) (U : InputSet y.1.1.operation)
    (U' : InputSet (transportObj (chainBase k H X) hC (toOutputPart ρ) y.1).1.operation)
    (hV : fullNode (isHecke_output hρ v) V ∅ ≤
      (fullNode (isHecke_image hρ y) U' ∅).lift (slicePointHom y).operation)
    (hU : fullNode (sliceFrame hρ y).isHecke U ∅ ≤
      (fullNode (isHecke_image hρ y) U' ∅).lift (sliceImageHom y).operation) :
    pushLattice (outputBase hρ v).affine (AlgHom.comp_id (sliceFrame hρ y).map.hom)
        ((startFrame v.1 (isHecke_output hρ v)).cutLattice e V) =
      (sliceFrame hρ y).cutLattice e U := by
  have := isIso_sliceImageHom_map y
  have hφ : (slicePointHom y).map ≫ inv (sliceImageHom y).map = (sliceFrame hρ y).map := by
    have h : (sliceFrame hρ y).map ≫ (sliceImageHom y).map =
        𝟙 v.1.algebra ≫ (slicePointHom y).map :=
      congrArg Frame.map (sliceFrame_push_sliceImageHom hρ y)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have key : ∀ (φ : v.1.algebra →ₐ[k] y.1.1.algebra)
      (h : φ.comp (startFrame v.1 (isHecke_output hρ v)).map.hom = (sliceFrame hρ y).map.hom),
      φ = ((slicePointHom y).map ≫ inv (sliceImageHom y).map).hom →
      pushLattice (outputBase hρ v).affine h
          ((startFrame v.1 (isHecke_output hρ v)).cutLattice e V) =
        (sliceFrame hρ y).cutLattice e U := by
    rintro φ h rfl
    exact pushLattice_cutLattice_of_eq hc (startFrame v.1 (isHecke_output hρ v)) (slicePointHom y)
      (slicePointHom_facts y).2.1.2 (sliceFrame hρ y) (sliceImageHom y)
      (sliceImageHom_facts y).2.1.2 (isHecke_image hρ y) (isIso_sliceImageHom_map y)
      (sliceFrame_push_sliceImageHom hρ y) V U U' hV hU h
  exact key _ (AlgHom.comp_id _) (congrArg CommAlgCat.Hom.hom hφ).symm

include hc in
/-- **The first cut has the lattice of that of `v`.** -/
theorem cutLattice_start :
    pushLattice (outputBase hρ v).affine (AlgHom.comp_id (sliceFrame hρ y).map.hom)
        ((startFrame v.1 (isHecke_output hρ v)).cutLattice e (startInputs _)) =
      (sliceFrame hρ y).cutLattice e (startInputs _) :=
  cutLattice_of_end hρ hc y _ _ (startInputs _)
    (cut_le_lift (slicePointHom_facts y).1 (slicePointHom_facts y).2.1.2 _ _).1
    (cut_le_lift (sliceImageHom_facts y).1 (sliceImageHom_facts y).2.1.2 _ _).1

include hc in
/-- **The last cut has the lattice of that of `v`.** -/
theorem cutLattice_end :
    pushLattice (outputBase hρ v).affine (AlgHom.comp_id (sliceFrame hρ y).map.hom)
        ((startFrame v.1 (isHecke_output hρ v)).cutLattice e (endInputs _)) =
      (sliceFrame hρ y).cutLattice e (endInputs _) :=
  cutLattice_of_end hρ hc y _ _ (endInputs _)
    (cut_le_lift (slicePointHom_facts y).1 (slicePointHom_facts y).2.1.2 _ _).2
    (cut_le_lift (sliceImageHom_facts y).1 (sliceImageHom_facts y).2.1.2 _ _).2

end Ends

end LanglandsTheory.Hecke
