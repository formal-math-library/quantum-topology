/-
Composition with a free bimodule category keeps the vertices of the gadget quiver.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.Image
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.Vertices

/-!
# Rigidity of the gadget over a semisimple tensor category

Let the gadget be its own composite with a bimodule category `Z` that is free of rank one on both
sides. Composition with a generator is a linear equivalence of the gadget, so it keeps the vertices
of the representations. It follows that the functor into the monoidal category given by a vertex is
an equivalence. The unit object need not be simple.

* `FurtherProofs.TVRT.Multifusion.isSupported_image`: supports are kept.
* `FurtherProofs.TVRT.Multifusion.isIso_image`: morphisms invertible at a vertex stay so.
* `FurtherProofs.TVRT.Multifusion.isEquivalence_value`: the functor given by a vertex.
-/

namespace FurtherProofs.TVRT.Multifusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable FieldTheoryResults.Spherical.Gadget
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [IsSemisimple C.carrier]
  {n : ℕ} {G : C.carrier} {f : Fin n → (G ⊗ G ⟶ G)} {hG : Detects G}
  {Z : FinBimodCat k C C}

attribute [local instance] abelianCarrier Rep.rightAction preservesFiniteColimits_tensorLeft
  imageRightLinear

variable (c : Composite (bimodule f hG) Z (bimodule f hG)) (m : Z.carrier)
  [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
  [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence]

include m in
/-- A representation vanishing at a vertex goes to one vanishing there. -/
theorem isZero_image {X : Rep G f} {p : Vert n} (hX : IsZero (X.obj p)) (z : Z.carrier) :
    IsZero ((image c X z).obj p) := by
  refine isZero_image_of_generator c m ?_ z
  have := isEquivalence_image c m
  have : (c.functor.functor.flip.obj m).Additive := (c.functor.isRightExactBilinear.2 m).1
  have : (c.functor.functor.flip.obj m).Linear k := (c.functor.isRightExactBilinear.2 m).2.1
  exact isZero_obj hG (c.functor.functor.flip.obj m) hX

include m in
/-- A representation supported at a vertex goes to one supported at that vertex. -/
theorem isSupported_image {X : Rep G f} {p : Vert n} (hX : X.IsSupported p) (z : Z.carrier) :
    (image c X z).IsSupported p :=
  fun q hq => isZero_image c m (hX q hq) z

include m in
/-- A morphism invertible at a vertex stays invertible there. -/
theorem isIso_image {X Y : Rep G f} (φ : X ⟶ Y) {p : Vert n} [IsIso (φ.app p)]
    (z : Z.carrier) : IsIso (((c.functor.functor.map φ).app z).app p) := by
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  let F : Rep G f ⥤ C.carrier := θ ⋙ Rep.ev p
  have : Mono (F.map φ) := Preadditive.mono_of_cancel_zero _ fun g hg => by
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _
      (KernelFork.mapIsLimit _ (Rep.kernelForkIsLimit φ) θ) (Rep.ev p)) g hg
    have hz : IsZero (F.obj (Rep.kernelRep φ)) :=
      isZero_image c m (X := Rep.kernelRep φ) (isZero_kernel_of_mono (φ.app p)) m
    exact hl.symm.trans (by rw [hz.eq_of_tgt l 0]; exact zero_comp)
  have : Epi (F.map φ) := Preadditive.epi_of_cancel_zero _ fun g hg => by
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _
      (CokernelCofork.mapIsColimit _ (Rep.cokernelCoforkIsColimit φ) θ) (Rep.ev p)) g hg
    have hz : IsZero (F.obj (Rep.cokernelRep φ)) :=
      isZero_image c m (X := Rep.cokernelRep φ) (isZero_cokernel_of_epi (φ.app p)) m
    exact hl.symm.trans (by rw [hz.eq_of_src l 0]; exact comp_zero)
  have hF : IsIso (F.map φ) := isIso_of_mono_of_epi _
  have h := congrArg (fun t => Rep.Hom.app t p) (imageIso_naturality c m φ z)
  have : IsIso (((c.functor.functor.map φ).app z).app p ≫
      (Rep.ev p).map (imageIso c m Y z).hom) := by
    refine (congrArg IsIso h).mpr ?_
    exact ((Rep.ev p).mapIso (imageIso c m X z) ≪≫
      (tensorRight _).mapIso (@asIso _ _ _ _ (F.map φ) hF)).isIso_hom
  have := ((Rep.ev p).mapIso (imageIso c m Y z)).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((Rep.ev p).map (imageIso c m Y z).hom) this ‹_›

include m in
/-- At a generator, the object of a unit at its vertex is invertible. -/
theorem exists_inverse_image_unitAt (p : Vert n) :
    ∃ d, Nonempty ((image c (unitAt p) m).obj p ⊗ d ≅ 𝟙_ C.carrier) ∧
      Nonempty (d ⊗ (image c (unitAt p) m).obj p ≅ 𝟙_ C.carrier) := by
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  have : θ.Linear k := (c.functor.isRightExactBilinear.2 m).2.1
  have : θ.asEquivalence.functor.Additive := ‹θ.Additive›
  have : θ.asEquivalence.functor.Linear k := ‹θ.Linear k›
  have : θ.inv.Additive := θ.asEquivalence.inverse_additive
  have : θ.inv.Linear k := θ.asEquivalence.inverseLinear k
  let X := θ.inv.obj (unitAt p)
  let e : θ.obj X ≅ unitAt p := θ.asEquivalence.counitIso.app (unitAt p)
  have hX : X.IsSupported p := fun q hq =>
    isZero_obj hG θ.inv (Rep.isSupported_single (G := G) (f := f) p (𝟙_ C.carrier) q hq)
  let d := (MonoidalRightAction.actionLeft C.carrier m).objPreimage (X.obj p ⊙ₗ m)
  have i : (image c (unitAt p) m).obj p ⊗ d ≅ 𝟙_ C.carrier :=
    (Rep.ev p).mapIso ((imageIso c m (unitAt p) (X.obj p ⊙ₗ m)).symm ≪≫
      (c.functor.balancing (unitAt p) (X.obj p) m).symm ≪≫ θ.mapIso (isoUnitAtAct hX) ≪≫ e) ≪≫
      eqToIso (Rep.single_obj_self (G := G) (f := f) p _)
  obtain ⟨S⟩ := exists_simpleBasis (k := k) (C := C.carrier)
  obtain ⟨j⟩ := S.nonempty_tensor_comm i
  exact ⟨d, ⟨i⟩, ⟨j⟩⟩

include m in
/-- The functor into the monoidal category given by a vertex is an equivalence. -/
theorem isEquivalence_value (p : Vert n) : (value c (unitAt p) p).IsEquivalence := by
  obtain ⟨d, ⟨i⟩, ⟨j⟩⟩ := exists_inverse_image_unitAt c m p
  have : (tensorLeft ((image c (unitAt p) m).obj p)).IsEquivalence :=
    isEquivalence_tensorLeft_of_tensorIso i j
  have : (MonoidalRightAction.actionLeft C.carrier m ⋙ value c (unitAt p) p).IsEquivalence :=
    Functor.isEquivalence_of_iso (NatIso.ofComponents (fun x =>
      (Rep.ev p).mapIso (Functor.RightLinear.μᵣIso (c.functor.functor.obj (unitAt p)) m x))
      fun {x y} g => congrArg (fun t => Rep.Hom.app t p)
        (μᵣ_naturality_right (c.functor.functor.obj (unitAt p)) m g) :
      tensorLeft ((image c (unitAt p) m).obj p) ≅
        MonoidalRightAction.actionLeft C.carrier m ⋙ value c (unitAt p) p)
  exact Functor.isEquivalence_of_comp_left (MonoidalRightAction.actionLeft C.carrier m) _

end

end FurtherProofs.TVRT.Multifusion
