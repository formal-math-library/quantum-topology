import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Objects under a vertex and objects over it in the opposite

For `g : D ⟶ C` and a vertex `c` the opposite of `c / g` is `gᵒᵖ / c`.  So an initial object
under `c` is a final object over `c` in the opposite.  Cylinders pass to opposites with their
ends exchanged.

## Main results

* `InfinityCat.unopCylinder`: the cylinder of a cylinder between opposites.
* `InfinityCat.underObjectsOpIso`: the isomorphism.
* `InfinityCat.exists_isStronglyFinal_overObjects_op`,
  `InfinityCat.exists_isStronglyInitial_underObjects`: initial and final vertices correspond.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A A' C D X : SSet.{u}}

attribute [local instance] SSet.opFunctor_isEquivalence

/-- The inverse of `opCylinder`. -/
noncomputable def opCylinderInv (A : SSet.{u}) : (A ⊗ Δ[1]).op ⟶ A.op ⊗ Δ[1] :=
  A.op ◁ (stdSimplex.opIso ⦋1⦌).hom

/-- `opCylinderInv` is a left inverse. -/
theorem opCylinder_opCylinderInv (A : SSet.{u}) : opCylinder A ≫ opCylinderInv A = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rfl
  · exact congrArg (fun f => snd A.op Δ[1] ≫ f) (stdSimplex.opIso ⦋1⦌).inv_hom_id

/-- `opCylinderInv` is a right inverse. -/
theorem opCylinderInv_opCylinder (A : SSet.{u}) : opCylinderInv A ≫ opCylinder A = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext (X := A.op) (Y := (Δ[1] : SSet.{u}).op) _ _ ?_ ?_
  · rfl
  · exact congrArg (fun f => snd A.op (Δ[1] : SSet.{u}).op ≫ f)
      (stdSimplex.opIso ⦋1⦌).hom_inv_id

/-- The cylinder of a cylinder between opposites. -/
noncomputable def unopCylinder (H : A.op ⊗ Δ[1] ⟶ X.op) : A ⊗ Δ[1] ⟶ X :=
  opFunctor.preimage (X := A ⊗ Δ[1]) (Y := X) (opCylinderInv A ≫ H)

/-- The opposite of `unopCylinder` is the cylinder. -/
theorem opCylinder_map_unopCylinder (H : A.op ⊗ Δ[1] ⟶ X.op) :
    opCylinder A ≫ opFunctor.map (unopCylinder H) = H := by
  rw [unopCylinder, Functor.map_preimage]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ H) (opCylinder_opCylinderInv A))).trans (Category.id_comp H)

/-- A cylinder is determined by its opposite. -/
theorem unopCylinder_injective {f f' : A ⊗ Δ[1] ⟶ X}
    (h : opCylinder A ≫ opFunctor.map f = opCylinder A ≫ opFunctor.map f') : f = f' := by
  refine opFunctor.map_injective ?_
  have := congrArg (opCylinderInv A ≫ ·) h
  simpa only [← Category.assoc, opCylinderInv_opCylinder, Category.id_comp] using this

/-- The start of `unopCylinder` is the opposite of the end. -/
theorem map_ι₀_unopCylinder (H : A.op ⊗ Δ[1] ⟶ X.op) :
    opFunctor.map (ι₀ ≫ unopCylinder H) = ι₁ ≫ H := by
  conv_rhs => rw [← opCylinder_map_unopCylinder H, ← Category.assoc, ι₁_opCylinder]
  exact opFunctor.map_comp _ _

/-- The end of `unopCylinder` is the opposite of the start. -/
theorem map_ι₁_unopCylinder (H : A.op ⊗ Δ[1] ⟶ X.op) :
    opFunctor.map (ι₁ ≫ unopCylinder H) = ι₀ ≫ H := by
  conv_rhs => rw [← opCylinder_map_unopCylinder H, ← Category.assoc, ι₀_opCylinder]
  exact opFunctor.map_comp _ _

/-- `opCylinder` is natural. -/
theorem whiskerRight_opCylinder (i : A' ⟶ A) :
    (opFunctor.map i ▷ Δ[1]) ≫ opCylinder A = opCylinder A' ≫ opFunctor.map (i ▷ Δ[1]) :=
  rfl

/-- The opposite of an object under `c`, as an object over it in the opposite. -/
noncomputable def underObjectsToOverOp (g : D ⟶ C) (c : C _⦋0⦌) :
    (underObjects g c).op ⟶ overObjects (opFunctor.map g) (opObjEquiv.symm c : C.op _⦋0⦌) :=
  overObjects.mk (opFunctor.map (underObjects.base g c))
    (opCylinder (underObjects g c) ≫ opFunctor.map (underObjects.homotopy (𝟙 _))) (by
      rw [← Category.assoc, ι₀_opCylinder, ← Functor.map_comp,
        (underObjects.homotopy_ends (𝟙 (underObjects g c))).2, Category.id_comp,
        Functor.map_comp]) (by
      rw [← Category.assoc, ι₁_opCylinder, ← Functor.map_comp,
        (underObjects.homotopy_ends (𝟙 (underObjects g c))).1]
      exact opFunctor_map_const c)

/-- For `g : D ⟶ C` the opposite of `c / g` is `gᵒᵖ / c`. -/
theorem isIso_underObjectsToOverOp (g : D ⟶ C) (c : C _⦋0⦌) :
    IsIso (underObjectsToOverOp g c) := by
  let U : SSet.{u} := underObjects g c
  let W : SSet.{u} := overObjects (opFunctor.map g) (opObjEquiv.symm c : C.op _⦋0⦌)
  let Ψ : U.op ⟶ W := underObjectsToOverOp g c
  let i : W.op.op ≅ W := opFunctorCompOpFunctorIso.app W
  let H' : W.op.op ⊗ Δ[1] ⟶ C.op := (i.hom ▷ Δ[1]) ≫ overObjects.homotopy (𝟙 W)
  let bW : W.op ⟶ D := opFunctor.preimage (X := W.op) (Y := D)
    (i.hom ≫ overObjects.base _ _)
  have hb : opFunctor.map bW = i.hom ≫ overObjects.base _ _ := Functor.map_preimage _ _
  let ψ : W.op ⟶ U := underObjects.mk bW (unopCylinder (A := W.op) H') (by
      refine opFunctor.map_injective ?_
      rw [map_ι₀_unopCylinder]
      change ι₁ ≫ (i.hom ▷ Δ[1]) ≫ _ = _
      rw [ι₁_comp_assoc, overObjects.ι₁_homotopy, comp_const]
      exact (opFunctor_map_const c).symm) (by
      refine opFunctor.map_injective ?_
      rw [map_ι₁_unopCylinder]
      change ι₀ ≫ (i.hom ▷ Δ[1]) ≫ _ = _
      rw [ι₀_comp_assoc, overObjects.ι₀_homotopy, Category.id_comp, Functor.map_comp, hb,
        Category.assoc])
  let Φ : W ⟶ U.op := i.inv ≫ opFunctor.map ψ
  have hΦΨ : Φ ≫ Ψ = 𝟙 W := by
    refine overObjects.hom_ext ?_ ?_
    · simp only [Ψ, underObjectsToOverOp]
      rw [Category.assoc, overObjects.mk_base, Category.assoc, ← Functor.map_comp,
        underObjects.mk_base, hb, ← Category.assoc, i.inv_hom_id]
    · simp only [Ψ, underObjectsToOverOp]
      rw [overObjects.homotopy_comp, overObjects.homotopy_mk, comp_whiskerRight, Category.assoc,
        ← Category.assoc (opFunctor.map ψ ▷ _), whiskerRight_opCylinder, Category.assoc,
        ← Functor.map_comp, ← underObjects.homotopy_comp, Category.comp_id,
        underObjects.homotopy_mk, opCylinder_map_unopCylinder, ← comp_whiskerRight_assoc,
        i.inv_hom_id, id_whiskerRight, Category.id_comp]
  have hΨΦ : Ψ ≫ Φ = 𝟙 U.op := by
    obtain ⟨p, hp⟩ := opFunctor.map_surjective (X := U) (Y := U) (Ψ ≫ Φ)
    rw [← hp, ← opFunctor.map_id U]
    refine congrArg opFunctor.map (underObjects.hom_ext ?_ ?_)
    · refine opFunctor.map_injective ?_
      rw [Functor.map_comp, hp, Category.assoc, Category.assoc, ← Functor.map_comp,
        underObjects.mk_base, hb, ← Category.assoc i.inv, i.inv_hom_id, Category.id_comp,
        Category.id_comp]
      simp only [Ψ, underObjectsToOverOp]
      rw [overObjects.mk_base]
    · rw [← Category.comp_id p, underObjects.homotopy_comp]
      refine unopCylinder_injective ?_
      rw [Functor.map_comp, ← Category.assoc, ← whiskerRight_opCylinder, Category.assoc, hp]
      have e := congrArg overObjects.homotopy
        ((Category.assoc Ψ Φ Ψ).trans ((congrArg (Ψ ≫ ·) hΦΨ).trans (Category.comp_id Ψ)))
      simp only [Ψ, underObjectsToOverOp] at e ⊢
      rw [overObjects.homotopy_comp, overObjects.homotopy_mk] at e
      exact e
  exact ⟨Φ, hΨΦ, hΦΨ⟩

/-- The opposite of `c / g` and `gᵒᵖ / c` as isomorphic simplicial sets. -/
noncomputable def underObjectsOpIso (g : D ⟶ C) (c : C _⦋0⦌) :
    (underObjects g c).op ≅ overObjects (opFunctor.map g) (opObjEquiv.symm c : C.op _⦋0⦌) :=
  have := isIso_underObjectsToOverOp g c
  asIso (underObjectsToOverOp g c)

/-- A vertex stays strongly final under an isomorphism. -/
theorem IsStronglyFinal.app_of_isIso {φ : A ⟶ A'} [IsIso φ] {x : A _⦋0⦌}
    (h : IsStronglyFinal x) : IsStronglyFinal (φ.app _ x) := fun n σ hσ => by
  obtain ⟨τ, hτ⟩ := h n (σ ≫ inv φ) ((congrArg ((inv φ).app _) hσ).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) (op ⦋0⦌)) x))
  exact ⟨τ ≫ φ, by rw [← Category.assoc, hτ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- If `c / g` has a strongly initial vertex, `gᵒᵖ / c` has a strongly final one. -/
theorem exists_isStronglyFinal_overObjects_op (g : D ⟶ C) (c : C _⦋0⦌)
    (h : ∃ v : (underObjects g c) _⦋0⦌, IsStronglyInitial v) :
    ∃ u : (overObjects (opFunctor.map g) (opObjEquiv.symm c : C.op _⦋0⦌)) _⦋0⦌,
      IsStronglyFinal u := by
  obtain ⟨v, hv⟩ := h
  have hfin : IsStronglyFinal (X := (underObjects g c).op) (opObjEquiv.symm v) :=
    (isStronglyFinal_iff_isStronglyInitial_op _).2
      ((isStronglyInitial_app_iff_of_isIso (opFunctorCompOpFunctorIso.hom.app _) _).1 hv)
  exact ⟨_, hfin.app_of_isIso (φ := (underObjectsOpIso g c).hom)⟩

/-- If `gᵒᵖ / c` has a strongly final vertex, `c / g` has a strongly initial one. -/
theorem exists_isStronglyInitial_underObjects (g : D ⟶ C) (c : C _⦋0⦌)
    (h : ∃ u : (overObjects (opFunctor.map g) (opObjEquiv.symm c : C.op _⦋0⦌)) _⦋0⦌,
      IsStronglyFinal u) :
    ∃ v : (underObjects g c) _⦋0⦌, IsStronglyInitial v := by
  obtain ⟨u, hu⟩ := h
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (opFunctorCompOpFunctorIso.hom.app _) _).2
    ((isStronglyFinal_iff_isStronglyInitial_op _).1
      (hu.app_of_isIso (φ := (underObjectsOpIso g c).inv)))⟩

end InfinityCat
