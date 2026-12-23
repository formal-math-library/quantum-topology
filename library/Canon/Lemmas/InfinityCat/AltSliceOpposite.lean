import Canon.InfinityCat.OppositeEdge
import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# Power functors in an opposite slice from copowers in a slice

The opposite of the slice of an ∞-category under a vertex `x` is the slice of the opposite over
`x`.  Hence a functor from finite sets to the slice under `x` that sends every finite set to the
coproduct of copies of its value at the point gives a power functor of that value in the slice of
the opposite over `x`.

## Main definitions and results

* `InfinityCat.altSlice.toOverOp`: the isomorphism of slices.
* `InfinityCat.altSlice.isPowerFunctor_oppositePower`: the power functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.altSlice

attribute [local instance] SSet.opFunctor_isEquivalence

variable {C Z : SSet.{u}}

/-- The tautological cylinder of the slice under a vertex. -/
noncomputable def cylinder (x : C _⦋0⦌) :
    altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⊗ Δ[1] ⟶ C where
  app d := ↾fun s => s.1.1.1.app d
    (((SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0),
      SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)), s.2) :
        (((Δ[0] : SSet.{u}) ⊗ SSet.stdSimplex.obj d.unop) ⊗ Δ[1]).obj d)
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨⟨G, v⟩, hG⟩, e⟩ := s
    exact ConcreteCategory.congr_hom (G.naturality φ)
      (((SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0),
        SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)), e) :
          (((Δ[0] : SSet.{u}) ⊗ SSet.stdSimplex.obj d.unop) ⊗ Δ[1]).obj d)

variable {x : C _⦋0⦌}

/-- The tautological cylinder at a map given by a pair. -/
theorem lift_cylinder (G : ((Δ[0] : SSet.{u}) ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
    (h₀ : ι₀ ≫ G = fst _ Z ≫ SSet.const x) (h₁ : ι₁ ≫ G = snd _ Z ≫ v) :
    (lift G v h₀ h₁ ▷ Δ[1]) ≫ cylinder x =
      (CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) ▷ Δ[1]) ≫ G := by
  ext d ⟨z, e⟩
  change G.app d ((_, ((yonedaEquiv (n := d.unop)).symm z).app d
    (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop))), e) = _
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  exact congrArg (fun w => G.app d ((_, w), e)) (Functor.map_id_apply Z _ z)

/-- The tautological cylinder starts at `x`. -/
theorem ι₀_cylinder : ι₀ ≫ cylinder x = SSet.const x := by
  obtain ⟨G, v, h₀, h₁, e⟩ := exists_lift_eq (𝟙 (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)))
  have h := congrArg (fun f => ι₀ ≫ (f ▷ Δ[1]) ≫ cylinder x) e
  rw [lift_cylinder, ι₀_comp_assoc, h₀, comp_const, comp_const, id_whiskerRight,
    Category.id_comp] at h
  exact h.symm

/-- The tautological cylinder ends at the projection. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder x = forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) := by
  obtain ⟨G, v, h₀, h₁, e⟩ := exists_lift_eq (𝟙 (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)))
  have hv : v = forget _ := by
    rw [← lift_forget' G v h₀ h₁, e, Category.id_comp]
  have h := congrArg (fun f => ι₁ ≫ (f ▷ Δ[1]) ≫ cylinder x) e
  rw [lift_cylinder, ι₁_comp_assoc, h₁, lift_snd_assoc, Category.id_comp, id_whiskerRight,
    Category.id_comp, hv] at h
  exact h.symm

/-- A map to the slice under a vertex is determined by its cylinder and its projection. -/
theorem hom_ext_cylinder {f g : Z ⟶ altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : (f ▷ Δ[1]) ≫ cylinder x = (g ▷ Δ[1]) ≫ cylinder x) (h' : f ≫ forget _ = g ≫ forget _) :
    f = g := by
  obtain ⟨G, v, h₀, h₁, rfl⟩ := exists_lift_eq f
  obtain ⟨G', v', h₀', h₁', rfl⟩ := exists_lift_eq g
  rw [lift_forget', lift_forget'] at h'
  rw [lift_cylinder, lift_cylinder] at h
  have := congrArg ((snd (Δ[0] : SSet.{u}) Z ▷ Δ[1]) ≫ ·) h
  simp only [← comp_whiskerRight_assoc] at this
  rw [show snd (Δ[0] : SSet.{u}) Z ≫ CartesianMonoidalCategory.lift
      (SSet.stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) = 𝟙 _ from
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
    id_whiskerRight, Category.id_comp, Category.id_comp] at this
  subst this h'
  rfl

variable (x)

/-- An object under `x`, read in the opposites, is an object over `x`. -/
noncomputable def toOverOp : (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).op ⟶
    altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : C.op _⦋0⦌)) :=
  altSliceOver.lift ((fst _ _ ▷ Δ[1]) ≫ opCylinder _ ≫ opFunctor.map (cylinder x))
    (opFunctor.map (forget _))
    (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_opCylinder, ← Functor.map_comp, ι₁_cylinder])
    (by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_opCylinder, ← Functor.map_comp, ι₀_cylinder,
        opFunctor_map_const, comp_const, (Equiv.symm_apply_eq _).2 (yonedaEquiv_const _).symm,
        comp_const])

/-- The comparison takes the tautological cocone to the opposite of the tautological cylinder. -/
theorem toOverOp_cocone :
    (toOverOp x ▷ Δ[1]) ≫ altSliceOver.cocone (opObjEquiv.symm x : C.op _⦋0⦌) =
      opCylinder _ ≫ opFunctor.map (cylinder x) := by
  have h := congrArg ((CartesianMonoidalCategory.lift (𝟙 _)
    (SSet.stdSimplex.isTerminalObj₀.from _) ▷ Δ[1]) ≫ ·)
      (altSliceOver.whiskerRight_comp_cocone (toOverOp x))
  rw [toOverOp, altSliceOver.lift_eval] at h
  simp only [← comp_whiskerRight_assoc, lift_fst, lift_fst_assoc, id_whiskerRight,
    Category.id_comp] at h
  exact h

/-- The comparison commutes with the projections. -/
theorem toOverOp_forget : toOverOp x ≫ altSliceOver.forget _ =
    opFunctor.map (forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) :=
  altSliceOver.lift_forget _ _ _ _

/-- **The opposite of the slice under `x` is the slice of the opposite over `x`.** -/
instance isIso_toOverOp : IsIso (toOverOp x) := by
  let U : SSet.{u} := altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let W : SSet.{u} := altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : C.op _⦋0⦌))
  let Ψ : U.op ⟶ W := toOverOp x
  let i : W.op.op ≅ W := opFunctorCompOpFunctorIso.app W
  let H' : W.op.op ⊗ Δ[1] ⟶ C.op := (i.hom ▷ Δ[1]) ≫ altSliceOver.cocone _
  let v : W.op ⟶ C := opFunctor.preimage (X := W.op) (Y := C)
    (i.hom ≫ altSliceOver.forget _)
  have hv : opFunctor.map v = i.hom ≫ altSliceOver.forget _ := Functor.map_preimage _ _
  have h₀ : ι₀ ≫ unopCylinder (A := W.op) H' = SSet.const x := by
    refine opFunctor.map_injective ?_
    rw [map_ι₀_unopCylinder]
    change ι₁ ≫ (i.hom ▷ Δ[1]) ≫ _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, opFunctor_map_const]
  have h₁ : ι₁ ≫ unopCylinder (A := W.op) H' = v := by
    refine opFunctor.map_injective ?_
    rw [map_ι₁_unopCylinder]
    change ι₀ ≫ (i.hom ▷ Δ[1]) ≫ _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hv]
  let back : W.op ⟶ U := lift ((snd _ _ ▷ Δ[1]) ≫ unopCylinder (A := W.op) H') v
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const]) (by rw [ι₁_comp_assoc, h₁])
  have hback : (back ▷ Δ[1]) ≫ cylinder x = unopCylinder (A := W.op) H' := by
    rw [lift_cylinder, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp]
  let Φ : W ⟶ U.op := i.inv ≫ opFunctor.map back
  have hΦΨ : Φ ≫ Ψ = 𝟙 W := by
    refine altSliceOver.hom_ext_cocone ?_
    rw [comp_whiskerRight, Category.assoc, toOverOp_cocone, comp_whiskerRight, Category.assoc,
      ← Category.assoc (opFunctor.map back ▷ _), whiskerRight_opCylinder, Category.assoc,
      ← Functor.map_comp, hback, opCylinder_map_unopCylinder, ← comp_whiskerRight_assoc,
      i.inv_hom_id]
  have hΨΦ : Ψ ≫ Φ = 𝟙 U.op := by
    obtain ⟨p, hp⟩ := opFunctor.map_surjective (X := U) (Y := U) (Ψ ≫ Φ)
    have e : (Ψ ≫ Φ) ≫ Ψ = Ψ := by rw [Category.assoc, hΦΨ, Category.comp_id]
    rw [← hp, ← opFunctor.map_id U]
    refine congrArg opFunctor.map (hom_ext_cylinder ?_ ?_)
    · refine unopCylinder_injective ?_
      rw [id_whiskerRight, Category.id_comp, Functor.map_comp, ← Category.assoc,
        ← whiskerRight_opCylinder, Category.assoc, hp, ← toOverOp_cocone,
        ← comp_whiskerRight_assoc]
      exact congrArg (fun f => (f ▷ Δ[1]) ≫ _) e
    · refine opFunctor.map_injective ?_
      rw [Functor.map_comp, hp, Category.id_comp, ← toOverOp_forget, ← Category.assoc]
      exact congrArg (· ≫ _) e
  exact ⟨Φ, hΨΦ, hΦΨ⟩

/-- The vertex of the slice under `x` given by an edge out of `x`. -/
noncomputable def edgeVertex {y : C _⦋0⦌} (ε : Edge x y) :
    (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm ε.edge) y
    (by
      rw [ι₀_snd_yonedaEquiv_symm, ε.src_eq, (Equiv.eq_symm_apply _).2 (yonedaEquiv_const x)])
    (by
      rw [ι₁_snd_yonedaEquiv_symm, ε.tgt_eq, (Equiv.eq_symm_apply _).2 (yonedaEquiv_const y)])

/-- The tautological cylinder at the vertex of an edge is the edge. -/
theorem edgeVertex_cylinder {y : C _⦋0⦌} (ε : Edge x y) :
    (SSet.yonedaEquiv.symm (edgeVertex x ε) ▷ Δ[1]) ≫ cylinder x =
      snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge := by
  ext d ⟨z, t⟩
  rfl

/-- The vertex of an edge goes to the vertex of the opposite edge. -/
theorem toOverOp_edgeVertex {y : C _⦋0⦌} (ε : Edge x y) :
    (toOverOp x).app (op ⦋0⦌) (opObjEquiv.symm (edgeVertex x ε)) =
      altSliceOver.coneVertex (opObjEquiv.symm x) (opEdge ε).edge (opEdge ε).tgt_eq := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · ext d ⟨⟨s, o⟩, e⟩
    rfl
  · change (yonedaEquiv (n := ⦋0⦌)).symm (opObjEquiv.symm (edgeVertex x ε)) ≫
      opFunctor.map (forget _) = yonedaEquiv.symm (C.op.δ 1 (opEdge ε).edge)
    refine (yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)
    rw [(opEdge ε).src_eq]
    exact congrArg opObjEquiv.symm (yonedaEquiv_const y)

variable {x}

/-- The functor to the slice of the opposite over `x` given by a functor to the slice under
`x`. -/
noncomputable def oppositePower
    (F : nerve FintypeCat.Skeleton.{u} ⟶ altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) :
    nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶
      altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : C.op _⦋0⦌)) :=
  (nerveOppositeIso _).hom ≫ opFunctor.map F ≫ toOverOp x

private theorem map_heq_of_eq {A B : Type*} [Preorder A] [Category* B] (G : A ⥤ B) {a b a' b' : A}
    (f : a ⟶ b) (f' : a' ⟶ b') (ha : a = a') (hb : b = b') : HEq (G.map f) (G.map f') := by
  subst ha hb
  rw [Subsingleton.elim f f']

/-- **Copowers under `x` give powers over `x` in the opposite.** -/
theorem isPowerFunctor_oppositePower
    (F : nerve FintypeCat.Skeleton.{u} ⟶ altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (c : (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (e : Edge c (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk 1))))
    (he : IsInvertibleEdge e)
    (hF : ∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ F)
      (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n)))) :
    IsPowerFunctor ((toOverOp x).app (op ⦋0⦌) (opObjEquiv.symm c)) (oppositePower F) := by
  refine ⟨⟨((opEdge e).map (toOverOp x)).ofEq ?_ rfl, ?_⟩, fun n => ?_⟩
  · refine congrArg (fun z => (toOverOp x).app _ (opObjEquiv.symm (F.app _ z))) ?_
    exact nerveEquiv.injective rfl
  · exact isInvertibleEdge_of_edge_eq rfl (IsInvertibleEdge.map
      ((isInvertibleEdge_opEdge_iff e).2 he) (toOverOp x))
  · let U : SSet.{u} := altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    let i := opFunctorCompOpFunctorIso.{u}
    have hrev : nerveReverse FintypeCat.Skeleton.{u} ≫
        opFunctor.map (nerveOppositeIso FintypeCat.Skeleton.{u}).hom =
          (i.app (nerve FintypeCat.Skeleton.{u})).inv := by
      ext d σ
      refine Functor.hext (fun j => ?_) fun a b g => ?_
      · change σ.obj j.rev.rev = σ.obj j
        rw [Fin.rev_rev]
      · exact map_heq_of_eq σ _ g (Fin.rev_rev _) (Fin.rev_rev _)
    have h := (hF n).comp_iso ((i.app U).symm ≪≫ opFunctor.mapIso (asIso (toOverOp x)))
    have hnat : ∀ {A : SSet.{u}} (g : A ⟶ U),
        (i.app A).inv ≫ opFunctor.map (opFunctor.map g) = g ≫ (i.app U).inv :=
      fun g => (i.inv.naturality g).symm
    have hc : pointsCocone (oppositePower F) n = (nerveCocone (pointsCofan n) ≫ F) ≫
        ((i.app U).symm ≪≫ opFunctor.mapIso (asIso (toOverOp x))).hom := by
      rw [pointsCocone, oppositePower, Functor.map_comp, Functor.map_comp, reassoc_of% hrev,
        ← Category.assoc (i.app _).inv, hnat]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
    rw [hc]
    convert h using 2
    rfl

end InfinityCat.altSlice
