import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.ConstantInitialColimit
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.OverSliceLifting

/-!
# The Čech conerve of an identity

In a quasicategory the identity of an object is final in the slice over that object, so the
constant functor at it is a power functor of it, and the constant augmented simplicial object is
an augmented Čech nerve of the identity.

## Main results

* `InfinityCat.isStronglyFinal_coneVertex_id`: the identity is final in the slice;
* `InfinityCat.isAugmentedCechNerve_const`, `InfinityCat.isAugmentedCechConerve_const`: constant
  diagrams are the Čech nerves and conerves of identities.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- The constant cocone at an initial object is a colimit cocone. -/
theorem isColimitCocone_const_of_isHomInitial [Quasicategory C] {x : C _⦋0⦌}
    (hx : IsHomInitial C x) (K : SSet.{u}) :
    IsColimitCocone (SSet.const x : K ⊗ Δ[1] ⟶ C) x := by
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := (SSet.const x : K ⟶ C)) _ x
    (comp_const _ _) (comp_const _ _),
    ← isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_forget_const hx K)]
  have h : (altSlice.forget (const x : K ⟶ C)).app (op ⦋0⦌)
      (altSlice.coconeVertexOf (const x) x (comp_const _ _) (comp_const _ _)) = x :=
    SSet.yonedaEquiv_const _
  rw [h]
  exact isStronglyInitial_of_isHomInitial hx

/-- The identity of an object is strongly final in the slice over it. -/
theorem isStronglyFinal_coneVertex_id [Quasicategory C] (d : C _⦋0⦌) (h : C.δ 0 (C.σ 0 d) = d) :
    IsStronglyFinal (altSliceOver.coneVertex d (C.σ 0 d) h) := by
  intro n σ hσ
  let B : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let E : (B ⊗ Δ[0]) ⊗ Δ[1] ⟶ C :=
    (σ ▷ Δ[0] ▷ Δ[1]) ≫ altSliceOver.eval (yonedaEquiv.symm d)
  let g : Δ[1] ⊗ B ⟶ C :=
    lift (lift (snd _ _) (stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫ E
  have hE₁ : ι₁ ≫ E = SSet.const d := by
    rw [ι₁_comp_assoc]
    ext m z
    refine (congrArg (fun φ : stdSimplex.obj m.unop ⊗ Δ[0] ⟶ C =>
      φ.app m (stdSimplex.objEquiv.symm (𝟙 m.unop), z.2)) (σ.app m z.1).2.2).trans ?_
    rw [SSet.yonedaEquiv_symm_zero]
    rfl
  obtain ⟨l, hl, hl₁⟩ := HomInitial.exists_extension_one
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (fun b => by simp [boundary_obj_eq_univ]) g (SSet.const d)
    (by
      ext m z
      exact congrArg (fun φ : B ⊗ Δ[0] ⟶ C =>
        φ.app m (z, (stdSimplex.isTerminalObj₀.from B).app m z)) hE₁)
    (fun k b _ hbA => by
      refine ⟨d, ?_⟩
      have hlast : (Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op b =
          (boundaryVertex.{u} n (Fin.last (n + 1))).1 := by
        obtain ⟨i, hi⟩ := not_not.1 hbA (Fin.last (n + 1))
        refine SSet.stdSimplex.ext _ _ fun o => ?_
        exact le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i)))
      rw [SSet.yonedaEquiv_comp]
      let c : B _⦋1⦌ := B.map (SimplexCategory.σ 0).op (boundaryVertex n (Fin.last (n + 1)))
      have hc : (σ.app _ c).1.1 = ((SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ▷ Δ[0]) ▷
          Δ[1]) ≫ snd _ _ ≫ yonedaEquiv.symm (C.σ 0 d) := by
        rw [NatTrans.naturality_apply, hσ]
        rfl
      refine Eq.trans (congrArg (g.app (op ⦋1⦌)) (a₂ := (SSet.yonedaEquiv (𝟙 Δ[1]), c))
        (Prod.ext rfl (Subtype.ext ?_))) ?_
      · exact (congrArg (fun q => (Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.σ (0 : Fin 1)).op q) hlast).trans rfl
      · change (σ.app (op ⦋1⦌) c).1.1.app (op ⦋1⦌) _ = _
        rw [hc]
        exact (SSet.yonedaEquiv (X := C)).apply_symm_apply (C.σ 0 d))
  let e' : Δ[n + 1] ⟶ C := HomInitial.endMap 0 _ ≫ l
  let E' : (Δ[n + 1] ⊗ Δ[0]) ⊗ Δ[1] ⟶ C := lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ l
  refine ⟨altSliceOver.lift E' e' ?_ ?_, altSliceOver.hom_ext ?_ ?_⟩
  · ext m z
    rfl
  · ext m z
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ m) z.1).trans ?_
    rw [SSet.yonedaEquiv_symm_zero]
    rfl
  · rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, altSliceOver.lift_eval]
    ext m z
    change l.app m (z.2, z.1.1.1) = _
    refine (congrArg (fun φ : Δ[1] ⊗ B ⟶ C => φ.app m (z.2, z.1.1)) hl).trans ?_
    change E.app m ((z.1.1, _), z.2) = E.app m ((z.1.1, z.1.2), z.2)
    congr 3
    exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · rw [Category.assoc, altSliceOver.lift_forget]
    ext m z
    refine (congrArg (fun φ : Δ[1] ⊗ B ⟶ C => φ.app m
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ Δ[1]).app m z, z)) hl).trans ?_
    have h₀ : ι₀ ≫ E = fst _ _ ≫ σ ≫ altSliceOver.forget _ := by
      rw [ι₀_comp_assoc, altSliceOver.ι₀_eval, whiskerRight_fst_assoc]
    exact congrArg (fun φ : B ⊗ Δ[0] ⟶ C =>
      φ.app m (z, (stdSimplex.isTerminalObj₀.from B).app m z)) h₀

/-- The constant augmented simplicial object at an object is an augmented Čech nerve of its
identity. -/
theorem isAugmentedCechNerve_const [Quasicategory C] {d : C _⦋0⦌} (f : Edge d d)
    (hf : f.edge = C.σ 0 d) :
    IsAugmentedCechNerve f
      (SSet.const d : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C) := by
  have hQ := quasicategory_altSliceOver d
  have : Quasicategory (altSliceOver (yonedaEquiv.symm d)).op := SSet.JoyalHorn.quasicategory_op
  let v := altSliceOver.coneVertex d f.edge f.tgt_eq
  have hv : IsStronglyFinal v := by
    have key : ∀ (ε : C _⦋1⦌) (h : C.δ 0 ε = d), ε = C.σ 0 d →
        IsStronglyFinal (altSliceOver.coneVertex d ε h) := by
      rintro ε h rfl
      exact isStronglyFinal_coneVertex_id d h
    exact key _ _ hf
  have hv' : IsHomInitial (altSliceOver (yonedaEquiv.symm d)).op (opObjEquiv.symm v) :=
    ((isStronglyFinal_iff_isStronglyInitial_op v).1 hv).isHomInitial
  refine ⟨SSet.const v, ⟨⟨(Edge.id v).ofEq (SSet.const_app_vertex _ _).symm rfl, ?_⟩,
    fun m => ?_⟩, ?_⟩
  · exact isInvertibleEdge_of_edge_eq (f := Edge.id v) rfl (isInvertibleEdge_id v)

  · have hc : pointsCocone (SSet.const v) m = SSet.const (opObjEquiv.symm v) := by
      ext i x
      rfl
    have hv₀ : (SSet.const v : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ _).app (op ⦋0⦌)
        (nerveEquiv.symm (op (FintypeCat.Skeleton.mk m))) = v := SSet.const_app_vertex _ _
    rw [hc]
    exact hv₀.symm ▸ isColimitCocone_const_of_isHomInitial hv' _
  · have hc : augmentedSimplicialPower (SSet.const v) ≫
        altSliceOver.forget (yonedaEquiv.symm d) = SSet.const d := by
      rw [augmentedSimplicialPower, comp_const, const_comp]
      congr 1
      change yonedaEquiv (yonedaEquiv.symm (C.δ 1 f.edge)) = d
      rw [Equiv.apply_symm_apply]
      exact f.src_eq
    rw [hc]
    exact areNaturallyEquivalent_refl _

/-- The constant augmented cosimplicial object at an object is an augmented Čech conerve of its
identity. -/
theorem isAugmentedCechConerve_const [Quasicategory C] (a : C _⦋0⦌) :
    IsAugmentedCechConerve (Edge.id a)
      (SSet.const a : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have h : oppositeAugmentedObject (SSet.const a) =
      (SSet.const (opObjEquiv.symm a) :
        nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C.op) := by
    ext i x
    rfl
  rw [IsAugmentedCechConerve, h]
  refine isAugmentedCechNerve_const _ ?_
  change opObjEquiv.symm (Edge.id a).edge = _
  rw [Edge.id_edge]
  refine opObjEquiv.injective ?_
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op a) (Subsingleton.elim _ _)

end InfinityCat
