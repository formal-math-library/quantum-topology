import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleEdges
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleFamilies
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleOfSection

/-!
# A map of right modules that moves the algebra on the right

For a unit `c` of a monoid `G` the map `x ↦ x * c⁻¹` is one of right modules among left
`G`-modules, between `G` and itself, that conjugates the algebra on the right by `c`.

* `FoundationalLemmas.OverAlgebra.exists_rightModule_edge_not_fixed`: if `c` is not central it is
  no edge of bimodules over `G` and `G`, although both its ends are bimodules over them.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

/-- A right module among left `A`-modules whose modules at the algebra letters are `B` is a
bimodule over `A` and `B`. -/
theorem exists_bimodule_vertex {C : SSet.{u}} {q : C ⟶ bmNerve.{u}}
    {A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌} {B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌}
    (v : (rightModuleObjects (leftModuleOperadOver.proj q A) : SSet.{u}) _⦋0⦌)
    (h : assToRM ≫ relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ v) ≫
      leftModuleOperadOver.toModule q A =
        relativeFunctorSpace.toHom ((bmSideAlgebras q 1).ι.app _ B)) :
    ∃ w : (bimoduleObjectsOver q A B) _⦋0⦌, (pullback.fst _ _ : bimoduleObjectsOver q A B ⟶
      rightModuleObjects (leftModuleOperadOver.proj q A)).app _ w = v := by
  have key : ∀ {P S : SSet.{u}} (x : ((ihom P).obj S) _⦋0⦌),
      SSet.yonedaEquiv.symm x = curry (fst P Δ[0] ≫ mapOfVertex x) := fun x =>
    (Equiv.symm_apply_eq _).2 (yonedaEquiv_curry_mapOfVertex x).symm
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm v) (𝟙 Δ[0]) (pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))), by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]⟩
  rw [Category.id_comp, Category.assoc, bimoduleAlgebraRestriction_fst, const_comp]
  refine Eq.trans ?_ ((SSet.yonedaEquiv_symm_zero _).symm.trans (key _)).symm
  rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
    key, curry_pre_app_assoc, ← curry_natural_right]
  refine congrArg curry ?_
  simp only [← Category.assoc]
  rw [whiskerRight_fst]
  simp only [Category.assoc]
  exact congrArg (fst _ _ ≫ ·) h

variable {G : Type} [Monoid G] (c : Gˣ)

/-- The twist by `c` on the right alone is constant on the colour `a₋`. -/
theorem bmAlgColour_zero_twistNerve :
    bmAlgColour 0 ▷ (Δ[1] : SSet.{u}) ≫ twistNerve ![1, c] =
      fst _ _ ≫ algebraMapOf (EndWord.multiplication G) 0 := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (EndWord.multiplication G).map ((BM.algColour 0).map (a.1.down.map f)) ≫
    twistMap (ends ![1, c] _ * (ends ![1, c] _)⁻¹) _ = _
  refine (congrArg ((EndWord.multiplication G).map ((BM.algColour 0).map (a.1.down.map f)) ≫ ·)
    (EndWord.Hom.ext_of_eq rfl fun j v => ?_ :
      twistMap (ends ![1, c] _ * (ends ![1, c] _)⁻¹) ((BM.algColour 0).obj (a.1.down.obj q)) =
        𝟙 _)).trans (Category.comp_id _)
  have h : ∀ s t : Fin 2, (ends ![1, c] s * (ends ![1, c] t)⁻¹) 0 = 1 := fun s t => by
    fin_cases s <;> fin_cases t <;> simp [ends]
  change ↑((ends ![1, c] _ * (ends ![1, c] _)⁻¹) 0) * v j _ *
    ↑((ends ![1, c] _ * (ends ![1, c] _)⁻¹) 0)⁻¹ = v j _
  rw [h]
  simp

/-- For a unit that is not central, `x ↦ x * c⁻¹` is an edge of right modules among the left
modules over a monoid, between two bimodules over it, and is no edge of bimodules over it. -/
theorem exists_rightModule_edge_not_fixed {g : G} (hc : ↑c * g ≠ g * c) :
    ∃ e : (rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G) (monoidAlgebra G 0)) :
        SSet.{u}) _⦋1⦌,
      (∀ i : Fin 2, ∃ v : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0)
        (monoidAlgebra G 1)) _⦋0⦌, (pullback.fst _ _ : bimoduleObjectsOver (endOver.{u} G)
          (monoidAlgebra G 0) (monoidAlgebra G 1) ⟶ _).app _ v =
            (rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G)
              (monoidAlgebra G 0)) : SSet.{u}).δ i e ∧ IsRegularBimodule v) ∧
      ¬ ∃ e' : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)) _⦋1⦌,
        (pullback.fst _ _ : bimoduleObjectsOver (endOver.{u} G)
          (monoidAlgebra G 0) (monoidAlgebra G 1) ⟶ _).app _ e' = e := by
  have hT := twistNerve_over.{u} (G := G) ![1, c]
  have hA : bmAlgColour 0 ▷ (Δ[1] : SSet.{u}) ≫ twistNerve ![1, c] =
      fst _ _ ≫ relativeFunctorSpace.toHom
        ((bmSideAlgebras (endOver.{u} G) 0).ι.app _ (monoidAlgebra G 0)) :=
    (bmAlgColour_zero_twistNerve c).trans (by rw [monoidAlgebra, toHom_algebraOfSection])
  have hinert : ∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) (e : bmNerve.{u} _⦋1⦌),
      IsInertOver bmProj e → IsInertOver (endOver.{u} G ≫ bmProj)
        ((lift (𝟙 bmNerve.{u}) (const t) ≫ twistNerve ![1, c]).app _ e) := fun t e he => by
    rw [twistNerve_end]
    exact ((monoidSection G).edge e he.1).1
  have hend : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌,
      lift (𝟙 rmNerve.{u}) (const t) ≫ familyOverAlgebra hT hinert hA =
        modulesOfSection (monoidSection G) := fun t => by
    have hp : lift (𝟙 rmNerve.{u}) (const t) ≫ familyOverAlgebra hT hinert hA ≫
        leftModuleOperadOver.proj _ _ = modulesOfSection.{u} (monoidSection G) ≫
          leftModuleOperadOver.proj (endOver.{u} G) (monoidAlgebra G 0) := by
      rw [familyOverAlgebra_proj, lift_fst]
      exact (modulesOfSection_proj _).symm
    refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad _).ι).1
      (pullback.hom_ext ?_ ?_)) ((Category.assoc _ _ _).trans hp)
    · simp only [Category.assoc]
      refine Eq.trans ?_ (modulesOfSection_fst (monoidSection G)).symm
      rw [familyOverAlgebra, pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, familyModules,
        pullback.lift_fst, ← curry_natural_left]
      refine congrArg curry ?_
      rw [← twistNerve_end ![1, c] t]
      rfl
    · simp only [Category.assoc]
      have hf := leftModuleOperadOver.fst_proj (endOver.{u} G) (monoidAlgebra G 0)
      exact (congrArg (fun φ => lift (𝟙 rmNerve.{u}) (const t) ≫
        familyOverAlgebra hT hinert hA ≫ φ) hf).trans
          (hp.trans (congrArg (modulesOfSection.{u} (monoidSection G) ≫ ·) hf.symm))
  set l := Subcomplex.lift _ (range_familyFunctors hT hinert hA fun t e he => by
    rw [hend t]
    exact isInertOver_modulesOfSection _ e he)
  have hl : l ≫ (rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G)
      (monoidAlgebra G 0))).ι ≫ pullback.fst _ _ = curry (familyOverAlgebra hT hinert hA) :=
    (Subcomplex.lift_ι_assoc _ _ _).trans (pullback.lift_fst _ _ _)
  set d : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _) with hd
  have hhom : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, relativeFunctorSpace.toHom
      ((rightModuleObjects _).ι.app _ (l.app _ t)) =
        modulesOfSection (monoidSection G) := fun t => by
    rw [relativeFunctorSpace.toHom, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hl]
    exact (SSet.OverAlgebra.mapOfVertex_curry_app _ t).trans (hend t)
  have hmod : modulesOfSection.{u} (monoidSection G) ≫
      leftModuleOperadOver.toModule (endOver.{u} G) (monoidAlgebra G 0) =
        prModuleSlice ≫ sectionNerve (EndWord.multiplication G) := modulesOfSection_toModule _
  have hreg : ∀ v : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0)
      (monoidAlgebra G 1)) _⦋0⦌, ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, (pullback.fst _ _ :
        bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1) ⟶ _).app _ v =
          l.app _ t → IsRegularBimodule v := fun v t h => by
    rw [IsRegularBimodule, h, hhom]
    exact hmod
  refine ⟨l.app _ d, fun i => ?_, ?_⟩
  · rw [← SSet.δ_naturality_apply]
    set t := (Δ[1] : SSet.{u}).δ i d
    obtain ⟨v, hv'⟩ := exists_bimodule_vertex (B := monoidAlgebra G 1) (l.app _ t) (by
      rw [hhom]
      refine (congrArg (assToRM ≫ ·) hmod).trans ?_
      rw [← Category.assoc, assToRM_prModuleSlice]
      exact (toHom_algebraOfSection (monoidSection G) 1).symm)
    exact ⟨v, hv', hreg v t hv'⟩
  rintro ⟨e', he'⟩
  have hδ : ∀ i : Fin 2, IsRegularBimodule
      ((bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)).δ i e') :=
    fun i => hreg _ ((Δ[1] : SSet.{u}).δ i d) <|
      (SSet.δ_naturality_apply (pullback.fst _ _ : bimoduleObjectsOver (endOver.{u} G)
        (monoidAlgebra G 0) (monoidAlgebra G 1) ⟶ _) i e').trans
          ((congrArg (fun z => (rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G)
            (monoidAlgebra G 0)) : SSet.{u}).δ i z) he').trans
              (SSet.δ_naturality_apply l i d).symm)
  have hcomp : ∀ x, bimoduleComponent e' x = x * ↑c⁻¹ := fun x => by
    have he : (bimoduleEval (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)).app _
        (rmNerve.{u}.σ 0 (rmVertex moduleRM), e') =
        (ULift.up (ComposableArrows.mk₁ (twistMap ![1, c]
          (BM.pr (LM.ofColor .m) (RM.reverse.obj moduleRM)))) : (endTotal.{u} G) _⦋1⦌) := by
      have h : rmNerve.{u} ◁ l ≫ uncurry ((rightModuleObjects (leftModuleOperadOver.proj
          (endOver.{u} G) (monoidAlgebra G 0))).ι ≫ pullback.fst _ _) =
            familyOverAlgebra hT hinert hA := by
        rw [← uncurry_natural_left, hl, uncurry_curry]
      rw [bimoduleEval, uncurry_natural_left]
      refine (congrArg (fun z : (rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G)
          (monoidAlgebra G 0)) : SSet.{u}) _⦋1⦌ =>
        (leftModuleOperadOver.toModule (endOver.{u} G) (monoidAlgebra G 0)).app (op ⦋1⦌)
          ((uncurry ((rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G)
            (monoidAlgebra G 0))).ι ≫ pullback.fst _ _)).app (op ⦋1⦌)
              ((rmNerve.{u}.σ 0 (rmVertex moduleRM), z) :
                (rmNerve.{u} ⊗ (rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G)
                  (monoidAlgebra G 0)) : SSet.{u}) : SSet.{u}) _⦋1⦌))) he').trans ?_
      refine (congrArg ((leftModuleOperadOver.toModule _ _).app _) (congrArg
        (fun φ : rmNerve.{u} ⊗ Δ[1] ⟶ _ => φ.app (op ⦋1⦌)
          (rmNerve.{u}.σ 0 (rmVertex moduleRM), d)) h)).trans ?_
      refine (congrArg (fun φ : rmNerve.{u} ⊗ Δ[1] ⟶ endTotal.{u} G => φ.app (op ⦋1⦌)
        (rmNerve.{u}.σ 0 (rmVertex moduleRM), d))
          (familyOverAlgebra_toModule hT hinert hA)).trans ?_
      refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change (EndWord.multiplication G).map (BM.prFunctor.map _) ≫
        twistMap (ends ![1, c] 1 * (ends ![1, c] 0)⁻¹) _ = twistMap ![1, c] _
      rw [show ends ![1, c] 1 * (ends ![1, c] 0)⁻¹ = ![1, c] by simp [ends]]
      refine (congrArg (fun a => (EndWord.multiplication G).map a ≫ _) ?_).trans
        ((congrArg (· ≫ _) ((EndWord.multiplication G).map_id _)).trans (Category.id_comp _))
      refine (congrArg BM.prFunctor.map ?_).trans (BM.prFunctor.map_id _)
      exact Prod.ext rfl (RM.reverse.map_id moduleRM)
    rw [bimoduleComponent, he]
    refine (dif_pos
      (show 0 < (BM.pr (LM.ofColor .m) (RM.reverse.obj moduleRM)).n by decide)).trans ?_
    change ↑(1 : Gˣ) * x * ↑c⁻¹ = x * ↑c⁻¹
    simp
  have h := bimoduleEdge_equivariant e' (hδ 1) (hδ 0) 1 g
  rw [hcomp, hcomp, one_mul, one_mul] at h
  refine hc ?_
  have h' := congrArg (fun y : G => (c : G) * y * (c : G)) h
  simp only [mul_assoc, Units.inv_mul, mul_one] at h'
  simp only [← mul_assoc, Units.mul_inv, one_mul] at h'
  exact h'

end FoundationalLemmas.OverAlgebra

end
