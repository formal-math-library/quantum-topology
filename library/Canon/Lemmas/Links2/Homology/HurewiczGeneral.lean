/-
The Hurewicz map of the fundamental group as a case of the Hurewicz map of the homotopy groups.
-/
import Canon.AlgebraicTopology.Hurewicz.Basic
import Canon.Lemmas.Links2.Homology.Hurewicz

/-!
# The Hurewicz map of the fundamental group and of the first homotopy group

## Main result

* `Published2.Homology.hurewiczMap_pi1EquivFundamentalGroup`: under the identification of the
  first homotopy group with the fundamental group, the Hurewicz map `hurewiczMap` is the case
  `n = 1` of the Hurewicz map `HomotopyGroup.hurewicz n` of the homotopy groups.
-/

universe u

open AlgebraicTopology CategoryTheory Opposite Simplicial

namespace Published2.Homology

/-- The image under a chain map `φ` of the homology class of a cycle given by a morphism `f`, seen
in the chains modulo boundaries, is the class of `f ≫ φ`. -/
private theorem liftCycles_homologyMap_ι {C : Type*} [Category C] [Preadditive C]
    [CategoryWithHomology C] {K L : ChainComplex C ℕ} (φ : K ⟶ L) {A : C} (f : A ⟶ K.X 1)
    (hf : f ≫ K.d 1 0 = 0) :
    (K.liftCycles f 0 (ChainComplex.next_nat_succ 0) hf ≫ K.homologyπ 1) ≫
      HomologicalComplex.homologyMap φ 1 ≫ L.homologyι 1 = f ≫ φ.f 1 ≫ L.pOpcycles 1 := by
  rw [HomologicalComplex.homologyι_naturality, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.p_opcyclesMap]

variable {X : Type u} [TopologicalSpace X]

/-- The Hurewicz map of the fundamental group is the Hurewicz map of the first homotopy group. -/
theorem hurewiczMap_pi1EquivFundamentalGroup (x : X) (p : HomotopyGroup (Fin 1) X x) :
    (hurewiczMap x (HomotopyGroup.pi1EquivFundamentalGroup p)).toAdd =
      HomotopyGroup.hurewicz 1 x p := by
  induction p using Quotient.ind with | _ γ =>
  apply (ModuleCat.mono_iff_injective
    ((Hurewicz.chains X (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyι 1)).1 inferInstance
  rw [toAdd_hurewiczMap]
  let g : Path x x := genLoopEquivOfUnique (Fin 1) γ
  refine (Hurewicz.homologyι_loopClass_mk (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
    g).trans ?_
  let q : unitInterval → unitInterval := fun t =>
    (Cube.fundamentalSimplex 1).1 (stdSimplexHomeomorphUnitInterval.symm t) 0
  have hq : Continuous q := by fun_prop
  have hval (t : stdSimplex ℝ (Fin 2)) (ht : t.1 0 * t.1 1 = 0) (c : ℝ)
      (hc : t.1 1 - (((1 : ℕ) : ℝ) + 1)⁻¹ = c) :
      ((Cube.fundamentalSimplex 1).1 t 0 : ℝ) = (1 + c / ‖c‖) / 2 := by
    have h : ((Cube.fundamentalSimplex 1).1 t 0 : ℝ) = (1 + (t.1 1 - (((1 : ℕ) : ℝ) + 1)⁻¹) /
        (‖fun j : Fin 1 => t.1 j.succ - (((1 : ℕ) : ℝ) + 1)⁻¹‖ + ∏ i, t.1 i)) / 2 := rfl
    have h' : (fun j : Fin 1 => t.1 j.succ - (((1 : ℕ) : ℝ) + 1)⁻¹) = fun _ => c :=
      funext fun j => by rw [Subsingleton.elim j 0]; exact hc
    rw [h, h', hc, Fin.prod_univ_two, ht, add_zero, pi_norm_const]
  have hq0 : q 0 = 0 := by
    simp only [q, Hurewicz.homeo_symm_zero]
    refine Subtype.ext ((hval _ (by simp) (-2⁻¹) (by simp; norm_num)).trans ?_)
    norm_num
  have hq1 : q 1 = 1 := by
    simp only [q, Hurewicz.homeo_symm_one]
    refine Subtype.ext ((hval _ (by simp) (2⁻¹) (by simp; norm_num)).trans ?_)
    norm_num
  have h1 : Hurewicz.pathClass (ModuleCat.of ℤ (ULift.{u} ℤ)) g =
      Hurewicz.pathClass (ModuleCat.of ℤ (ULift.{u} ℤ)) (g.reparam q hq hq0 hq1) :=
    Hurewicz.pathClass_eq_of_homotopic _ ⟨Path.Homotopy.reparam g q hq hq0 hq1⟩
  refine (congrArg (fun f => f.hom (ULift.up 1)) h1).trans ?_
  symm
  refine (congrArg (fun f : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ _ => f.hom (ULift.up 1))
    (liftCycles_homologyMap_ι (A := ModuleCat.of ℤ (ULift.{u} ℤ))
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
      (GenLoop.collapseMap γ)) _ _)).trans ?_
  refine congrArg (fun f : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ _ => f.hom (ULift.up 1)) ?_
  refine (Preadditive.sub_comp _ _ _).trans ?_
  have h3 (τ : (TopCat.toSSet.obj (Cube.boundaryCollapse.{u} 1)) _⦋1⦌) {a b : X} (α : Path a b)
      (hα : (TopCat.toSSet.map (GenLoop.collapseMap γ)).app _ τ = Hurewicz.pathSimplex α) :
      (TopCat.toSSet.obj (Cube.boundaryCollapse.{u} 1)).ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{u} ℤ)) τ ≫
        (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (GenLoop.collapseMap γ)).f 1 ≫
          (Hurewicz.chains X (ModuleCat.of ℤ (ULift.{u} ℤ))).pOpcycles 1 =
        Hurewicz.pathClass (ModuleCat.of ℤ (ULift.{u} ℤ)) α := by
    unfold Hurewicz.pathClass Hurewicz.simplexClass
    rw [← hα, ← SSet.ι_chainComplexMap_f, Category.assoc]
    rfl
  refine (congrArg₂ (· - ·) (h3 _ (g.reparam q hq hq0 hq1) ?_)
    ((h3 _ (Path.refl x) ?_).trans (Hurewicz.pathClass_refl _ x))).trans (sub_zero _)
  · refine ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun t => ?_)
    show γ ((Cube.fundamentalSimplex 1).1 t) = g (q (stdSimplexHomeomorphUnitInterval t))
    show γ ((Cube.fundamentalSimplex 1).1 t) = γ fun _ => q (stdSimplexHomeomorphUnitInterval t)
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp only [q, Homeomorph.symm_apply_apply]
  · rfl

end Published2.Homology
