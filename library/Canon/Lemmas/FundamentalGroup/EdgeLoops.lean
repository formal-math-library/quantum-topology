/-
One-cochains of homomorphisms of the fundamental group adapted to a circle in the space.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Closing the edges of a space up to loops, adapted to a circle

In a path-connected space with an embedded circle `γ` through the base point, the singular
one-simplices are closed up to loops by paths from the base point which stay on the circle for
the points of the circle.  The loops multiply around two-simplices, a based loop goes to its own
class, and a simplex on the circle goes to a power of the class of `γ`.  A homomorphism to the
integers thus gives a one-cocycle, and a function whose defect of additivity is the product of
two homomorphisms gives a primitive of the cup product of their cocycles.

## Main results

* `FundamentalGroup.exists_edgeLoops`: the loops.
* `AlgebraicTopology.singularCoboundary_edgeHom_eq_zero`: the cocycle of a homomorphism.
* `AlgebraicTopology.singularCoboundary_edgeCentral_eq_cochainCup`: the primitive of a cup product.
-/

open CategoryTheory Simplicial Opposite Set

namespace FundamentalGroup

open Hurewicz

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]

/-- **The edges of a space closed up to loops**: an assignment of an element of the fundamental
group to every singular one-simplex which multiplies around two-simplices, gives to a based loop
its class, and gives to a simplex lying on an embedded circle a power of the class of the
circle. -/
theorem exists_edgeLoops [T2Space X] (γ : C(Circle, X)) (hγ : Function.Injective γ) :
    ∃ ℓ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → FundamentalGroup X (γ 1),
      (∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
        ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
          ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) ∧
      (∀ p : Path (γ 1) (γ 1),
        ℓ (pathSimplex p) = fromPath (Path.Homotopic.Quotient.mk p)) ∧
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
        (∀ t : unitInterval, simplexPath σ t ∈ range γ) →
          ∃ m : ℤ, ℓ σ = circleClass γ ^ m := by
  classical
  -- the paths from the base point, inside the circle for the points of the circle
  have hR : IsPathConnected (range γ) := isPathConnected_range γ.continuous
  have hex : ∀ y : X, ∃ P : Path (γ 1) y, (y ∈ range γ → ∀ t, P t ∈ range γ) ∧
      ∀ h : y = γ 1, P = (Path.refl (γ 1)).cast rfl h := by
    intro y
    by_cases h : y = γ 1
    · exact ⟨(Path.refl (γ 1)).cast rfl h, fun _ _ => ⟨1, rfl⟩, fun _ => rfl⟩
    · by_cases hy : y ∈ range γ
      · have hj : JoinedIn (range γ) (γ 1) y := hR.joinedIn _ ⟨1, rfl⟩ _ hy
        exact ⟨hj.somePath, fun _ => hj.somePath_mem, fun h' => absurd h' h⟩
      · exact ⟨PathConnectedSpace.somePath _ _, fun hy' => absurd hy' hy,
          fun h' => absurd h' h⟩
  choose P hP hPrefl using hex
  -- the loop of an edge
  let L : ∀ {a b : X}, Path a b → FundamentalGroup X (γ 1) := fun {a b} q =>
    fromPath (Path.Homotopic.Quotient.mk ((P a).trans (q.trans (P b).symm)))
  have hLmk : ∀ {a b : X} (q : Path a b), L q =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (P a)) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (P b))) :=
    fun q => rfl
  -- it is the closed up edge of the chosen paths, corrected at the two ends
  let u : X → FundamentalGroup X (γ 1) := fun y =>
    fromPath (Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath (γ 1) y).trans (P y).symm))
  have humk : ∀ y, u y =
      FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (γ 1) y)) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (P y))) :=
    fun y => rfl
  have hLu : ∀ {a b : X} (q : Path a b), L q = u b * conjLoopClass (γ 1) q * (u a)⁻¹ := by
    intro a b q
    have hinv : (u a)⁻¹ = Groupoid.inv (toArrow (u a)) := rfl
    unfold conjLoopClass
    rw [hinv, End.mul_def, End.mul_def, mk_conjPath, hLmk]
    show _ = Groupoid.inv (u a) ≫ _ ≫ u b
    rw [humk, humk]
    simp
  have hLcongr : ∀ {a b a' b' : X} (q : Path a b) (q' : Path a' b'),
      (∀ t, q t = q' t) → L q = L q' := by
    intro a b a' b' q q' h
    obtain rfl : a = a' := by rw [← q.source, ← q'.source, h]
    obtain rfl : b = b' := by rw [← q.target, ← q'.target, h]
    obtain rfl : q = q' := Path.ext (funext h)
    rfl
  refine ⟨fun σ => L (simplexPath σ), fun τ => ?_, fun p => ?_, fun σ hσ => ?_⟩
  · -- around a two-simplex
    obtain ⟨v, hv⟩ : ∃ v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ → X,
        v = fun w => TopCat.toSSetObj₀Equiv w := ⟨_, rfl⟩
    have e0 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
          ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
        (TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) :=
      (TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ_apply (n := 0) (i := 0) (j := 0) le_rfl τ
    have e1 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
          ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
        (TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) :=
      ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ_apply (n := 0) (i := 1) (j := 1) le_rfl τ).symm
    have e2 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
          ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) =
        (TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) :=
      (TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) τ
    simp only [hLu, e0, e1, e2, conjLoopClass_triangle]
    group
  · -- a based loop
    show L (simplexPath (pathSimplex p)) = _
    rw [hLcongr _ p fun t => simplexPath_pathSimplex_apply p t, hLmk, hPrefl (γ 1) rfl]
    show 𝟙 _ ≫ _ ≫ Groupoid.inv (𝟙 _) = _
    simp
  · -- an edge on the circle is the image of a loop of the circle
    let E : Circle ≃ₜ range γ :=
      (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
    let q := (P _).trans ((simplexPath σ).trans (P _).symm)
    have ha : (simplexPath σ 0) ∈ range γ := hσ 0
    have hb : (simplexPath σ 1) ∈ range γ := hσ 1
    rw [Path.source] at ha
    rw [Path.target] at hb
    have hq : ∀ t, q t ∈ range γ := by
      rw [← range_subset_iff]
      simp only [q, Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
      exact ⟨hP _ ha, hσ, hP _ hb⟩
    have hE1 : E.symm ⟨γ 1, ⟨1, rfl⟩⟩ = 1 := (Homeomorph.symm_apply_eq E).2 (Subtype.ext rfl)
    let r : Path (1 : Circle) 1 :=
      { toFun := fun t => E.symm ⟨q t, hq t⟩
        continuous_toFun := by fun_prop
        source' := by simpa using hE1
        target' := by simpa using hE1 }
    let g : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
    have hg : Circle.fundamentalGroupEquiv 1 g = Multiplicative.ofAdd 1 :=
      Circle.fundamentalGroupEquiv_circleClass_id
    have hgen : ∀ z : FundamentalGroup Circle 1, ∃ m : ℤ, z = g ^ m := by
      intro z
      refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 z),
        (Circle.fundamentalGroupEquiv 1).injective ?_⟩
      rw [_root_.map_zpow, hg, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      rfl
    obtain ⟨m, hm⟩ := hgen (fromPath (Path.Homotopic.Quotient.mk r))
    refine ⟨m, ?_⟩
    have hmap : FundamentalGroup.map γ 1 (fromPath (Path.Homotopic.Quotient.mk r)) =
        L (simplexPath σ) := by
      show fromPath (Path.Homotopic.Quotient.mk (r.map γ.continuous)) =
        fromPath (Path.Homotopic.Quotient.mk q)
      congr 2
      ext t
      show γ (E.symm ⟨q t, hq t⟩) = q t
      exact congrArg Subtype.val (E.apply_symm_apply ⟨q t, hq t⟩)
    show L (simplexPath σ) = _
    rw [← hmap, hm, map_zpow]
    rfl

end FundamentalGroup

namespace Hurewicz

open AlgebraicTopology

/-- **The chain of a based loop**: the singular simplex of a loop is a cycle, whose class is the
Hurewicz image of the class of the loop. -/
theorem cycleClass_single_pathSimplex {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    singularChainBoundary X 1 (Finsupp.single (pathSimplex p) 1) = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ X) 1
          ((singularChainLinearEquivFinsupp ℤ X 1).symm (Finsupp.single (pathSimplex p) 1)) =
        loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) := by
  have hz : singularChainBoundary X 1 (Finsupp.single (pathSimplex p) 1) = 0 := by
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two, δ_zero_pathSimplex,
      δ_one_pathSimplex]
    simp
  refine ⟨hz, ?_⟩
  have hc := isCycle_singularChainLinearEquivFinsupp_symm _ hz
  have hs : (singularChainLinearEquivFinsupp ℤ X 1).symm (Finsupp.single (pathSimplex p) 1) =
      singularSimplexChain ℤ (pathSimplex p) :=
    (LinearEquiv.symm_apply_eq _).2
      (singularChainLinearEquivFinsupp_singularSimplexChain (R := ℤ) (X := X) (pathSimplex p)).symm
  apply (ModuleCat.mono_iff_injective
    ((chains X (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyι 1)).1 inferInstance
  rw [homologyι_loopClass_mk, cycleClass_of_isCycle ℤ 1 _ hc]
  have h1 := congrArg (fun f => f.hom
    (((singularChainComplexB ℤ X).sc 1).moduleCatCyclesIso.inv.hom ⟨_, hc⟩))
    ((chains X (ModuleCat.of ℤ (ULift.{0} ℤ))).homology_π_ι 1)
  refine h1.trans ?_
  exact congrArg ((chains X (ModuleCat.of ℤ (ULift.{0} ℤ))).pOpcycles 1).hom
    ((iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc).trans hs)

end Hurewicz

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {P : Type*} [Group P]
  {ℓ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → P}

/-- A homomorphism to the integers of the group of the loops of the edges is a cocycle. -/
theorem singularCoboundary_edgeHom_eq_zero
    (hℓ : ∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
    (a : P →* Multiplicative ℤ) :
    singularCoboundary ℤ X ℤ 1 (fun σ => Multiplicative.toAdd (a (ℓ σ))) = 0 := by
  funext τ
  show ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
    Multiplicative.toAdd (a (ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ i τ))) = 0
  rw [Fin.sum_univ_three, hℓ]
  simp

/-- **A primitive of a cup product.**  If the defect of additivity of `z` is the product of the
homomorphisms `a` and `b`, in the order of the loops, then the negative of `z` on the loops of
the edges bounds the cup product of the cocycles of `a` and `b`. -/
theorem singularCoboundary_edgeCentral_eq_cochainCup
    (hℓ : ∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
    (a b : P →* Multiplicative ℤ) (z : P → ℤ)
    (hz : ∀ x y, z (x * y) = z x + z y + Multiplicative.toAdd (a y) * Multiplicative.toAdd (b x)) :
    singularCoboundary ℤ X ℤ 1 (fun σ => -z (ℓ σ)) =
      cochainCup (LinearMap.mul ℤ ℤ) 1 1 (fun σ => Multiplicative.toAdd (a (ℓ σ)))
        (fun σ => Multiplicative.toAdd (b (ℓ σ))) := by
  funext τ
  have hf : frontFace 1 (1 + 1) = SimplexCategory.δ (n := 1) 2 := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val, simplexδ_val_of_lt _ _ (by have := i.isLt; simp; omega)]
    have := i.isLt
    omega
  have hb : backFace 1 (1 + 1) = SimplexCategory.δ (n := 1) 0 := simplexHom_ext_val _ _ fun i => by
    rw [backFace_val, simplexδ_val_of_le _ _ (by simp)]
    have := i.isLt
    omega
  rw [cochainCup_eq_cochainCupAux, cochainCupAux_apply, hf, hb, LinearMap.mul_apply']
  show ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
      -z (ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) =
    Multiplicative.toAdd (a (ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))) *
      Multiplicative.toAdd (b (ℓ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)))
  rw [Fin.sum_univ_three, hℓ, hz]
  simp
  ring

end AlgebraicTopology
