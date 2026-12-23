/-
The intersection form of a closed four-manifold over the integers.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.ClosedForm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Duality

/-!
# The intersection form over the integers

Over the integers, the intersection form of a closed oriented four-manifold on the homology of the
trivial system is the intersection form of its second integral homology.

## Main results

* `HandleCalculus.Gompf.singularCocycleEval_trivialHomologyEquiv`: values of cocycles.
* `HandleCalculus.Gompf.closedForm_int`: comparison of the two forms.
-/

open AlgebraicTopology Canon Canon.EdgeTwist Finsupp Set
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

section Chains

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- A singular cocycle as a cocycle of the trivial system. -/
theorem coboundary_ofMap_eq_zero (α : singularCocyclesB ℤ X ℤ k) :
    (EdgeTwist.trivial X ℤ).coboundary k (fun σ => α.1 (SingularSimplex.ofMap σ)) = 0 := by
  rw [coboundary_comp_ofMap, mem_singularCocycles_iff.1 α.2]
  rfl

/-- The value of a cochain on a chain of maps. -/
theorem linearCombination_mapChain (α : singularCochain X ℤ k) (c : singularChain X k) :
    Finsupp.linearCombination ℤ (fun σ => α (SingularSimplex.ofMap σ)) (mapChain k c) =
      Finsupp.linearCombination ℤ α c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [mapChain_single, linearCombination_single, linearCombination_single]

/-- The value of a cochain on a cap product is that of the cup product. -/
theorem linearCombination_frontCapChain (α β : singularCochain X ℤ 2) (μ : singularChain X 4) :
    Finsupp.linearCombination ℤ β (frontCapChain 2 2 4 α μ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α β) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    simp only [frontCapChain, linearCombination_single, map_smul, smul_eq_mul]
    rfl

/-- The value of a singular cocycle on a homology class of the trivial system. -/
theorem singularCocycleEval_trivialHomologyEquiv (α : singularCocyclesB ℤ X ℤ (k + 1))
    (x : (EdgeTwist.trivial X ℤ).Homology univ (k + 1)) :
    singularCocycleEval ℤ (k + 1) α (trivialHomologyEquiv X ℤ (k + 1) x) =
      (EdgeTwist.trivial X ℤ).cocycleEval (k + 1) ⟨_, coboundary_ofMap_eq_zero α⟩ x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective x
  obtain ⟨c, rfl⟩ := (mapChain (k + 1)).surjective z
  have e : singularEquiv X ℤ (k + 1) (mapChain (k + 1) c) =
      (singularChainLinearEquivFinsupp ℤ X (k + 1)).symm c :=
    congrArg (singularChainLinearEquivFinsupp ℤ X (k + 1)).symm
      ((Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) _)).symm_apply_apply c)
  rw [trivialHomologyEquiv_relClass, e]
  refine (kronecker_mk_cycleClass_symm α c ((mapChain k).injective ?_)).trans
    (linearCombination_mapChain α.1 c).symm
  rw [mapChain_boundary, map_zero]
  exact (Submodule.mem_bot ℤ).1 hz.2

end Chains

variable {M : ClosedFour}

/-- **The integers**: over them the intersection form is the one of integral homology. -/
theorem closedForm_int {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : Manifold.IsHomologyIntersectionForm M.orientation Q)
    (x y : (EdgeTwist.trivial M.carrier ℤ).Homology univ 2) :
    closedForm M ℤ x y =
      Q (trivialHomologyEquiv M.carrier ℤ 2 x) (trivialHomologyEquiv M.carrier ℤ 2 y) := by
  have hμ := (exists_fundamentalCycle M.orientation).choose_spec
  set μ := (exists_fundamentalCycle M.orientation).choose
  have hμ0 : fundamentalChain M ℤ = mapChain 4 μ := Finsupp.ext fun _ => Int.cast_id
  let f := toUniv M.carrier
  let i := subtypeInclusion (univ : Set M.carrier)
  let θ := EdgeTwist.trivial (univ : Set M.carrier) ℤ
  -- a cocycle with cap class `y`, and one dual to `x`
  obtain ⟨β, hβ⟩ := exists_isCapClass hμ (trivialHomologyEquiv M.carrier ℤ 2 y)
  obtain ⟨K, φ, ν, hK, hx⟩ := exists_isDual_fundamentalChain isOpen_univ
    (toUnivHomology M.carrier ℤ 2 x)
  have hφ : θ.coboundary 2 φ = 0 := hx.coboundary_eq_zero
  have hφf : (EdgeTwist.trivial M.carrier ℤ).coboundary 2 (fun σ => φ (f.comp σ)) = 0 :=
    (θ.coboundary_comap f φ).trans (funext fun σ => congrFun hφ _)
  let α : singularCocyclesB ℤ M.carrier ℤ 2 := ⟨fun s => φ (f.comp (SingularSimplex.toMap s)),
    mem_singularCocycles_iff.2 (funext fun s => by
      have h := congrFun (coboundary_comp_ofMap (R := ℤ)
        fun s => φ (f.comp (SingularSimplex.toMap s))) (SingularSimplex.toMap s)
      simp only [SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h
      rw [← h, hφf]
      rfl)⟩
  have hα : (fun σ => α.1 (SingularSimplex.ofMap σ)) = fun σ => φ (f.comp σ) :=
    funext fun σ => by simp only [α, SingularSimplex.toMap_ofMap]
  -- the form is the value of the second on the class `y`, so that of a cup product
  have h : closedForm M ℤ x y =
      singularCocycleEval ℤ 2 α (trivialHomologyEquiv M.carrier ℤ 2 y) := by
    rw [singularCocycleEval_trivialHomologyEquiv]
    refine (twistedForm_eq_cocycleEval isOpen_univ trivial_inv.symm hK hx hφ _).trans ?_
    refine (cocycleEval_pushHomology θ f hφ hφf y).trans ?_
    exact congrArg (fun a => (EdgeTwist.trivial M.carrier ℤ).cocycleEval 2 a y)
      (Subtype.ext hα.symm)
  refine (h.trans (hβ.eq_singularCocycleEval α).symm).trans ?_
  refine Eq.trans ?_ ((form_symm hQ _ _).trans (form_apply hQ hμ (α := ⟨β.1, β.2.2⟩) hβ _)).symm
  rw [singularCocycleEval_trivialHomologyEquiv]
  -- this is the value of the first on the class `x`
  have hν : AgreesOn (fundamentalChain M ℤ) K (pushTwisted ℤ f 4 (fundamentalChain M ℤ)) := by
    have e : pushTwisted ℤ i 4 (pushTwisted ℤ f 4 (fundamentalChain M ℤ)) = fundamentalChain M ℤ :=
      (Finsupp.mapDomain_comp (f := fun σ : SingularSimplex M.carrier 4 => f.comp σ)
        (g := fun σ => i.comp σ)).symm.trans Finsupp.mapDomain_id
    exact ⟨0, by rw [e, sub_self, map_zero, sub_zero]; exact zero_mem _⟩
  obtain ⟨-, -, -, hz, e⟩ := hx.change isOpen_univ (hK.image continuous_subtype_val).isClosed
    (boundary_fundamentalChain M ℤ) hν
  have hβM := coboundary_ofMap_eq_zero (X := M.carrier) (k := 2) ⟨β.1, β.2.2⟩
  have hβi : θ.coboundary 2 (fun σ => β.1 (SingularSimplex.ofMap (i.comp σ))) = 0 :=
    ((EdgeTwist.trivial M.carrier ℤ).coboundary_comap i _).trans (funext fun σ => congrFun hβM _)
  refine Eq.trans ?_ (cocycleEval_pushHomology θ f hβi hβM x)
  refine Eq.trans ?_ (congrArg (θ.cocycleEval 2 ⟨_, hβi⟩) e)
  change _ = Finsupp.linearCombination ℤ (fun σ => β.1 (SingularSimplex.ofMap (i.comp σ)))
    (θ.cap (show 2 + 2 = 4 from rfl) φ (pushTwisted ℤ f 4 (fundamentalChain M ℤ)))
  rw [cap_pushTwisted, linearCombination_pushTwisted, ← hα, hμ0]
  refine Eq.trans ?_ (congrArg _ (mapChain_frontCapChain (show 2 + 2 = 4 from rfl) α.1 μ))
  refine Eq.trans ?_ (linearCombination_mapChain β.1 _).symm
  exact (linearCombination_frontCapChain α.1 β.1 μ).symm

end HandleCalculus.Gompf
