/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.LineRiemannRoch
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Subsheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.LineSum
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Subsheaves of sums of line bundles

A subbundle of a sum of line bundles of degree at most zero on a curve maps injectively to some of
them, as many as its rank. So its degree is at most zero.

## Main results

* `CurveField.bundleDegree_restrict_nonpos`: for lattices.
* `ClassicalLanglands.CurveBridge.degree_nonpos_of_lines`: for sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Module AlgebraicSet
open SatakeTheory.CoarseFunctor.Lambda

namespace CurveField

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K V]
  {L : Place k K → Submodule k V} {ι : Type*}

/-- **A bundle with maps to line bundles of degree at most zero** that have no common kernel has no
subbundle of positive degree. -/
theorem bundleDegree_restrict_nonpos (hL : IsLatticeFamily L) {p : ι → V →ₗ[K] K}
    (hp : ∀ v, (∀ i, p i v = 0) → v = 0) {D : ι → Place k K →₀ ℤ} (hD : ∀ i, degree (D i) ≤ 0)
    (h : ∀ x, ∀ v ∈ L x, ∀ i, p i v ∈ divisorLattice (D i) x) (W : Submodule K V) :
    bundleDegree (restrict L W) ≤ 0 := by
  obtain ⟨t, ht, hcard, hspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn K
    (Set.range fun i ↦ (p i).comp W.subtype)
  let φ : W →ₗ[K] t → K := LinearMap.pi fun f ↦ f.1
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    refine Subtype.ext (hp _ fun i ↦ ?_)
    have h1 : Submodule.span K (t : Set (W →ₗ[K] K)) ≤ LinearMap.ker (Dual.eval K W w) :=
      Submodule.span_le.2 fun f hf ↦ congrFun hw ⟨f, hf⟩
    exact h1 (hspan.ge (Submodule.subset_span ⟨i, rfl⟩))
  have hW : Fintype.card t = finrank K W := by
    refine le_antisymm ?_ ?_
    · rw [Fintype.card_coe, hcard]
      exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
    · exact (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq (finrank_fintype_fun_eq_card K)
  have hr : φ.range = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [LinearMap.finrank_range_of_inj hφ, finrank_fintype_fun_eq_card, hW]
  choose i hi using fun f : t ↦ ht f.2
  have hc := isLatticeFamily_lineSum (Pi.basisFun K t) fun f ↦ D (i f)
  have h1 := chi_le_chi_restrict_range (hL.restrict W) hc hφ fun x w hw f ↦ by
    rw [Pi.basisFun_repr]
    change f.1 w ∈ _
    rw [← hi]
    exact h x _ hw (i f)
  rw [hr, chi_restrict_top hc] at h1
  have h2 := bundleDegree_lineSum (Pi.basisFun K t) fun f ↦ D (i f)
  rw [bundleDegree, finrank_fintype_fun_eq_card, hW] at h2
  have h3 := Finset.sum_nonpos fun (f : t) (_ : f ∈ Finset.univ) ↦ hD (i f)
  rw [bundleDegree]
  linarith

end CurveField

namespace ClassicalLanglands.CurveBridge

open CurveField (bundleDegree degree divisorLattice)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsNoetherian X]
  {M : X.Modules}

/-- The generic fibre of a line bundle of degree `d` is the line bundle of a divisor of degree `d`
in the function field. -/
theorem exists_divisor_of_hasLineDegree {N : X.Modules} {d : ℤ} (hN : N.HasLineDegree f d) :
    letI := functionFieldAlgebra f
    letI := fibreModule f N
    ∃ (q : GenericFibre N ≃ₗ[X.functionField] X.functionField)
      (D : Place k X.functionField →₀ ℤ), degree D = d ∧
        ∀ P, ∀ v ∈ lattice f N P, q v ∈ divisorLattice D P := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f N
  have := fibreModule_isScalarTower f N
  have := isCurveField f
  have hr := StatementNotions.isLocallyFreeOfRank_one hN.2.2.1
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hr (genericPoint X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have hL := isLatticeFamily_lattice f (hasFrames_of_isLocallyFreeOfRank hr)
  have h1 : finrank X.functionField (GenericFibre N) = 1 := by
    rw [finrank_eq_card he, Fintype.card_fin]
  have hv := he.fibreBasis.ne_zero 0
  obtain ⟨D, hD⟩ := CurveField.exists_divisor_of_isLatticeFamily h1 hL hv
  let q := LinearEquiv.ofBijective (LinearMap.toSpanSingleton X.functionField _ (he.fibreBasis 0))
    ⟨smul_left_injective _ hv, exists_smul_eq_of_finrank_eq_one h1 hv⟩
  refine ⟨q.symm, D, ?_, fun P v hv ↦ (hD P _).1 ?_⟩
  · obtain ⟨i⟩ := FurtherNotions.nonempty_det_one_iso N
    rw [eq_of_hasLineDegree_det f hr (hN.of_iso i.symm), CurveField.chi_congr
      (CurveField.isLatticeFamily_divisorLattice D).isFiniteFamily (q.restrictScalars k) hD,
      CurveField.chi_divisorLattice]
    ring
  · rwa [show q.symm v • he.fibreBasis 0 = v from q.apply_symm_apply v]

/-- **A bundle with maps to line bundles of degree at most zero** that have no common kernel at the
generic point has no subsheaf of positive degree. -/
theorem degree_nonpos_of_lines (hM : HasFrames M) {ι : Type*} {N : ι → X.Modules}
    (p : ∀ i, M ⟶ N i) (hp : ∀ v, (∀ i, fibreMap (p i) v = 0) → v = 0)
    (hN : ∀ i, ∃ d ≤ 0, (N i).HasLineDegree f d) {F : X.Modules} (i : F ⟶ M) [Mono i] {r : ℕ}
    (hF : Scheme.Modules.IsLocallyFreeOfRank r F) {d : ℤ}
    (hd : (Scheme.Modules.det F r).HasLineDegree f d) : d ≤ 0 := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  have := isCurveField f
  have := finiteDimensional_genericFibre hM
  choose e he hN using hN
  choose q D hD hq using fun i ↦ exists_divisor_of_hasLineDegree f (hN i)
  refine (forall_degree_nonpos_iff f hM).2 (fun W ↦ ?_) F i r inferInstance hF d hd
  refine sub_nonpos.1 (CurveField.bundleDegree_restrict_nonpos (isLatticeFamily_lattice f hM)
    (p := fun i ↦ (q i).toLinearMap ∘ₗ fibreMap (p i)) (fun v h ↦ hp v fun i ↦ ?_)
    (fun i ↦ (hD i).trans_le (he i)) (fun P v hv i ↦ hq i P _ ?_) W)
  · exact (q i).map_eq_zero_iff.1 (h i)
  · exact fibreMap_mem_stalkSubgroup (p i) hv

end ClassicalLanglands.CurveBridge
