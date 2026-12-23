/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology.Contraction
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology.WallDimension
import Canon.Lemmas.KTheory.FHT.AlcoveMap
import Canon.Lemmas.KTheory.Transgression.Filling
import Canon.Lemmas.KTheory.Transgression.GroupRetraction
import Canon.Lemmas.Lie.CompactStrata.Exists
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Surfaces in a simply connected compact group

The conjugates of the torus points at which a root has the value one have codimension three in a
simply connected compact group, and their complement contracts to the identity inside the group.
Therefore a compact surface in the group, moved off these conjugates, contracts to a point, and the
maps of the boundary of a simplex of dimension at most three extend to the simplex.

## Main results

* `Supplements.dense_forall_mem_nearSet`: small translations move surfaces off the conjugates.
* `Supplements.homotopic_const_of_surface`: maps of compact surfaces are null-homotopic.
* `Supplements.fillsBoundary_of_isSimplyConnectedCompactForm`: maps of the boundary of a simplex
  extend.
-/

noncomputable section

open FurtherTheory.SecondHomology KTheory KTheory.ConjugationTwisting LieAlgebra LieStrata Metric
  Module Set Topology
open scoped Matrix.Norms.L2Operator unitInterval

namespace Supplements

section

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*}
  [Fintype n] [DecidableEq n] {φ : L →ₗ[ℂ] Matrix n n ℂ} {S : Submonoid (Matrix n n ℂ)}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame S φ b θ)

include hF

omit [DecidableEq ι] in
/-- **The conjugates of the torus points on a wall** are, up to finitely many translations, those by
the exponentials of a subspace that is smaller than the Lie algebra by the rank and two. -/
theorem exists_wallConjugators {𝔤 : Submodule ℝ (Matrix n n ℂ)}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra S) {α : Dual ℝ (ι → ℝ)} (hα : α ∈ rootForms b) :
    ∃ (V : Submodule ℝ (Matrix n n ℂ)) (T : Finset (Matrix n n ℂ)),
      finrank ℝ V + Fintype.card ι + 2 = finrank ℝ 𝔤 ∧ ∀ k ∈ S, ∀ x, α x = 1 → ∃ t ∈ T, ∃ X ∈ V,
        k * torusPoint b φ x * k.adjugate =
          t * (NormedSpace.exp X * torusPoint b φ x * NormedSpace.exp (-X)) * t.adjugate := by
  obtain ⟨β, hβ, hne, rfl⟩ := mem_rootForms.1 hα
  obtain ⟨V, W, hVW, hdim, hcomm⟩ := exists_complement hF h𝔤 hβ hne
  obtain ⟨T, -, hcov⟩ := exists_finset_cover hF (V := V) (W := W) fun X => by rw [hVW, h𝔤]
  refine ⟨V, T, hdim, fun k hk x hx => ?_⟩
  obtain ⟨t, ht, X, hX, Z, hZ, rfl⟩ := hcov k hk
  have hexp : ∀ Y ∈ V ⊔ W, NormedSpace.exp Y ∈ S := fun Y hY => by
    simpa using (h𝔤 Y).1 (hVW ▸ hY) 1
  have hXa : (NormedSpace.exp X).adjugate = NormedSpace.exp (-X) := left_inv_eq_right_inv
    (hF.adjugate_mul (hexp X (Submodule.mem_sup_left hX))) (NormedSpace.exp_mul_exp_neg X)
  have hfix := hF.conj_eq_self_of_commute (hexp Z (Submodule.mem_sup_right hZ))
    (hcomm x hx Z hZ).exp_right
  refine ⟨t, ht, X, hX, ?_⟩
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hXa]
  conv_rhs => rw [← hfix]
  simp only [mul_assoc]

/-- **Small translations move surfaces off the walls**, up to the directions of a complement of the
Lie algebra. -/
theorem dense_forall_mem_nearSet {𝔤 W : Submodule ℝ (Matrix n n ℂ)}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra S) (hW : IsCompl 𝔤 W) {κ E : Type*} [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ 2)
    {F : κ → E → Matrix n n ℂ} (hC : ∀ i, ContDiff ℝ 1 (F i)) :
    Dense {h : Matrix n n ℂ | ∀ i p (g : S), ∀ D ∈ W, F i p + h = g * (1 + D) →
      g ∈ nearSet hF} := by
  rcases (rootForms b).eq_empty_or_nonempty with hr | ⟨α₀, hα₀⟩
  · simp [nearSet, hr]
  choose! V T hV hT using fun α (hα : α ∈ rootForms b) => exists_wallConjugators hF h𝔤 hα
  let x₀ : Dual ℝ (ι → ℝ) → ι → ℝ := fun α => (2⁻¹ : ℝ) • hF.alcoveSystem.coroot α
  have hx₀ : ∀ α ∈ rootForms b, α (x₀ α) = 1 := fun α hα => by
    rw [map_smul, hF.alcoveSystem.apply_coroot α hα, smul_eq_mul, inv_mul_cancel₀ two_ne_zero]
  let Ψ : ∀ (_ : κ) (α : Dual ℝ (ι → ℝ)) (_ : Matrix n n ℂ),
      E × V α × LinearMap.ker α × W → Matrix n n ℂ := fun i α t p =>
    t * (NormedSpace.exp (p.2.1 : Matrix n n ℂ) * torusPoint b φ (x₀ α + p.2.2.1) *
      NormedSpace.exp (-(p.2.1 : Matrix n n ℂ))) * t.adjugate * (1 + p.2.2.2) - F i p.1
  have hΨ : ∀ i α t, ContDiff ℝ 1 (Ψ i α t) := fun i α t => by
    have hexp : ContDiff ℝ 1 (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) :=
      contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt
    let A : (ι → ℝ) →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
      ⟨⟨torusDir b φ, IsCompactFrame.torusDir_map_add⟩, IsCompactFrame.torusDir_map_smul⟩
    have h1 : ContDiff ℝ 1 fun p : E × V α × LinearMap.ker α × W => (p.2.1 : Matrix n n ℂ) :=
      (V α).subtypeL.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ 1 fun p : E × V α × LinearMap.ker α × W => (p.2.2.1 : ι → ℝ) :=
      (LinearMap.ker α).subtypeL.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have h3 : ContDiff ℝ 1 fun p : E × V α × LinearMap.ker α × W => (p.2.2.2 : Matrix n n ℂ) :=
      W.subtypeL.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact ((((contDiff_const.mul (((hexp.comp h1).mul (hexp.comp (A.contDiff.comp
      (contDiff_const.add h2)))).mul (hexp.comp h1.neg))).mul contDiff_const).mul
        (contDiff_const.add h3))).sub ((hC i).comp contDiff_fst)
  have hdim : dimH (⋃ i, ⋃ α ∈ rootForms b, ⋃ t ∈ T α, range (Ψ i α t)) <
      finrank ℝ (Matrix n n ℂ) := by
    have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstance
    have hM := Submodule.finrank_add_eq_of_isCompl hW
    refine lt_of_le_of_lt (b := ((finrank ℝ (Matrix n n ℂ) - 1 : ℕ) : ENNReal)) ?_ ?_
    · rw [dimH_iUnion]
      refine iSup_le fun i => (dimH_bUnion (rootForms b).countable_toSet _).trans_le
        (iSup₂_le fun α hα => (dimH_bUnion (T α).countable_toSet _).trans_le
          (iSup₂_le fun t _ => (hΨ i α t).dimH_range_le.trans ?_))
      have hk := Module.Dual.finrank_ker_add_one_of_ne_zero (f := α) fun h => by
        simpa [h] using hx₀ α hα
      rw [finrank_fintype_fun_eq_card] at hk
      have := hV α hα
      rw [finrank_prod, finrank_prod, finrank_prod]
      exact_mod_cast (by omega)
    · have := hV α₀ hα₀
      exact_mod_cast Nat.sub_lt (by omega) one_pos
  refine (dense_compl_of_dimH_lt_finrank hdim).mono fun h hh i p g D hD e α hα hx => ?_
  obtain ⟨k, hk, hkg⟩ := hF.exists_conj_alcovePoint g
  obtain ⟨t, ht, X, hX, hXg⟩ := hT α hα k hk _ hx
  refine hh (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨α, hα, mem_iUnion₂.2 ⟨t, ht,
    ⟨(p, ⟨X, hX⟩, ⟨hF.alcovePoint g - x₀ α, ?_⟩, ⟨D, hD⟩), ?_⟩⟩⟩⟩)
  · rw [LinearMap.mem_ker, map_sub, hx, hx₀ α hα, sub_self]
  · simp only [Ψ, add_sub_cancel]
    rw [← hXg, hkg, ← e, add_sub_cancel_left]

end

section

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*}
  [Fintype n] [DecidableEq n] {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

/-- **Maps of compact surfaces to a simply connected compact group are null-homotopic.** -/
theorem homotopic_const_of_surface {X V E κ : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ 2) [Finite κ] {j : X → V}
    (hj : Continuous j) (hi : Function.Injective j) {ψ : κ → E → V}
    (hψ : ∀ i, ContDiff ℝ 1 (ψ i)) (hX : ∀ x, ∃ i p, ψ i p = j x) (f : C(X, G)) :
    (ContinuousMap.const X (1 : G)).Homotopic f := by
  obtain ⟨W, hW⟩ := (lieSubmodule G).exists_isCompl
  obtain ⟨N, r, hN, hr, hrD⟩ := exists_groupRetraction hW
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_extension' (hj.isClosedEmbedding hi)
    (⟨fun x => toMatrix G (f x), continuous_toMatrix.comp f.continuous⟩ : C(X, Matrix n n ℂ))
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_range
    (continuous_toMatrix (G := G))).exists_thickening_subset_open hN
      (range_subset_iff.2 fun g => (hr g).1)
  obtain ⟨F₁, hF₁, hF₁', -⟩ := F₀.continuous.exists_contDiff_approx 1
    (continuous_const (y := δ / 2)) fun _ => half_pos hδ
  obtain ⟨h, hh, hhδ⟩ := (dense_forall_mem_nearSet hF (fun _ => mem_lieSubmodule) hW hE
    (F := fun i p => F₁ (ψ i p)) fun i => hF₁.comp (hψ i)).exists_mem_open isOpen_ball
      ⟨0, mem_ball_self (half_pos hδ)⟩
  have hd : ∀ x, ‖F₁ (j x) + h - toMatrix G (f x)‖ < δ := fun x => by
    have h1 : ‖F₁ (j x) - toMatrix G (f x)‖ < δ / 2 := by
      rw [← dist_eq_norm, ← show F₀ (j x) = toMatrix G (f x) from congrFun hF₀ x]
      exact hF₁' (j x)
    rw [← sub_add_eq_add_sub]
    exact (norm_add_le _ _).trans_lt (by linarith [mem_ball_zero_iff.1 hhδ])
  have hmem : ∀ p : I × X, toMatrix G (f p.2) +
      (p.1 : ℝ) • (F₁ (j p.2) + h - toMatrix G (f p.2)) ∈ N := fun p =>
    hδN (mem_thickening_iff.2 ⟨_, mem_range_self (f p.2), by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt (hd p.2)⟩)
  let K : C(I × X, G) := ⟨fun p => r ⟨_, hmem p⟩, r.continuous.comp <| Continuous.subtype_mk
    ((continuous_toMatrix.comp (f.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (((hF₁.continuous.comp
        (hj.comp continuous_snd)).add continuous_const).sub
          (continuous_toMatrix.comp (f.continuous.comp continuous_snd))))) _⟩
  let e : G ≃ₜ matrixSubmonoid G := Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective formPoint ⟨fun _ _ h => by
      have h' := congrArg Subtype.val h
      exact toMatrix_injective h', fun M =>
        (KTheory.exists_toMatrix_eq M.2).imp fun _ => Subtype.ext⟩)
    (continuous_toMatrix.subtype_mk toMatrix_mem_matrixSubmonoid)
  obtain ⟨C, hC0, hC1⟩ := exists_contraction hF
  have hnear : ∀ x, e (K (1, x)) ∈ nearSet hF := fun x => by
    obtain ⟨i, p, hp⟩ := hX x
    obtain ⟨D, hD, hxD⟩ := hrD ⟨_, hmem (1, x)⟩
    exact hh i p _ D hD (Eq.trans (by simp [hp]) hxD)
  refine ContinuousMap.Homotopic.trans (g := K.comp ⟨fun x => (1, x), by fun_prop⟩)
    ⟨⟨⟨fun p => e.symm (C (p.1, ⟨e (K (1, p.2)), hnear p.2⟩)), by fun_prop⟩, fun x => ?_,
      fun x => ?_⟩⟩ (ContinuousMap.Homotopic.symm ⟨⟨K, fun x => ?_, fun x => rfl⟩⟩)
  · exact (congrArg e.symm (hC0 _)).trans (e.symm_apply_eq.2 rfl)
  · exact (congrArg e.symm (hC1 _)).trans (e.symm_apply_apply _)
  · exact (congrArg r (Subtype.ext (by simp))).trans (hr (f x)).2

end

/-- **Maps of the boundary of a simplex** of dimension at most three to a simply connected compact
group extend to the simplex. -/
theorem fillsBoundary_of_isSimplyConnectedCompactForm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [IsKilling ℂ L] [FiniteDimensional ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (hG : IsKilling.IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (k : ℕ) (hk : k ≤ 2) :
    FillsBoundary G k := fun f => by
  classical
  obtain ⟨_, _, _, b, τ, -, -, hF⟩ := exists_isCompactFrame hG
  have := compactSpace_simplexBoundary (k + 1)
  let ψ : Fin (k + 2) → (Fin k → ℝ) → Fin (k + 2) → ℝ := fun i u =>
    i.insertNth 0 (Fin.cons (1 - ∑ l, u l) u : Fin (k + 1) → ℝ)
  refine exists_extend_of_homotopic_const f (homotopic_const_of_surface hF (E := Fin k → ℝ)
    (by simpa using hk) (j := fun x => (x.1 : Fin (k + 2) → ℝ))
    (continuous_subtype_val.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (Subtype.ext h)) (ψ := ψ) (fun i => ?_) (fun x => ?_) f)
  · refine contDiff_pi.2 fun m => ?_
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m, rfl⟩
    · simpa [ψ] using contDiff_const
    · refine Fin.cases ?_ (fun l => ?_) m
      · simpa [ψ] using contDiff_const.sub (ContDiff.sum fun l _ => contDiff_apply ℝ ℝ l)
      · simpa [ψ] using contDiff_apply ℝ ℝ l
  · obtain ⟨i, y, rfl⟩ := exists_boundaryFace_eq x
    have hy : ∑ m, y m = 1 := y.2.2
    rw [Fin.sum_univ_succ] at hy
    refine ⟨i, fun l => y l.succ, funext fun m => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m, rfl⟩
    · exact (Fin.insertNth_apply_same ..).trans (simplexFace_self _ y).symm
    · refine (Fin.insertNth_apply_succAbove ..).trans (.trans ?_ (simplexFace_succAbove i y m).symm)
      exact Fin.cases (sub_eq_iff_eq_add.2 hy.symm) (fun l => rfl) m

end Supplements
