import Canon.Lemmas.FurtherProofs.SeidelSmith.AlgebraicVariation
import Canon.Lemmas.FurtherProofs.SeidelSmith.CurveSelection
import Canon.Lemmas.FurtherProofs.SeidelSmith.CurveVariation
import Canon.Lemmas.FurtherProofs.SeidelSmith.PolynomialFunctions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Critical points of the norm on the fibres of a polynomial map

Let the equation `G (b, y) = 0` be polynomial, and let directions of the base lift to directions of
its zeros of linear growth.  Then the critical points of the norm on the fibres stay bounded over
compact sets.  Otherwise a curve of critical points is parametrised by the square of the norm, with
algebraic coordinates.  Its component in the base has bounded variation, and it bounds the logarithm
of the parameter, because the norm changes to first order with the lifts only.

## Main results

* `FurtherProofs.SeidelSmith.exists_curve_of_polynomialFunctions`: curve selection at infinity.
* `FurtherProofs.SeidelSmith.exists_norm_le_of_critical`: the bound.
-/

open Set Metric
open scoped InnerProductSpace

namespace FurtherProofs.SeidelSmith

/-- **Curve selection at infinity on a product.**  If a polynomial function `N` is unbounded on the
common zeros of polynomial functions whose first components lie in a bounded set, then a curve of
such zeros is parametrised by `N`, and its first component has bounded variation. -/
theorem exists_curve_of_polynomialFunctions {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type*} [Finite ι] {P : ι → B × F → ℝ} (hP : ∀ i, P i ∈ polynomialFunctions (B × F))
    {N : B × F → ℝ} (hN : N ∈ polynomialFunctions (B × F))
    (h : ∀ R, ∃ x, (∀ i, P i x = 0) ∧ R ≤ N x) {K : Set B} (hK : Bornology.IsBounded K)
    (hPK : ∀ x, (∀ i, P i x = 0) → x.1 ∈ K) :
    ∃ (r₀ : ℝ) (s : ℝ → B × F), ContinuousOn s (Ici r₀) ∧
      (∀ r, r₀ ≤ r → (∀ i, P i (s r) = 0) ∧ N (s r) = r) ∧
      BoundedVariationOn (fun r => (s r).1) (Ici r₀) ∧ ∀ R, BoundedVariationOn s (Icc r₀ R) := by
  classical
  have := Fintype.ofFinite ι
  set eB := Module.finBasis ℝ B
  set e := (eB.prod (Module.finBasis ℝ F)).reindex finSumFinEquiv with he
  choose p hp using fun i => exists_eval_repr_eq e (hP i)
  obtain ⟨q, hq⟩ := exists_eval_repr_eq e hN
  obtain ⟨r₀, c, hc, hcP, hca⟩ := exists_curve_atTop (Finset.univ.image p) q
    fun R => by
      obtain ⟨x, hx, hR⟩ := h R
      exact ⟨fun i => e.repr x i, by simpa [hp] using hx, by rwa [hq]⟩
  set s : ℝ → B × F := fun r => e.equivFunL.symm (c r) with hs
  have hrepr : ∀ r, (fun i => e.repr (s r) i) = c r := fun r => e.equivFunL.apply_symm_apply (c r)
  have hsP : ∀ r, r₀ ≤ r → (∀ i, P i (s r) = 0) ∧ N (s r) = r := fun r hr => by
    refine ⟨fun i => ?_, ?_⟩
    · rw [← hp, hrepr]
      exact (hcP r hr).1 _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
    · rw [← hq, hrepr]
      exact (hcP r hr).2
  have hci : ∀ i, ContinuousOn (fun r => c r i) (Ici r₀) := fun i =>
    continuousOn_pi.1 hc i
  refine ⟨r₀, s, e.equivFunL.symm.continuous.comp_continuousOn hc, hsP,
    boundedVariationOn_of_repr eB fun j => ?_,
    fun R => boundedVariationOn_of_repr e fun i => ?_⟩
  · have h2 : ∀ r, eB.repr (s r).1 j = c r (finSumFinEquiv (.inl j)) := fun r => by
      rw [← hrepr, he]
      simp
    obtain ⟨q, hq0, hq⟩ := hca (finSumFinEquiv (.inl j))
    simp only [h2]
    refine boundedVariationOn_of_eval_eq_zero ordConnected_Ici (hci _)
      (((eB.coord j).toContinuousLinearMap.lipschitz.isBounded_image hK).subset ?_) hq0 hq
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨(s r).1, hPK _ (hsP r hr).1, h2 r⟩
  · obtain ⟨q, hq0, hq⟩ := hca i
    have hi := (hci i).mono (Icc_subset_Ici_self : Icc r₀ R ⊆ _)
    simp only [fun r => congrFun (hrepr r) i]
    exact boundedVariationOn_of_eval_eq_zero ordConnected_Icc hi
      (isCompact_Icc.image_of_continuousOn hi).isBounded hq0 fun r hr => hq r hr.1

/-- The error of the linear approximation is quadratic on balls. -/
theorem exists_norm_sub_fderiv_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → W}
    (hG : ContDiff ℝ 2 G) (ρ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : V) ρ, ∀ x' ∈ closedBall (0 : V) ρ,
      ‖G x' - G x - fderiv ℝ G x (x' - x)‖ ≤ M * ‖x' - x‖ ^ 2 := by
  have := FiniteDimensional.proper_real V
  obtain ⟨M, hM⟩ := (hG.fderiv_right (m := 1) (by norm_num)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : V) ρ) (isCompact_closedBall 0 ρ)
  refine ⟨M, M.2, fun x hx x' hx' => ?_⟩
  have hseg := (convex_closedBall (0 : V) ρ).segment_subset hx hx'
  refine ((convex_segment x x').norm_image_sub_le_of_norm_fderiv_le' (f := G)
    (fun z _ => hG.differentiable (by norm_num) z) (C := M * ‖x' - x‖) (fun z hz => ?_)
      (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')).trans (by rw [pow_two, mul_assoc])
  have h1 := hM.norm_sub_le (hseg hz) hx
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) M.2)

section Real

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {G : B × E → W}

/-- The common zeros of polynomial functions on which a curve of critical points is selected: the
points `(b, y, μ, t)` with `G (b, y) = 0`, with `⟪y, v⟫ = μ (G' (0, v))` for all `v` and with `b` at
the Euclidean distance `√(ε² - t²)` from `b₀`. -/
theorem exists_polynomials (hG : ∀ l : W →ₗ[ℝ] ℝ, (fun z => l (G z)) ∈ polynomialFunctions (B × E))
    (b₀ : B) (ε : ℝ) :
    ∃ (ι : Type) (_ : Finite ι) (P : ι → B × E × (W →L[ℝ] ℝ) × ℝ → ℝ),
      (∀ i, P i ∈ polynomialFunctions _) ∧
      ∀ b y μ t, (∀ i, P i (b, y, μ, t) = 0) ↔
        G (b, y) = 0 ∧ (∀ v, ⟪y, v⟫_ℝ = μ (fderiv ℝ G (b, y) (0, v))) ∧
          Euclidean.dist b b₀ ^ 2 + t ^ 2 = ε ^ 2 := by
  set V := B × E × (W →L[ℝ] ℝ) × ℝ
  set eW := Module.finBasis ℝ W
  set eE := Module.finBasis ℝ E
  set π : V →ₗ[ℝ] B × E := LinearMap.id.prodMap (LinearMap.fst ℝ E _)
  set p : V →ₗ[ℝ] (W →L[ℝ] ℝ) × ℝ := LinearMap.snd ℝ E _ ∘ₗ LinearMap.snd ℝ B _
  have hsmooth := contDiff_of_polynomialFunctions hG
  refine ⟨Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ E) ⊕ Fin 1, inferInstance, Sum.elim
    (fun j x => eW.coord j (G (π x))) (Sum.elim
      (fun i x => ⟪eE i, x.2.1⟫_ℝ - x.2.2.1 (fderiv ℝ G (π x) (0, eE i)))
      fun _ x => Euclidean.dist x.1 b₀ ^ 2 + x.2.2.2 ^ 2 - ε ^ 2), ?_, fun b y μ t => ?_⟩
  · rintro (j | i | -)
    · exact comp_mem_polynomialFunctions (hG (eW.coord j)) π
    · have h : (fun x : V => x.2.2.1 (fderiv ℝ G (π x) (0, eE i))) =
          ∑ j, (fun x : V => fderiv ℝ (fun z => eW.coord j (G z)) (π x) (0, eE i)) *
            fun x => x.2.2.1 (eW j) := by
        funext x
        have h1 := congrArg x.2.2.1 (eW.sum_repr (fderiv ℝ G (π x) (0, eE i)))
        simp only [map_sum, map_smul, smul_eq_mul] at h1
        rw [← h1, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
        exact congrArg (· (0, eE i)) ((eW.coord j).toContinuousLinearMap.hasFDerivAt.comp (π x)
          (hsmooth.differentiable (by simp) (π x)).hasFDerivAt).fderiv.symm
      have h2 : (fun x : V => x.2.2.1 (fderiv ℝ G (π x) (0, eE i))) ∈ polynomialFunctions V := by
        rw [h]
        refine sum_mem fun j _ => mul_mem (comp_mem_polynomialFunctions
          ((contDiff_and_fderiv_mem (hG (eW.coord j))).2 (0, eE i)) π) ?_
        exact linear_mem_polynomialFunctions
          ((ContinuousLinearMap.apply ℝ ℝ (eW j)).toLinearMap ∘ₗ LinearMap.fst ℝ _ ℝ ∘ₗ p)
      exact sub_mem (linear_mem_polynomialFunctions
        (innerₗ E (eE i) ∘ₗ LinearMap.snd ℝ B E ∘ₗ π)) h2
    · have h : (fun x : V => Euclidean.dist x.1 b₀ ^ 2 + x.2.2.2 ^ 2 - ε ^ 2) =
          (fun x : V => ‖toEuclidean x.1‖ ^ 2) -
            (fun x => 2 * ⟪toEuclidean b₀, toEuclidean x.1⟫_ℝ) +
            (fun _ => ‖toEuclidean b₀‖ ^ 2 - ε ^ 2) + fun x => x.2.2.2 ^ 2 := by
        funext x
        simp only [Pi.add_apply, Pi.sub_apply, Euclidean.dist, dist_eq_norm, norm_sub_sq_real,
          real_inner_comm]
        ring
      rw [Sum.elim_inr, Sum.elim_inr, h]
      have hB : (fun x : V => ‖toEuclidean x.1‖ ^ 2) ∈ polynomialFunctions V :=
        comp_mem_polynomialFunctions norm_sq_mem_polynomialFunctions
          (toEuclidean.toLinearMap ∘ₗ LinearMap.fst ℝ B E ∘ₗ π)
      have hb : (fun x : V => 2 * ⟪toEuclidean b₀, toEuclidean x.1⟫_ℝ) ∈ polynomialFunctions V :=
        linear_mem_polynomialFunctions ((2 : ℝ) • innerₗ _ (toEuclidean b₀) ∘ₗ
          toEuclidean.toLinearMap ∘ₗ LinearMap.fst ℝ B E ∘ₗ π)
      exact add_mem (add_mem (sub_mem hB hb) (const_mem_polynomialFunctions _))
        (pow_mem (linear_mem_polynomialFunctions (LinearMap.snd ℝ _ ℝ ∘ₗ p)) 2)
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
    refine and_congr ?_ (and_congr ?_ ?_)
    · exact eW.forall_coord_eq_zero_iff
    · refine ⟨fun h v => ?_, fun h i => ?_⟩
      · exact LinearMap.congr_fun (eE.ext (f₁ := innerₗ E y) (f₂ := μ.toLinearMap ∘ₗ
          (fderiv ℝ G (b, y)).toLinearMap ∘ₗ LinearMap.inr ℝ B E) fun i =>
            (real_inner_comm _ _).trans (sub_eq_zero.1 (h i))) v
      · rw [real_inner_comm, h]
        exact sub_self _
    · simp [sub_eq_zero]

/-- Critical points of the norm on the fibres over a small ball are bounded. -/
theorem exists_norm_le_closedBall
    (hG : ∀ l : W →ₗ[ℝ] ℝ, (fun z => l (G z)) ∈ polynomialFunctions (B × E)) {b₀ : B} {ε C : ℝ}
    (hε : 0 ≤ ε) (hlift : ∀ b ∈ Euclidean.closedBall b₀ ε, ∀ y, G (b, y) = 0 → ∀ w : B, ∃ v : E,
      fderiv ℝ G (b, y) (w, v) = 0 ∧ ‖v‖ ≤ C * (1 + ‖y‖) * ‖w‖) :
    ∃ R : ℝ, ∀ b ∈ Euclidean.closedBall b₀ ε, ∀ y, G (b, y) = 0 →
      (∀ v, fderiv ℝ G (b, y) (0, v) = 0 → ⟪y, v⟫_ℝ = 0) → ‖y‖ ≤ R := by
  by_contra! hcon
  obtain ⟨ι, _, P, hP, hP0⟩ := exists_polynomials hG b₀ ε
  have hN : (fun x : B × E × (W →L[ℝ] ℝ) × ℝ => ‖x.2.1‖ ^ 2) ∈ polynomialFunctions _ :=
    comp_mem_polynomialFunctions norm_sq_mem_polynomialFunctions
      (LinearMap.fst ℝ E ((W →L[ℝ] ℝ) × ℝ) ∘ₗ LinearMap.snd ℝ B _)
  have hK : ∀ x, (∀ i, P i x = 0) → x.1 ∈ Euclidean.closedBall b₀ ε := fun x hx => by
    have := ((hP0 x.1 x.2.1 x.2.2.1 x.2.2.2).1 hx).2.2
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg x.2.2.2]) hε
  obtain ⟨r₀, s, hs, hs0, hsb, hsR⟩ := exists_curve_of_polynomialFunctions hP hN (fun R => by
    obtain ⟨b, hb, y, hy, hcrit, hR⟩ := hcon (|R| + 1)
    have hb' : Euclidean.dist b b₀ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg hb 2
    obtain ⟨μ, hμ⟩ : innerₗ E y ∈ LinearMap.range
        ((fderiv ℝ G (b, y)).toLinearMap ∘ₗ LinearMap.inr ℝ B E).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator _).2 fun v hv => hcrit v hv
    refine ⟨(b, y, μ.toContinuousLinearMap, √(ε ^ 2 - Euclidean.dist b b₀ ^ 2)), (hP0 _ _ _ _).2
      ⟨hy, fun v => (LinearMap.congr_fun hμ v).symm, ?_⟩, ?_⟩
    · rw [Real.sq_sqrt (sub_nonneg.2 hb')]
      ring
    · show R ≤ ‖y‖ ^ 2
      nlinarith [le_abs_self R, abs_nonneg R]) (Euclidean.isCompact_closedBall.isBounded) hK
  have h0 : 0 ≤ r₀ := (hs0 r₀ le_rfl).2 ▸ sq_nonneg _
  refine false_of_sub_le (C := 4 * |C|) h0 hsb hsR hs fun R => ?_
  obtain ⟨ρ, hρ⟩ := (isCompact_Icc.image_of_continuousOn
    (hs.mono (Icc_subset_Ici_self : Icc r₀ R ⊆ _))).isBounded.exists_norm_le
  obtain ⟨M, hM0, hM⟩ := exists_norm_sub_fderiv_le
    ((contDiff_of_polynomialFunctions hG).of_le le_top) ρ
  refine ⟨2 * (ρ * M) + 1, fun r hr r' hr' hle => ?_⟩
  obtain ⟨hz, hμ, -⟩ := (hP0 _ _ _ _).1 (hs0 r hr.1).1
  obtain ⟨hz', -, -⟩ := (hP0 _ _ _ _).1 (hs0 r' hr'.1).1
  have hρr := hρ _ (mem_image_of_mem s hr)
  have hρr' := hρ _ (mem_image_of_mem s hr')
  have hyr : ‖(s r).2.1‖ ^ 2 = r := (hs0 r hr.1).2
  have hyr' : ‖(s r').2.1‖ ^ 2 = r' := (hs0 r' hr'.1).2
  obtain ⟨v, hv, hvn⟩ := hlift _ (hK _ (hs0 r hr.1).1) _ hz ((s r').1 - (s r).1)
  set b := (s r).1
  set y := (s r).2.1
  set μ := (s r).2.2.1
  set b' := (s r').1
  set y' := (s r').2.1
  have hD : fderiv ℝ G (b, y) (0, y' - y - v) = fderiv ℝ G (b, y) ((b', y') - (b, y)) := by
    have : ((0 : B), y' - y - v) = ((b', y') - (b, y)) - (b' - b, v) := by ext <;> simp
    rw [this, map_sub, hv, sub_zero]
  have h1 : ⟪y, y' - y⟫_ℝ = ⟪y, v⟫_ℝ + μ (fderiv ℝ G (b, y) ((b', y') - (b, y))) := by
    rw [← hD, ← hμ, ← inner_add_right, add_sub_cancel]
  have h2 : r' - r = 2 * ⟪y, y' - y⟫_ℝ + ‖y' - y‖ ^ 2 := by
    have := norm_add_sq_real y (y' - y)
    rw [add_sub_cancel, hyr, hyr'] at this
    linarith
  -- the parts of a tuple are no larger than the tuple
  have hpair : ∀ x : B × E × (W →L[ℝ] ℝ) × ℝ, ‖(x.1, x.2.1)‖ ≤ ‖x‖ := fun x =>
    max_le (norm_fst_le x) ((norm_fst_le x.2).trans (norm_snd_le x))
  set d := dist (s r) (s r') with hd
  rw [dist_comm, dist_eq_norm] at hd
  have hxd : ‖(b', y') - (b, y)‖ ≤ d := hd ▸ hpair (s r' - s r)
  have hyd : ‖y' - y‖ ≤ d := (norm_snd_le ((b', y') - (b, y))).trans hxd
  have hμρ : ‖μ‖ ≤ ρ :=
    ((norm_fst_le (s r).2.2).trans ((norm_snd_le (s r).2).trans (norm_snd_le (s r)))).trans hρr
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hμρ
  have hT := hM (b, y) (mem_closedBall_zero_iff.2 ((hpair _).trans hρr)) (b', y')
    (mem_closedBall_zero_iff.2 ((hpair _).trans hρr'))
  rw [hz, hz', sub_self, zero_sub, norm_neg] at hT
  have h3 : μ (fderiv ℝ G (b, y) ((b', y') - (b, y))) ≤ ρ * M * d ^ 2 := by
    calc μ (fderiv ℝ G (b, y) ((b', y') - (b, y)))
        ≤ ‖μ‖ * ‖fderiv ℝ G (b, y) ((b', y') - (b, y))‖ := (le_abs_self _).trans (μ.le_opNorm _)
      _ ≤ ρ * (M * d ^ 2) := mul_le_mul hμρ (hT.trans (by gcongr)) (norm_nonneg _) hρ0
      _ = _ := by ring
  have h4 : ⟪y, v⟫_ℝ ≤ 2 * |C| * (1 + r) * ‖b' - b‖ := by
    have h5 : ‖y‖ * (1 + ‖y‖) ≤ 2 * (1 + r) := by nlinarith [sq_nonneg (‖y‖ - 1)]
    calc ⟪y, v⟫_ℝ ≤ ‖y‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (|C| * (1 + ‖y‖) * ‖b' - b‖) := by
          gcongr
          exact hvn.trans (by gcongr; exact le_abs_self C)
      _ = ‖y‖ * (1 + ‖y‖) * (|C| * ‖b' - b‖) := by ring
      _ ≤ 2 * (1 + r) * (|C| * ‖b' - b‖) := by gcongr
      _ = _ := by ring
  rw [h2, h1, dist_comm, dist_eq_norm]
  have h6 : ‖y' - y‖ ^ 2 ≤ d ^ 2 := by gcongr
  linarith

end Real

/-- **Critical points of the norm** on the fibres of a polynomial map with linear lifts are bounded
over compact sets. -/
theorem exists_norm_le_of_critical {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W}
    (hG : ∀ l : W →ₗ[ℝ] ℝ, (fun z => l (G z)) ∈ polynomialFunctions (B × E))
    (hc : ∀ b, Differentiable ℂ fun y => G (b, y)) {O : Set B} (hO : IsOpen O)
    (hlift : ∀ K ⊆ O, IsCompact K → ∃ C : ℝ, ∀ b ∈ K, ∀ y, G (b, y) = 0 → ∀ w : B, ∃ v : E,
      fderiv ℝ G (b, y) (w, v) = 0 ∧ ‖v‖ ≤ C * (1 + ‖y‖) * ‖w‖)
    {K : Set B} (hK : K ⊆ O) (hKc : IsCompact K) :
    ∃ R : ℝ, ∀ b ∈ K, ∀ y, G (b, y) = 0 →
      (∀ v, fderiv ℂ (fun y => G (b, y)) y v = 0 → ⟪y, v⟫_ℂ = 0) → ‖y‖ ≤ R := by
  refine hKc.induction_on (p := fun S => ∃ R : ℝ, ∀ b ∈ S, ∀ y, G (b, y) = 0 →
      (∀ v, fderiv ℂ (fun y => G (b, y)) y v = 0 → ⟪y, v⟫_ℂ = 0) → ‖y‖ ≤ R) ⟨0, by simp⟩
    (fun S T hST ⟨R, hR⟩ => ⟨R, fun b hb => hR b (hST hb)⟩)
    (fun S T ⟨R, hR⟩ ⟨R', hR'⟩ => ⟨max R R', fun b hb y hy hcrit => hb.elim
      (fun hb => (hR b hb y hy hcrit).trans (le_max_left _ _))
      fun hb => (hR' b hb y hy hcrit).trans (le_max_right _ _)⟩) fun b₀ hb₀ => ?_
  obtain ⟨ε, hε, hεO⟩ := Euclidean.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hK hb₀))
  obtain ⟨C, hC⟩ := hlift _ hεO Euclidean.isCompact_closedBall
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨R, hR⟩ := exists_norm_le_closedBall hG hε.le hC
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Euclidean.closedBall_mem_nhds hε), R,
    fun b hb y hy hcrit => hR b hb y hy fun v hv => ?_⟩
  have h1 : fderiv ℝ (fun y => G (b, y)) y v = fderiv ℝ G (b, y) (0, v) := by
    have := (contDiff_of_polynomialFunctions hG).differentiable (by simp) (b, y)
    exact congrArg (· v) (this.hasFDerivAt.comp y (hasFDerivAt_prodMk_right b y)).fderiv
  have h2 := congrArg (· v) ((hc b y).fderiv_restrictScalars ℝ)
  have h3 := hcrit v ((h2.symm.trans h1).trans hv)
  exact (congrArg Complex.re h3).trans Complex.zero_re

end FurtherProofs.SeidelSmith
