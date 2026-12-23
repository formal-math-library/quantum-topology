/-
The turning normal to an invariant plane of a piecewise affine injection.
-/
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube
import Canon.Lemmas.Topology.LocalTurning
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Turning normal to an invariant plane

An injective map of an open set of `ℂ × ℂ` that is affine with positive determinant on finitely
many polyhedral pieces, and affine on the plane `ℂ × 0`, which it preserves, turns once about
the plane, in the sense of its map on the plane.

## Main statements

* `Complex.det_eq_mul_of_snd_eq_zero`: determinants of maps preserving the plane.
* `Complex.exists_hasTurning_normal`: the turning.
-/

open Set Metric
open scoped Real Topology ComplexConjugate

namespace Complex

/-- The determinant of a linear map of `ℂ × ℂ` that preserves the first factor is the product of
the determinants on the factor and on the quotient. -/
theorem det_eq_mul_of_snd_eq_zero (L : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) (h : ∀ u, (L (u, 0)).2 = 0) :
    LinearMap.det L =
      LinearMap.det (LinearMap.fst ℝ ℂ ℂ ∘ₗ L ∘ₗ LinearMap.inl ℝ ℂ ℂ) *
        LinearMap.det (LinearMap.snd ℝ ℂ ℂ ∘ₗ L ∘ₗ LinearMap.inr ℝ ℂ ℂ) := by
  let b := Complex.basisOneI
  rw [← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b,
    ← LinearMap.det_toMatrix b, ← Matrix.det_fromBlocks_zero₂₁ _
      (LinearMap.toMatrix b b (LinearMap.fst ℝ ℂ ℂ ∘ₗ L ∘ₗ LinearMap.inr ℝ ℂ ℂ))]
  congr 1
  ext (i | i) (j | j) <;>
    simp [LinearMap.toMatrix_apply, Matrix.fromBlocks, h]

/-- Mirroring the target negates the imaginary part of the turning. -/
theorem HasTurning.conj_comp {F : ℂ → ℂ} {z d : ℂ} {ρ : ℝ} (h : HasTurning F z d) (hρ : 0 < ρ)
    (hF : ContinuousOn F (closedBall z ρ)) (hinj : InjOn F (closedBall z ρ)) :
    HasTurning (fun w => conj (F w)) z (conj d) := by
  filter_upwards [h, Ioo_mem_nhdsGT hρ] with r hr hrρ
  have hmem : ∀ t, smallCircle z r t ∈ closedBall z ρ := fun t => by
    rw [mem_closedBall_iff_norm, norm_smallCircle_sub _ hrρ.1.le]; exact hrρ.2.le
  rw [← hr, ← logChange_conj]
  · simp only [map_sub]
  · exact (hF.comp_continuous (continuous_smallCircle.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))) hmem).sub continuous_const
  · intro t e
    have h1 := congrArg (‖· - z‖) (hinj (hmem t) (mem_closedBall_self hρ.le) (sub_eq_zero.1 e))
    simp only [norm_smallCircle_sub _ hrρ.1.le, sub_self, norm_zero] at h1
    exact hrρ.1.ne' h1

/-- The identity turns once. -/
theorem hasTurning_id (z : ℂ) : HasTurning id z (2 * π * I) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [show (fun t => id (smallCircle z r t) - id z) =
      fun t : unitInterval => (r : ℂ) * exp (2 * π * I * t) from
        funext fun t => by simp [smallCircle],
    logChange_const_mul (ofReal_ne_zero.2 (ne_of_gt hr)) (by fun_prop) fun _ => exp_ne_zero _,
    logChange_exp_two_pi]

/-- An affine map of the plane turns by the sign of its determinant. -/
theorem hasTurning_affine (L : ℂ →ₗ[ℝ] ℂ) (c z : ℂ) (hL : LinearMap.det L ≠ 0) :
    HasTurning (fun w => c + L w) z (Real.sign (LinearMap.det L) * (2 * π * I)) := by
  have hpos : ∀ (M : ℂ →ₗ[ℝ] ℂ) (c : ℂ), 0 < LinearMap.det M →
      HasTurning (fun w => c + M w) z (2 * π * I) := fun M c hM =>
    (hasTurning_id z).comp_left one_pos continuousOn_id (injOn_id _) (G := fun w => c + M w)
      (A := LinearMap.toContinuousLinearMap M)
      ((LinearMap.toContinuousLinearMap M).hasFDerivAt.const_add c) (by simpa using hM)
      Filter.univ_mem ((continuous_const.add M.continuous_of_finiteDimensional).continuousOn)
  rcases hL.lt_or_gt with hneg | hp
  · let M : ℂ →ₗ[ℝ] ℂ := conjAe.toLinearMap ∘ₗ L
    have hM : 0 < LinearMap.det M := by
      rw [LinearMap.det_comp, det_conjAe]; linarith
    have hinj : Function.Injective M :=
      (LinearMap.equivOfDetNeZero M hM.ne').injective
    have h := (hpos M (conj c) hM).conj_comp one_pos
      (continuous_const.add M.continuous_of_finiteDimensional).continuousOn
      fun x _ y _ e => hinj (add_left_cancel e)
    simpa [M, Real.sign_of_neg hneg, map_mul, conj_ofReal, map_ofNat] using h
  · simpa [Real.sign_of_pos hp] using hpos L c hp

/-- If finitely many closed sets cover a nonempty open set, one of them contains a nonempty open
part of it. -/
theorem exists_interior_inter_nonempty {X ι : Type*} [TopologicalSpace X] {Q : ι → Set X}
    (hQ : ∀ i, IsClosed (Q i)) (S : Finset ι) : ∀ {U : Set X}, IsOpen U → U.Nonempty →
      (∀ p ∈ U, ∃ i ∈ S, p ∈ Q i) → ∃ i ∈ S, (interior (U ∩ Q i)).Nonempty := by
  classical
  induction S using Finset.induction_on with
  | empty => intro U _ ⟨p, hp⟩ h; obtain ⟨i, hi, -⟩ := h p hp; simp at hi
  | insert a S _ ih =>
    intro U hU hne h
    by_cases ha : (U \ Q a).Nonempty
    · obtain ⟨i, hi, hint⟩ := ih (hU.sdiff (hQ a)) ha fun p hp => by
        obtain ⟨i, hi, hp'⟩ := h p hp.1
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact absurd hp' hp.2
        · exact ⟨i, hi, hp'⟩
      exact ⟨i, Finset.mem_insert_of_mem hi,
        hint.mono (interior_mono (inter_subset_inter_left _ sdiff_subset))⟩
    · refine ⟨a, Finset.mem_insert_self _ _,
        hne.mono (hU.subset_interior_iff.2 fun p hp => ⟨hp, ?_⟩)⟩
      exact by_contra fun hpa => ha ⟨p, hp, hpa⟩

/-- An affine function that is not zero on all of the plane `ℂ × 0` is nonzero on a nonempty open
part of every nonempty open subset of it. -/
theorem exists_generic_point (S : Finset ((ℂ × ℂ) →ᵃ[ℝ] ℝ)) :
    ∀ {O : Set ℂ}, IsOpen O → O.Nonempty →
      ∃ u₀ ∈ O, ∀ l ∈ S, l (u₀, 0) = 0 → ∀ u, l (u, 0) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => intro O _ hne; obtain ⟨u, hu⟩ := hne; exact ⟨u, hu, by simp⟩
  | insert l S _ ih =>
    intro O hO hne
    by_cases hz : ∀ u, l (u, 0) = 0
    · obtain ⟨u, hu, h⟩ := ih hO hne
      refine ⟨u, hu, fun l' hl' => ?_⟩
      rcases Finset.mem_insert.1 hl' with rfl | hl'
      · exact fun _ => hz
      · exact h l' hl'
    · have hc : Continuous fun u : ℂ => l (u, 0) :=
        l.continuous_of_finiteDimensional.comp (continuous_id.prodMk continuous_const)
      have hne' : (O ∩ {u | l (u, 0) ≠ 0}).Nonempty := by
        by_contra hcon
        obtain ⟨a, ha⟩ := hne
        refine hz fun u => ?_
        let g : ℝ →ᵃ[ℝ] ℝ := l.comp (AffineMap.lineMap ((a, 0) : ℂ × ℂ) ((u, 0) : ℂ × ℂ))
        have hg : ∀ t, g t = l ((1 - t) • a + t • u, 0) := fun t => by
          change l (AffineMap.lineMap ((a, 0) : ℂ × ℂ) ((u, 0) : ℂ × ℂ) t) = _
          rw [AffineMap.lineMap_apply_module]
          simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
        have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), g t = 0 := by
          have hcont : Continuous fun t : ℝ => (1 - t) • a + t • u := by fun_prop
          filter_upwards [hcont.continuousAt.preimage_mem_nhds
            (hO.mem_nhds (show (1 - (0 : ℝ)) • a + (0 : ℝ) • u ∈ O by simpa using ha))] with t ht
          rw [hg]
          exact by_contra fun e => hcon ⟨_, ht, e⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
        have h0 := hball (y := 0) (by simpa using hδ)
        have h1 := hball (y := δ / 2) (by simp [abs_of_pos hδ]; linarith)
        have hlin : ∀ t, g t = t * g.linear 1 + g 0 := fun t => by
          conv_lhs => rw [g.decomp]
          have ht : g.linear t = t • g.linear 1 := by rw [← g.linear.map_smul, smul_eq_mul, mul_one]
          simp only [Pi.add_apply, ht, smul_eq_mul]
        rw [hlin, h0] at h1
        have hg1 : g.linear 1 = 0 := by simpa [hδ.ne'] using h1
        have := hlin 1
        rw [hg, hg1, h0] at this
        simpa using this
      obtain ⟨u, ⟨huO, hul⟩, h⟩ := ih (hO.inter (isOpen_ne_fun hc continuous_const)) hne'
      refine ⟨u, huO, fun l' hl' => ?_⟩
      rcases Finset.mem_insert.1 hl' with rfl | hl'
      · exact fun e => absurd e hul
      · exact h l' hl'

/-- **The turning about an invariant plane.**  Let `H` be injective on an open set `U` of `ℂ × ℂ`,
affine with positive determinant on each of finitely many polyhedral pieces, and equal to an
invertible affine map `a` on the plane `ℂ × 0`.  In every open part of the plane there is a point
at which the second coordinate of `H` turns by the sign of the determinant of `a`. -/
theorem exists_hasTurning_normal {ι : Type*} [Fintype ι]
    (C : ι → Finset ((ℂ × ℂ) →ᵃ[ℝ] ℝ)) (A : ι → (ℂ × ℂ) →ᵃ[ℝ] ℂ × ℂ)
    {H : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hcover : ∀ p ∈ U, ∃ i, ∀ l ∈ C i, 0 ≤ l p)
    (hH : ∀ i, ∀ p ∈ U, (∀ l ∈ C i, 0 ≤ l p) → H p = A i p) (hinj : InjOn H U)
    (hdet : ∀ i, (interior (U ∩ {p | ∀ l ∈ C i, 0 ≤ l p})).Nonempty →
      0 < LinearMap.det (A i).linear)
    (a : ℂ →ᵃ[ℝ] ℂ) (ha : LinearMap.det a.linear ≠ 0)
    (hplane : ∀ u, (u, 0) ∈ U → H (u, 0) = (a u, 0))
    {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) (hOU : ∀ u ∈ O, (u, (0 : ℂ)) ∈ U) :
    ∃ u₀ ∈ O, HasTurning (fun v => (H (u₀, v)).2) 0
      (Real.sign (LinearMap.det a.linear) * (2 * π * I)) := by
  classical
  obtain ⟨u₀, hu₀, hgen⟩ := exists_generic_point (Finset.univ.biUnion C) hO hne
  refine ⟨u₀, hu₀, ?_⟩
  let Q : ι → Set (ℂ × ℂ) := fun i => {p | ∀ l ∈ C i, 0 ≤ l p}
  have hQ : ∀ i, IsClosed (Q i) := fun i => by
    simp only [Q, ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le continuous_const l.continuous_of_finiteDimensional
  let q₀ : ℂ × ℂ := (u₀, 0)
  -- a radius within which membership in the pieces is unchanged by shifts along the plane
  obtain ⟨δ, hδ, hδU, hsign⟩ : ∃ δ > 0, ball q₀ δ ⊆ U ∧
      ∀ p ∈ ball q₀ δ, ∀ l ∈ Finset.univ.biUnion C, l q₀ ≠ 0 → (0 ≤ l p ↔ 0 ≤ l q₀) := by
    have h1 : ∀ l ∈ Finset.univ.biUnion C, ∀ᶠ p in 𝓝 q₀, l q₀ ≠ 0 → (0 ≤ l p ↔ 0 ≤ l q₀) := by
      intro l _
      rcases lt_trichotomy (l q₀) 0 with h | h | h
      · filter_upwards [l.continuous_of_finiteDimensional.continuousAt.eventually_lt
          continuousAt_const h] with p hp _
        simp [not_le.2 hp, not_le.2 h]
      · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
      · filter_upwards [continuousAt_const.eventually_lt
          l.continuous_of_finiteDimensional.continuousAt h] with p hp _
        simp [hp.le, h.le]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (Filter.Eventually.and (hU.mem_nhds (hOU u₀ hu₀)) ((Finset.eventually_all _).2 h1))
    exact ⟨δ, hδ, fun p hp => (hball hp).1, fun p hp => (hball hp).2⟩
  have hshift : ∀ {u v u' : ℂ}, (u, v) ∈ ball q₀ δ → (u', v) ∈ ball q₀ δ → ∀ i,
      (u, v) ∈ Q i → (u', v) ∈ Q i := by
    intro u v u' hp hp' i hi l hl
    have hlS : l ∈ Finset.univ.biUnion C := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hl⟩
    by_cases h : l q₀ = 0
    · have e : l (u', v) = l (u, v) := by
        have hz := hgen l hlS h
        have e1 := l.map_vadd ((u, v) : ℂ × ℂ) ((u' - u, 0) : ℂ × ℂ)
        have e2 := l.map_vadd ((u, 0) : ℂ × ℂ) ((u' - u, 0) : ℂ × ℂ)
        simp only [vadd_eq_add, Prod.mk_add_mk, sub_add_cancel, zero_add] at e1 e2
        rw [hz, hz] at e2
        linarith
      rw [e]; exact hi l hl
    · rw [hsign _ hp' l hlS h, ← hsign _ hp l hlS h]; exact hi l hl
  have hlinP : ∀ i, q₀ ∈ Q i → ∀ w : ℂ, (A i).linear (w, 0) = (a.linear w, 0) := by
    intro i hi w
    obtain ⟨t, ht, htw⟩ : ∃ t : ℝ, 0 < t ∧ ‖t • w‖ < δ :=
      ⟨δ / (‖w‖ + 1), by positivity, by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]⟩
    have hmem : (u₀ + t • w, (0 : ℂ)) ∈ ball q₀ δ := by
      rw [mem_ball_iff_norm, Prod.norm_def]
      exact max_lt (by simpa [q₀] using htw) (by simpa [q₀] using hδ)
    have e := hH i _ (hδU hmem) (hshift (mem_ball_self hδ) hmem i hi)
    have e0 := hH i _ (hOU u₀ hu₀) hi
    rw [hplane _ (hδU hmem)] at e
    rw [hplane _ (hOU u₀ hu₀)] at e0
    have h2 := (A i).map_vadd ((u₀, 0) : ℂ × ℂ) ((t • w, 0) : ℂ × ℂ)
    simp only [vadd_eq_add, Prod.mk_add_mk, add_zero, add_comm (t • w)] at h2
    rw [← e, ← e0, show a (u₀ + t • w) = a.linear (t • w) + a u₀ by
      rw [add_comm u₀, ← vadd_eq_add, a.map_vadd, vadd_eq_add]] at h2
    have h3 : (A i).linear (t • w, 0) = (a.linear (t • w), 0) := by
      refine add_right_cancel (b := ((a u₀, 0) : ℂ × ℂ)) ?_
      simpa using h2.symm
    rw [show ((t • w, 0) : ℂ × ℂ) = t • (w, 0) by simp, map_smul, map_smul] at h3
    have h4 := congrArg (fun z => t⁻¹ • z) h3
    simp only [Prod.smul_mk, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, smul_zero] at h4
    exact h4
  have hHshift : ∀ u v, (u, v) ∈ ball q₀ δ → (u₀, v) ∈ ball q₀ δ →
      H (u, v) = H (u₀, v) + (a.linear (u - u₀), 0) := by
    intro u v hp hp'
    obtain ⟨i, hi⟩ := hcover _ (hδU hp)
    have hi' := hshift hp hp' i hi
    have hq₀ : q₀ ∈ Q i := fun l hl => by
      have hlS : l ∈ Finset.univ.biUnion C := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hl⟩
      by_cases h : l q₀ = 0
      · exact h.ge
      · exact (hsign _ hp l hlS h).1 (hi l hl)
    rw [hH i _ (hδU hp) hi, hH i _ (hδU hp') hi', ← hlinP i hq₀,
      show ((u, v) : ℂ × ℂ) = ((u - u₀, (0 : ℂ)) : ℂ × ℂ) +ᵥ ((u₀, v) : ℂ × ℂ) by simp,
      AffineMap.map_vadd,
      vadd_eq_add, add_comm]
  have hHc : ContinuousOn H (ball q₀ δ) := by
    intro p hp
    have hcov : ball q₀ δ = ⋃ i, ball q₀ δ ∩ Q i := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hx => (hcover x (hδU hx)).imp fun i hi => ⟨hx, hi⟩, fun ⟨i, hx, _⟩ => hx⟩
    rw [hcov, ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
    intro i
    by_cases hi : p ∈ Q i
    · exact (A i).continuous_of_finiteDimensional.continuousWithinAt.congr
        (fun x hx => hH i x (hδU hx.1) hx.2) (hH i p (hδU hp) hi)
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hi ((hQ i).closure_subset ((closure_mono inter_subset_right) hc))
  let aE := LinearMap.equivOfDetNeZero a.linear ha
  have haE : ∀ w, aE w = a.linear w := fun w => rfl
  -- small discs on which the normal part of `H` is injective
  let F : ℂ → ℂ := fun v => (H (u₀, v)).2
  let K : ℝ := ‖(LinearMap.toContinuousLinearMap aE.symm.toLinearMap)‖ + 1
  have hK : ∀ z, ‖aE.symm z‖ ≤ K * ‖z‖ := fun z =>
    ((LinearMap.toContinuousLinearMap aE.symm.toLinearMap).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (by simp [K]) (norm_nonneg _))
  have hslice : ContinuousAt (fun v : ℂ => H (u₀, v)) 0 :=
    (hHc.continuousAt (ball_mem_nhds _ hδ)).comp (f := fun v : ℂ => (u₀, v))
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨ρ₀, hρ₀, hρ₀H⟩ := Metric.continuousAt_iff.1 hslice (δ / (4 * K))
    (by have := norm_nonneg (LinearMap.toContinuousLinearMap aE.symm.toLinearMap); positivity)
  let ρ : ℝ := min (δ / 4) (ρ₀ / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hKpos : 0 < K := by
    have := norm_nonneg (LinearMap.toContinuousLinearMap aE.symm.toLinearMap)
    simp only [K]; linarith
  have hball : ∀ {v : ℂ}, ‖v‖ ≤ ρ → (u₀, v) ∈ ball q₀ δ := fun {v} hv => by
    rw [mem_ball_iff_norm, Prod.norm_def]
    have : ‖v‖ < δ := by linarith [min_le_left (δ / 4) (ρ₀ / 2)]
    exact max_lt (by simpa [q₀] using hδ) (by simpa [q₀] using this)
  have hFc : ContinuousOn F (closedBall 0 ρ) := continuous_snd.comp_continuousOn
    (hHc.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv =>
      hball (mem_closedBall_zero_iff.1 hv))
  have hFinj : InjOn F (closedBall 0 ρ) := by
    intro v₁ h₁ v₂ h₂ e
    rw [mem_closedBall_zero_iff] at h₁ h₂
    let w := aE.symm ((H (u₀, v₁)).1 - (H (u₀, v₂)).1)
    have hw : ‖w‖ < δ := by
      have d₁ := hρ₀H (x := v₁) (by rw [dist_zero_right]; linarith [min_le_right (δ / 4) (ρ₀ / 2)])
      have d₂ := hρ₀H (x := v₂) (by rw [dist_zero_right]; linarith [min_le_right (δ / 4) (ρ₀ / 2)])
      have h3 : ‖H (u₀, v₁) - H (u₀, v₂)‖ < δ / (2 * K) := by
        rw [← dist_eq_norm]
        refine (dist_triangle_right _ _ (H (u₀, 0))).trans_lt ((add_lt_add d₁ d₂).trans_le ?_)
        rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      refine (hK _).trans_lt ?_
      calc K * ‖(H (u₀, v₁)).1 - (H (u₀, v₂)).1‖ ≤ K * ‖H (u₀, v₁) - H (u₀, v₂)‖ :=
            mul_le_mul_of_nonneg_left (norm_fst_le (H (u₀, v₁) - H (u₀, v₂))) hKpos.le
        _ < K * (δ / (2 * K)) := mul_lt_mul_of_pos_left h3 hKpos
        _ ≤ δ := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    have hp : (u₀ + w, v₂) ∈ ball q₀ δ := by
      rw [mem_ball_iff_norm, Prod.norm_def]
      have : ‖v₂‖ < δ := by linarith [min_le_left (δ / 4) (ρ₀ / 2)]
      exact max_lt (by simpa [q₀] using hw) (by simpa [q₀] using this)
    have he : H (u₀ + w, v₂) = H (u₀, v₁) := by
      rw [hHshift _ _ hp (hball h₂), add_sub_cancel_left, ← haE, LinearEquiv.apply_symm_apply]
      exact Prod.ext (by simp) (by simpa using e.symm)
    exact (congrArg Prod.snd (hinj (hδU hp) (hδU (hball h₁)) he)).symm
  obtain ⟨d, hd⟩ := exists_hasTurning hρ hFc hFinj
  -- an open part of one piece
  obtain ⟨i, -, p, hpint⟩ := exists_interior_inter_nonempty hQ Finset.univ
    (U := ball q₀ ρ) isOpen_ball ⟨q₀, mem_ball_self hρ⟩ fun p hp =>
      (hcover p (hδU (ball_subset_ball (by linarith [min_le_left (δ / 4) (ρ₀ / 2)]) hp))).imp
        fun i hi => ⟨Finset.mem_univ i, hi⟩
  obtain ⟨u, v⟩ := p
  have hρδ : ball q₀ ρ ⊆ ball q₀ δ := ball_subset_ball (by linarith [min_le_left (δ / 4) (ρ₀ / 2)])
  have hi : q₀ ∈ Q i := fun l hl => by
    have hlS : l ∈ Finset.univ.biUnion C := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hl⟩
    by_cases h : l q₀ = 0
    · exact h.ge
    · exact (hsign _ (hρδ (interior_subset hpint).1) l hlS h).1 ((interior_subset hpint).2 l hl)
  have hdetA : 0 < LinearMap.det (A i).linear := hdet i ⟨_, interior_mono
    (inter_subset_inter_left _ ((hρδ).trans hδU)) hpint⟩
  have hP : ∀ w, ((A i).linear (w, 0)).2 = 0 := fun w => by rw [hlinP i hi]
  have hdetprod := det_eq_mul_of_snd_eq_zero _ hP
  rw [show LinearMap.fst ℝ ℂ ℂ ∘ₗ (A i).linear ∘ₗ LinearMap.inl ℝ ℂ ℂ = a.linear from
    LinearMap.ext fun w => by simp [hlinP i hi]] at hdetprod
  set ψ := LinearMap.snd ℝ ℂ ℂ ∘ₗ (A i).linear ∘ₗ LinearMap.inr ℝ ℂ ℂ
  have hψ : LinearMap.det ψ ≠ 0 := fun e => by rw [e, mul_zero] at hdetprod; linarith
  have hsignψ : Real.sign (LinearMap.det ψ) = Real.sign (LinearMap.det a.linear) := by
    rw [hdetprod] at hdetA
    rcases ha.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (by nlinarith)]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (by nlinarith)]
  have hv : ‖v - 0‖ < ρ := by
    have := (interior_subset hpint).1
    rw [mem_ball_iff_norm, Prod.norm_def] at this
    simpa [q₀] using (max_lt_iff.1 this).2
  have hnear : F =ᶠ[𝓝 v] fun w => ((A i) (u₀, 0)).2 + ψ w := by
    have hc : ContinuousAt (fun w : ℂ => (u, w)) v :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hc.preimage_mem_nhds (isOpen_interior.mem_nhds hpint),
      (Metric.isOpen_ball).mem_nhds (show v ∈ ball (0 : ℂ) ρ by simpa using hv)] with w hw hw'
    have h1 := interior_subset hw
    have hw0 : (u₀, w) ∈ ball q₀ δ := hball (by simpa using (mem_ball_zero_iff.1 hw').le)
    have h2 := hH i _ (hδU hw0) (hshift (hρδ h1.1) hw0 i h1.2)
    simp only [F, h2]
    rw [show ((u₀, w) : ℂ × ℂ) = (((0 : ℂ), w) : ℂ × ℂ) +ᵥ ((u₀, 0) : ℂ × ℂ) by simp,
      AffineMap.map_vadd]
    simp [ψ, add_comm]
  have := HasTurning.unique ((hd v hv).congr hnear) (hasTurning_affine ψ _ v hψ)
  rw [← hsignψ, ← this]
  exact hd 0 (by simpa using hρ)

end Complex
