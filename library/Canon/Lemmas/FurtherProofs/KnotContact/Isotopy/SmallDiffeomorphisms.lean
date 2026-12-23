/-
Knots near a given one are joined by diffeomorphisms near the identity.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.KnotAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmoothCalculus

/-!
# Small diffeomorphisms between near knots

The difference of two near knots extends to a small vector field of space with compact support.  The
sum with the identity is a diffeomorphism near the identity, which carries one knot to the other.

## Main result

* `KnotContact.exists_diffeomorph_tendsto`: the diffeomorphisms.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness (TendstoSmoothlyOn)

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Set E} {h h' : ℕ → E → F} {f : E → F}

/-- Limits with all derivatives, point by point. -/
private theorem tendstoSmoothlyOn_iff_norm (hA : IsOpen A) : TendstoSmoothlyOn univ A h f ↔
    ∀ k : ℕ, ∀ x ∈ A, ∀ ε > 0, ∃ t ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ t,
      ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k (h n) y‖ < ε := by
  simp only [TendstoSmoothlyOn, Metric.tendstoLocallyUniformlyOn_iff, inter_univ,
    iteratedFDerivWithin_univ, dist_eq_norm]
  refine forall_congr' fun k => ⟨fun h x hx ε hε => ?_, fun h ε hε x hx => ?_⟩
  · simpa only [hA.nhdsWithin_eq hx] using h ε hε x hx
  · simpa only [hA.nhdsWithin_eq hx] using h x hx ε hε

/-- Limits with all derivatives are local. -/
private theorem tendstoSmoothlyOn_of_forall_exists (hA : IsOpen A)
    (H : ∀ x ∈ A, ∃ (U : Set E) (h' : ℕ → E → F), IsOpen U ∧ x ∈ U ∧ TendstoSmoothlyOn univ U h' 0 ∧
      ∀ᶠ n in atTop, EqOn (h n) (h' n) U) : TendstoSmoothlyOn univ A h 0 := by
  refine (tendstoSmoothlyOn_iff_norm hA).2 fun k x hx ε hε => ?_
  obtain ⟨U, h', hU, hxU, h1, h2⟩ := H x hx
  obtain ⟨t, ht, h3⟩ := (tendstoSmoothlyOn_iff_norm hU).1 h1 k x hxU ε hε
  refine ⟨t ∩ U, inter_mem ht (hU.mem_nhds hxU), ?_⟩
  filter_upwards [h2, h3] with n hn hn' y hy
  have h4 : h n =ᶠ[𝓝 y] h' n := hn.eventuallyEq_of_mem (hU.mem_nhds hy.2)
  rw [(h4.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hn' y hy.1

/-- A fixed function times maps that tend to zero. -/
private theorem tendstoSmoothlyOn_smul (hA : IsOpen A) {χ : E → ℝ} (hχ : ContDiffOn ℝ ∞ χ A)
    (hh : ∀ n, ContDiffOn ℝ ∞ (h n) A) (h0 : TendstoSmoothlyOn univ A h 0) :
    TendstoSmoothlyOn univ A (fun n x => χ x • h n x) 0 := by
  refine (tendstoSmoothlyOn_iff_norm hA).2 fun k x hx ε hε => ?_
  set B : ℕ → ℝ := fun i => ‖iteratedFDerivWithin ℝ i χ A x‖ + 1
  set C := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i
  have hB (i : ℕ) : 0 ≤ B i := by positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hB i)
  set δ := ε / (C + 1)
  have hδ : 0 < δ := by positivity
  choose t ht h1 using fun j : ℕ => (tendstoSmoothlyOn_iff_norm hA).1 h0 j x hx δ hδ
  have h2 (i : ℕ) : ∀ᶠ y in 𝓝 x, ‖iteratedFDerivWithin ℝ i χ A y‖ < B i :=
    ((hχ.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hA.uniqueDiffOn).continuousAt
      (hA.mem_nhds hx)).norm.eventually_lt_const (lt_add_one _)
  refine ⟨{y | y ∈ A ∧ ∀ i ∈ Finset.range (k + 1),
    ‖iteratedFDerivWithin ℝ i χ A y‖ < B i ∧ y ∈ t (k - i)}, ?_, ?_⟩
  · exact (hA.eventually_mem hx).and ((Finset.range (k + 1)).eventually_all.2 fun i _ =>
      (h2 i).and (ht _))
  · filter_upwards [(Finset.range (k + 1)).eventually_all.2 fun i _ => h1 (k - i)] with n hn y hy
    have h3 (j : ℕ) (f : E → F) : iteratedFDeriv ℝ j f y = iteratedFDerivWithin ℝ j f A y :=
      (iteratedFDerivWithin_of_isOpen j hA hy.1).symm
    have h4 (j : ℕ) (y : E) : iteratedFDeriv ℝ j (0 : E → F) y = 0 := by simp [Pi.zero_def]
    simp only [h4, zero_sub, norm_neg] at hn ⊢
    rw [h3]
    calc _ ≤ _ := norm_iteratedFDerivWithin_smul_le hχ (hh n) hA.uniqueDiffOn hy.1
          (n := k) (mod_cast le_top)
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * δ := Finset.sum_le_sum fun i hi => by
          rw [← h3]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hy.2 i hi).1.le (Nat.cast_nonneg _))
            (hn i hi y (hy.2 i hi).2).le (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB i))
      _ = C * δ := (Finset.sum_mul _ _ _).symm
      _ < (C + 1) * δ := by linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)

end Calculus

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}

/-- The difference of two near knots extends to a small vector field of space. -/
private theorem exists_fields (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) : ∃ (R : ℝ) (w : ℕ → Space → Space), (∀ n, ContDiff ℝ ∞ (w n)) ∧
      (∀ n q, R ≤ ‖q‖ → w n q = 0) ∧ TendstoSmoothlyOn univ univ w 0 ∧
        ∀ n, (∀ s, K₀ 0 s + w n (K₀ 0 s) = K n 0 s) ∧ p₀ + w n p₀ = p n := by
  obtain ⟨χ, θ, hχ, hχc, hχp, hχK, hU⟩ := exists_knotAngle h₀
  obtain ⟨η, hηt, hηc, hη, -, hη1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((isClosed_tsupport χ).isOpen_compl.mem_nhds hχp)
  set v : ℕ → ℝ → Space := fun n s => K n 0 s - K₀ 0 s
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := ((K n).contDiff 0).sub (K₀.contDiff 0)
  have hv' (n : ℕ) {s t : ℝ} (h : (s : Real.Angle) = t) : v n s = v n t := by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    have h1 : s = t + k * (2 * Real.pi) := by linarith
    simp only [v, h1, ((K n).periodic 0).int_mul k t, (K₀.periodic 0).int_mul k t]
  have hv0 : TendstoSmoothlyOn univ univ v 0 := by
    refine (tendstoSmoothlyOn_iff_norm isOpen_univ).2 fun k x _ ε hε => ⟨univ, univ_mem, ?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.1 (hK k) ε hε] with n hn s _
    have h1 : iteratedDeriv k (v n) s = iteratedDeriv k (K n 0) s - iteratedDeriv k (K₀ 0) s :=
      iteratedDeriv_fun_sub (((K n).contDiff 0).contDiffAt.of_le (mod_cast le_top))
        ((K₀.contDiff 0).contDiffAt.of_le (mod_cast le_top))
    have h2 : iteratedFDeriv ℝ k (0 : ℝ → Space) s = 0 := by simp [Pi.zero_def]
    rw [h2, zero_sub, norm_neg, norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1, ← dist_eq_norm,
      dist_comm]
    exact hn s
  set w : ℕ → Space → Space := fun n q => χ q • v n (θ q) + η q • (p n - p₀)
  have hloc (q : Space) : ∃ (U : Set Space) (h : ℕ → Space → Space), IsOpen U ∧ q ∈ U ∧
      (∀ n, ContDiffOn ℝ ∞ (h n) U) ∧ TendstoSmoothlyOn univ U h 0 ∧ ∀ n, EqOn (w n) (h n) U := by
    by_cases hq : q ∈ tsupport χ
    · obtain ⟨U, hU, hqU, σ, hσ, h⟩ := hU q
      have hV : IsOpen (U ∩ (tsupport η)ᶜ) := hU.inter (isClosed_tsupport η).isOpen_compl
      have hσ' := hσ.mono (inter_subset_left (t := (tsupport η)ᶜ))
      have h1 (n : ℕ) : ContDiffOn ℝ ∞ (v n ∘ σ) (U ∩ (tsupport η)ᶜ) := (hv n).comp_contDiffOn hσ'
      refine ⟨_, fun n x => χ x • v n (σ x), hV, ⟨hqU, fun h => hηt h hq⟩, fun n =>
        hχ.contDiffOn.smul (h1 n), tendstoSmoothlyOn_smul hV hχ.contDiffOn h1 ?_, fun n x hx => ?_⟩
      · refine tendstoSmoothlyOn_comp (f := fun _ => σ) (f₀ := σ) (g := v) (g₀ := 0) hV isOpen_univ
          (fun _ => hσ') hσ' (fun n => (hv n).contDiffOn) contDiffOn_const
            (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _) ?_ hv0
        exact (tendstoSmoothlyOn_iff_norm hV).2 fun k x _ ε hε => ⟨univ, univ_mem,
          .of_forall fun n y _ => by rwa [sub_self, norm_zero]⟩
      · have h2 : η x = 0 := image_eq_zero_of_notMem_tsupport hx.2
        simp only [w, h2, zero_smul, add_zero]
        rcases h x hx.1 with h3 | h3
        · rw [h3, zero_smul, zero_smul]
        · rw [hv' n h3]
    · refine ⟨(tsupport χ)ᶜ, fun n x => η x • (p n - p₀), (isClosed_tsupport χ).isOpen_compl, hq,
        fun n => hη.contDiffOn.smul contDiffOn_const, tendstoSmoothlyOn_smul
          (isClosed_tsupport χ).isOpen_compl hη.contDiffOn (fun n => contDiffOn_const) ?_,
        fun n x hx => ?_⟩
      · refine (tendstoSmoothlyOn_iff_norm (isClosed_tsupport χ).isOpen_compl).2 fun k x _ ε hε =>
          ⟨univ, univ_mem, ?_⟩
        filter_upwards [Metric.tendsto_nhds.1 hp ε hε] with n hn y _
        have h2 : iteratedFDeriv ℝ k (0 : Space → Space) y = 0 := by simp [Pi.zero_def]
        rw [h2, zero_sub, norm_neg]
        rcases k with _ | k
        · rwa [norm_iteratedFDeriv_zero, ← dist_eq_norm]
        · rwa [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      · simp [w, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ n q, R ≤ ‖q‖ → w n q = 0 := by
    obtain ⟨R, hR⟩ := (hχc.isBounded.union hηc.isBounded).subset_ball 0
    refine ⟨R, fun n q hq => ?_⟩
    have h1 : q ∉ tsupport χ ∪ tsupport η := fun h => by
      have h2 := hR h
      rw [mem_ball_zero_iff] at h2
      exact h2.not_ge hq
    rw [mem_union, not_or] at h1
    simp [w, image_eq_zero_of_notMem_tsupport h1.1, image_eq_zero_of_notMem_tsupport h1.2]
  refine ⟨R, w, fun n => contDiff_iff_contDiffAt.2 fun q => ?_, hR,
    tendstoSmoothlyOn_of_forall_exists isOpen_univ fun q _ => ?_, fun n => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨U, h, hU, hq, h1, -, h2⟩ := hloc q
    exact ((h1 n).congr (h2 n)).contDiffAt (hU.mem_nhds hq)
  · obtain ⟨U, h, hU, hq, -, h1, h2⟩ := hloc q
    exact ⟨U, h, hU, hq, h1, .of_forall h2⟩
  · have h1 : η (K₀ 0 s) = 0 := image_eq_zero_of_notMem_tsupport fun h => hηt h
      (subset_tsupport χ (by simp [(hχK s).1]))
    simp only [w, (hχK s).1, h1, hv' n (hχK s).2, one_smul, zero_smul, add_zero, v]
    abel
  · simp [w, image_eq_zero_of_notMem_tsupport hχp, hη1]

/-- The sums of the identity with small fields are diffeomorphisms. -/
private theorem exists_diffeomorph_add {w : ℕ → Space → Space} {R : ℝ}
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hR : ∀ n q, R ≤ ‖q‖ → w n q = 0)
    (h0 : TendstoSmoothlyOn univ univ w 0) :
    ∃ ψ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space, (∀ n q, R ≤ ‖q‖ → ψ n q = q) ∧
      TendstoSmoothlyOn univ univ (fun n => ⇑(ψ n)) id ∧ ∀ᶠ n in atTop, ∀ q, ψ n q = q + w n q := by
  have h4 (k : ℕ) (y : Space) : iteratedFDeriv ℝ k (0 : Space → Space) y = 0 := by
    simp [Pi.zero_def]
  have h0' := (tendstoSmoothlyOn_iff_norm isOpen_univ).1 h0
  simp only [h4, zero_sub, norm_neg] at h0'
  have h1 : ∀ᶠ n in atTop, ∀ q, ‖fderiv ℝ (w n) q‖₊ ≤ 1 / 2 := by
    have h5 : ∀ᶠ n in atTop, ∀ q ∈ Metric.closedBall (0 : Space) R,
        ‖fderiv ℝ (w n) q‖₊ ≤ 1 / 2 := by
      refine (isCompact_closedBall 0 R).induction_on (p := fun s => ∀ᶠ n in atTop, ∀ q ∈ s,
        ‖fderiv ℝ (w n) q‖₊ ≤ 1 / 2) (by simp) (fun s t hst h => h.mono fun n hn q hq =>
          hn q (hst hq)) (fun s t hs ht => ?_) fun x _ => ?_
      · filter_upwards [hs, ht] with n h h' q hq using hq.elim (h q) (h' q)
      · obtain ⟨t, ht, h6⟩ := h0' 1 x (mem_univ x) (1 / 2) (by norm_num)
        refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, h6.mono fun n hn q hq => ?_⟩
        have h7 := (hn q hq).le
        rwa [norm_iteratedFDeriv_one] at h7
    refine h5.mono fun n hn q => ?_
    by_cases hq : ‖q‖ ≤ R
    · exact hn q (mem_closedBall_zero_iff.2 hq)
    · have h6 : w n =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt (not_le.1 hq)] with x hx
          using hR n x hx.le
      rw [h6.fderiv_eq]
      simp
  have h2 (n : ℕ) : ∃ ψ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space, (∀ q, R ≤ ‖q‖ → ψ q = q) ∧
      ((∀ q, ‖fderiv ℝ (w n) q‖₊ ≤ 1 / 2) → ∀ q, ψ q = q + w n q) := by
    by_cases h : ∀ q, ‖fderiv ℝ (w n) q‖₊ ≤ 1 / 2
    · obtain ⟨φ, hφ, hl, hr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) (hw n)
        (by norm_num : (1 / 2 : NNReal) < 1) h
      exact ⟨⟨⟨_, φ, hl, hr⟩, (contDiff_id.add (hw n)).contMDiff, hφ.contMDiff⟩,
        fun q hq => (congrArg (q + ·) (hR n q hq)).trans (add_zero q), fun _ q => rfl⟩
    · exact ⟨.refl _ _ _, fun _ _ => rfl, fun h' => (h h').elim⟩
  choose ψ hψ hψ' using h2
  have h3 : ∀ᶠ n in atTop, ∀ q, ψ n q = q + w n q := h1.mono fun n hn => hψ' n hn
  refine ⟨ψ, hψ, (tendstoSmoothlyOn_iff_norm isOpen_univ).2 fun k x hx ε hε => ?_, h3⟩
  obtain ⟨t, ht, h5⟩ := h0' k x hx ε hε
  refine ⟨t, ht, ?_⟩
  filter_upwards [h3, h5] with n hn hn' y hy
  have h6 : ⇑(ψ n) = id + w n := funext hn
  rw [h6, iteratedFDeriv_add_apply contDiff_id.contDiffAt
    ((hw n).contDiffAt.of_le (mod_cast le_top)), sub_add_cancel_left, norm_neg]
  exact hn' y hy

/-- **Near knots are joined by diffeomorphisms near the identity**, which also carry a point off the
knots to a near one. -/
theorem exists_diffeomorph_tendsto (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀) :
    ∃ (R : ℝ) (φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space),
      (∀ n q, R ≤ ‖q‖ → φ n q = q) ∧ TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id ∧
        ∀ᶠ n in atTop, (∀ s, φ n (K n 0 s) = K' n 0 s) ∧ φ n (p n) = p' n := by
  obtain ⟨R, w, hw, hR, hw0, h⟩ := exists_fields hK hp h₀
  obtain ⟨R', w', hw', hR', hw0', h'⟩ := exists_fields hK' hp' h₀
  obtain ⟨ψ, h1, h2, h3⟩ := exists_diffeomorph_add hw hR hw0
  obtain ⟨ψ', h1', h2', h3'⟩ := exists_diffeomorph_add hw' hR' hw0'
  refine ⟨max R R', fun n => (ψ n).symm.trans (ψ' n), fun n q hq => ?_, ?_, ?_⟩
  · have h4 : (ψ n).symm q = q :=
      (ψ n).injective (((ψ n).apply_symm_apply q).trans (h1 n q ((le_max_left _ _).trans hq)).symm)
    exact (congrArg (ψ' n) h4).trans (h1' n q ((le_max_right _ _).trans hq))
  · exact tendstoSmoothlyOn_comp (f := fun n => ⇑(ψ n).symm) (f₀ := id) (g := fun n => ⇑(ψ' n))
      (g₀ := id) isOpen_univ isOpen_univ (fun n => (ψ n).symm.contMDiff.contDiff.contDiffOn)
      contDiff_id.contDiffOn (fun n => (ψ' n).contMDiff.contDiff.contDiffOn) contDiff_id.contDiffOn
      (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _) (tendstoSmoothlyOn_symm h2) h2'
  · filter_upwards [h3, h3'] with n hn hn'
    have h4 {q x : Space} (hq : x + w n x = q) : (ψ n).symm q = x :=
      (ψ n).injective (((ψ n).apply_symm_apply q).trans (hq.symm.trans (hn x).symm))
    refine ⟨fun s => ?_, ?_⟩
    · exact (congrArg (ψ' n) (h4 ((h n).1 s))).trans ((hn' _).trans ((h' n).1 s))
    · exact (congrArg (ψ' n) (h4 (h n).2)).trans ((hn' _).trans (h' n).2)

end KnotContact

end
