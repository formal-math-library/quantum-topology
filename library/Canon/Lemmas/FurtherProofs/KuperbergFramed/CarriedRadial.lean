/-
The combing of a framing carried by an isotopy is nowhere radial near the start of the fan.
-/
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedRadial

/-!
# Carried framings near the start of a fan

A framing has the form of a presented framing in a chart of a Heegaard surface. An isotopy that
keeps the surface and the centre of the ball in which the fan starts carries it to a path of
framings. Near the centre the first vectors of these are never radial in any other chart with the
same centre: a diffeomorphism takes the rays from a fixed point to curves which are close to rays.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_norm_sub_ray_le`: the rays from a fixed point.
* `FurtherProofs.KuperbergFramed.eventually_ne_radial`: the first vectors.
-/

open Set Filter Function Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (modelCombing)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- **Rays from a fixed point.** Maps `φ t` that depend on a parameter `t` fix the point `c`, where
the differential is injective. For `x` near `c` a vector whose image under the differential of
`φ t` at `x` is `φ t x - c` is close to `x - c`. -/
theorem eventually_norm_sub_ray_le {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : V × E → E} {t₀ : V}
    {c : E} (hφ : ContDiffAt ℝ 1 φ (t₀, c)) (hc : ∀ t, φ (t, c) = c)
    (hinj : Injective (fderiv ℝ (fun x => φ (t₀, x)) c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : V × E in 𝓝 (t₀, c), ∀ r : E, fderiv ℝ (fun x => φ (q.1, x)) q.2 r = φ q - c →
      ‖r - (q.2 - c)‖ ≤ ε * ‖q.2 - c‖ := by
  have hpart (q : V × E) (hq : DifferentiableAt ℝ φ q) (r : E) :
      fderiv ℝ (fun x => φ (q.1, x)) q.2 r = fderiv ℝ φ q (0, r) := by
    have h1 : HasFDerivAt (fun x : E => (q.1, x)) (ContinuousLinearMap.inr ℝ V E) q.2 :=
      hasFDerivAt_prodMk_right _ _
    exact congrArg (· r) (HasFDerivAt.comp q.2 (g := φ) hq.hasFDerivAt h1).fderiv
  have hd0 : DifferentiableAt ℝ φ (t₀, c) := hφ.differentiableAt one_ne_zero
  obtain ⟨K, hK, hKA⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ (fun x => φ (t₀, x)) c).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have hKn (u : E) : ‖u‖ ≤ K * ‖fderiv ℝ φ (t₀, c) (0, u)‖ := by
    have := hKA.le_mul_dist u 0
    simpa [← hpart (t₀, c) hd0 u] using this
  have hK' : (0 : ℝ) < K := hK
  set η : ℝ := min 1 ε / (4 * K) with hη
  have hη0 : 0 < η := by positivity
  have h1 : ∀ᶠ q : V × E in 𝓝 (t₀, c), ‖fderiv ℝ φ q - fderiv ℝ φ (t₀, c)‖ < η := by
    have h2 : ContinuousAt (fderiv ℝ φ) (t₀, c) :=
      (hφ.fderiv_right (m := 0) (by simp)).continuousAt
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 h2 η hη0
  have h2 : ∀ᶠ q : V × E in 𝓝 (t₀, c),
      ‖φ q - φ (q.1, c) - fderiv ℝ φ (t₀, c) (q - (q.1, c))‖ ≤ η * ‖q - (q.1, c)‖ := by
    have h3 : Tendsto (fun q : V × E => (q, (q.1, c))) (𝓝 (t₀, c)) (𝓝 ((t₀, c), (t₀, c))) :=
      (show Continuous fun q : V × E => (q, (q.1, c)) by fun_prop).tendsto (t₀, c)
    exact h3.eventually ((hφ.hasStrictFDerivAt one_ne_zero).isLittleO.def hη0)
  filter_upwards [h1, h2, hφ.eventually (by simp)] with q hq1 hq2 hq3 r hr
  have e1 : q - (q.1, c) = (0, q.2 - c) := Prod.ext (sub_self _) rfl
  rw [hpart q (hq3.differentiableAt one_ne_zero)] at hr
  rw [hc, e1] at hq2
  have hn : ‖((0, q.2 - c) : V × E)‖ = ‖q.2 - c‖ := by simp
  have hn' : ‖((0, r) : V × E)‖ = ‖r‖ := by simp
  have h3 : ‖fderiv ℝ φ (t₀, c) (0, r - (q.2 - c))‖ ≤ η * ‖r‖ + η * ‖q.2 - c‖ := by
    have e2 : fderiv ℝ φ (t₀, c) (0, r - (q.2 - c)) =
        -((fderiv ℝ φ q - fderiv ℝ φ (t₀, c)) (0, r)) +
          (φ q - c - fderiv ℝ φ (t₀, c) (0, q.2 - c)) := by
      rw [← hr, sub_apply, show ((0, r - (q.2 - c)) : V × E) =
        (0, r) - (0, q.2 - c) by simp, map_sub]
      abel
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hn ▸ hq2))
    rw [norm_neg, ← hn']
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have h4 : ‖r‖ ≤ ‖r - (q.2 - c)‖ + ‖q.2 - c‖ := by
    simpa using norm_add_le (r - (q.2 - c)) (q.2 - c)
  have h5 := hKn (r - (q.2 - c))
  have h6 : 4 * K * η = min 1 ε := by rw [hη]; field_simp
  have h7 : min 1 ε ≤ 1 := min_le_left _ _
  have h8 : min 1 ε ≤ ε := min_le_right _ _
  have h9 : ‖r - (q.2 - c)‖ ≤ K * (η * (‖r - (q.2 - c)‖ + ‖q.2 - c‖) + η * ‖q.2 - c‖) :=
    h5.trans (by gcongr; exact h3.trans (by gcongr))
  nlinarith [norm_nonneg (r - (q.2 - c)), norm_nonneg (q.2 - c)]

/-- Near the centre of the ball in which the fan starts, the horizontal part of the model field is
not parallel to a vector close to the one from the centre. -/
theorem modelCombing_mul_ne {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v r : VecThree} (hv2 : v 2 = 0)
    (hvc : v ≠ !₂[0, σ / 2, 0]) (hv : ‖v - !₂[0, σ / 2, 0]‖ ≤ 1 / 10)
    (hr : ‖r - (v - !₂[0, σ / 2, 0])‖ ≤ 1 / 10 * ‖v - !₂[0, σ / 2, 0]‖) :
    modelCombing v 0 * r 1 ≠ modelCombing v 1 * r 0 := by
  intro he
  set W := ‖v - !₂[0, σ / 2, 0]‖ with hW
  have hW0 : 0 < W := norm_pos_iff.2 (sub_ne_zero.2 hvc)
  obtain ⟨x, hx⟩ : ∃ x, v 0 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, v 1 = σ / 2 + y := ⟨v 1 - σ / 2, by ring⟩
  obtain ⟨e, he0⟩ : ∃ e, r 0 = x + e := ⟨r 0 - x, by ring⟩
  obtain ⟨f, hf0⟩ : ∃ f, r 1 = y + f := ⟨r 1 - y, by ring⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hW2 : W ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hW, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hx, hy, hv2]
  have he1 : |e| ≤ W / 10 := by
    have := (PiLp.norm_apply_le (r - (v - !₂[0, σ / 2, 0])) 0).trans hr
    simp only [PiLp.sub_apply, he0, hx, Matrix.cons_val, Real.norm_eq_abs] at this
    rw [sub_zero, add_sub_cancel_left] at this
    linarith
  have hf1 : |f| ≤ W / 10 := by
    have := (PiLp.norm_apply_le (r - (v - !₂[0, σ / 2, 0])) 1).trans hr
    simp only [PiLp.sub_apply, hf0, hy, Matrix.cons_val, Real.norm_eq_abs] at this
    rw [add_sub_cancel_left, add_sub_cancel_left] at this
    linarith
  have hx1 : |x| ≤ W := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hW0.le
  have hy1 : |y| ≤ W := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) hW0.le
  have h1 : W ^ 2 = -(y * f + x * e) - σ * ((y ^ 2 - x ^ 2) * (y + f) + 2 * x * y * (x + e)) := by
    simp only [modelCombing, hv2, PiLp.toLp_apply, Matrix.cons_val, hx, hy, he0, hf0] at he
    linear_combination hW2 + σ * he - (y ^ 2 + y * f + x ^ 2 + x * e + σ * (y + f) / 4) * hσ2
  have h2 : |y * f + x * e| ≤ W * (W / 10) + W * (W / 10) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> gcongr
  have h3 : |(y ^ 2 - x ^ 2) * (y + f) + 2 * x * y * (x + e)| ≤
      W ^ 2 * (W + W / 10) + W ^ 2 * (W + W / 10) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> gcongr
    · exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · exact (abs_add_le _ _).trans (add_le_add hy1 hf1)
    · exact abs_le.2 ⟨by nlinarith [sq_nonneg (x + y)], by nlinarith [sq_nonneg (x - y)]⟩
    · exact (abs_add_le _ _).trans (add_le_add hx1 he1)
  have h4 : W ^ 2 ≤ |y * f + x * e| +
      |(y ^ 2 - x ^ 2) * (y + f) + 2 * x * y * (x + e)| := by
    rw [h1]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_neg, abs_mul, hσ1, one_mul]
  have h5 : W ^ 2 * W ≤ W ^ 2 * (1 / 10) := by gcongr
  nlinarith [pow_pos hW0 2]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M}
  {χ χ' : VecThree → M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {G : ℝ → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The first vectors of carried framings are nowhere radial** near the centre of the ball in
which the fan starts, in any chart of the surface with this centre. -/
theorem eventually_ne_radial (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsSurfaceChart o h χ) (hχ' : IsSurfaceChart o h χ')
    (h0 : χ' !₂[0, σ / 2, 0] = χ !₂[0, σ / 2, 0]) (hF : IsSidePinned h σ γ χ' δ F)
    {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Ψ q.1 q.2)
    (hfix : ∀ t, Ψ t (χ !₂[0, σ / 2, 0]) = χ !₂[0, σ / 2, 0])
    (hside : ∀ t p, SignType.sign (h (Ψ t p)) = SignType.sign (h p))
    (hG : ∀ t p v, G t (Ψ t p) v = mfderiv (𝓡 3) (𝓡 3) (Ψ t) p (F p v)) :
    ∀ᶠ v in 𝓝 (!₂[0, σ / 2, 0] : VecThree), v 2 = 0 → v ≠ !₂[0, σ / 2, 0] →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, a • gradVec (G t) h (χ v) + b • (G t (χ v)).symm
        (mfderiv (𝓡 3) (𝓡 3) χ v (v - !₂[0, σ / 2, 0] : VecThree)) ≠
          EuclideanSpace.single 0 1 := by
  set c : VecThree := !₂[0, σ / 2, 0]
  have hl := hχ.2.2.1.isLocalDiffeomorph hχ.1
  have hl' := hχ'.2.2.1.isLocalDiffeomorph hχ'.1
  have hz {x : M} (hx : x ∈ range χ) := contMDiffAt_invFun_of_isLocalDiffeomorph hl hχ.2.1 hx
  have hz' {x : M} (hx : x ∈ range χ') := contMDiffAt_invFun_of_isLocalDiffeomorph hl' hχ'.2.1 hx
  have hzχ := leftInverse_invFun hχ.2.1
  have hzχ' := leftInverse_invFun hχ'.2.1
  suffices ∀ᶠ v in 𝓝 c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set M), Ψ q.1 q.2 = χ v → v 2 = 0 → v ≠ c →
      ∀ a b : ℝ, a • gradVec (G q.1) h (χ v) + b • (G q.1 (χ v)).symm
        (mfderiv (𝓡 3) (𝓡 3) χ v (v - c : VecThree)) ≠ EuclideanSpace.single 0 1 by
    filter_upwards [this] with v hv hv2 hvc t ht
    exact hv (t, (Ψ t).symm (χ v)) ⟨ht, mem_univ _⟩ ((Ψ t).apply_symm_apply _) hv2 hvc
  refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually ?_
  rintro ⟨t₀, p₀⟩ -
  by_cases hp₀ : p₀ = χ c
  swap
  · -- at the other points there is nothing to show
    have h1 : Ψ t₀ p₀ ≠ χ c := fun h1 => hp₀ ((Ψ t₀).injective (h1.trans (hfix t₀).symm))
    have h2 : Continuous fun z : VecThree × (ℝ × M) => (Ψ z.2.1 z.2.2, χ z.1) :=
      (hΨ.continuous.comp continuous_snd).prodMk (hχ.1.continuous.comp continuous_fst)
    filter_upwards [h2.continuousAt.eventually (isClosed_diagonal.isOpen_compl.mem_nhds h1)]
      with z hz he
    exact (hz he).elim
  -- the isotopy in the charts
  let φ : ℝ × VecThree → VecThree := fun q => invFun χ (Ψ q.1 (χ' q.2))
  have hφc (t : ℝ) : φ (t, c) = c := by simp only [φ, h0, hfix, hzχ c]
  have hφ : ContDiffAt ℝ ∞ φ (t₀, c) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × VecThree) (𝓡 3) ∞ fun q : ℝ × VecThree => Ψ q.1 (χ' q.2) :=
      hΨ.comp (contDiff_fst.contMDiff.prodMk (hχ'.1.comp contDiff_snd.contMDiff))
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (t₀, c) (hz ⟨c, by simp only [h0, hfix]⟩)
      h1.contMDiffAt)
  have hb (t : ℝ) (x : VecThree) : Bijective fun r : VecThree =>
      (mfderiv (𝓡 3) (𝓡 3) (Ψ t) (χ' x) (mfderiv (𝓡 3) (𝓡 3) χ' x r) : VecThree) :=
    (((Ψ t).isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      ((hl' x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hφd {t : ℝ} {x v r u : VecThree} (he : Ψ t (χ' x) = χ v)
      (hr : (mfderiv (𝓡 3) (𝓡 3) (Ψ t) (χ' x) (mfderiv (𝓡 3) (𝓡 3) χ' x r) : VecThree) =
        mfderiv (𝓡 3) (𝓡 3) χ v u) : fderiv ℝ (fun x => φ (t, x)) x r = u := by
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) χ' x := hχ'.1.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (Ψ t) (χ' x) :=
      (Ψ t).contMDiff.mdifferentiableAt (by simp)
    have h3 {y : M} (hy : y = χ v) : MDifferentiableAt (𝓡 3) (𝓡 3) (invFun χ) y :=
      (hz ⟨v, hy.symm⟩).mdifferentiableAt (by simp)
    have h4 : mfderiv (𝓡 3) (𝓡 3) (invFun χ ∘ (Ψ t ∘ χ')) x r =
        mfderiv (𝓡 3) (𝓡 3) (invFun χ) (Ψ t (χ' x))
          (mfderiv (𝓡 3) (𝓡 3) (Ψ t) (χ' x) (mfderiv (𝓡 3) (𝓡 3) χ' x r)) := by
      rw [mfderiv_comp x (h3 he) (h2.comp x h1), mfderiv_comp x h2 h1]
      rfl
    have h5 {y : M} (hy : y = χ v) {w : VecThree} (hw : w = mfderiv (𝓡 3) (𝓡 3) χ v u) :
        mfderiv (𝓡 3) (𝓡 3) (invFun χ) y w = u := by
      subst hy hw
      have h6 := mfderiv_comp v (h3 rfl) (hχ.1.mdifferentiableAt (by simp) (x := v))
      rw [hzχ.comp_eq_id, mfderiv_id] at h6
      exact (congrArg (fun L : VecThree →L[ℝ] VecThree => L u) h6).symm
    rw [← mfderiv_eq_fderiv]
    exact h4.trans (h5 he hr)
  have hinj : Injective (fderiv ℝ (fun x => φ (t₀, x)) c) := by
    refine fun r r' hrr => (hb t₀ c).injective ?_
    have h1 : Ψ t₀ (χ' c) = χ c := by rw [h0, hfix]
    have h2 : Surjective (mfderiv (𝓡 3) (𝓡 3) χ c) :=
      ((hl c).mfderivToContinuousLinearEquiv (by simp)).surjective
    obtain ⟨u, hu⟩ := h2 (mfderiv (𝓡 3) (𝓡 3) (Ψ t₀) (χ' c) (mfderiv (𝓡 3) (𝓡 3) χ' c r))
    obtain ⟨u', hu'⟩ := h2 (mfderiv (𝓡 3) (𝓡 3) (Ψ t₀) (χ' c) (mfderiv (𝓡 3) (𝓡 3) χ' c r'))
    rw [hφd h1 hu.symm, hφd h1 hu'.symm] at hrr
    exact hu.symm.trans ((congrArg _ hrr).trans hu')
  -- near the centre
  have hlim : Tendsto (fun z : VecThree × (ℝ × M) => (z.2.1, invFun χ' z.2.2)) (𝓝 (c, (t₀, p₀)))
      (𝓝 (t₀, c)) := by
    have h1 : ContinuousAt (invFun χ') p₀ := (hz' ⟨c, by rw [h0, hp₀]⟩).continuousAt
    have h2 : invFun χ' p₀ = c := by rw [hp₀, ← h0, hzχ' c]
    have h3 : Tendsto (fun z : VecThree × (ℝ × M) => z.2.2) (𝓝 (c, (t₀, p₀))) (𝓝 p₀) :=
      (continuous_snd.comp continuous_snd).tendsto _
    have h4 : Tendsto (fun z : VecThree × (ℝ × M) => z.2.1) (𝓝 (c, (t₀, p₀))) (𝓝 t₀) :=
      (continuous_fst.comp continuous_snd).tendsto _
    have h5 := h1.tendsto.comp h3
    rw [h2] at h5
    exact h4.prodMk_nhds h5
  have hran : ∀ᶠ z : VecThree × (ℝ × M) in 𝓝 (c, (t₀, p₀)), z.2.2 ∈ range χ' :=
    ((continuous_snd.comp continuous_snd).tendsto (c, (t₀, p₀))).eventually
      (hl'.isOpen_range.mem_nhds ⟨c, by simp only [Function.comp_apply, h0, hp₀]⟩)
  have hball : ∀ᶠ q : ℝ × VecThree in 𝓝 (t₀, c), ‖q.2 - c‖ ≤ 1 / 10 := by
    have h1 : Tendsto (fun q : ℝ × VecThree => ‖q.2 - c‖) (𝓝 (t₀, c)) (𝓝 ‖c - c‖) :=
      (show Continuous fun q : ℝ × VecThree => ‖q.2 - c‖ by fun_prop).tendsto (t₀, c)
    exact h1.eventually (eventually_le_nhds (by simp))
  filter_upwards [hran, hlim.eventually hball, hlim.eventually (eventually_norm_sub_ray_le
    (hφ.of_le (by simp)) hφc hinj (by norm_num : (0 : ℝ) < 1 / 10))]
  rintro ⟨v, t, _⟩ ⟨x, rfl⟩ hx1 hx2 he hv2 hvc a b
  simp only [hzχ' x] at hx1 hx2 he
  obtain ⟨r, hr⟩ := (hb t x).surjective (mfderiv (𝓡 3) (𝓡 3) χ v (v - c : VecThree))
  have hφx : φ (t, x) = v := by simp only [φ, he, hzχ v]
  have hrx := hx2 r (by rw [hφd he hr, hφx])
  have hxc : x ≠ c := by
    rintro rfl
    exact hvc (hχ.2.1 (by rw [← he, h0, hfix]))
  have hxs : x 2 = 0 := by
    rw [← sign_eq_zero_iff, ← hχ'.2.2.2, ← hside t, he, hχ.2.2.2, hv2, sign_zero]
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p => h (Ψ t p) := hh.comp (Ψ t).contMDiff
  have hχk : IsSurfaceChart o (fun p => h (Ψ t p)) χ' :=
    ⟨hχ'.1, hχ'.2.1, hχ'.2.2.1, fun v => (hside t _).trans (hχ'.2.2.2 v)⟩
  have hxb : x ∈ startBall σ := mem_closedBall_iff_norm.2 (hx1.trans (by norm_num))
  have key {y : M} (hy : Ψ t (χ' x) = y) {u : VecThree} (hu : (mfderiv (𝓡 3) (𝓡 3) (Ψ t) (χ' x)
      (mfderiv (𝓡 3) (𝓡 3) χ' x r) : VecThree) = u) : gradVec (G t) h y =
        gradVec F (fun p => h (Ψ t p)) (χ' x) ∧
      (G t y).symm u = (F (χ' x)).symm (mfderiv (𝓡 3) (𝓡 3) χ' x r) := by
    subst hy hu
    refine ⟨?_, (G t (Ψ t (χ' x))).injective ?_⟩
    · ext i
      have h1 := mfderiv_comp_apply (χ' x) (g := h) (f := Ψ t) (hh.mdifferentiableAt (by simp))
        ((Ψ t).contMDiff.mdifferentiableAt (by simp)) (F (χ' x) (EuclideanSpace.single i 1))
      rw [gradVec_apply, gradVec_apply, frameGradient, frameGradient, hG]
      exact h1.symm
    · rw [LinearEquiv.apply_symm_apply, hG, LinearEquiv.apply_symm_apply]
  rw [(key he hr).1, (key he hr).2]
  exact hF.ne_add hχk hk hxb hxs (modelCombing_mul_ne hσ hxs hxc hx1 hrx) a b

end FurtherProofs.KuperbergFramed
