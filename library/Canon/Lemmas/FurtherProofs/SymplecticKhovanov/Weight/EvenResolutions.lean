/-
Resolutions have even functions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SmallHandles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenBelow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HandleFunction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductFunction

/-!
# Even functions on resolutions

Products of spheres and lines have even functions.  If a submanifold of a product with planes has
one, then so have the handle over it and the bundle of spheres over it.  So every resolution that is
made of these has an even function.

## Main results

* `SymplecticKhovanov.IsHandleChart.hasEvenFunction`: handles.
* `SymplecticKhovanov.IsSpherePower.hasEvenFunction_withLines`: products with lines.
* `SymplecticKhovanov.IsSideChart.hasEvenFunction`: bundles of spheres.
* `SymplecticKhovanov.eventually_hasEvenFunction`: small handles and small spheres.
-/

open Set Filter Function Metric Module SeidelSmith Topology
open FurtherProofs.SeidelSmith (isCompact_fibre injective_linearChart_zero)
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {d N : ℕ} {K : Set E₀} {L : (Fin N → Bool) → Set E₀}
  {V : Set (PlaneSpace E₀ N)} {r : ℝ} {ε : Bool} {η : ℝ} {H : Handle}
  {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ} {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E}

/-- The derivative along a ray in a plane. -/
theorem hasDerivAt_ray {f : PlaneSpace E N → ℝ} {p : PlaneSpace E N}
    (hf : DifferentiableAt ℝ f p) (k : Fin N) :
    HasDerivAt (fun c : ℝ => f (planePoint p.fst (update p.snd k (c * p.snd k))))
      (fderiv ℝ f p (planePoint 0 (Pi.single k (p.snd k)))) 1 := by
  have h1 : ∀ c : ℝ, planePoint p.fst (update p.snd k (c * p.snd k)) =
      p + (c - 1) • planePoint 0 (Pi.single k (p.snd k)) := fun c => by
    refine congrArg₂ planePoint (x' := p.fst + (c - 1) • 0) (y' := (p.snd : Fin N → ℂ) +
      (c - 1) • (Pi.single k (p.snd k) : Fin N → ℂ)) (by simp) (funext fun j => ?_)
    by_cases h : j = k
    · subst h
      simp
      ring
    · simp [h]
  have h2 := (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const
    (planePoint (0 : E) (Pi.single k (p.snd k)))).const_add p
  have h3 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) h2 (by simp)
  rw [one_smul] at h3
  exact h3.congr_of_eventuallyEq (.of_forall fun c => congrArg f (h1 c))

/-- **Handles have even functions.** -/
theorem IsHandleChart.hasEvenFunction [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E]
    (h : IsHandleChart ε η H P Ψ V) (hη : 0 < η) (hV : IsTrace d K L V r)
    (hf : HasEvenFunction V) : HasEvenFunction (handleSet ε η H P Ψ V) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  obtain ⟨f, Q, i, hf, r₁, C, hC⟩ := hf
  have hH := h.isHandle
  have hν := contDiff_handlePole (N := N) h.contDiff_projection
  obtain ⟨ρ, hρ, hρ'⟩ := hH.exists_inner
  obtain ⟨R, hR, hR'⟩ := hH.exists_outer
  obtain ⟨χ, g, Q', i', hχ, hg, hQ', hQ, hgf, -⟩ := hf.exists_crossSpace hH.toIsCross hρ
    (fun s hs => (hρ' s hs).2) hV.isSubmanifold hν fun p => h.norm_handlePole
  obtain ⟨-, -, -, m, hm, hm'⟩ := h.isSubmanifold_handleSet hV.isSubmanifold hV.isClosed
    hV.isBounded
  obtain ⟨r', -, hr', -⟩ := hH.exists_axes_handleSet (ε := ε) (Ψ := Ψ) hV h.projection hη
  have hE : IsEvenMorseOn (crossSpace H.cap H.rise (handlePole P) V) g Q' i' := by
    refine ⟨hg, fun x hx => ?_, ?_⟩
    · obtain ⟨h1, h2 | h2⟩ := hQ' x hx
      · exact h2 ▸ hf.even _ h1
      · exact h2 ▸ (hf.even _ h1).add even_two
    · obtain ⟨p, ⟨hp, hp0⟩, hp'⟩ := hf.existsUnique
      obtain ⟨x, ⟨hx, rfl, hx0⟩, hx'⟩ := hQ p hp
      refine ⟨x, ⟨hx, hx0.trans hp0⟩, fun y ⟨hy, hy0⟩ => hx' y ⟨hy, ?_⟩⟩
      obtain ⟨h1, h2 | h2⟩ := hQ' y hy
      · have h3 := hp' y.1 ⟨h1, h2 ▸ hy0⟩
        exact ⟨h3, h2.trans (by rw [h3])⟩
      · omega
  have h0 := hE.image (hH.contDiff_handleMap (ε := ε) (N := N) h.contDiff_projection
    h.contDiff_chart) hm hm'
  rw [h.image_handleMap] at h0
  -- the function on the points of the handle
  have h1 : ∀ x ∈ crossSpace H.cap H.rise (handlePole P) V,
      (g ∘ m) (handleMap ε η H P Ψ x) = f x.1 + 2 * x.2.2.1 ^ 2 - χ x.2.2.1 * x.2.2.2 :=
    fun x hx => by rw [comp_apply, hm' x hx, hgf x hx]
  -- the plane
  have hp : ∀ s t, ‖H.plane s t‖ ^ 2 = 2 * (s ^ 2 + (H.side t * H.spread s) ^ 2) := fun s t => by
    rw [Complex.sq_norm, Complex.normSq_apply, (H.plane_re_im s t).1, (H.plane_re_im s t).2]
    ring
  have hp' : ∀ x ∈ crossSpace H.cap H.rise (handlePole P) V, R ≤ |x.2.2.1| →
      ‖H.plane x.2.2.1 x.2.2.2‖ ^ 2 = 4 * x.2.2.1 ^ 2 := fun x hx hs => by
    obtain ⟨h2, h3⟩ := hR' _ hs
    obtain ⟨h4, h5⟩ := h.mem_surface hx
    dsimp only at h4 h5
    have h6 : H.side x.2.2.2 ^ 2 = 1 := by
      rcases le_abs.1 ((one_le_sq_iff_one_le_abs x.2.2.2).1
        (by linarith [hH.cap_nonneg h4])) with h6 | h6
      · rw [(hH.side_eq _ h6).1, one_pow]
      · rw [← neg_neg x.2.2.2, (hH.side_eq _ h6).2, neg_one_sq]
    rw [hp, h2, mul_pow, h6]
    ring
  -- the last term is bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ crossSpace H.cap H.rise (handlePole P) V,
      |χ x.2.2.1 * x.2.2.2| ≤ B := by
    obtain ⟨p, ⟨hpQ, -⟩, -⟩ := hf.existsUnique
    have hpV := hf.subset hpQ
    have h2 : √(H.cap 1 - 1) ^ 2 + 1 = H.cap 1 := by
      rw [Real.sq_sqrt (by linarith [hH.two_le_cap_one]), sub_add_cancel]
    have h3 := hg.contDiff.continuous
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-ρ) ρ)
      (f := fun s => f p + 2 * s ^ 2 - g (p, handlePole P p, s, √(H.cap 1 - 1)))
      (Continuous.continuousOn (by fun_prop))
    refine ⟨max B 0, fun x hx => ?_⟩
    rcases le_total ρ |x.2.2.1| with h4 | h4
    · rw [hχ _ h4, zero_mul, abs_zero]
      exact le_max_right _ _
    · refine le_max_of_le_left (le_trans ?_ (hB _ (abs_le.1 h4)))
      have h5 := (hρ' _ h4).2
      rw [hgf (p, handlePole P p, x.2.2.1, _) ⟨hpV, h.norm_handlePole hpV, ?_⟩]
      · obtain ⟨h6, h7⟩ := h.mem_surface hx
        dsimp only at h6 h7
        rw [(hρ' _ h4).2, add_zero] at h7
        have h8 : |x.2.2.2| ≤ √(H.cap 1 - 1) := Real.abs_le_sqrt (by
          have h8 : MonotoneOn H.cap (Icc (-1) 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            hH.contDiff_cap.continuous.continuousOn
            (hH.contDiff_cap.differentiable (by simp)).differentiableOn
            fun u hu => (hH.deriv_cap_pos u (interior_subset hu)).le
          linarith [h8 h6 (right_mem_Icc.2 (by norm_num)) h6.2])
        rw [abs_mul, Real.norm_eq_abs, sub_sub_cancel, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left h8 (abs_nonneg _)
      · change √(H.cap 1 - 1) ^ 2 + 1 = H.cap (inner ℝ (handlePole P p) (handlePole P p)) +
          H.rise x.2.2.1
        rw [real_inner_self_eq_norm_sq, h.norm_handlePole hpV, one_pow, h2, h5, add_zero]
  have hn : ∀ x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ,
      ‖(handleMap ε η H P Ψ x).snd‖ ^ 2 =
        ‖x.1.snd‖ ^ 2 + ‖H.plane x.2.2.1 x.2.2.2‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => by
      rw [handleMap, snocPoint_snd_castSucc]) (by rw [handleMap, snocPoint_snd_last])
  refine ⟨_, _, _, h0, |r| + |r₁| + |r'| + 2 * R + 2 * ρ + 1, C + B + R ^ 2, fun q hq => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.image_handleMap.ge hq
  refine ⟨?_, fun k hk => ?_⟩
  · rw [h1 x hx, hn]
    have h2 : |2 * x.2.2.1 ^ 2 - ‖H.plane x.2.2.1 x.2.2.2‖ ^ 2 / 2| ≤ R ^ 2 := by
      rcases le_total R |x.2.2.1| with h2 | h2
      · rw [hp' x hx h2, show 2 * x.2.2.1 ^ 2 - 4 * x.2.2.1 ^ 2 / 2 = 0 by ring, abs_zero]
        positivity
      · have h3 := sq_le_sq.2 (hH.abs_side_mul_spread_le x.2.2.1 x.2.2.2)
        have h4 := sq_le_sq.2 (h2.trans (le_abs_self R))
        rw [hp, abs_le]
        constructor <;> nlinarith [sq_nonneg (H.side x.2.2.2 * H.spread x.2.2.1)]
    have h3 := abs_le.1 (hC x.1 hx.1).1
    have h4 := abs_le.1 (hB x hx)
    rw [abs_le] at h2 ⊢
    constructor <;> linarith
  · refine (hasDerivAt_ray (h0.contDiff.differentiable (by simp) _) k).unique ?_
    induction k using Fin.lastCases with
    | last =>
      have h2 : (handleMap ε η H P Ψ x).snd (Fin.last N) = H.plane x.2.2.1 x.2.2.2 :=
        snocPoint_snd_last _
      rw [h2] at hk ⊢
      have h3 : r' < ‖H.plane x.2.2.1 x.2.2.2‖ ∧ R ≤ |x.2.2.1| ∧ ρ < |x.2.2.1| := by
        have h3 := hH.norm_plane_le x.2.2.1 x.2.2.2
        refine ⟨?_, ?_, ?_⟩ <;>
          linarith [abs_nonneg r, abs_nonneg r₁, abs_nonneg r', le_abs_self r']
      have h4 := ((((hasDerivAt_id (1 : ℝ)).mul_const x.2.2.1).pow 2).const_mul 2).const_add (f x.1)
      rw [hp' x hx h3.2.1]
      refine (h4.congr_of_eventuallyEq ?_).congr_deriv (by simp; ring)
      have h5 : Tendsto (fun c : ℝ => ‖c * H.plane x.2.2.1 x.2.2.2‖) (𝓝 1)
          (𝓝 ‖H.plane x.2.2.1 x.2.2.2‖) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h6 : Tendsto (fun c : ℝ => |c * x.2.2.1|) (𝓝 1) (𝓝 |x.2.2.1|) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [h5.eventually_const_lt h3.1, h6.eventually_const_lt h3.2.2] with c hc hc'
      have h7 := (hr' _ hq (Fin.last N) (h2 ▸ h3.1.le)).2 c (h2 ▸ hc.le)
      rw [h2, handleMap, planePoint_update_last, ← h.image_handleMap] at h7
      rw [handleMap, planePoint_update_last]
      obtain ⟨y, hy, hyc⟩ := h7
      rw [← hyc, h1 y hy]
      obtain ⟨h8, h9⟩ := Prod.ext_iff.1 (snocPoint_injective hyc)
      obtain ⟨h9, h10⟩ := Prod.ext_iff.1 h9
      have h11 : y.1 = x.1 := WithLp.ofLp_injective 2
        (Prod.ext (Prod.ext_iff.1 (h.injOn ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ h8)).1 h9)
      have h12 : y.2.2.1 = c * x.2.2.1 := by
        have h12 : (H.plane y.2.2.1 y.2.2.2).re + (H.plane y.2.2.1 y.2.2.2).im =
            c * ((H.plane x.2.2.1 x.2.2.2).re + (H.plane x.2.2.1 x.2.2.2).im) := by
          rw [show H.plane y.2.2.1 y.2.2.2 = c * H.plane x.2.2.1 x.2.2.2 from h10,
            Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_add]
        simp only [Handle.plane_re_im] at h12
        linarith
      rw [h11, h12, hχ _ hc'.le, zero_mul, sub_zero]
      rfl
    | cast l =>
      have h2 : (handleMap ε η H P Ψ x).snd l.castSucc = x.1.snd l := snocPoint_snd_castSucc _ _
      rw [h2] at hk ⊢
      have h3 : r < ‖x.1.snd l‖ ∧ r₁ ≤ ‖x.1.snd l‖ := by
        constructor <;> linarith [le_abs_self r, le_abs_self r₁, abs_nonneg r, abs_nonneg r₁,
          abs_nonneg r']
      have h4 := (hasDerivAt_ray (hf.contDiff.differentiable (by simp) x.1) l).add_const
        (2 * x.2.2.1 ^ 2 - χ x.2.2.1 * x.2.2.2)
      rw [(hC x.1 hx.1).2 l h3.2] at h4
      refine h4.congr_of_eventuallyEq ?_
      have h5 : Tendsto (fun c : ℝ => ‖c * x.1.snd l‖) (𝓝 1) (𝓝 ‖x.1.snd l‖) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [h5.eventually_const_lt h3.1] with c hc
      have h6 := hV.update_mem x.1 hx.1 l h3.1.le c hc.le
      have h7 := h1 (planePoint x.1.fst (update x.1.snd l (c * x.1.snd l)), x.2) ⟨h6, hx.2⟩
      rw [handleMap, planePoint_update_castSucc]
      exact h7.trans (add_sub_assoc _ _ _)

/-- The square of the norm is an even function. -/
theorem isEvenMorseOn_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsEvenMorseOn univ (fun t : F => ‖t‖ ^ 2) {0} 0 := by
  refine ⟨⟨contDiff_norm_sq ℝ, finite_singleton 0, subset_univ _, fun y _ h => ?_, ?_, ?_⟩,
    fun _ _ => Even.zero, 0, ⟨rfl, rfl⟩, fun _ h => h.1⟩
  · have h1 := h y (by rw [tangentConeAt_univ]; exact mem_univ y)
    rw [fderiv_norm_sq_apply] at h1
    simpa using h1
  · rintro _ rfl
    rw [fderiv_norm_sq_apply]
    simp
  · rintro _ rfl
    refine hasIndex_zero fun v _ hv => ?_
    rw [fderiv_norm_sq]
    change 0 < fderiv ℝ (2 • innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) 0 v v
    rw [ContinuousLinearMap.fderiv]
    exact nsmul_pos (real_inner_self_pos.2 hv) two_ne_zero

/-- **Products of spheres and lines have even functions.** -/
theorem IsSpherePower.hasEvenFunction_withLines [FiniteDimensional ℂ E₀] {n : ℕ}
    (hK : IsSpherePower n K) (N : ℕ) : HasEvenFunction (withLines N K) := by
  have : FiniteDimensional ℝ E₀ := FiniteDimensional.complexToReal _
  obtain ⟨f, Q, i, hf⟩ := hK.exists_isEvenMorseOn
  let φ : E₀ × EuclideanSpace ℝ (Fin N) → PlaneSpace E₀ N := fun x =>
    planePoint x.1 fun k => x.2 k * (1 - Complex.I)
  let φ' : PlaneSpace E₀ N → E₀ × EuclideanSpace ℝ (Fin N) := fun p =>
    (p.fst, WithLp.toLp 2 fun k => (p.snd k).re)
  have h1 : ContDiff ℝ ∞ φ := contDiff_planePoint contDiff_fst (contDiff_pi.2 fun k =>
    (Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj k : _ →L[ℝ] ℝ).contDiff.comp
      contDiff_snd)).mul contDiff_const)
  have h2 : ContDiff ℝ ∞ φ' := contDiff_planeFst.prodMk
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ).symm.contDiff.comp (contDiff_pi.2 fun k =>
      Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ k).comp contDiff_planeSnd)))
  have h3 : φ '' K ×ˢ univ = withLines N K := by
    ext p
    refine ⟨?_, fun hp => ⟨φ' p, ⟨hp.1, trivial⟩, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.1, fun k => by simp [φ, planePoint]⟩
    · refine congrArg (planePoint p.fst) (funext fun k => ?_)
      have h3 := hp.2 k
      apply Complex.ext <;> simp [φ']
      linarith
  have h4 := (hf.prod isEvenMorseOn_norm_sq).image h1 h2 fun x _ => by simp [φ, φ', planePoint]
  rw [h3] at h4
  let g : PlaneSpace E₀ N → ℝ := fun p => f p.fst + ‖p.snd‖ ^ 2 / 2
  have h5 : EqOn ((fun z : E₀ × EuclideanSpace ℝ (Fin N) => f z.1 + ‖z.2‖ ^ 2) ∘ φ') g
      (withLines N K) := fun p hp => by
    refine congrArg (f p.fst + ·) ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h5 : (p.snd k).im = -(p.snd k).re := by linarith [hp.2 k]
    rw [Complex.sq_norm, Complex.normSq_apply, h5]
    change ‖(p.snd k).re‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have h6 : IsCompact K := by
    obtain ⟨ψ, -, hψ, -, hb, -⟩ := hK
    exact hb.image_eq ▸ (isCompact_univ_pi fun _ => isCompact_sphere _ _).image hψ.continuous
  obtain ⟨C, hC⟩ := h6.exists_bound_of_continuousOn hf.contDiff.continuous.continuousOn
  refine ⟨_, _, _, h4, 0, C, fun p hp => ⟨?_, fun k _ => ?_⟩⟩
  · rw [h5 hp]
    simpa [g] using hC _ hp.1
  · refine (hasDerivAt_ray (h4.contDiff.differentiable (by simp) p) k).unique ?_
    have h7 := (hasDerivAt_ray (contDiff_planeNormSq.differentiable (by simp) p) k).const_add
      (f p.fst)
    rw [fderiv_planeNormSq] at h7
    refine h7.congr_of_eventuallyEq (.of_forall fun c => h5 ⟨hp.1, fun j => ?_⟩)
    change (update p.snd k (c * p.snd k) j).re + (update p.snd k (c * p.snd k) j).im = 0
    rcases eq_or_ne j k with rfl | h8
    · rw [update_self, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_add, hp.2 j, mul_zero]
    · rw [update_of_ne h8, hp.2 j]

/-- **Bundles of spheres have even functions.** -/
theorem IsSideChart.hasEvenFunction [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E]
    (h : IsSideChart ε η P Ψ V) (hV : IsTrace d K L V r) (hf : HasEvenFunction V) :
    HasEvenFunction (sideMap ε η P Ψ '' V ×ˢ sphere 0 1) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  obtain ⟨f, Q, i, hf, r₁, C, hC⟩ := hf
  obtain ⟨g, j, hg, h0, h2⟩ := exists_isMorseOn_sphere
    (e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
  have hg' : IsEvenMorseOn _ g _ j := ⟨hg, by rintro _ (rfl | rfl) <;> simp [h0, h2], _,
    ⟨mem_insert _ _, h0⟩, by rintro _ ⟨rfl | rfl, h⟩; exacts [rfl, by rw [h2] at h; cases h]⟩
  obtain ⟨-, -, -, m, hm, hm'⟩ := h.isSubmanifold_image hV.isSubmanifold hV.isClosed hV.isBounded
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_bound_of_continuousOn
    hg.contDiff.continuous.continuousOn
  have h3 := (hf.prod hg').image h.contDiff_sideMap hm hm'
  have h4 : ∀ x ∈ V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((fun z : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) => f z.1 + g z.2) ∘ m)
        (sideMap ε η P Ψ x) = f x.1 + g x.2 := fun x hx => by rw [comp_apply, hm' x hx]
  refine ⟨_, _, _, h3, |r| + |r₁| + 1, C + B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, fun k hk => ?_⟩
  · rw [h4 x hx, add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (hC x.1 hx.1).1 (hB x.2 hx.2))
  · refine (hasDerivAt_ray (h3.contDiff.differentiable (by simp) _) k).unique ?_
    replace hk : |r| + |r₁| + 1 ≤ ‖x.1.snd k‖ := hk
    have h5 : r < ‖x.1.snd k‖ ∧ r₁ ≤ ‖x.1.snd k‖ := by
      constructor <;> linarith [le_abs_self r, le_abs_self r₁, abs_nonneg r, abs_nonneg r₁]
    have h6 := (hasDerivAt_ray (hf.contDiff.differentiable (by simp) x.1) k).add_const (g x.2)
    rw [(hC x.1 hx.1).2 k h5.2] at h6
    refine h6.congr_of_eventuallyEq ?_
    have h7 : Tendsto (fun c : ℝ => ‖c * x.1.snd k‖) (𝓝 1) (𝓝 ‖x.1.snd k‖) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h7.eventually_const_lt h5.1] with c hc
    exact h4 (planePoint x.1.fst (update x.1.snd k (c * x.1.snd k)), x.2)
      ⟨hV.update_mem x.1 hx.1 k h5.1.le c hc.le, hx.2⟩

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)}

/-- **Small handles and small spheres** over submanifolds with even functions have such. -/
theorem eventually_hasEvenFunction (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0) (R : ℝ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {N : ℕ} {K : Set (Slice n)} {L : (Fin N → Bool) → Set (Slice n)}
      {V : Set (PlaneSpace (Slice n) N)} {r : ℝ}, IsTrace (2 * n) K L V r →
      V ⊆ overPlanes (fibre n c) N → (∀ p ∈ V, ‖p.fst‖ ≤ R) → HasEvenFunction V →
      (∀ H, IsHandle η H → ∀ ε,
        HasEvenFunction (handleSet ε η H (strandProjection c k) (strandChart c k) V)) ∧
      ∀ ε, HasEvenFunction (arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V) := by
  have hP : ContDiff ℝ ∞ (strandProjection c k) :=
    (contDiff_strandProjection.restrict_scalars ℝ).of_le le_top
  have hP' := fun {Q} => strandProjection_spec (Q := Q) hn hc hk
  have hΨ : ContDiff ℝ ∞ (strandChart c k) :=
    (contDiff_strandChart.restrict_scalars ℝ).of_le le_top
  have hd : Differentiable ℂ (strandChart c k) := contDiff_strandChart.differentiable (by simp)
  have hA := (isCompact_fibre hn (isCompact_singleton (x := (0 : ℝ))) (continuous_const (y := c))
    R).image continuous_snd
  have h := isCoreChart_strandChart hn hc hk
  obtain ⟨W, hW, hAW, -, hWi, -, -, -, hWd⟩ := StatementNotions.Tubes.exists_chart_nhdsSet
    (hA.prod (isCompact_singleton (x := (0 : Matrix (Fin 2) (Fin 2) ℂ)))) (f := strandChart c k)
    (Eventually.of_forall fun x => hΨ.contDiffAt) (by
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, rfl⟩
      have h1 := h.bijective 0 (left_mem_Icc.2 zero_le_one) x.2 hx.2.1
      rwa [((hd _).hasFDerivAt.restrictScalars ℝ).fderiv]) (by
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, rfl⟩ ⟨_, _⟩ ⟨⟨y, hy, rfl⟩, rfl⟩ h1
      have h2 := (h.apply_zero 0 x.2).symm.trans (h1.trans (h.apply_zero 0 y.2))
      exact Prod.ext (injective_linearChart_zero hn _ _ _ _ h2) rfl) isOpen_univ (subset_univ _)
  obtain ⟨δ, hδ, hδW⟩ := Metric.eventually_nhds_iff.1 (hA.eventually_forall_of_forall_eventually
    (x₀ := (0 : Matrix (Fin 2) (Fin 2) ℂ)) (P := fun m Q => (Q, m) ∈ W) fun Q hQ =>
      (Continuous.tendsto (by fun_prop) _).eventually (hW.mem_nhds (hAW ⟨hQ, rfl⟩)))
  replace hWd : ∀ z ∈ W, Injective (fderiv ℝ (strandChart c k) z) := fun z hz => (hWd z hz).1
  filter_upwards [eventually_norm_sideMatrix_lt hA hP.continuous (by
    rintro _ ⟨x, hx, rfl⟩
    exact hP' hx.2.1) hδ, self_mem_nhdsWithin] with η h1 hη N K L V r hV hVF hVR hf
  have h2 : ∀ p ∈ V, p.fst ∈ Prod.snd '' {x : ℝ × Slice n | x.1 ∈ ({0} : Set ℝ) ∧
      x.2 ∈ fibre n c ∧ ‖x.2‖ ≤ R} := fun p hp => ⟨(0, p.fst), ⟨rfl, hVF hp, hVR p hp⟩, rfl⟩
  have h3 : ∀ {Q m}, Q ∈ Prod.snd '' {x : ℝ × Slice n | x.1 ∈ ({0} : Set ℝ) ∧
      x.2 ∈ fibre n c ∧ ‖x.2‖ ≤ R} → ‖m‖ < δ → (Q, m) ∈ W := fun hQ hm =>
    hδW (by rwa [dist_zero_right]) _ hQ
  refine ⟨fun H hH ε => ?_, fun ε => ?_⟩
  · exact (hH.isHandleChart hVF hP (fun Q hQ => hP' hQ) hΨ hWi hWd fun p hp v hv t ht =>
      h3 (h2 p hp) ((h1 ε _ (h2 p hp) v hv).2 hH t ht)).hasEvenFunction hη hV hf
  · have h4 : ∀ x ∈ V ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        sidePoint ε η (strandProjection c k) x ∈ W := fun x hx =>
      h3 (h2 x.1 hx.1) (h1 ε _ (h2 x.1 hx.1) x.2 hx.2).1
    have h5 : IsSideChart ε η (strandProjection c k) (strandChart c k) V :=
      ⟨hη, hP, fun p hp => hP' (hVF hp), hΨ, hWi.mono (forall_mem_image.2 h4), fun x hx =>
        hWd _ (h4 x hx)⟩
    have h6 := h5.hasEvenFunction hV hf
    rwa [show sideMap ε η (strandProjection c k) (strandChart c k) '' V ×ˢ sphere 0 1 =
      arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V from ext fun _ => h5.mem_image_sideMap_iff] at h6

end SymplecticKhovanov
