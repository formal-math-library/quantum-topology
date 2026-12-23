import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Twist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Matching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Orbits
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Exists

/-!
# The sections of a cancelling pair at the seam

The section of a chart of index one reaches the upper end of the band at the germ of a tube along
a knot, that of the coordinates of a trace of a twist of the tube lies on the lines over the same
points, and an orbit below the knot is cut at a level.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_level_point`: the cut of an orbit;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eventually_reach`: the section at index
  one;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eventually_line`: the section at index two;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_line_circle`: the circle about the
  upper point. -/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics BordismB FurtherProofs.DInvariant.BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {A B : BordismB.ClosedOrientedManifold 3} {W : BordismB A B} {P : Type}
  [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
  [IsManifold (𝓡 4) ∞ P] {h : P → ℝ} {X : P → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → P → P}

/-- An orbit through the upper level which gets below the band passes a given level inside the
band. -/
theorem exists_level_point {F : W.carrier → ℝ} {δW : ℝ} (hW : IsCollaredHeight W F δW)
    {j : W.carrier → P} {O : Set P} {b : ℝ} (hb : 0 < b) (hj : IsBandCopy W F b j h O)
    (hg : ∀ w, F w ∈ Icc b (1 - b) → h ∘ j =ᶠ[𝓝 w] F) (hX : IsPseudoGradient h X)
    (hF : IsFlowOf φ X) {ε δ' : ℝ} (hεb : ε < b) (hbδ : b < δ') (hδ' : δ' ≤ δW)
    (hout : ∀ p : EuclideanHalfSpace 1 × B.carrier, p.1.1 0 ∈ Ioo ε δ' →
      X (j (W.outCollar p)) = -differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) (j ∘ W.outCollar) p
        (EuclideanSpace.single 0 1, 0))
    {y : B.carrier} (hy : h (j (W.outCollar (Manifold.halfLineMk b, y))) = 1 - b)
    {b₁ : ℝ} (hb₁ : b < b₁) (hb₁' : b₁ ≤ 1 / 2) {s : ℝ} (hs : s ≤ 0)
    (hlt : h (φ s (j (W.outCollar (Manifold.halfLineMk b, y)))) < b) :
    ∃ z ∈ O, h z = b₁ ∧ ∃ t, φ t z = j (W.outCollar (Manifold.halfLineMk b, y)) := by
  set x := j (W.outCollar (Manifold.halfLineMk b, y))
  have hhs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hj.isMorse.1
  have hδ8 := hW.le_eighth
  obtain ⟨u, hu⟩ : ∃ u, u ∈ Ioo b δ' := exists_between hbδ
  obtain ⟨hzO, hzv, t₂, ht₂, hct⟩ := exists_collar_point hW hb hj hg hX hF hεb hδ' hout hu y
  set z' := j (W.outCollar (Manifold.halfLineMk u, y))
  have hback : φ (-t₂) x = z' := by
    rw [show x = φ t₂ z' from hct.symm, ← hF.map_add, neg_add_cancel, hF.map_zero]
  have hc : Continuous fun r => h (φ r x) :=
    hhs.continuous.comp (hF.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨s', -, hs'⟩ := intermediate_value_Icc hs hc.continuousOn
    (show b₁ ∈ Icc (h (φ s x)) (h (φ 0 x)) by
      rw [hF.map_zero, hy]; constructor <;> linarith [hu.2])
  replace hs' : h (φ s' x) = b₁ := hs'
  have hle : s' ≤ -t₂ := le_of_not_gt fun hlt' => by
    have h1 := hX.monotone_height hF hhs x hlt'.le
    simp only [hback, hs', hzv] at h1
    linarith [hu.2]
  refine ⟨φ s' x, ?_, hs', -s', by rw [← hF.map_add, neg_add_cancel, hF.map_zero]⟩
  have h1 := mem_band_of_flow hj.isBand hX hF hhs (x := φ s' x) (t := -t₂ - s') (by linarith)
    (by rw [hs']; constructor <;> linarith [hu.2])
    (by rwa [← hF.map_add, sub_add_cancel, hback]) 0 (left_mem_Icc.2 (by linarith))
  rwa [hF.map_zero] at h1

variable {p : P} {χ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 4))} {ρ ρ₁ δ R : ℝ}
  {K : Knot.Link (𝓡 3) B.carrier 1} {T : Knot.Tube K}

/-- Near the middle the section at index one runs to the upper end along the germ of the tube. -/
theorem eventually_reach (hχ : IsLinearChart X p 1 χ) (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) P))
    (hR : coordBox R ⊆ χ.target) (hρ₁ : 0 < ρ₁) (hρ₁ρ : ρ₁ ≤ ρ) (hρR : ρ < R) (hδ : 0 < δ)
    {x : B.carrier → P}
    (hgerm : ∀ (t : ℝ) (w : ℂ), |t| < δ → ‖w‖ < δ → !₂[t, ρ, w.re, w.im] ∈ χ.target ∧
      ∃ s, 0 < s ∧ φ s (χ.symm !₂[t, ρ, w.re, w.im]) =
        x (T 0 (Real.arctan t, (√(1 + t ^ 2) : ℂ) * w))) :
    ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∃ s, φ s (χ.symm (lowerSection ρ₁ z)) =
      x (T 0 (Real.arctan (ρ₁ / ρ * z 0),
        (√(1 + (ρ₁ / ρ * z 0) ^ 2) : ℂ) * ⟨z 1 / (ρ₁ / ρ), z 2 / (ρ₁ / ρ)⟩)) := by
  have hρ : 0 < ρ := hρ₁.trans_le hρ₁ρ
  set k := ρ₁ / ρ
  have hk : 0 < k := div_pos hρ₁ hρ
  have hz : ∀ l, Continuous fun z : EuclideanSpace ℝ (Fin 3) => z l := fun l =>
    (EuclideanSpace.proj l).continuous
  have hsmall : ∀ {c : ℝ}, 0 < c → ∀ l, ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), |z l| < c :=
    fun hc l => (hz l).abs.tendsto' 0 0 (by simp) |>.eventually (gt_mem_nhds hc)
  have hR0 : 0 < R := hρ.trans hρR
  filter_upwards [hsmall (lt_min (div_pos hδ hk) (lt_min hR0 (div_pos hR0 hk))) 0,
    hsmall (lt_min (mul_pos hk (half_pos hδ)) (lt_min hR0 (mul_pos hk hR0))) 1,
    hsmall (lt_min (mul_pos hk (half_pos hδ)) (lt_min hR0 (mul_pos hk hR0))) 2] with z h0 h1 h2
  simp only [lt_min_iff, lt_div_iff₀ hk] at h0 h1 h2
  have hdiv : ∀ {v c : ℝ}, |v| < k * c → |v / k| < c := fun {v c} hv => by
    rwa [abs_div, abs_of_pos hk, div_lt_iff₀ hk, mul_comm]
  have ht : |k * z 0| = |z 0| * k := by rw [abs_mul, abs_of_pos hk, mul_comm]
  obtain ⟨-, s, -, hs⟩ := hgerm (k * z 0) ⟨z 1 / k, z 2 / k⟩ (by rw [ht]; exact h0.1)
    ((Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
      dsimp only; linarith [hdiv h1.1, hdiv h2.1]))
  have he : Real.exp (Real.log (ρ / ρ₁)) = k⁻¹ := by
    rw [Real.exp_log (div_pos hρ hρ₁), inv_div]
  have hlin : linFlow 1 (Real.log (ρ / ρ₁)) (lowerSection ρ₁ z) =
      !₂[k * z 0, ρ, z 1 / k, z 2 / k] := by
    ext l
    fin_cases l <;> simp [lowerSection, morseSign, Real.exp_neg, he, k] <;> field_simp
  have hflow := hχ.flow_symm hF hX hR (t := Real.log (ρ / ρ₁)) (y := lowerSection ρ₁ z)
    (fun l => by
      fin_cases l <;> simp [lowerSection, abs_of_pos hρ₁]
      exacts [h0.2.1.le, (hρ₁ρ.trans_lt hρR).le, h1.2.1.le, h2.2.1.le])
    (hlin.symm ▸ fun l => by
      fin_cases l <;> simp [abs_of_pos hρ]
      exacts [by rw [abs_of_pos hk, mul_comm]; exact h0.2.2.le, hρR.le,
        by simpa using (hdiv h1.2.2).le, by simpa using (hdiv h2.2.2).le])
  exact ⟨s + Real.log (ρ / ρ₁), by rw [hF.map_add, hflow, hlin]; exact hs⟩

variable {N' : BordismB.ClosedOrientedManifold 3} {V : BordismB B N'}
  {FV : BordismB.AdaptedMorseFunction V} {δV : ℝ} {Z : V.carrier → EuclideanSpace ℝ (Fin 4)}
  {L : ℝ × B.carrier → V.carrier} {e : ℂ × ℂ → V.carrier} {r : ℝ} {ξ : B.carrier → N'.carrier}
  {n : ℤ}

omit [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] in
/-- Near the middle the section at index two lies below the critical level on the lines over the
germ of the tube. -/
theorem eventually_line
    (hT : Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ξ V FV δV Z L e r) {r₀ k : ℝ}
    (hr₀ : 0 < r₀) (hr₀r : r₀ < min r (1 / 4)) (hk : 0 < k) :
    ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∃ v, 0 < v ∧ v < 1 / 2 ∧
      e (Kirby.toR4.symm (upperSection r₀ (r₀ * k) (r₀ * k)⁻¹ z)) =
        L (v, T 0 (Real.arctan (k * z 0),
          (√(1 + (k * z 0) ^ 2) : ℂ) * ⟨z 1 / k, z 2 / k⟩)) := by
  set u : EuclideanSpace ℝ (Fin 3) → ℂ × ℂ :=
    fun z => Kirby.toR4.symm (upperSection r₀ (r₀ * k) (r₀ * k)⁻¹ z)
  have huc : Continuous u :=
    Kirby.toR4.symm.continuous.comp (contDiff_upperSection r₀ (r₀ * k) (r₀ * k)⁻¹).continuous
  have hu0 : u 0 = ((r₀ : ℂ), 0) := by
    simp only [u, Kirby.toR4_symm_apply]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [upperSection]
  have hball : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      u z ∈ Metric.ball (0 : ℂ × ℂ) (min r (1 / 4)) :=
    huc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by
      rw [hu0, mem_ball_zero_iff, Prod.norm_def]
      simpa [abs_of_pos hr₀, hT.radius_pos] using hr₀r))
  have hord : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ‖(u z).2‖ < ‖(u z).1‖ :=
    (huc.snd.norm.continuousAt.eventually_lt huc.fst.norm.continuousAt
      (by rw [hu0]; simpa [abs_of_pos hr₀] using hr₀))
  have hang : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), |Real.arctan (k * z 0)| < 1 / 2 :=
    ((Real.continuous_arctan.comp (continuous_const.mul
      (EuclideanSpace.proj (0 : Fin 3)).continuous)).abs.tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hball, hord, hang] with z hz hlt hα
  have hz' := lt_min_iff.1 (mem_ball_zero_iff.1 hz)
  have h1 : ‖(u z).1‖ < 1 / 4 := (norm_fst_le _).trans_lt hz'.2
  have h1' := norm_nonneg (u z).1
  have h2' := norm_nonneg (u z).2
  refine ⟨1 / 2 - ‖(u z).1‖ ^ 2 + ‖(u z).2‖ ^ 2, by nlinarith, by nlinarith, ?_⟩
  have hne : (u z).1 ≠ 0 := norm_pos_iff.1 (h2'.trans_lt hlt)
  rw [hT.coord_eq_line_tube (p := u z) (mem_ball_zero_iff.2 hz'.1) hne]
  have hu1 : (u z).1 = ⟨r₀, r₀ * k * z 0⟩ := by
    simp only [u, Kirby.toR4_symm_apply]
    refine Complex.ext ?_ ?_ <;> simp [upperSection]
  have harg : Complex.arg (u z).1 = Real.arctan (k * z 0) := by
    have hlt' : |Complex.arg (u z).1| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (by rw [hu1]; exact hr₀))
    rw [← Real.arctan_tan (abs_lt.1 hlt').1 (abs_lt.1 hlt').2, Complex.tan_arg, hu1]
    dsimp only
    congr 1
    field_simp
  have hnorm : ‖(u z).1‖ = r₀ * √(1 + (k * z 0) ^ 2) := by
    rw [hu1, Complex.norm_def, Complex.normSq_mk,
      show r₀ * r₀ + r₀ * k * z 0 * (r₀ * k * z 0) = r₀ ^ 2 * (1 + (k * z 0) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr₀.le]
  rw [harg, Trace.twist_apply_of_abs_le T n 0 hα.le]
  refine congrArg (fun q => L (_, T 0 (_, q))) ?_
  rw [hnorm]
  simp only [u, Kirby.toR4_symm_apply]
  refine Complex.ext ?_ ?_ <;> simp [upperSection] <;> field_simp

omit [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] in
/-- The circle about the critical point in the descending disc lies, off the middle direction,
on the lines over the rest of the knot. -/
theorem exists_line_circle
    (hT : Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ξ V FV δV Z L e r) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀r : r₀ < min r (1 / 4)) {θ : ℝ} (hθ : 0 < |θ|) (hθπ : |θ| ≤ Real.pi) :
    ∃ v α, 0 < v ∧ v < 1 / 2 ∧ 0 < |α| ∧ |α| ≤ Real.pi ∧
      e (Kirby.toR4.symm !₂[r₀ * Real.cos θ, r₀ * Real.sin θ, 0, 0]) = L (v, T 0 (α, 0)) := by
  rw [lt_min_iff] at hr₀r
  set c : ℂ := ⟨r₀ * Real.cos θ, r₀ * Real.sin θ⟩
  have hu : Kirby.toR4.symm !₂[r₀ * Real.cos θ, r₀ * Real.sin θ, 0, 0] = (c, 0) := by
    rw [Kirby.toR4_symm_apply]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [c]
  have hc : ‖c‖ = r₀ := by
    rw [Complex.norm_def, Complex.normSq_mk,
      show r₀ * Real.cos θ * (r₀ * Real.cos θ) + r₀ * Real.sin θ * (r₀ * Real.sin θ) = r₀ ^ 2 by
        linear_combination r₀ ^ 2 * Real.sin_sq_add_cos_sq θ,
      Real.sqrt_sq hr₀.le]
  refine ⟨1 / 2 - r₀ ^ 2, Complex.arg c, by nlinarith, by nlinarith, abs_pos.2 fun h0 => ?_,
    Complex.abs_arg_le_pi c, ?_⟩
  · obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 h0
    have hsin : Real.sin θ = 0 := (mul_eq_zero.1 him).resolve_left hr₀.ne'
    have hπ : |θ| = Real.pi := hθπ.antisymm <| le_of_not_gt fun hlt => abs_pos.1 hθ
      ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hlt).1 (abs_lt.1 hlt).2).1 hsin)
    have hcos : Real.cos θ = -1 := by rw [← Real.cos_abs, hπ, Real.cos_pi]
    simp only [c, hcos] at hre
    linarith
  · rw [hu, hT.coord_eq_line_tube
      (by rw [mem_ball_zero_iff, Prod.norm_def, hc, norm_zero, max_eq_left hr₀.le]; exact hr₀r.1)
      (norm_pos_iff.1 (hc.symm ▸ hr₀))]
    simp [hc, Knot.Tube.core]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
