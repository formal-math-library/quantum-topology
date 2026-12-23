/-
The twist along curves under isotopies and changes of parameter.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.Twist

/-!
# Twists under isotopies

The twist of a field along a curve is kept by an isotopy under which the curve is never vertical
and the field stays upright at the ends.  In a kink the curve may become vertical: there a
horizontal reference that goes with the angle about the axis replaces the vertical one, and the
twist drops by the turns that the angle gains, counted with the direction of the vertical part.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.IsTwist.map`: the twist under an isotopy of a nowhere vertical
  curve.
* `FieldTheoryResults.SurgeryHQFT.Exact.IsTwist.map_kink`: the twist under a kink.
-/

open Set Filter Function IsotopyExtension
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev eZ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
private abbrev 𝕀 : Set ℝ := Icc (0 : ℝ) 1

/-- The part of `v` about the vertical axis at the angle `θ`. -/
def angularPart (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v 1 * Real.cos θ - v 0 * Real.sin θ

/-- The coordinate of the part of `W` normal to `v` in the frame of `F`, up to one positive
factor. -/
def turnCoord (v F W : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(normalCoord v F W).re, ‖v‖ * (normalCoord v F W).im⟩

/-! ### Turn numbers -/

/-- A complex number is its modulus exactly on the nonnegative real axis. -/
theorem norm_eq_iff {z : ℂ} : (‖z‖ : ℂ) = z ↔ z.im = 0 ∧ 0 ≤ z.re := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [← h, Complex.ofReal_im]
  · rw [← h, Complex.ofReal_re]
    exact norm_nonneg z
  · obtain ⟨hi, hr⟩ := h
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
    rw [e, Complex.norm_of_nonneg hr]

/-- A turning path begins and ends on the positive real axis. -/
theorem IsTurnNumber.real_ends {z : ℝ → ℂ} {m : ℤ} (h : IsTurnNumber z m) :
    (‖z 0‖ : ℂ) = z 0 ∧ (‖z 1‖ : ℂ) = z 1 := by
  obtain ⟨θ, -, h0, h1, h⟩ := h
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [(h 0 ⟨le_rfl, zero_le_one⟩).2, h0]
    simp
  · conv_rhs => rw [(h 1 ⟨zero_le_one, le_rfl⟩).2, h1]
    push_cast
    rw [mul_assoc (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Stretching the imaginary axis keeps the number of turns. -/
theorem IsTurnNumber.scale_im {z : ℝ → ℂ} {m : ℤ} (h : IsTurnNumber z m) (hz : ContinuousOn z 𝕀)
    {f : ℝ → ℝ} (hf : ContinuousOn f 𝕀) (hf0 : ∀ t ∈ 𝕀, 0 < f t) :
    IsTurnNumber (fun t => ⟨(z t).re, f t * (z t).im⟩) m := by
  have hends := h.real_ends
  set Z : ℝ → ℝ → ℂ := fun u t =>
    ((z t).re : ℂ) + ((((1 - u) + u * f t) * (z t).im : ℝ) : ℂ) * Complex.I with hZ
  have hpos : ∀ u ∈ 𝕀, ∀ t ∈ 𝕀, 0 < (1 - u) + u * f t := fun u hu t ht => by
    rcases hu.1.eq_or_lt with rfl | hu0
    · norm_num
    · nlinarith [hu.2, mul_pos hu0 (hf0 t ht)]
  have hZe : ∀ u t, (Z u t).re = (z t).re ∧ (Z u t).im = ((1 - u) + u * f t) * (z t).im :=
    fun u t => by simp [hZ]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (𝕀 ×ˢ 𝕀) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => z p.2) (𝕀 ×ˢ 𝕀) :=
      hz.comp continuousOn_snd fun p hp => hp.2
    have h2 : ContinuousOn (fun p : ℝ × ℝ => f p.2) (𝕀 ×ˢ 𝕀) :=
      hf.comp continuousOn_snd fun p hp => hp.2
    exact (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn
      h1)).add ((Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.mul h2)).mul
          (Complex.continuous_im.comp_continuousOn h1))).mul continuousOn_const)
  have hend : ∀ u ∈ 𝕀, ∀ t ∈ 𝕀, (‖z t‖ : ℂ) = z t → (‖Z u t‖ : ℂ) = Z u t := fun u _ t _ e => by
    rw [norm_eq_iff] at e ⊢
    rw [(hZe u t).1, (hZe u t).2, e.1, mul_zero]
    exact ⟨rfl, e.2⟩
  have key := IsTurnNumber.of_homotopy (Z := Z) hcont
    (fun u hu t ht e => h.ne_zero ht (Complex.ext
      (by rw [← (hZe u t).1, e]) (by
        have := congrArg Complex.im e
        rw [(hZe u t).2] at this
        exact (mul_eq_zero.1 this).resolve_left (hpos u hu t ht).ne')))
    (fun u hu => hend u hu 0 ⟨le_rfl, zero_le_one⟩ hends.1)
    (fun u hu => hend u hu 1 ⟨zero_le_one, le_rfl⟩ hends.2)
    (show IsTurnNumber (Z 0) m by
      rwa [show Z 0 = z from funext fun t => Complex.ext (hZe 0 t).1 (by
        rw [(hZe 0 t).2]
        ring)])
  rwa [show Z 1 = fun t => ⟨(z t).re, f t * (z t).im⟩ from funext fun t => Complex.ext (hZe 1 t).1
    (by
      rw [(hZe 1 t).2]
      ring)] at key

/-! ### The normal coordinate -/

/-- The normal coordinate depends continuously on the three vectors. -/
theorem continuous_normalCoord : Continuous fun p : E3 × E3 × E3 =>
    normalCoord p.1 p.2.1 p.2.2 := by
  have hb : ContDiff ℝ ∞ fun p : E3 × E3 × E3 => Knot.cross p.1 p.2.1 :=
    Knot.contDiff_cross contDiff_fst (contDiff_fst.comp contDiff_snd)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_snd.comp continuous_snd |>.inner
      (Knot.contDiff_cross hb contDiff_fst).continuous).prodMk
      (continuous_snd.comp continuous_snd |>.inner hb.continuous))

/-- The normal coordinate of three continuous families is continuous. -/
theorem continuousOn_normalCoord {α : Type*} [TopologicalSpace α] {s : Set α}
    {V F X : α → EuclideanSpace ℝ (Fin 3)} (hV : ContinuousOn V s) (hF : ContinuousOn F s)
    (hX : ContinuousOn X s) : ContinuousOn (fun p => normalCoord (V p) (F p) (X p)) s :=
  continuous_normalCoord.comp_continuousOn (f := fun p => (V p, F p, X p))
    (hV.prodMk (hF.prodMk hX))

/-- A vector not parallel to `v` has nonzero coordinates in any frame at `v`. -/
private theorem normalCoord_ne_zero_of_not_parallel {v F W : E3} (hF : Knot.cross v F ≠ 0)
    (hW : ∀ r : ℝ, W ≠ r • v) : normalCoord v F W ≠ 0 := by
  intro e
  have hv : v ≠ 0 := by
    rintro rfl
    exact hF (by ext i; fin_cases i <;> simp [Knot.cross])
  have e₁ : ⟪W, Knot.cross (Knot.cross v F) v⟫_ℝ = 0 := congrArg Complex.re e
  have e₂ : ⟪W, Knot.cross v F⟫_ℝ = 0 := congrArg Complex.im e
  have hl : ⟪Knot.cross v W, Knot.cross v W⟫_ℝ * ⟪Knot.cross v F, Knot.cross v F⟫_ℝ =
      ⟪W, Knot.cross (Knot.cross v F) v⟫_ℝ ^ 2 + ⟪v, v⟫_ℝ * ⟪W, Knot.cross v F⟫_ℝ ^ 2 := by
    simp only [Knot.inner_eq_three]
    simp [Knot.cross]
    ring
  rw [e₁, e₂] at hl
  have h0 : Knot.cross v W = 0 := by
    simpa [hF] using hl
  have h := Knot.cross_cross_self v W
  rw [h0, show Knot.cross v 0 = 0 by ext i; fin_cases i <;> simp [Knot.cross], eq_comm,
    sub_eq_zero] at h
  refine hW (⟪v, W⟫_ℝ / ⟪v, v⟫_ℝ) ?_
  rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ (inner_self_ne_zero.2 hv)]

/-- The frame vector has positive coordinate in its own frame. -/
theorem normalCoord_self (v F : E3) :
    normalCoord v F F = (⟪Knot.cross v F, Knot.cross v F⟫_ℝ : ℝ) := by
  apply Complex.ext <;>
    simp only [normalCoord, Knot.inner_eq_three, Complex.ofReal_re, Complex.ofReal_im] <;>
    simp [Knot.cross] <;> ring

/-- The coordinates in two frames differ by the coordinate of one frame in the other. -/
theorem turnCoord_mul (v F F' W : EuclideanSpace ℝ (Fin 3)) :
    turnCoord v F' W * (⟪Knot.cross v F, Knot.cross v F⟫_ℝ : ℝ) =
      turnCoord v F W * turnCoord v F' F := by
  have hA : (normalCoord v F' W).re * ⟪Knot.cross v F, Knot.cross v F⟫_ℝ =
      (normalCoord v F W).re * (normalCoord v F' F).re -
        ⟪v, v⟫_ℝ * ((normalCoord v F W).im * (normalCoord v F' F).im) := by
    simp only [normalCoord, Knot.inner_eq_three]
    simp [Knot.cross]
    ring
  have hB : (normalCoord v F' W).im * ⟪Knot.cross v F, Knot.cross v F⟫_ℝ =
      (normalCoord v F W).re * (normalCoord v F' F).im +
        (normalCoord v F W).im * (normalCoord v F' F).re := by
    simp only [normalCoord, Knot.inner_eq_three]
    simp [Knot.cross]
    ring
  rw [real_inner_self_eq_norm_sq v] at hA
  apply Complex.ext <;>
    simp only [turnCoord, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, zero_add]
  · linear_combination hA
  · linear_combination ‖v‖ * hB

/-- A vector that is not vertical has a frame from the vertical. -/
theorem cross_vertical_ne_zero {v : E3} (hv : ¬(v 0 = 0 ∧ v 1 = 0)) : Knot.cross v eZ ≠ 0 := by
  intro e
  have e₀ := congrArg (fun z : E3 => z 0) e
  have e₁ := congrArg (fun z : E3 => z 1) e
  simp [Knot.cross] at e₀ e₁
  exact hv ⟨e₁, e₀⟩

/-- A vector with an angular part has a frame from each combination of the vertical and the
radial direction. -/
theorem cross_blend_ne_zero {v : E3} {θ : ℝ} (hv : angularPart θ v ≠ 0) (β : ℝ) :
    Knot.cross v ((1 - β) • eZ + β • Braid.ClosedBraid.cyl (1, 0) θ) ≠ 0 := by
  intro e
  have e₀ := congrArg (fun z : E3 => z 0) e
  have e₁ := congrArg (fun z : E3 => z 1) e
  have e₂' := congrArg (fun z : E3 => z 2) e
  simp [Knot.cross, Braid.ClosedBraid.cyl] at e₀ e₁ e₂'
  refine hv ?_
  rcases eq_or_ne β 0 with rfl | hβ
  · simp at e₀ e₁
    simp [angularPart, e₀, e₁]
  · unfold angularPart
    refine mul_left_cancel₀ hβ ?_
    linear_combination -e₂'

/-- A vector with a vertical part has a frame from each horizontal direction. -/
theorem cross_radial_ne_zero {v : E3} (hv : v 2 ≠ 0) (θ : ℝ) :
    Knot.cross v (Braid.ClosedBraid.cyl (1, 0) θ) ≠ 0 := by
  intro e
  have e₀ := congrArg (fun z : E3 => z 0) e
  have e₁ := congrArg (fun z : E3 => z 1) e
  simp [Knot.cross, Braid.ClosedBraid.cyl, hv] at e₀ e₁
  have := Real.sin_sq_add_cos_sq θ
  rw [e₀, e₁] at this
  norm_num at this

/-- The velocity of a curve in cylindrical coordinates has the angular part radius times rate. -/
theorem angularPart_deriv {c : ℝ → E3} {p : ℝ → ℝ × ℝ} {θ : ℝ → ℝ} {t : ℝ}
    (hc : c =ᶠ[𝓝 t] fun s => Braid.ClosedBraid.cyl (p s) (θ s)) (hp : DifferentiableAt ℝ p t)
    (hθ : DifferentiableAt ℝ θ t) : angularPart (θ t) (deriv c t) = (p t).1 * deriv θ t := by
  have h₁ : HasDerivAt (fun s => (p s).1) (deriv p t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp.hasDerivAt
  have hx := h₁.mul hθ.hasDerivAt.cos
  have hy := h₁.mul hθ.hasDerivAt.sin
  have hd : DifferentiableAt ℝ (fun s => Braid.ClosedBraid.cyl (p s) (θ s)) t := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [Braid.ClosedBraid.cyl]
    · exact hx.differentiableAt
    · exact hy.differentiableAt
    · exact hp.snd
  have hk : ∀ i : Fin 3, HasDerivAt (fun s => Braid.ClosedBraid.cyl (p s) (θ s) i)
      (deriv c t i) t := fun i => by
    rw [hc.deriv_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have k₀ : deriv c t 0 = _ := (hk 0).unique (hx.congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp [Braid.ClosedBraid.cyl]))
  have k₁ : deriv c t 1 = _ := (hk 1).unique (hy.congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp [Braid.ClosedBraid.cyl]))
  rw [angularPart, k₀, k₁]
  linear_combination (p t).1 * deriv θ t * Real.sin_sq_add_cos_sq (θ t)

/-- The normal coordinates of a moving triple keep their number of turns. -/
theorem IsTurnNumber.of_triple {V F X : ℝ → ℝ → E3} {m : ℤ}
    (hV : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (𝕀 ×ˢ 𝕀))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (𝕀 ×ˢ 𝕀))
    (hX : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (𝕀 ×ˢ 𝕀))
    (hVF : ∀ u ∈ 𝕀, ∀ t ∈ 𝕀, Knot.cross (V u t) (F u t) ≠ 0)
    (hVX : ∀ u ∈ 𝕀, ∀ t ∈ 𝕀, ∀ r : ℝ, X u t ≠ r • V u t)
    (h0 : ∀ u ∈ 𝕀, (‖normalCoord (V u 0) (F u 0) (X u 0)‖ : ℂ) =
      normalCoord (V u 0) (F u 0) (X u 0))
    (h1 : ∀ u ∈ 𝕀, (‖normalCoord (V u 1) (F u 1) (X u 1)‖ : ℂ) =
      normalCoord (V u 1) (F u 1) (X u 1))
    (h : IsTurnNumber (fun t => normalCoord (V 0 t) (F 0 t) (X 0 t)) m) :
    IsTurnNumber (fun t => normalCoord (V 1 t) (F 1 t) (X 1 t)) m :=
  IsTurnNumber.of_homotopy (Z := fun u t => normalCoord (V u t) (F u t) (X u t))
    (continuousOn_normalCoord hV hF hX)
    (fun u hu t ht => normalCoord_ne_zero_of_not_parallel (hVF u hu t ht) (hVX u hu t ht)) h0 h1 h

/-! ### Isotopies -/

section Isotopy

variable {H : ℝ → E3 → E3} {c W : ℝ → E3}

/-- The differential of a stage, from that of the family. -/
theorem fderiv_stage (hH : IsAmbientIsotopyRel ∅ H) (u : ℝ) (x y : E3) :
    fderiv ℝ (H u) x y = fderiv ℝ (fun p : ℝ × E3 => H p.1 p.2) (u, x) (0, y) := by
  have h : HasFDerivAt (fun x => H u x) _ x :=
    ((hH.1.differentiable (by simp) (u, x)).hasFDerivAt).comp x (hasFDerivAt_prodMk_right u x)
  rw [h.fderiv]
  rfl

/-- The differential of a stage is injective. -/
theorem fderiv_stage_injective (hH : IsAmbientIsotopyRel ∅ H) (u : ℝ) (x : E3) :
    Injective (fderiv ℝ (H u) x) := by
  obtain ⟨⟨K, hK, hl, -⟩, -⟩ := hH.2.2 u
  have hs : DifferentiableAt ℝ (H u) x :=
    ((hH.1.comp (contDiff_prodMk_right u)).differentiable (by simp)) x
  have h := (hK.differentiable (by simp) (H u x)).hasFDerivAt.comp x hs.hasFDerivAt
  rw [show K ∘ H u = id from hl.id] at h
  have e := h.unique (hasFDerivAt_id x)
  exact LeftInverse.injective (g := fderiv ℝ K (H u x)) fun y => by
    simpa using congrArg (fun L : E3 →L[ℝ] E3 => L y) e

/-- The velocity of the moved curve is the differential at the velocity of the curve. -/
theorem deriv_stage_comp (hH : IsAmbientIsotopyRel ∅ H) {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (u : ℝ) : deriv (H u ∘ c) t = fderiv ℝ (H u) (c t) (deriv c t) :=
  fderiv_comp_deriv t (((hH.1.comp (contDiff_prodMk_right u)).differentiable (by simp)) _) hc

/-- The velocities and fields moved by an isotopy depend continuously on the two times, and stay
independent. -/
theorem moved_facts (hH : IsAmbientIsotopyRel ∅ H) (hc : ∀ t ∈ 𝕀, ContDiffAt ℝ 1 c t)
    (hW : ContinuousOn W 𝕀) (hWc : ∀ t ∈ 𝕀, ∀ r : ℝ, W t ≠ r • deriv c t) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (H p.1 ∘ c) p.2) (𝕀 ×ˢ 𝕀) ∧
      ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (H p.1) (c p.2) (W p.2)) (𝕀 ×ˢ 𝕀) ∧
      ∀ u, ∀ t ∈ 𝕀, ∀ r : ℝ, fderiv ℝ (H u) (c t) (W t) ≠ r • deriv (H u ∘ c) t := by
  have hcd : ∀ t ∈ 𝕀, DifferentiableAt ℝ c t := fun t ht => (hc t ht).differentiableAt (by simp)
  have hc0 : ContinuousOn c 𝕀 := fun t ht => (hc t ht).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (deriv c) 𝕀 := fun t ht =>
    ((((hc t ht).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
      continuousAt_const).continuousWithinAt
  have hpush : ∀ {Y : ℝ → E3}, ContinuousOn Y 𝕀 →
      ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (H p.1) (c p.2) (Y p.2)) (𝕀 ×ˢ 𝕀) := fun hY => by
    simp only [fderiv_stage hH]
    exact ((hH.1.continuous_fderiv (by simp)).comp_continuousOn
      (continuousOn_fst.prodMk (hc0.comp continuousOn_snd fun p hp => hp.2))).clm_apply
      (continuousOn_const.prodMk (hY.comp continuousOn_snd fun p hp => hp.2))
  refine ⟨(hpush hc1).congr fun p hp => deriv_stage_comp hH (hcd _ hp.2) _, hpush hW,
    fun u t ht r e => ?_⟩
  rw [deriv_stage_comp hH (hcd t ht), ← map_smul] at e
  exact hWc t ht r (fderiv_stage_injective hH u (c t) e)

/-- At the start an isotopy moves neither velocities nor fields. -/
theorem stage_zero (hH : IsAmbientIsotopyRel ∅ H) (x y : E3) :
    fderiv ℝ (H 0) x y = y ∧ H 0 ∘ c = c := by
  have e : H 0 = id := funext hH.2.1
  rw [e]
  exact ⟨by simp, rfl⟩

variable {k : ℤ}

/-- **Twists under isotopies.**  If the moved curve is never vertical and the moved field is
upright at both ends at all times, the twist is kept. -/
theorem IsTwist.map (hk : IsTwist c W k) (hH : IsAmbientIsotopyRel ∅ H)
    (hc : ∀ t ∈ 𝕀, ContDiffAt ℝ 1 c t) (hW : ContinuousOn W 𝕀)
    (hWc : ∀ t ∈ 𝕀, ∀ r : ℝ, W t ≠ r • deriv c t)
    (hhor : ∀ u ∈ 𝕀, ∀ t ∈ 𝕀, ¬(deriv (H u ∘ c) t 0 = 0 ∧ deriv (H u ∘ c) t 1 = 0))
    (h0 : ∀ u ∈ 𝕀, (‖normalCoord (deriv (H u ∘ c) 0) eZ (fderiv ℝ (H u) (c 0) (W 0))‖ : ℂ) =
      normalCoord (deriv (H u ∘ c) 0) eZ (fderiv ℝ (H u) (c 0) (W 0)))
    (h1 : ∀ u ∈ 𝕀, (‖normalCoord (deriv (H u ∘ c) 1) eZ (fderiv ℝ (H u) (c 1) (W 1))‖ : ℂ) =
      normalCoord (deriv (H u ∘ c) 1) eZ (fderiv ℝ (H u) (c 1) (W 1))) :
    IsTwist (H 1 ∘ c) (fun t => fderiv ℝ (H 1) (c t) (W t)) k := by
  obtain ⟨hV, hX, hVX⟩ := moved_facts hH hc hW hWc
  exact IsTurnNumber.of_triple (V := fun u t => deriv (H u ∘ c) t) (F := fun _ _ => eZ)
    (X := fun u t => fderiv ℝ (H u) (c t) (W t)) hV continuousOn_const hX
    (fun u hu t ht => cross_vertical_ne_zero (hhor u hu t ht)) (fun u _ => hVX u) h0 h1
    (hk.congr (c := fun _ => 1) (fun _ _ => one_pos) fun t _ => by
      simp only [(stage_zero (c := c) hH (c t) (W t)).1, (stage_zero (c := c) hH (c t) (W t)).2,
        Complex.ofReal_one, one_mul])

/-- The vertical frame and one from the radial direction give the same turns. -/
theorem IsTurnNumber.blend {V X : ℝ → E3} {θ β : ℝ → ℝ} {m : ℤ} (hV : ContinuousOn V 𝕀)
    (hX : ContinuousOn X 𝕀) (hθ : ContinuousOn θ 𝕀) (hβ : Continuous β) (hβ0 : β 0 = 0)
    (hβ1 : β 1 = 0) (hang : ∀ t ∈ 𝕀, angularPart (θ t) (V t) ≠ 0)
    (hVX : ∀ t ∈ 𝕀, ∀ r : ℝ, X t ≠ r • V t) :
    IsTurnNumber (fun t => normalCoord (V t) eZ (X t)) m ↔
      IsTurnNumber (fun t => normalCoord (V t)
        ((1 - β t) • eZ + β t • Braid.ClosedBraid.cyl (1, 0) (θ t)) (X t)) m := by
  set F : ℝ → ℝ → E3 := fun s t =>
    (1 - s * β t) • eZ + (s * β t) • Braid.ClosedBraid.cyl (1, 0) (θ t) with hF
  have hR : Continuous fun x : ℝ => Braid.ClosedBraid.cyl (1, 0) x := by
    unfold Braid.ClosedBraid.cyl
    fun_prop
  have key : ∀ g : ℝ → ℝ, Continuous g → MapsTo g 𝕀 𝕀 →
      IsTurnNumber (fun t => normalCoord (V t) (F (g 0) t) (X t)) m →
      IsTurnNumber (fun t => normalCoord (V t) (F (g 1) t) (X t)) m := fun g hg hgI h => by
    have hw : ∀ {Y : ℝ → E3}, ContinuousOn Y 𝕀 →
        ContinuousOn (fun p : ℝ × ℝ => Y p.2) (𝕀 ×ˢ 𝕀) :=
      fun hY => hY.comp continuousOn_snd fun p hp => hp.2
    have hends : ∀ s : ℝ, F s 0 = F (g 0) 0 ∧ F s 1 = F (g 0) 1 := fun s => by
      simp [hF, hβ0, hβ1]
    refine IsTurnNumber.of_triple (V := fun _ t => V t) (F := fun s t => F (g s) t)
      (X := fun _ t => X t) (hw hV) ?_ (hw hX)
      (fun s _ t ht => cross_blend_ne_zero (hang t ht) _) (fun _ _ => hVX)
      (fun s _ => ?_) (fun s _ => ?_) h
    · have hsb : Continuous fun p : ℝ × ℝ => g p.1 * β p.2 :=
        (hg.comp continuous_fst).mul (hβ.comp continuous_snd)
      exact ((continuous_const.sub hsb).smul continuous_const).continuousOn.add
        (hsb.continuousOn.smul (hR.comp_continuousOn
          (hθ.comp continuousOn_snd fun p hp => hp.2)))
    · simp only [(hends (g s)).1]
      exact h.real_ends.1
    · simp only [(hends (g s)).2]
      exact h.real_ends.2
  have e0 : ∀ t, F 0 t = eZ := fun t => by simp [hF]
  have e1 : ∀ t, F 1 t = (1 - β t) • eZ + β t • Braid.ClosedBraid.cyl (1, 0) (θ t) :=
    fun t => by simp [hF]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [id, e1] using key id continuous_id (mapsTo_id _) (by simpa only [id, e0] using h)
  · simpa only [sub_self, e0] using key (fun s => 1 - s) (continuous_const.sub continuous_id)
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by simpa only [sub_zero, e1] using h)

/-- The turns of a field in two frames differ by those of one frame in the other. -/
theorem IsTurnNumber.change_frame {V F F' X : ℝ → E3} {m n : ℤ} (hV : ContinuousOn V 𝕀)
    (hF : ContinuousOn F 𝕀) (hF' : ContinuousOn F' 𝕀) (hX : ContinuousOn X 𝕀)
    (hVF : ∀ t ∈ 𝕀, Knot.cross (V t) (F t) ≠ 0)
    (h : IsTurnNumber (fun t => normalCoord (V t) (F t) (X t)) m)
    (hn : IsTurnNumber (fun t => normalCoord (V t) (F' t) (F t)) n) :
    IsTurnNumber (fun t => normalCoord (V t) (F' t) (X t)) (m + n) := by
  have hV0 : ∀ t ∈ 𝕀, 0 < ‖V t‖ := fun t ht => norm_pos_iff.2 fun e => hVF t ht (by
    rw [e]
    ext i
    fin_cases i <;> simp [Knot.cross])
  have hz : ∀ {A B : ℝ → E3}, ContinuousOn A 𝕀 → ContinuousOn B 𝕀 →
      ContinuousOn (fun t => normalCoord (V t) (A t) (B t)) 𝕀 :=
    fun hA hB => continuousOn_normalCoord hV hA hB
  have hp : IsTurnNumber (fun t =>
      turnCoord (V t) (F t) (X t) * turnCoord (V t) (F' t) (F t)) (m + n) :=
    (h.scale_im (hz hF hX) hV.norm hV0).mul (hn.scale_im (hz hF' hF) hV.norm hV0)
  have hT : IsTurnNumber (fun t => turnCoord (V t) (F' t) (X t)) (m + n) := by
    refine hp.congr (c := fun t => (⟪Knot.cross (V t) (F t), Knot.cross (V t) (F t)⟫_ℝ)⁻¹)
      (fun t ht => inv_pos.2 (real_inner_self_pos.2 (hVF t ht))) fun t ht => ?_
    rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀
      (Complex.ofReal_ne_zero.2 (real_inner_self_pos.2 (hVF t ht)).ne'), mul_comm,
      turnCoord_mul]
  have hTc : ContinuousOn (fun t => turnCoord (V t) (F' t) (X t)) 𝕀 :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      ((Complex.continuous_re.comp_continuousOn (hz hF' hX)).prodMk
        (hV.norm.mul (Complex.continuous_im.comp_continuousOn (hz hF' hX))))
  refine (hT.scale_im hTc (hV.norm.inv₀ fun t ht => (hV0 t ht).ne')
    fun t ht => inv_pos.2 (hV0 t ht)).congr (c := fun _ => 1) (fun _ _ => one_pos) fun t ht => ?_
  apply Complex.ext <;> simp [turnCoord, (hV0 t ht).ne']

/-- **Twists under kinks.**  Outside the window the moved curve turns about the axis, inside it
rises in the direction `ε`; the final curve has gained `j` turns of the angle behind the window.
Then the twist falls by `ε j`. -/
theorem IsTwist.map_kink (hk : IsTwist c W k) (hH : IsAmbientIsotopyRel ∅ H)
    (hc : ∀ t ∈ 𝕀, ContDiffAt ℝ 1 c t) (hW : ContinuousOn W 𝕀)
    (hWc : ∀ t ∈ 𝕀, ∀ r : ℝ, W t ≠ r • deriv c t) {θ θ' : ℝ → ℝ} (hθ : ContinuousOn θ 𝕀)
    (hθ' : ContinuousOn θ' 𝕀) (hang : ∀ t ∈ 𝕀, angularPart (θ t) (deriv c t) ≠ 0)
    (hang' : ∀ t ∈ 𝕀, angularPart (θ' t) (deriv (H 1 ∘ c) t) ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (ε : ℤˣ) {j : ℤ}
    (hwin : ∀ u ∈ 𝕀, ∀ t ∈ Icc a b, 0 < ((ε : ℤ) : ℝ) * deriv (H u ∘ c) t 2)
    (hoff : ∀ u ∈ 𝕀, ∀ t ∈ 𝕀, t ∉ Icc a b → angularPart (θ t) (deriv (H u ∘ c) t) ≠ 0)
    (hbefore : ∀ t ∈ Icc 0 a, θ' t = θ t)
    (hafter : ∀ t ∈ Icc b 1, θ' t = θ t + j * (2 * Real.pi))
    (h0 : ∀ u ∈ 𝕀, (‖normalCoord (deriv (H u ∘ c) 0) eZ (fderiv ℝ (H u) (c 0) (W 0))‖ : ℂ) =
      normalCoord (deriv (H u ∘ c) 0) eZ (fderiv ℝ (H u) (c 0) (W 0)))
    (h1 : ∀ u ∈ 𝕀, (‖normalCoord (deriv (H u ∘ c) 1) eZ (fderiv ℝ (H u) (c 1) (W 1))‖ : ℂ) =
      normalCoord (deriv (H u ∘ c) 1) eZ (fderiv ℝ (H u) (c 1) (W 1))) :
    IsTwist (H 1 ∘ c) (fun t => fderiv ℝ (H 1) (c t) (W t)) (k - (ε : ℤ) * j) := by
  set V : ℝ → ℝ → E3 := fun u t => deriv (H u ∘ c) t with hVdef
  set X : ℝ → ℝ → E3 := fun u t => fderiv ℝ (H u) (c t) (W t) with hXdef
  obtain ⟨hV, hX, hVX⟩ := moved_facts hH hc hW hWc
  have hI0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have hVu : ∀ u ∈ 𝕀, ContinuousOn (V u) 𝕀 ∧ ContinuousOn (X u) 𝕀 := fun u hu =>
    ⟨hV.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hu, ht⟩,
      hX.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hu, ht⟩⟩
  -- the blended reference
  set β : ℝ → ℝ := fun t => max 0 (min 1 (min (t / a) ((1 - t) / (1 - b)))) with hβ
  have hβc : Continuous β := by fun_prop
  have hβ0 : β 0 = 0 := by
    have : 0 ≤ (1 - (0 : ℝ)) / (1 - b) := div_nonneg (by norm_num) (by linarith)
    simp [hβ]
  have hβ1 : β 1 = 0 := by
    have : (0 : ℝ) ≤ 1 / a := by positivity
    simp [hβ]
  have hβw : ∀ t ∈ Icc a b, β t = 1 := fun t ht => by
    have h₁ : 1 ≤ t / a := (one_le_div ha).2 ht.1
    have h₂ : 1 ≤ (1 - t) / (1 - b) := (one_le_div (by linarith)).2 (by linarith [ht.2])
    simp only [hβ, min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]
  set F : (ℝ → ℝ) → ℝ → E3 := fun α t =>
    (1 - β t) • eZ + β t • Braid.ClosedBraid.cyl (1, 0) (α t) with hF
  have hFc : ∀ {α : ℝ → ℝ}, ContinuousOn α 𝕀 → ContinuousOn (F α) 𝕀 := fun hα => by
    have hR : Continuous fun x : ℝ => Braid.ClosedBraid.cyl (1, 0) x := by
      unfold Braid.ClosedBraid.cyl
      fun_prop
    exact ((continuous_const.sub hβc).smul continuous_const).continuousOn.add
      (hβc.continuousOn.smul (hR.comp_continuousOn hα))
  have hFends : ∀ α : ℝ → ℝ, F α 0 = eZ ∧ F α 1 = eZ := fun α => by simp [hF, hβ0, hβ1]
  have hvalid : ∀ u ∈ 𝕀, ∀ t ∈ 𝕀, Knot.cross (V u t) (F θ t) ≠ 0 := fun u hu t ht => by
    by_cases hw : t ∈ Icc a b
    · simp only [hF, hβw t hw, sub_self, zero_smul, one_smul, zero_add]
      exact cross_radial_ne_zero (right_ne_zero_of_mul (hwin u hu t hw).ne') _
    · exact cross_blend_ne_zero (hoff u hu t ht hw) _
  have hsame : ∀ t ∈ 𝕀, t ∉ Ioo a b → F θ' t = F θ t := fun t ht hw => by
    rcases not_and_or.1 hw with h | h
    · simp only [hF, hbefore t ⟨ht.1, not_lt.1 h⟩]
    · simp [hF, hafter t ⟨not_lt.1 h, ht.2⟩, Braid.ClosedBraid.cyl]
  -- the twist in the blended frame at both ends of the isotopy
  have hstart : IsTurnNumber (fun t => normalCoord (V 0 t) eZ (X 0 t)) k := by
    simpa [V, X, (stage_zero (c := c) hH _ _).1, (stage_zero (c := c) hH 0 0).2, IsTwist] using hk
  have hmid : IsTurnNumber (fun t => normalCoord (V 1 t) (F θ t) (X 1 t)) k :=
    IsTurnNumber.of_triple (V := V) (F := fun _ t => F θ t) (X := X) hV
      ((hFc hθ).comp continuousOn_snd fun p hp => hp.2) hX hvalid (fun u _ => hVX u)
      (fun u hu => by simpa [(hFends θ).1] using h0 u hu)
      (fun u hu => by simpa [(hFends θ).2] using h1 u hu)
      ((IsTurnNumber.blend (hVu 0 hI0).1 (hVu 0 hI0).2 hθ hβc hβ0 hβ1
        (fun t ht => by simpa [V, (stage_zero (c := c) hH 0 0).2] using hang t ht)
        (hVX 0)).1 hstart)
  -- one frame turns in the other as the angles differ
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  set α : ℝ → ℝ := fun t => ((ε : ℤ) : ℝ) *
    (θ (projIcc 0 1 zero_le_one t) - θ' (projIcc 0 1 zero_le_one t)) with hαdef
  have hαc : Continuous α := continuous_const.mul
    ((hθ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => Subtype.coe_prop _).sub
      (hθ'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t => Subtype.coe_prop _))
  have hαe : ∀ t ∈ 𝕀, α t = ((ε : ℤ) : ℝ) * (θ t - θ' t) := fun t ht => by
    simp [hαdef, projIcc_of_mem zero_le_one ht]
  have hexp : IsTurnNumber (fun t => Complex.exp (α t * Complex.I)) (-((ε : ℤ) * j)) := by
    refine ⟨α, hαc, ?_, ?_, fun t _ => ⟨Complex.exp_ne_zero _, ?_⟩⟩
    · rw [hαe 0 hI0, hbefore 0 ⟨le_rfl, ha.le⟩]
      ring
    · rw [hαe 1 hI1, hafter 1 ⟨hb.le, le_rfl⟩]
      push_cast
      ring
    · rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]
  have hframe : IsTurnNumber (fun t => normalCoord (V 1 t) (F θ' t) (F θ t))
      (-((ε : ℤ) * j)) := by
    set Z : ℝ → ℝ → ℂ := fun s t => ((1 - s : ℝ) : ℂ) * Complex.exp (α t * Complex.I) +
      (s : ℂ) * normalCoord (V 1 t) (F θ' t) (F θ t) with hZ
    have hout : ∀ t ∈ 𝕀, t ∉ Ioo a b →
        normalCoord (V 1 t) (F θ' t) (F θ t) =
          (⟪Knot.cross (V 1 t) (F θ t), Knot.cross (V 1 t) (F θ t)⟫_ℝ : ℝ) ∧
        Complex.exp (α t * Complex.I) = 1 := fun t ht hw => by
      refine ⟨by rw [hsame t ht hw, normalCoord_self], ?_⟩
      rw [hαe t ht, Complex.exp_eq_one_iff]
      rcases not_and_or.1 hw with h | h
      · exact ⟨0, by simp [hbefore t ⟨ht.1, not_lt.1 h⟩]⟩
      · exact ⟨-((ε : ℤ) * j), by rw [hafter t ⟨not_lt.1 h, ht.2⟩]; push_cast; ring⟩
    have houtZ : ∀ s ∈ 𝕀, ∀ t ∈ 𝕀, t ∉ Ioo a b →
        ∃ r : ℝ, 0 < r ∧ Z s t = r := fun s hs t ht hw => by
      refine ⟨(1 - s) + s * ⟪Knot.cross (V 1 t) (F θ t), Knot.cross (V 1 t) (F θ t)⟫_ℝ, ?_, ?_⟩
      · rcases hs.1.eq_or_lt with rfl | hs0
        · norm_num
        · nlinarith [hs.2, mul_pos hs0 (real_inner_self_pos.2 (hvalid 1 hI1 t ht))]
      · simp [hZ, hout t ht hw]
    have hreal : ∀ s ∈ 𝕀, ∀ t ∈ 𝕀, t ∉ Ioo a b → (‖Z s t‖ : ℂ) = Z s t := fun s hs t ht hw => by
      obtain ⟨r, hr, e⟩ := houtZ s hs t ht hw
      rw [e, Complex.norm_of_nonneg hr.le]
    have hinside : ∀ s ∈ 𝕀, ∀ t ∈ Icc a b, Z s t ≠ 0 := fun s hs t hw e => by
      have ht : t ∈ 𝕀 := ⟨ha.le.trans hw.1, hw.2.trans hb.le⟩
      set z := V 1 t 2
      have hz : 0 < ((ε : ℤ) : ℝ) * z := hwin 1 hI1 t hw
      have hR := cross_radial_ne_zero (v := V 1 t) (right_ne_zero_of_mul hz.ne') (θ' t)
      set δ := θ t - θ' t
      set R' := Braid.ClosedBraid.cyl (1, 0) (θ' t) with hR'
      have hsin : (normalCoord (V 1 t) (F θ' t) (F θ t)).im = z * Real.sin δ := by
        simp [normalCoord, Knot.inner_eq_three, Knot.cross, hF, hβw t hw,
          Braid.ClosedBraid.cyl, z, δ, Real.sin_sub]
        ring
      have hcos : Real.sin δ = 0 → (normalCoord (V 1 t) (F θ' t) (F θ t)).re =
          Real.cos δ * ⟪Knot.cross (V 1 t) R', Knot.cross (V 1 t) R'⟫_ℝ := fun h0 => by
        have c₀ : Real.cos (θ t) = Real.cos δ * Real.cos (θ' t) := by
          rw [show θ t = δ + θ' t by simp [δ], Real.cos_add, h0]
          ring
        have s₀ : Real.sin (θ t) = Real.cos δ * Real.sin (θ' t) := by
          rw [show θ t = δ + θ' t by simp [δ], Real.sin_add, h0]
          ring
        simp only [normalCoord, Knot.inner_eq_three, hF, hR']
        simp [Knot.cross, hβw t hw, Braid.ClosedBraid.cyl, c₀, s₀]
        ring
      have ei := congrArg Complex.im e
      have er := congrArg Complex.re e
      simp only [hZ, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, add_zero,
        hsin, hαe t ht] at ei er
      have hsinε : Real.sin (((ε : ℤ) : ℝ) * δ) = ((ε : ℤ) : ℝ) * Real.sin δ := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      have hcosε : Real.cos (((ε : ℤ) : ℝ) * δ) = Real.cos δ := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      rw [hsinε] at ei
      rw [hcosε] at er
      have hp : ∀ x : ℝ, 0 < x → 0 < (1 - s) + s * x := fun x hx => by
        rcases hs.1.eq_or_lt with e | hs0
        · rw [← e]
          norm_num
        · nlinarith [hs.2, mul_pos hs0 hx]
      have hsz : Real.sin δ * ((1 - s) + s * (((ε : ℤ) : ℝ) * z)) = 0 := by
        linear_combination ((ε : ℤ) : ℝ) * ei - (1 - s) * Real.sin δ * hε
      have hs0 := (mul_eq_zero.1 hsz).resolve_right (hp _ hz).ne'
      rw [hcos hs0] at er
      have hsq := Real.sin_sq_add_cos_sq δ
      have hc0 : Real.cos δ * ((1 - s) +
          s * ⟪Knot.cross (V 1 t) R', Knot.cross (V 1 t) R'⟫_ℝ) = 0 := by
        linear_combination er
      rw [hs0, (mul_eq_zero.1 hc0).resolve_right (hp _ (real_inner_self_pos.2 hR)).ne'] at hsq
      norm_num at hsq
    have hcont : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (𝕀 ×ˢ 𝕀) := by
      have hw : ∀ {Y : ℝ → E3}, ContinuousOn Y 𝕀 →
          ContinuousOn (fun p : ℝ × ℝ => Y p.2) (𝕀 ×ˢ 𝕀) :=
        fun hY => hY.comp continuousOn_snd fun p hp => hp.2
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (hαc.comp continuous_snd)).mul continuous_const))).continuousOn.add
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
          (continuousOn_normalCoord (hw (hVu 1 hI1).1) (hw (hFc hθ')) (hw (hFc hθ))))
    have h := IsTurnNumber.of_homotopy (Z := Z) hcont
      (fun s hs t ht => if hw : t ∈ Icc a b then hinside s hs t hw else by
        obtain ⟨r, hr, e⟩ := houtZ s hs t ht fun h => hw (Ioo_subset_Icc_self h)
        rw [e]
        exact Complex.ofReal_ne_zero.2 hr.ne')
      (fun s hs => hreal s hs 0 hI0 fun h => (ha.trans h.1).false)
      (fun s hs => hreal s hs 1 hI1 fun h => (h.2.trans hb).false)
      (show IsTurnNumber (Z 0) _ by simpa [hZ] using hexp)
    simpa [hZ] using h
  have hend := IsTurnNumber.change_frame (hVu 1 hI1).1 (hFc hθ) (hFc hθ') (hVu 1 hI1).2
    (hvalid 1 hI1) hmid hframe
  rw [← sub_eq_add_neg] at hend
  exact (IsTurnNumber.blend (hVu 1 hI1).1 (hVu 1 hI1).2 hθ' hβc hβ0 hβ1 hang' (hVX 1)).2 hend

end Isotopy

/-- Only velocities and fields over `[0, 1]` count. -/
theorem IsTwist.congr {c c' W W' : ℝ → E3} {k : ℤ} (hk : IsTwist c W k)
    (hc : EqOn (deriv c') (deriv c) 𝕀) (hW : EqOn W' W 𝕀) : IsTwist c' W' k :=
  IsTurnNumber.congr (c := fun _ => 1) hk (fun _ _ => one_pos) fun t ht => by
    simp [hc ht, hW ht]

end FieldTheoryResults.SurgeryHQFT.Exact

end
