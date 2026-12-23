/-
Codes of fields up to exponentials, and framings with prescribed values.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.SmoothField
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Codes up to exponentials

The code of a field in a pair of fields is linear in the field.  Two functions without zeros are
equivalent on a set if they differ there by a continuous exponential; so are two functions joined
by segments without zeros and the code of a turned field and the code times the turn.  A framing
may be given values on a closed set in the class of its angle.

## Main definitions and results

* `Lasagna.IsLogEquiv K f g`: they differ by a continuous exponential on `K`.
* `Lasagna.Surface.IsCode.combine`: codes are linear.
* `Lasagna.Surface.IsCode.logEquiv_turn`: the code of a turned field.
* `Lasagna.Diagram.exists_prescribed`: prescribed values.
-/

open scoped Manifold ContDiff Topology
open Set Function Complex

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The functions differ on `K` by a continuous exponential. -/
def IsLogEquiv {X : Type*} [TopologicalSpace X] (K : Set X) (f g : X → ℂ) : Prop :=
  ∃ l : X → ℂ, ContinuousOn l K ∧ ∀ x ∈ K, f x = g x * exp (l x)

namespace IsLogEquiv

variable {X : Type*} [TopologicalSpace X] {K K' : Set X} {f g h : X → ℂ}

theorem of_eqOn (e : EqOn f g K) : IsLogEquiv K f g :=
  ⟨fun _ => 0, continuousOn_const, fun x hx => by rw [e hx, exp_zero, mul_one]⟩

theorem symm (e : IsLogEquiv K f g) : IsLogEquiv K g f := by
  obtain ⟨l, hl, he⟩ := e
  exact ⟨fun x => -l x, hl.neg, fun x hx => by
    rw [he x hx, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]⟩

theorem trans (e : IsLogEquiv K f g) (e' : IsLogEquiv K g h) : IsLogEquiv K f h := by
  obtain ⟨l, hl, he⟩ := e
  obtain ⟨l', hl', he'⟩ := e'
  exact ⟨fun x => l' x + l x, hl'.add hl, fun x hx => by
    rw [he x hx, he' x hx, exp_add, mul_assoc]⟩

theorem mono (e : IsLogEquiv K f g) (hK : K' ⊆ K) : IsLogEquiv K' f g :=
  let ⟨l, hl, he⟩ := e
  ⟨l, hl.mono hK, fun x hx => he x (hK hx)⟩

theorem mul_right (e : IsLogEquiv K f g) (u : X → ℂ) :
    IsLogEquiv K (fun x => f x * u x) (fun x => g x * u x) :=
  let ⟨l, hl, he⟩ := e
  ⟨l, hl, fun x hx => by simp only [he x hx]; ring⟩

theorem ne_zero (e : IsLogEquiv K f g) (hg : ∀ x ∈ K, g x ≠ 0) : ∀ x ∈ K, f x ≠ 0 :=
  let ⟨_, _, he⟩ := e
  fun x hx => he x hx ▸ mul_ne_zero (hg x hx) (exp_ne_zero _)

/-- Functions whose quotient avoids the negative real axis. -/
theorem of_mem_slitPlane (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hg0 : ∀ x ∈ K, g x ≠ 0) (h : ∀ x ∈ K, f x / g x ∈ slitPlane) : IsLogEquiv K f g :=
  ⟨fun x => log (f x / g x), (hf.div hg hg0).clog h, fun x hx => by
    rw [exp_log (slitPlane_ne_zero (h x hx)), mul_div_cancel₀ _ (hg0 x hx)]⟩

/-- Functions joined by segments without zeros. -/
theorem of_segment (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℝ) • g x + (s : ℝ) • f x ≠ 0) :
    IsLogEquiv K f g := by
  have hg0 : ∀ x ∈ K, g x ≠ 0 := fun x hx h0 => h x hx 0 ⟨le_rfl, zero_le_one⟩ (by simp [h0])
  refine of_mem_slitPlane hf hg hg0 fun x hx => ?_
  by_contra hn
  rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hn
  set c := (f x / g x).re with hc
  have hfx : f x = (c : ℂ) * g x := by
    rw [show (c : ℂ) = f x / g x from Complex.ext (by simp [hc]) (by simp [hn.2]),
      div_mul_cancel₀ _ (hg0 x hx)]
  have hc1 : (0 : ℝ) < 1 - c := by linarith [hn.1]
  refine h x hx (1 / (1 - c)) ⟨by positivity, (div_le_one hc1).2 (by linarith [hn.1])⟩ ?_
  rw [hfx, ← Complex.real_smul (x := c), smul_smul, ← add_smul,
    show 1 - 1 / (1 - c) + 1 / (1 - c) * c = 0 by field_simp; ring, zero_smul]

end IsLogEquiv

namespace Surface

variable {S : Surface (𝓡 4) E4} {n m v v' w : E4 → E4} {g g' : E4 → ℂ}

/-- The code in determinants. -/
theorem IsCode.vol_eq' (hg : S.IsCode n m v g)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) :
    vol (fibreVec q.1) (fibreVec q.2) (v q.1.proj) (m q.1.proj) =
        (g q.1.proj).re * vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (m q.1.proj) ∧
      vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (v q.1.proj) =
        (g q.1.proj).im * vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (m q.1.proj) := by
  obtain ⟨a, b, e⟩ := hg q hq
  rw [e]
  constructor <;>
    (simp only [Lasagna.vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

/-- A code is unique. -/
theorem IsCode.eqOn (hm : S.IsPartner n m) (hg : S.IsCode n m v g) (hg' : S.IsCode n m v g') :
    EqOn g g' S.carrier := fun x hx => by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ S.frames, q.1.proj = x := by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames hx
    exact ⟨_, hT x ⟨hx, mem_of_mem_nhds hO⟩, rfl⟩
  exact Complex.ext
    (mul_right_cancel₀ (hm q hq).ne' ((hg.vol_eq' hq).1.symm.trans (hg'.vol_eq' hq).1))
    (mul_right_cancel₀ (hm q hq).ne' ((hg.vol_eq' hq).2.symm.trans (hg'.vol_eq' hq).2))

/-- Codes are linear. -/
theorem IsCode.combine (hg : S.IsCode n m v g) (hg' : S.IsCode n m v' g') (α β : E4 → ℝ) :
    S.IsCode n m (fun x => α x • v x + β x • v' x) fun x => α x • g x + β x • g' x := by
  intro q hq
  obtain ⟨a, b, e⟩ := hg q hq
  obtain ⟨a', b', e'⟩ := hg' q hq
  refine ⟨α q.1.proj * a + β q.1.proj * a', α q.1.proj * b + β q.1.proj * b', ?_⟩
  simp only [e, e', Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
  module

/-- The determinant of two fields with the tangent plane in their codes. -/
theorem IsCode.vol_pair (hg : S.IsCode n m v g) (hg' : S.IsCode n m w g')
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) :
    vol (fibreVec q.1) (fibreVec q.2) (v q.1.proj) (w q.1.proj) =
      ((g q.1.proj).re * (g' q.1.proj).im - (g q.1.proj).im * (g' q.1.proj).re) *
        vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (m q.1.proj) := by
  obtain ⟨a, b, e⟩ := hg q hq
  obtain ⟨a', b', e'⟩ := hg' q hq
  rw [e, e']
  simp only [Lasagna.vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The codes of a field and of its partner are independent, in this order. -/
theorem IsCode.det_pos (hm : S.IsPartner n m) (hvw : S.IsPartner v w) (hg : S.IsCode n m v g)
    (hg' : S.IsCode n m w g') {x : E4} (hx : x ∈ S.carrier) :
    0 < (g x).re * (g' x).im - (g x).im * (g' x).re := by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ S.frames, q.1.proj = x := by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames hx
    exact ⟨_, hT x ⟨hx, mem_of_mem_nhds hO⟩, rfl⟩
  exact pos_of_mul_pos_left ((hg.vol_pair hg' hq) ▸ hvw q hq) (hm q hq).le

/-- **The code of a turned field** is the code times the turn. -/
theorem IsCode.logEquiv_turn (hm : S.IsPartner n m) (hvw : S.IsPartner v w)
    (hg : S.IsCode n m v g) (hg' : S.IsCode n m w g') (hgc : ContinuousOn g S.carrier)
    (hg'c : ContinuousOn g' S.carrier) {θ : E4 → ℝ} (hθ : ContinuousOn θ S.carrier) :
    IsLogEquiv S.carrier (fun x => Real.cos (θ x) • g x + Real.sin (θ x) • g' x)
      fun x => g x * exp (θ x * I) := by
  have he : ∀ x, exp ((θ x : ℂ) * I) = (Real.cos (θ x) : ℂ) + Real.sin (θ x) * I := fun x => by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  refine IsLogEquiv.of_segment
    (((Real.continuous_cos.comp_continuousOn hθ).smul hgc).add
      ((Real.continuous_sin.comp_continuousOn hθ).smul hg'c))
    (hgc.mul (continuous_exp.comp_continuousOn
      ((continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const))) fun x hx s hs h => ?_
  have hd := hg.det_pos hm hvw hg' hx
  set c := Real.cos (θ x) with hc
  set d := Real.sin (θ x) with hd'
  have hcd : c ^ 2 + d ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ x)
  simp only [he, ← hc, ← hd'] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, smul_eq_mul] at h1 h2
  set a := (g x).re
  set b := (g x).im
  set a' := (g' x).re
  set b' := (g' x).im
  have key : d * ((1 - s) * (a ^ 2 + b ^ 2) + s * (a * b' - b * a')) = 0 := by
    linear_combination a * h2 - b * h1
  have hpos : 0 < (1 - s) * (a ^ 2 + b ^ 2) + s * (a * b' - b * a') := by
    have hab : 0 < a ^ 2 + b ^ 2 := by
      by_contra h0
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp [ha, hb] at hd
    rcases hs.1.eq_or_lt with e | e
    · rw [← e]; simpa using hab
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hab.le) (mul_pos e hd)
  have hd0 : d = 0 := (mul_eq_zero.1 key).resolve_right hpos.ne'
  rw [hd0] at h1 h2 hcd
  have hc0 : c ≠ 0 := fun e => by simp [e] at hcd
  have ha : a * c = 0 := by linear_combination h1
  have hb : b * c = 0 := by linear_combination h2
  simp [(mul_eq_zero.1 ha).resolve_right hc0, (mul_eq_zero.1 hb).resolve_right hc0] at hd

end Surface

namespace Diagram

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **Prescribed values of a framing.**  Let the angle `θ` vanish on the boundary and let a smooth
field near a closed set agree there, up to positive factors and tangent vectors, with the framing
turned by `θ`, and with the framing on the boundary.  Then an isotopic diagram has this field
there, and its framing is joined by transverse segments to the turned one. -/
theorem exists_prescribed (D : Diagram L T) {v m w : E4 → E4} {θ : E4 → ℝ}
    (hv : D.surface.normal = (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hvc : ContinuousOn v D.surface.carrier) (hm : D.surface.IsPartner v m)
    (hmc : ContinuousOn m D.surface.carrier) (hθ : ContinuousOn θ D.surface.carrier)
    (hθb : ∀ x ∈ D.surface.boundary, θ x = 0) {A O : Set E4} (hA : IsClosed A) (hO : IsOpen O)
    (hAO : A ⊆ O) (hw : ContDiffOn ℝ ∞ w O)
    (hwA : ∀ q ∈ D.surface.frames, q.1.proj ∈ A → ∃ a b r : ℝ, 0 < r ∧
      w q.1.proj = a • fibreVec q.1 + b • fibreVec q.2 + r • Surface.turnField v m θ q.1.proj)
    (hb : ∀ x ∈ D.surface.boundary, x ∈ A ∧ w x = v x) :
    ∃ (N : E4 → E4) (D' : Diagram L T), ContDiff ℝ ∞ N ∧ EqOn N w A ∧ D'.ball = D.ball ∧
      D'.surface.carrier = D.surface.carrier ∧ D'.surface.boundary = D.surface.boundary ∧
      D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ D.surface.frames,
        (1 - s) • Surface.turnField v m θ q.1.proj + s • N q.1.proj ∉
          Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4)) ∧
      D.IsIsotopicRel D' := by
  let G : ℝ → E4 → E4 := fun t => Surface.turnField v m fun x => t * θ x
  have hG1 : G 1 = Surface.turnField v m θ := by simp [G]
  have hG0 : ∀ x, G 0 x = v x := fun x => by simp [G, Surface.turnField]
  have hGc : ContinuousOn (fun p : ℝ × E4 => G p.1 p.2) (Icc 0 1 ×ˢ D.surface.carrier) := by
    have hs : ∀ {f : E4 → E4}, ContinuousOn f D.surface.carrier →
        ContinuousOn (fun p : ℝ × E4 => f p.2) (Icc (0 : ℝ) 1 ×ˢ D.surface.carrier) := fun hf =>
      hf.comp continuous_snd.continuousOn fun p hp => hp.2
    have ht : ContinuousOn (fun p : ℝ × E4 => p.1 * θ p.2)
        (Icc (0 : ℝ) 1 ×ˢ D.surface.carrier) :=
      continuous_fst.continuousOn.mul (hθ.comp continuous_snd.continuousOn fun p hp => hp.2)
    exact ((Real.continuous_cos.comp_continuousOn ht).smul (hs hvc)).add
      ((Real.continuous_sin.comp_continuousOn ht).smul (hs hmc))
  have hpart : D.surface.IsPartner (G 1) (Surface.turnField v m fun x => θ x + Real.pi / 2) :=
    hG1 ▸ hm.turn θ
  obtain ⟨N, D', hN, hNA, hDb, hDc, hDbd, hDf, hDn, hseg, hiso⟩ := D.exists_smoothed hGc
    (fun t _ q hq => hm.turnField_notMem (fun x => t * θ x) hq)
    (fun t _ x hx => by simp [G, Surface.turnField, hθb x hx])
    (hv.trans (image_congr fun x _ => by rw [hG0])) hpart
    (Surface.continuousOn_turnField hvc hmc (hθ.add continuousOn_const)) hA hO hAO hw
    (fun q hq hqA => by
      obtain ⟨a, b, r, hr, e⟩ := hwA q hq hqA
      refine lt_of_lt_of_eq (mul_pos hr (hpart q hq)) ?_
      rw [e, hG1]
      simp only [Lasagna.vol_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring)
    fun x hx => ⟨(hb x hx).1, (hb x hx).2.trans (hG0 x).symm⟩
  exact ⟨N, D', hN, hNA, hDb, hDc, hDbd, hDf, hDn, hG1 ▸ hseg, hiso⟩

end Diagram

end Lasagna

end
