/-
Comparison of boundary conditions and terms of order zero on parts of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Patched
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Coefficients of problems on the half plane

The boundary condition and the term of order zero of a problem are compared with those of another
one at a scale that depends on the point.  They are seen in other coordinates, and beyond a radius
those of another problem take their place.

## Main definitions

* `KnotContact.Coefficients V W`: functions on the real line and on the half plane.
* `KnotContact.Coefficients.zoom T b lam`: the coefficients in the coordinate `(z - b) / lam`.
* `KnotContact.Coefficients.cut κ T T'`: the coefficients `T` near zero and `T'` far out.
* `KnotContact.IsNearBy d O η T T'`: on `O` they agree up to `η` at the scale `d`.

## Main results

* `KnotContact.IsNearBy.zoom`: other coordinates.
* `KnotContact.exists_isNearBy_cut`: cutting.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale)

/-- A function on the real line and one on the half plane: a boundary condition with a term of order
zero. -/
abbrev Coefficients (V W : Type*) : Type _ :=
  (ℝ → V) × (ℂ → W)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

/-- On the part `O` of the half plane the coefficients agree up to `η` at the scale `d`. -/
structure IsNearBy (d : ℂ → ℝ) (O : Set ℂ) (η : ℝ) (T T' : Coefficients V W) : Prop where
  frame : ∀ s : ℝ, (s : ℂ) ∈ O → ‖T'.1 s - T.1 s‖ ≤ η
  deriv : ∀ s : ℝ, (s : ℂ) ∈ O → d s * ‖deriv T'.1 s - deriv T.1 s‖ ≤ η
  potential : ∀ z ∈ O ∩ upperHalf, d z * ‖T'.2 z - T.2 z‖ ≤ η

theorem isClose_iff {X : Finset ℂ} {O : Set ℂ} {η : ℝ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B B' : ℂ → Vec →L[ℝ] Vec} :
    IsClose X O η F F' B B' ↔ IsNearBy (scale X) (O \ X) η (F, B) (F', B') :=
  ⟨fun h => ⟨h.frame, h.deriv, fun z hz => h.potential z ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩⟩,
    fun h => ⟨h.frame, h.deriv, fun z hz => h.potential z ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩⟩⟩

namespace IsNearBy

variable {d d' : ℂ → ℝ} {O O' : Set ℂ} {η η' : ℝ} {T T' T'' : Coefficients V W}

theorem refl (hη : 0 ≤ η) : IsNearBy d O η T T :=
  ⟨fun _ _ => by simpa, fun _ _ => by simpa, fun _ _ => by simpa⟩

theorem symm (h : IsNearBy d O η T T') : IsNearBy d O η T' T :=
  ⟨fun s hs => by rw [norm_sub_rev]; exact h.frame s hs,
    fun s hs => by rw [norm_sub_rev]; exact h.deriv s hs,
    fun z hz => by rw [norm_sub_rev]; exact h.potential z hz⟩

theorem trans (h : IsNearBy d O η T T') (h' : IsNearBy d O η' T' T'') (hd : ∀ z ∈ O, 0 ≤ d z) :
    IsNearBy d O (η + η') T T'' where
  frame s hs := by
    rw [← sub_add_sub_cancel' (T'.1 s)]
    exact (norm_add_le _ _).trans (add_le_add (h.frame s hs) (h'.frame s hs))
  deriv s hs := by
    rw [← sub_add_sub_cancel' (_root_.deriv T'.1 s)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hd _ hs)).trans ?_
    rw [mul_add]
    exact add_le_add (h.deriv s hs) (h'.deriv s hs)
  potential z hz := by
    rw [← sub_add_sub_cancel' (T'.2 z)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hd _ hz.1)).trans ?_
    rw [mul_add]
    exact add_le_add (h.potential z hz) (h'.potential z hz)

/-- A smaller part, a larger bound, and a scale that is smaller up to a factor. -/
theorem mono (h : IsNearBy d O η T T') (hO : O' ⊆ O) {c : ℝ} (hc : 1 ≤ c) (hη0 : 0 ≤ η)
    (hη : c * η ≤ η') (hd : ∀ z ∈ O', d' z ≤ c * d z) : IsNearBy d' O' η' T T' where
  frame s hs := (h.frame s (hO hs)).trans ((le_mul_of_one_le_left hη0 hc).trans hη)
  deriv s hs := (mul_le_mul_of_nonneg_right (hd s hs) (norm_nonneg _)).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.deriv s (hO hs)) (zero_le_one.trans hc)).trans hη)
  potential z hz := (mul_le_mul_of_nonneg_right (hd z hz.1) (norm_nonneg _)).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.potential z ⟨hO hz.1, hz.2⟩)
      (zero_le_one.trans hc)).trans hη)

theorem union (h : IsNearBy d O η T T') (h' : IsNearBy d O' η T T') : IsNearBy d (O ∪ O') η T T' :=
  ⟨fun s hs => hs.elim (h.frame s) (h'.frame s), fun s hs => hs.elim (h.deriv s) (h'.deriv s),
    fun z hz => hz.1.elim (fun h1 => h.potential z ⟨h1, hz.2⟩) fun h1 => h'.potential z ⟨h1, hz.2⟩⟩

/-- Only the points of the closed half plane matter. -/
theorem mono_inter (h : IsNearBy d O η T T') (hO : O' ∩ upperHalf ⊆ O) {c : ℝ} (hc : 1 ≤ c)
    (hη0 : 0 ≤ η) (hη : c * η ≤ η') (hd : ∀ z ∈ O' ∩ upperHalf, d' z ≤ c * d z) :
    IsNearBy d' O' η' T T' :=
  have h1 := h.mono hO hc hη0 hη hd
  have h2 (s : ℝ) : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
  ⟨fun s hs => h1.frame s ⟨hs, h2 s⟩, fun s hs => h1.deriv s ⟨hs, h2 s⟩,
    fun z hz => h1.potential z ⟨hz, hz.2⟩⟩

/-- Coefficients that agree inside a circle. -/
theorem congr_ball {r : ℝ} (h : IsNearBy d O η T T') (hO : ∀ z ∈ O, ‖z‖ < r)
    (h1 : ∀ s : ℝ, |s| < r → T''.1 s = T'.1 s)
    (h2 : ∀ z ∈ upperHalf, ‖z‖ < r → T''.2 z = T'.2 z) : IsNearBy d O η T T'' := by
  have h3 {s : ℝ} (hs : (s : ℂ) ∈ O) : |s| < r := by simpa using hO s hs
  refine ⟨fun s hs => by rw [h1 s (h3 hs)]; exact h.frame s hs, fun s hs => ?_,
    fun z hz => by rw [h2 z hz.2 (hO z hz.1)]; exact h.potential z hz⟩
  have h4 : T''.1 =ᶠ[nhds s] T'.1 := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const (h3 hs)] with x hx using h1 x hx
  rw [h4.deriv_eq]
  exact h.deriv s hs

end IsNearBy

private theorem contDiff_cutOff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (κ : ℝ) :
    ContDiff ℝ ∞ fun x : X => Real.smoothTransition (‖x‖ / κ - 1) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have h := (contDiffAt_outerCutOff (2 * κ)⁻¹ x).comp x (f := fun x : X => (x, (2 * κ)⁻¹))
    (contDiffAt_id.prodMk contDiffAt_const)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => congrArg _ ?_)
  rw [mul_inv]
  ring

variable [NormedSpace ℝ W]

namespace Coefficients

/-- The coefficients in the coordinate `(z - b) / lam`. -/
def zoom (T : Coefficients V W) (b lam : ℝ) : Coefficients V W :=
  (fun s => T.1 (b + lam * s), fun z => lam • T.2 (b + lam * z))

/-- The coefficients `T` up to the distance `κ` from zero and `T'` beyond the distance `2 * κ`. -/
def cut (κ : ℝ) (T T' : Coefficients V W) : Coefficients V W :=
  (fun s => T.1 s + Real.smoothTransition (|s| / κ - 1) • (T'.1 s - T.1 s),
    fun z => T.2 z + Real.smoothTransition (‖z‖ / κ - 1) • (T'.2 z - T.2 z))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem zoom_zoom (T : Coefficients V W) (b lam b' lam' : ℝ) :
    (T.zoom b lam).zoom b' lam' = T.zoom (b + lam * b') (lam * lam') := by
  refine Prod.ext (funext fun s => congrArg T.1 (by ring)) (funext fun z => ?_)
  show lam' • lam • T.2 _ = (lam * lam') • T.2 _
  rw [smul_smul, mul_comm lam']
  refine congrArg _ (congrArg T.2 ?_)
  push_cast
  ring

variable {κ : ℝ} {T T' : Coefficients V W}

theorem cut_fst_of_le (hκ : 0 < κ) {s : ℝ} (h : |s| ≤ κ) : (cut κ T T').1 s = T.1 s := by
  have h1 := (div_le_one hκ).2 h
  simp [cut, Real.smoothTransition.zero_of_nonpos (x := |s| / κ - 1) (by linarith)]

theorem cut_snd_of_le (hκ : 0 < κ) {z : ℂ} (h : ‖z‖ ≤ κ) : (cut κ T T').2 z = T.2 z := by
  have h1 := (div_le_one hκ).2 h
  simp [cut, Real.smoothTransition.zero_of_nonpos (x := ‖z‖ / κ - 1) (by linarith)]

theorem cut_fst_of_ge (hκ : 0 < κ) {s : ℝ} (h : 2 * κ ≤ |s|) : (cut κ T T').1 s = T'.1 s := by
  have h1 := (le_div_iff₀ hκ).2 h
  simp [cut, Real.smoothTransition.one_of_one_le (x := |s| / κ - 1) (by linarith)]

theorem cut_snd_of_ge (hκ : 0 < κ) {z : ℂ} (h : 2 * κ ≤ ‖z‖) : (cut κ T T').2 z = T'.2 z := by
  have h1 := (le_div_iff₀ hκ).2 h
  simp [cut, Real.smoothTransition.one_of_one_le (x := ‖z‖ / κ - 1) (by linarith)]

theorem contDiff_zoom (hT : ContDiff ℝ ∞ T.1) (b lam : ℝ) : ContDiff ℝ ∞ (T.zoom b lam).1 :=
  hT.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem contDiffOn_zoom (hT : ContDiffOn ℝ ∞ T.2 upperHalf) (b : ℝ) {lam : ℝ} (hl : 0 ≤ lam) :
    ContDiffOn ℝ ∞ (T.zoom b lam).2 upperHalf := by
  refine (hT.comp (f := fun z : ℂ => (b + lam * z : ℂ)) (by fun_prop) fun z hz => ?_).const_smul lam
  show 0 ≤ (b + lam * z : ℂ).im
  simpa using mul_nonneg hl hz

theorem contDiff_cut (hT : ContDiff ℝ ∞ T.1) (hT' : ContDiff ℝ ∞ T'.1) :
    ContDiff ℝ ∞ (cut κ T T').1 :=
  hT.add ((contDiff_cutOff (X := ℝ) κ).smul (hT'.sub hT))

theorem contDiffOn_cut {S : Set ℂ} (hT : ContDiffOn ℝ ∞ T.2 S) (hT' : ContDiffOn ℝ ∞ T'.2 S) :
    ContDiffOn ℝ ∞ (cut κ T T').2 S :=
  hT.add ((contDiff_cutOff (X := ℂ) κ).contDiffOn.smul (hT'.sub hT))

end Coefficients

/-- Other coordinates. -/
theorem IsNearBy.zoom {d : ℂ → ℝ} {O : Set ℂ} {η : ℝ} {T T' : Coefficients V W}
    (h : IsNearBy d O η T T') (b : ℝ) {lam : ℝ} (hl : 0 < lam) :
    IsNearBy (fun z => lam⁻¹ * d (b + lam * z)) {z | (b + lam * z : ℂ) ∈ O} η (T.zoom b lam)
      (T'.zoom b lam) where
  frame s hs := h.frame (b + lam * s) (by push_cast; exact hs)
  deriv s hs := by
    have h1 : ∀ F : ℝ → V, _root_.deriv (fun s => F (b + lam * s)) s =
        lam • _root_.deriv F (b + lam * s) := fun F => by
      rw [deriv_comp_mul_left lam (fun x => F (b + x)) s, deriv_comp_const_add]
    have h2 := h.deriv (b + lam * s) (by push_cast; exact hs)
    push_cast at h2
    refine (Eq.le ?_).trans h2
    rw [Coefficients.zoom, Coefficients.zoom, h1, h1, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hl.le]
    field_simp
  potential z hz := by
    have h1 : (b + lam * z : ℂ) ∈ upperHalf := by
      show 0 ≤ (b + lam * z : ℂ).im
      simpa using mul_nonneg hl.le hz.2
    refine (Eq.le ?_).trans (h.potential _ ⟨hz.1, h1⟩)
    simp only [Coefficients.zoom]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
    field_simp

private theorem exists_norm_deriv_le : ∃ K, 0 ≤ K ∧ ∀ x, |deriv Real.smoothTransition x| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · exact (hK x hx).trans (le_max_left _ _)
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [abs_eq_zero]
    rcases lt_or_ge x (-1) with h | h
    · have h1 : Real.smoothTransition =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds (show x < 0 by linarith)] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [h1.deriv_eq, deriv_const]
    · have h2 : 2 < x := lt_of_not_ge fun h' => hx ⟨h, h'⟩
      have h1 : Real.smoothTransition =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds (show 1 < x by linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [h1.deriv_eq, deriv_const]

/-- The combination of two vectors near a third one. -/
private theorem mul_norm_combo_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b g : V} {c η d : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (ha : c < 1 → d * ‖a - g‖ ≤ η)
    (hb : 0 < c → d * ‖b - g‖ ≤ η) (hd : 0 ≤ d) : d * ‖a + c • (b - a) - g‖ ≤ η := by
  rw [show a + c • (b - a) - g = (1 - c) • (a - g) + c • (b - g) by module]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  rcases h0.eq_or_lt with rfl | h0'
  · simpa using ha zero_lt_one
  rcases h1.eq_or_lt with rfl | h1'
  · simpa using hb zero_lt_one
  · have := ha h1'
    have := hb h0'
    nlinarith

/-- **Cutting.**  Coefficients that are near others on the two sides may be joined. -/
theorem exists_isNearBy_cut : ∃ K : ℝ, 1 ≤ K ∧ ∀ {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℂ → ℝ} {O : Set ℂ} {η κ : ℝ}
    {G T T' : Coefficients V W}, 0 < κ → 0 ≤ η → (∀ z ∈ O, 0 ≤ d z ∧ (‖z‖ ≤ 2 * κ → d z ≤ 4 * κ)) →
    (∀ s : ℝ, (s : ℂ) ∈ O → κ ≤ |s| → |s| ≤ 2 * κ →
      DifferentiableAt ℝ T.1 s ∧ DifferentiableAt ℝ T'.1 s) →
    IsNearBy d (O ∩ {z | ‖z‖ ≤ 2 * κ}) η G T → IsNearBy d (O ∩ {z | κ ≤ ‖z‖}) η G T' →
      IsNearBy d O (K * η) G (Coefficients.cut κ T T') := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_deriv_le
  refine ⟨1 + 8 * K, by linarith, ?_⟩
  intro V W _ _ _ _ d O η κ G T T' hκ hη hd hT h h'
  have hc0 (u : ℝ) : 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg u
  have hc1 (u : ℝ) : Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one u
  have hη' : η ≤ (1 + 8 * K) * η := le_mul_of_one_le_left hη (by linarith)
  have hlt {u : ℝ} (h : Real.smoothTransition (u / κ - 1) < 1) : u ≤ 2 * κ := by
    by_contra h1
    exact h.ne (Real.smoothTransition.one_of_one_le (by
      have := (le_div_iff₀ hκ).2 (not_le.1 h1).le
      linarith))
  have hgt {u : ℝ} (h : 0 < Real.smoothTransition (u / κ - 1)) : κ ≤ u := by
    by_contra h1
    exact h.ne' (Real.smoothTransition.zero_of_nonpos (by
      have := (div_le_one hκ).2 (not_le.1 h1).le
      linarith))
  have hs {s : ℝ} (h : |s| ≤ 2 * κ) : ‖(s : ℂ)‖ ≤ 2 * κ := by simpa using h
  have hs' {s : ℝ} (h : κ ≤ |s|) : κ ≤ ‖(s : ℂ)‖ := by simpa using h
  refine ⟨fun s hO => ?_, fun s hO => ?_, fun z hz => (mul_norm_combo_sub_le (hc0 _) (hc1 _)
    (fun h1 => h.potential z ⟨⟨hz.1, hlt h1⟩, hz.2⟩)
    (fun h1 => h'.potential z ⟨⟨hz.1, hgt h1⟩, hz.2⟩) (hd z hz.1).1).trans hη'⟩
  · exact (one_mul _).symm.trans_le ((mul_norm_combo_sub_le (hc0 _) (hc1 _)
      (fun h1 => (one_mul _).trans_le (h.frame s ⟨hO, hs (hlt h1)⟩))
      (fun h1 => (one_mul _).trans_le (h'.frame s ⟨hO, hs' (hgt h1)⟩)) zero_le_one).trans hη')
  · rcases lt_or_ge |s| κ with h1 | h1
    · have e : (Coefficients.cut κ T T').1 =ᶠ[nhds s] T.1 := by
        filter_upwards [continuous_abs.continuousAt.eventually_lt_const h1] with x hx
        exact Coefficients.cut_fst_of_le hκ hx.le
      rw [e.deriv_eq]
      exact (h.deriv s ⟨hO, hs (by linarith)⟩).trans hη'
    rcases lt_or_ge (2 * κ) |s| with h2 | h2
    · have e : (Coefficients.cut κ T T').1 =ᶠ[nhds s] T'.1 := by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt h2] with x hx
        exact Coefficients.cut_fst_of_ge hκ hx.le
      rw [e.deriv_eq]
      exact (h'.deriv s ⟨hO, hs' h1⟩).trans hη'
    have h3 : HasDerivAt (fun x => Real.smoothTransition (|x| / κ - 1))
        (deriv Real.smoothTransition (|s| / κ - 1) * ((SignType.sign s : ℝ) / κ)) s :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp s
        (((hasDerivAt_abs (abs_pos.1 (hκ.trans_le h1))).div_const κ).sub_const 1)
    have h4 := (hT s hO h1 h2).1.hasDerivAt
    have h5 := h4.add (h3.smul ((hT s hO h1 h2).2.hasDerivAt.sub h4))
    have h6 : deriv (Coefficients.cut κ T T').1 s = _ := h5.deriv
    have hds := hd s hO
    have h7 : |deriv Real.smoothTransition (|s| / κ - 1) * ((SignType.sign s : ℝ) / κ)| ≤
        K / κ := by
      rw [mul_div_assoc', abs_div, abs_of_pos hκ, abs_mul]
      refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans
        ((mul_one _).trans_le (hK _))) hκ.le
      rcases lt_trichotomy s 0 with hs0 | rfl | hs0 <;> simp [*]
    have h8 : ‖T'.1 s - T.1 s‖ ≤ 2 * η := by
      rw [← sub_sub_sub_cancel_right _ _ (G.1 s), two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (h'.frame s ⟨hO, hs' h1⟩) (h.frame s ⟨hO, hs h2⟩))
    have h9 := mul_norm_combo_sub_le (hc0 (|s| / κ - 1)) (hc1 _)
      (fun _ => h.deriv s ⟨hO, hs h2⟩) (fun _ => h'.deriv s ⟨hO, hs' h1⟩) hds.1
    have h10 : d s * (K / κ * (2 * η)) ≤ 8 * K * η := by
      have := mul_le_mul_of_nonneg_right (hds.2 (hs h2)) (show 0 ≤ K / κ * (2 * η) by positivity)
      refine this.trans_eq ?_
      field_simp
      ring
    rw [h6, ← add_assoc, add_sub_right_comm, add_mul, one_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hds.1).trans ?_
    rw [mul_add]
    refine add_le_add h9 (le_trans (mul_le_mul_of_nonneg_left ?_ hds.1) h10)
    rw [norm_smul]
    exact mul_le_mul h7 h8 (norm_nonneg _) (by positivity)

end KnotContact
