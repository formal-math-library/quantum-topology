/-
Cobordisms swept by homotopic movements of parallels.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Cobordism.SmoothFamily.Links
import Canon.Lemmas.Lasagna.CableBraid.Slide.Exchange

/-!
# Homotopies of moving parallels

Close parallels with different offsets at every pass form a link, so a smooth family of movements
of such parallels, still near both ends, gives isotopic link cobordisms.  The links are the mirror
images of the parallels, as the shells of cobordisms need them.  The states of an exchange are
convex in the half width and the turn, so any two paths of states with equal ends are joined by
such a family, whatever the two functions of the parameter are.

## Main definitions

* `Lasagna.CableBraid.Parallels.mirrorLink`: the mirror image of the link of parallels.
* `Lasagna.CableBraid.Exchange.State.mix`: the states between two states.

## Main results

* `Lasagna.CableBraid.Parallels.isotopicB_of_homotopy`: the isotopy.
* `Lasagna.CableBraid.Exchange.State.offset_ne`, `Lasagna.CableBraid.Exchange.State.isClose`.
* `Lasagna.CableBraid.Exchange.isotopicB_of_statePaths`: paths of states with equal ends.
-/

open scoped Manifold ContDiff
open Diagram Set Knot Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid

variable {m : ℕ} {W : Winding m} {n n₀ n₁ : ℕ} {η σ γ : ℝ}

namespace Parallels

/-- The mirror image of the link of parallels. -/
def mirrorLink (P : Parallels W n) (h : P.winding.IsEmbedded) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  (P.winding.link h).mirror

theorem mirrorLink_apply (P : Parallels W n) (h : P.winding.IsEmbedded) (a : Fin n) (θ : ℝ) :
    P.mirrorLink h a θ = mirrorMap (P.winding.curve a θ) := rfl

/-- The mirror image of the mirror image is the parallels. -/
theorem mirror_mirrorLink (P : Parallels W n) (h : P.winding.IsEmbedded) (a : Fin n) (θ : ℝ) :
    (P.mirrorLink h).mirror a θ = P.winding.curve a θ := by
  show mirrorMap (mirrorMap (P.winding.curve a θ)) = _
  ext i
  fin_cases i <;> simp [mirrorMap_apply]

theorem mem_carrier_mirrorLink_iff (P : Parallels W n) (h : P.winding.IsEmbedded)
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (P.mirrorLink h).carrier ↔ ∃ a θ, mirrorMap (P.winding.curve a θ) = x := by
  simp only [Link.carrier, mem_iUnion, mem_range, mirrorLink_apply]

/-- Parallels of one component and directions with equal offsets have the same curves. -/
theorem curve_congr {P Q : Parallels W n} (hc : P.comp = Q.comp) (hd : P.dir = Q.dir)
    (ho : P.offset = Q.offset) : P.winding.curve = Q.winding.curve := by
  obtain ⟨c, d, o, _, _, _⟩ := P
  obtain ⟨c', d', o', _, _, _⟩ := Q
  obtain rfl : c = c' := hc
  obtain rfl : d = d' := hd
  obtain rfl : o = o' := ho
  rfl

/-- Parallels with smoothly varying offsets have smoothly varying mirror images. -/
theorem contDiff_mirror_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Fin n → Fin m} {d : Fin n → ℤˣ} (P : E → Parallels W n) (hc : ∀ p, (P p).comp = c)
    (hd : ∀ p, (P p).dir = d) (ho : ∀ a, ContDiff ℝ ∞ fun p : E × ℝ => (P p.1).offset a p.2)
    (a : Fin n) :
    ContDiff ℝ ∞ fun p : E × ℝ => mirrorMap ((P p.1).winding.curve a p.2) := by
  have hs : ContDiff ℝ ∞ fun p : E × ℝ => ((d a : ℤ) : ℝ) * p.2 :=
    contDiff_const.mul contDiff_snd
  have ho' : ContDiff ℝ ∞ fun p : E × ℝ => (P p.1).offset a (((d a : ℤ) : ℝ) * p.2) :=
    (ho a).comp (f := fun p : E × ℝ => (p.1, ((d a : ℤ) : ℝ) * p.2)) (contDiff_fst.prodMk hs)
  have hq : ContDiff ℝ ∞ fun p : E × ℝ => ((W.radius (c a) (((d a : ℤ) : ℝ) * p.2) +
      ((P p.1).offset a (((d a : ℤ) : ℝ) * p.2)).re,
      W.height (c a) (((d a : ℤ) : ℝ) * p.2) +
        ((P p.1).offset a (((d a : ℤ) : ℝ) * p.2)).im) : ℝ × ℝ) :=
    (((W.contDiff_radius _).comp hs).add (Complex.reCLM.contDiff.comp ho')).prodMk
      (((W.contDiff_height _).comp hs).add (Complex.imCLM.contDiff.comp ho'))
  have ha : ContDiff ℝ ∞ fun p : E × ℝ => ((d a * W.turns (c a) : ℤ) : ℝ) * p.2 :=
    contDiff_const.mul contDiff_snd
  convert mirrorMap.contDiff.comp (contDiff_cyl hq ha) using 1
  funext p
  simp only [Function.comp_apply, Winding.curve, winding, sign, hc, hd]

variable {c : Fin n → Fin m} {d : Fin n → ℤˣ}

/-- **Homotopic movements of close parallels sweep out isotopic cobordisms.** -/
theorem isotopicB_of_homotopy (hW : W.IsWindows η σ γ) (P : ℝ × ℝ → Parallels W n)
    (hc : ∀ p, (P p).comp = c) (hd : ∀ p, (P p).dir = d)
    (ho : ∀ a, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (P p.1).offset a p.2)
    (hclose : ∀ p, (P p).IsClose σ γ)
    (hne : ∀ p a b τ, c a = c b → a ≠ b → (P p).offset a τ ≠ (P p).offset b τ)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ r, ∀ t < ε, (P (r, t)).offset = (P (0, 0)).offset)
    (h1 : ∀ r, ∀ t > 1 - ε, (P (r, t)).offset = (P (0, 1)).offset)
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (e₀ : Fin n ≃ Fin n₀) (e₁ : Fin n ≃ Fin n₁)
    (hL₀ : ∀ a θ, mirrorMap ((P (0, 0)).winding.curve a θ) = L₀ (e₀ a) θ)
    (hL₁ : ∀ a θ, mirrorMap ((P (0, 1)).winding.curve a θ) = L₁ (e₁ a) θ)
    (S S' : LinkCobordism L₀ L₁)
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ ∃ a θ, mirrorMap ((P (0, t)).winding.curve a θ) = x)
    (hS' : ∀ x t, (x, t) ∈ S'.carrier ↔ ∃ a θ, mirrorMap ((P (1, t)).winding.curve a θ) = x) :
    S.IsotopicB S' := by
  have hemb : ∀ p, (P p).winding.IsEmbedded := fun p =>
    Parallels.isEmbedded (hclose p) hW fun a b τ e hab => hne p a b τ (by rwa [← hc p]) hab
  let Φ : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    fun r t => (P (r, t)).mirrorLink (hemb _)
  have heq : ∀ {p q}, (P p).offset = (P q).offset →
      (P p).mirrorLink (hemb p) = (P q).mirrorLink (hemb q) := fun {p q} h =>
    Link.ext fun a θ => by
      rw [mirrorLink_apply, mirrorLink_apply,
        curve_congr ((hc p).trans (hc q).symm) ((hd p).trans (hd q).symm) h]
  refine LinkCobordism.isotopicB_of_linkHomotopy Φ
    (fun a => contDiff_mirror_curve P hc hd ho a) hε (fun r t ht => heq (h0 r t ht))
    (fun r t ht => heq (h1 r t ht)) e₀ e₁ hL₀ hL₁ S S' ?_ ?_
  · exact fun x t => (hS x t).trans (mem_carrier_mirrorLink_iff _ (hemb _)).symm
  · exact fun x t => (hS' x t).trans (mem_carrier_mirrorLink_iff _ (hemb _)).symm

end Parallels

namespace Exchange

variable {X : Exchange W n}

namespace State

/-- The offsets of a state differ at every pass. -/
theorem offset_ne (Y : X.State) {a b : Fin n} {τ : ℝ} (hc : X.comp a = X.comp b) (hne : a ≠ b) :
    Y.offset a τ ≠ Y.offset b τ := by
  have key : Y.offset X.fst τ ≠ Y.offset X.snd τ := fun h => by
    rw [Y.offset_fst, Y.offset_snd] at h
    have h0 : (2 * Y.width τ) • X.turnPoint (Y.turn τ) = 0 := by
      rw [mul_smul, two_smul]
      linear_combination h
    exact X.turnPoint_ne_zero _ ((smul_eq_zero.1 h0).resolve_left
      (mul_ne_zero two_ne_zero (Y.width_pos τ).ne'))
  intro he
  obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Y.eq_of_re_offset_eq hc hne (congrArg Complex.re he)
  exacts [key he, key he.symm]

theorem norm_turnPoint_le {s : ℝ} (hs : |s| ≤ 1) : ‖X.turnPoint s‖ ≤ 1 := by
  have h1 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
  have hl : X.liftSign ^ 2 = 1 := by rw [← sq_abs, X.abs_liftSign, one_pow]
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  show s * s + X.liftSign * (1 - s ^ 2) * (X.liftSign * (1 - s ^ 2)) ≤ 1
  rw [show X.liftSign * (1 - s ^ 2) * (X.liftSign * (1 - s ^ 2)) =
    X.liftSign ^ 2 * (1 - s ^ 2) ^ 2 by ring, hl]
  nlinarith [sq_nonneg s]

/-- States are close if the levels are. -/
theorem isClose (Y : X.State) (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2) :
    Y.parallels.IsClose σ γ := by
  have key : ∀ a τ, ∃ b, ‖Y.offset a τ‖ ≤ |X.level b| := by
    intro a τ
    by_cases ha : a = X.fst ∨ a = X.snd
    · have hv : ‖Y.width τ • X.turnPoint (Y.turn τ)‖ ≤ X.half := by
        rw [norm_smul, Real.norm_of_nonneg (Y.width_pos τ).le]
        exact (mul_le_of_le_one_right (Y.width_pos τ).le
          (norm_turnPoint_le (Y.abs_turn_le τ))).trans (Y.width_le τ)
      have hle : ‖Y.offset a τ‖ ≤ |X.centre| + X.half := by
        rcases ha with rfl | rfl
        · rw [Y.offset_fst]
          exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
        · rw [Y.offset_snd]
          exact (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
      rcases le_total 0 X.centre with hc | hc
      · exact ⟨X.snd, hle.trans (by rw [X.level_snd, abs_of_nonneg hc]; exact le_abs_self _)⟩
      · refine ⟨X.fst, hle.trans ?_⟩
        rw [X.level_fst, abs_of_nonpos hc]
        exact le_trans (by linarith) (neg_le_abs _)
    · rw [not_or] at ha
      exact ⟨a, by rw [Y.offset_of_ne ha.1 ha.2, Complex.norm_real, Real.norm_eq_abs]⟩
  refine ⟨fun a τ => ?_, fun a τ => ?_⟩ <;> obtain ⟨b, hb⟩ := key a τ
  · exact hb.trans_lt (hX b).1
  · exact hb.trans_lt (hX b).2

/-- The states between two states. -/
def mix (r : ℝ) (Y Y' : X.State) : X.State where
  width τ := Y.width τ + Real.smoothTransition r * (Y'.width τ - Y.width τ)
  turn τ := Y.turn τ + Real.smoothTransition r * (Y'.turn τ - Y.turn τ)
  width_pos τ := by
    have h0 := Real.smoothTransition.nonneg r
    have h1 := Real.smoothTransition.le_one r
    exact lt_of_lt_of_le (lt_min (Y.width_pos τ) (Y'.width_pos τ))
      (by nlinarith [min_le_left (Y.width τ) (Y'.width τ), min_le_right (Y.width τ) (Y'.width τ)])
  width_le τ := by
    have h0 := Real.smoothTransition.nonneg r
    have h1 := Real.smoothTransition.le_one r
    nlinarith [Y.width_le τ, Y'.width_le τ]
  abs_turn_le τ := by
    have h0 := Real.smoothTransition.nonneg r
    have h1 := Real.smoothTransition.le_one r
    have h2 := abs_le.1 (Y.abs_turn_le τ)
    have h3 := abs_le.1 (Y'.abs_turn_le τ)
    rw [abs_le]
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
  contDiff_width := Y.contDiff_width.add
    (contDiff_const.mul (Y'.contDiff_width.sub Y.contDiff_width))
  contDiff_turn := Y.contDiff_turn.add
    (contDiff_const.mul (Y'.contDiff_turn.sub Y.contDiff_turn))
  periodic_width τ := by simp only [Y.periodic_width τ, Y'.periodic_width τ]
  periodic_turn τ := by simp only [Y.periodic_turn τ, Y'.periodic_turn τ]

/-- States with equal widths and turns have equal offsets. -/
theorem offset_congr {Y Y' : X.State} (hw : Y.width = Y'.width) (ht : Y.turn = Y'.turn) :
    Y.offset = Y'.offset := by
  funext a τ
  simp only [offset, hw, ht]

/-- Offsets of smoothly varying states vary smoothly. -/
theorem contDiff_offset_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : E → X.State) (hw : ContDiff ℝ ∞ fun p : E × ℝ => (Y p.1).width p.2)
    (ht : ContDiff ℝ ∞ fun p : E × ℝ => (Y p.1).turn p.2) (a : Fin n) :
    ContDiff ℝ ∞ fun p : E × ℝ => (Y p.1).offset a p.2 := by
  have h : ContDiff ℝ ∞ fun p : E × ℝ => (Y p.1).width p.2 • X.turnPoint ((Y p.1).turn p.2) :=
    hw.smul (X.contDiff_turnPoint.comp ht)
  show ContDiff ℝ ∞ fun p : E × ℝ => (Y p.1).offset a p.2
  unfold offset
  split_ifs
  exacts [contDiff_const.add h, contDiff_const.sub h, contDiff_const]

/-- Mixtures of smoothly varying states vary smoothly. -/
theorem contDiff_mix {Y Y' : ℝ → X.State}
    (hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y p.1).width p.2)
    (ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y p.1).turn p.2)
    (hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y' p.1).width p.2)
    (ht' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y' p.1).turn p.2) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (mix p.1.1 (Y p.1.2) (Y' p.1.2)).width p.2) ∧
      ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (mix p.1.1 (Y p.1.2) (Y' p.1.2)).turn p.2) := by
  have hr : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => Real.smoothTransition p.1.1 :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hq : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨(hw.comp hq).add (hr.mul ((hw'.comp hq).sub (hw.comp hq))),
    (ht.comp hq).add (hr.mul ((ht'.comp hq).sub (ht.comp hq)))⟩

theorem offset_mix_zero (Y Y' : X.State) : (mix 0 Y Y').offset = Y.offset :=
  offset_congr (funext fun τ => by simp [mix]) (funext fun τ => by simp [mix])

theorem offset_mix_one (Y Y' : X.State) : (mix 1 Y Y').offset = Y'.offset :=
  offset_congr (funext fun τ => by simp [mix]) (funext fun τ => by simp [mix])

theorem offset_mix_self (r : ℝ) {Y Y' : X.State} (hw : Y'.width = Y.width)
    (ht : Y'.turn = Y.turn) : (mix r Y Y').offset = Y.offset :=
  offset_congr (funext fun τ => by simp [mix, hw]) (funext fun τ => by simp [mix, ht])

end State

/-- **Paths of states with equal ends sweep out isotopic cobordisms.** -/
theorem isotopicB_of_statePaths (hW : W.IsWindows η σ γ)
    (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2) (Y Y' : ℝ → X.State)
    (hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y p.1).width p.2)
    (ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y p.1).turn p.2)
    (hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y' p.1).width p.2)
    (ht' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Y' p.1).turn p.2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t < ε, Y t = Y 0 ∧ Y' t = Y 0) (h1 : ∀ t > 1 - ε, Y t = Y 1 ∧ Y' t = Y 1)
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (e₀ : Fin n ≃ Fin n₀) (e₁ : Fin n ≃ Fin n₁)
    (hL₀ : ∀ a θ, mirrorMap ((Y 0).parallels.winding.curve a θ) = L₀ (e₀ a) θ)
    (hL₁ : ∀ a θ, mirrorMap ((Y 1).parallels.winding.curve a θ) = L₁ (e₁ a) θ)
    (S S' : LinkCobordism L₀ L₁)
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ ∃ a θ, mirrorMap ((Y t).parallels.winding.curve a θ) = x)
    (hS' : ∀ x t, (x, t) ∈ S'.carrier ↔
      ∃ a θ, mirrorMap ((Y' t).parallels.winding.curve a θ) = x) :
    S.IsotopicB S' := by
  obtain ⟨hmw, hmt⟩ := State.contDiff_mix hw ht hw' ht'
  let Z : ℝ × ℝ → X.State := fun p => State.mix p.1 (Y p.2) (Y' p.2)
  have hcurve : ∀ r t (V : X.State), (Z (r, t)).offset = V.offset →
      (Z (r, t)).parallels.winding.curve = V.parallels.winding.curve := fun r t V h =>
    Parallels.curve_congr rfl rfl h
  have hb : ∀ r, ∀ t < ε, (Z (r, t)).offset = (Y 0).offset := fun r t ht₀ => by
    simp only [Z, (h0 t ht₀).1, (h0 t ht₀).2]
    exact State.offset_mix_self r rfl rfl
  have he : ∀ r, ∀ t > 1 - ε, (Z (r, t)).offset = (Y 1).offset := fun r t ht₁ => by
    simp only [Z, (h1 t ht₁).1, (h1 t ht₁).2]
    exact State.offset_mix_self r rfl rfl
  refine Parallels.isotopicB_of_homotopy hW (fun p => (Z p).parallels) (c := X.comp) (d := X.dir)
    (fun _ => rfl) (fun _ => rfl) (State.contDiff_offset_family Z hmw hmt)
    (fun p => (Z p).isClose hX) (fun p a b τ hc hne => (Z p).offset_ne hc hne) hε
    (fun r t ht₀ => (hb r t ht₀).trans (hb 0 0 hε).symm)
    (fun r t ht₁ => (he r t ht₁).trans (he 0 1 (by linarith)).symm) e₀ e₁ ?_ ?_ S S' ?_ ?_
  · intro a θ
    rw [hcurve 0 0 _ (State.offset_mix_zero _ _), hL₀]
  · intro a θ
    rw [hcurve 0 1 _ (State.offset_mix_zero _ _), hL₁]
  · intro x t
    rw [hcurve 0 t _ (State.offset_mix_zero _ _), hS]
  · intro x t
    rw [hcurve 1 t _ (State.offset_mix_one _ _), hS']

end Exchange

end Lasagna.CableBraid

end
