/-
The twist detour round a triple point, as an isotopy of tracks.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.TrackHomotopy
import Canon.Lemmas.Diagram.Detour
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Positive
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Turned

/-!
# The detour round a triple point

At a triple point the twist of `Canon.Lemmas.Diagram.Detour` by an angle `θ` turns the top branch
by `θ` and keeps the other two, so its crossings with them get any signs.  The amplitude of the
twist can be switched off continuously, so the twisted family has, up to isotopy relative to the
ends, the track of the family itself.  The same for the family turned upside down turns the bottom
branch.  So a triple point whose middle crossing with the top or the bottom branch is positive is
replaced by one with three positive crossings, and every triple point by one of the former.

## Main definitions

* `FloerLinks.CyclicThird.AvoidsTriples`: no triple point of the projections has signs in a
  given set.

## Main results

* `FloerLinks.CyclicThird.planeDet_twisted`: the crossings at the twisted triple point.
* `FloerLinks.CyclicThird.hasDetour_positive`, `FloerLinks.CyclicThird.hasDetour_half`: the
  detours.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Knot
open Diagram (PlaneDiagram planeDet SameParam vertProj IsTripleTime spaceTwist twistLink)

namespace FloerLinks.CyclicThird

variable {n : ℕ}

/-- Some crossing of the triangle is negative, or the signs are limits of such. -/
def HasNonpositive (tm tb mb : ℝ) : Prop :=
  tm ≤ 0 ∨ tb ≤ 0 ∨ mb ≤ 0

/-- The middle branch crosses both others negatively, or the signs are limits of such. -/
def HasNegativeMiddle (tm _tb mb : ℝ) : Prop :=
  tm ≤ 0 ∧ mb ≤ 0

/-- Otherwise all three crossings are positive. -/
theorem isPositiveSigns_of_not_hasNonpositive {tm tb mb : ℝ} (h : ¬ HasNonpositive tm tb mb) :
    IsPositiveSigns tm tb mb := by
  simp only [HasNonpositive, not_or, not_le] at h
  exact h

/-- The projections of the curves are immersed and at a triple point the signs of the crossings
of top and middle, top and bottom, middle and bottom branch are not in `Bad`. -/
def AvoidsTriplesAt (Bad : ℝ → ℝ → ℝ → Prop) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i t, deriv (fun t => vertProj (γ i t)) t ≠ 0) ∧
    ∀ i j k s t r, vertProj (γ i s) = vertProj (γ j t) →
      vertProj (γ j t) = vertProj (γ k r) →
      γ j t 2 < γ i s 2 → γ k r 2 < γ j t 2 →
      ¬ Bad
        (planeDet (deriv (fun t => vertProj (γ i t)) s) (deriv (fun t => vertProj (γ j t)) t))
        (planeDet (deriv (fun t => vertProj (γ i t)) s) (deriv (fun t => vertProj (γ k t)) r))
        (planeDet (deriv (fun t => vertProj (γ j t)) t) (deriv (fun t => vertProj (γ k t)) r))

/-- At all times from `0` to `1` the projections are immersed and at a triple point the signs of
the crossings of top and middle, top and bottom, middle and bottom branch are not in `Bad`. -/
def AvoidsTriples (Bad : ℝ → ℝ → ℝ → Prop)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ v ∈ Icc (0 : ℝ) 1, AvoidsTriplesAt Bad fun i t => Φ v i t

/-- Near the time `e` there are isotopies that avoid `Bad` and have, up to isotopy relative to the
ends, the tracks of the family. -/
def HasDetour (Bad : ℝ → ℝ → ℝ → Prop)
    (F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (e : ℝ) : Prop :=
  ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
    ∀ h : IsIsotopyPath (F s) (F t) fun w => F (s + (t - s) * smoothStep (1 / 3) (2 / 3) w),
      ∃ (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (h' : IsIsotopyPath (F s) (F t) Φ), AvoidsTriples Bad Φ ∧
          (LinkCobordism.track _ h).IsotopicB (LinkCobordism.track Φ h')

/-- A homotopy of the family near `e`, standing still near the ends, to one that avoids `Bad`. -/
def HasTwistHomotopy (Bad : ℝ → ℝ → ℝ → Prop)
    (F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (e : ℝ) : Prop :=
  ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
    ∃ (H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (σ : ℝ → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ l, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 l q.2) ∧
        (∀ v, v < 1 / 6 → σ v = s ∧ ∀ r, H r v = F s) ∧
        (∀ v, 1 - 1 / 6 < v → σ v = t ∧ ∀ r, H r v = F t) ∧
        H 0 = (fun v => F (σ v)) ∧ AvoidsTriples Bad (H 1)

/-- **Homotopic tracks.** Such a homotopy gives detours. -/
theorem HasTwistHomotopy.hasDetour {Bad : ℝ → ℝ → ℝ → Prop}
    {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e : ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) (h : HasTwistHomotopy Bad F e) :
    HasDetour Bad F e := by
  obtain ⟨δ, hδ, hH⟩ := h
  refine ⟨δ, hδ, fun s t hs hse het ht h => ?_⟩
  obtain ⟨H, σ, hσs, hH, hlo, hhi, e₀, hbad⟩ := hH s t hs hse het ht
  have hp : ∀ r, IsIsotopyPath (F s) (F t) (H r) := fun r =>
    ⟨fun l => (hH l).comp (f := fun p : ℝ × ℝ => ((r, p.1), p.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), 1 / 6, by norm_num,
      fun v hv => (hlo v hv).2 r, fun v hv => (hhi v hv).2 r⟩
  refine ⟨H 1, hp 1, hbad, ?_⟩
  have key := LinkCobordism.isotopic_track_of_homotopic hH (by norm_num : (0 : ℝ) < 1 / 6)
    (fun r r' v hv => by
      rcases hv with hv | hv
      · rw [(hlo v hv).2 r, (hlo v hv).2 r']
      · rw [(hhi v hv).2 r, (hhi v hv).2 r']) 0 1 (hp 0) (hp 1)
  have hp₀ : IsIsotopyPath (F s) (F t) fun v => F (σ v) := e₀ ▸ hp 0
  simp only [e₀] at key
  refine LinkCobordism.IsotopicB.comp (LinkCobordism.isotopicB_track_comp hF
    (contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))) hσs
    (by norm_num : (0 : ℝ) < 1 / 6) (fun v hv => ?_) h hp₀) key
  rcases hv with hv | hv
  · rw [(hlo v hv).1, smoothStep_of_le (by norm_num) (by linarith), mul_zero, add_zero]
  · rw [(hhi v hv).1, smoothStep_of_ge (by norm_num) (by linarith)]
    ring

/-- The velocity of a twisted curve over the centre is rotated by the angle. -/
theorem deriv_vertProj_spaceTwist_centre {κ₁ κ₂ : ℝ → ℝ} {r₁ : ℝ} {U₁ : Set ℝ} (hr₁ : 0 < r₁)
    (hκ₁ : ∀ d, d < r₁ ^ 2 → κ₁ d = 1) (hU₁ : IsOpen U₁) (h1 : ∀ z ∈ U₁, κ₂ z = 1) (θ : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ} (hγ : DifferentiableAt ℝ γ τ)
    (hz : γ τ 2 ∈ U₁) :
    deriv (fun σ => vertProj (Diagram.spaceTwist κ₁ κ₂ θ (vertProj (γ τ)) (γ σ))) τ =
      Diagram.planeRot θ (deriv (fun σ => vertProj (γ σ)) τ) := by
  set c := vertProj (γ τ)
  have hzc : ContinuousAt (fun σ => γ σ 2) τ :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3)) (n := 0)).continuous.continuousAt.comp
      hγ.continuousAt
  have hv : DifferentiableAt ℝ (fun σ => vertProj (γ σ)) τ :=
    (Diagram.vertProjL).differentiableAt.comp τ hγ
  have hd : ContinuousAt (fun σ => Diagram.sqDist c (vertProj (γ σ))) τ := by
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 2) => Diagram.sqDist c q := by
      unfold Diagram.sqDist
      fun_prop
    exact h2.continuousAt.comp hv.continuousAt
  have h3 : Diagram.sqDist c (vertProj (γ τ)) < r₁ ^ 2 := by
    rw [Diagram.sqDist_self]
    positivity
  have h4 : (fun σ => vertProj (Diagram.spaceTwist κ₁ κ₂ θ c (γ σ))) =ᶠ[𝓝 τ]
      fun σ => c + Diagram.planeRot θ (vertProj (γ σ) - c) := by
    filter_upwards [hzc (hU₁.mem_nhds hz), hd.eventually_lt_const h3] with σ hσ hσ'
    rw [Diagram.vertProj_spaceTwist, h1 _ hσ, mul_one]
    ext k
    fin_cases k <;> simp [Diagram.planeTwist, Diagram.planeRot, hκ₁ _ hσ'] <;> ring
  have h5 := Diagram.hasDerivAt_planeShear_planeRot (hv.hasDerivAt.sub_const c) 0 θ
  simp only [Diagram.planeShear_zero] at h5
  exact h4.deriv_eq.trans (h5.const_add c).deriv

/-- A vector can be rotated so that it crosses two others positively, if the first of these
crosses the second so. -/
theorem exists_planeRot_positive {u v w : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h : 0 < planeDet v w) :
    ∃ θ, 0 < planeDet (Diagram.planeRot θ u) v ∧ 0 < planeDet (Diagram.planeRot θ u) w := by
  let z : ℂ := ⟨u 0, u 1⟩
  let d : ℂ := ⟨v 0 - w 0, v 1 - w 1⟩
  have hz : z ≠ 0 := fun hz => hu <| by
    ext i
    fin_cases i
    · exact congrArg Complex.re hz
    · exact congrArg Complex.im hz
  have hd : d ≠ 0 := fun hd => by
    have h0 : v 0 - w 0 = 0 := congrArg Complex.re hd
    have h1 : v 1 - w 1 = 0 := congrArg Complex.im hd
    simp only [Diagram.planeDet, sub_eq_zero.1 h0, sub_eq_zero.1 h1] at h
    linarith [mul_comm (w 0) (w 1)]
  refine ⟨Complex.arg (d / z), ?_⟩
  have hq : 0 < ‖d / z‖ := norm_pos_iff.2 (div_ne_zero hd hz)
  have key := congrArg (fun x => x * z) (Complex.norm_mul_cos_add_sin_mul_I (d / z))
  simp only [div_mul_cancel₀ d hz] at key
  generalize hqd : ‖d / z‖ = q at key hq
  generalize Complex.arg (d / z) = θ at key ⊢
  have h0 : q * (Real.cos θ * u 0 - Real.sin θ * u 1) = v 0 - w 0 := by
    simpa [z, d, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, mul_sub, mul_assoc] using congrArg Complex.re key
  have h1 : q * (Real.sin θ * u 0 + Real.cos θ * u 1) = v 1 - w 1 := by
    simpa [z, d, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, mul_add, mul_assoc, add_comm] using congrArg Complex.im key
  have e : ∀ x : EuclideanSpace ℝ (Fin 2), q * planeDet (Diagram.planeRot θ u) x =
      (v 0 - w 0) * x 1 - (v 1 - w 1) * x 0 := fun x => by
    rw [← h0, ← h1]
    simp [Diagram.planeDet, Diagram.planeRot]
    ring
  constructor
  · refine pos_of_mul_pos_right ?_ hq.le
    rw [e]
    simp only [Diagram.planeDet] at h
    linarith [mul_comm (v 0) (v 1), mul_comm (w 0) (v 1), mul_comm (w 1) (v 0)]
  · refine pos_of_mul_pos_right ?_ hq.le
    rw [e]
    simp only [Diagram.planeDet] at h
    linarith [mul_comm (w 0) (w 1), mul_comm (w 0) (v 1), mul_comm (w 1) (v 0)]

variable {κ₁ κ₂ : ℝ → ℝ} {r₁ : ℝ} {U₁ U₀ : Set ℝ}

/-- The twist by `θ` about a triple point rotates the velocity of the top branch by `θ` and keeps
those of the two others. -/
theorem planeDet_twisted
    {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {e : ℝ} {i j k : Fin n} {s₀ t₀ r₀ : ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hr₁ : 0 < r₁) (hκ₁ : ∀ d, d < r₁ ^ 2 → κ₁ d = 1) (hU₁ : IsOpen U₁) (hU₀ : IsOpen U₀)
    (h1 : ∀ z ∈ U₁, κ₂ z = 1) (h0 : ∀ z ∈ U₀, κ₂ z = 0) (hz₁ : F e i s₀ 2 ∈ U₁)
    (hz₂ : F e j t₀ 2 ∈ U₀) (hz₃ : F e k r₀ 2 ∈ U₀) (θ : ℝ) {l₁ l₂ l₃ : Fin n} {τ₁ τ₂ τ₃ : ℝ}
    (e12 : vertProj (F e l₁ τ₁) = vertProj (F e l₂ τ₂))
    (e23 : vertProj (F e l₂ τ₂) = vertProj (F e l₃ τ₃))
    (hh12 : F e l₂ τ₂ 2 < F e l₁ τ₁ 2) (hh23 : F e l₃ τ₃ 2 < F e l₂ τ₂ 2) :
    let w := fun l τ =>
      deriv (fun τ => vertProj (spaceTwist κ₁ κ₂ θ (vertProj (F e i s₀)) (F e l τ))) τ
    let v := fun l τ => deriv (fun τ => vertProj (F e l τ)) τ
    planeDet (w l₁ τ₁) (w l₂ τ₂) = planeDet (Diagram.planeRot θ (v i s₀)) (v j t₀) ∧
      planeDet (w l₁ τ₁) (w l₃ τ₃) = planeDet (Diagram.planeRot θ (v i s₀)) (v k r₀) ∧
        planeDet (w l₂ τ₂) (w l₃ τ₃) = planeDet (v j t₀) (v k r₀) := by
  intro w v
  have ns : ∀ {l l' : Fin n} {τ τ' : ℝ}, F e l' τ' 2 < F e l τ 2 → ¬ SameParam l l' τ τ' :=
    fun hlt hsp => (ne_of_gt hlt) (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
      (PlaneDiagram.link_apply_eq_of_sameParam (F e) hsp))
  have hx : vertProj (F e l₁ τ₁) = vertProj (F e i s₀) :=
    he.eq_of_triple l₁ l₂ l₃ τ₁ τ₂ τ₃ e12 e23 (ns hh12) (ns hh23) (ns (hh23.trans hh12))
  have hx₂ : vertProj (F e l₂ τ₂) = vertProj (F e i s₀) := e12.symm.trans hx
  have hx₃ : vertProj (F e l₃ τ₃) = vertProj (F e i s₀) := e23.symm.trans hx₂
  -- velocities at parameters that are the same point of the circles
  have hd : ∀ {l m : Fin n} {a b : ℝ}, SameParam l m a b → v m b = v l a := fun {l m a b} h => by
    obtain ⟨rfl, z, hz⟩ := h
    have hper : Function.Periodic (fun τ => vertProj (F e l τ)) (2 * π) := fun τ =>
      congrArg vertProj ((F e).periodic l τ)
    show deriv (fun τ => vertProj (F e l τ)) b = deriv (fun τ => vertProj (F e l τ)) a
    rw [show a = b + z * (2 * π) by linarith]
    exact ((Reidemeister.periodic_deriv hper).int_mul z b).symm
  have hcase : ∀ (l : Fin n) (τ : ℝ), vertProj (F e l τ) = vertProj (F e i s₀) →
      (v l τ = v i s₀ ∧ F e l τ 2 = F e i s₀ 2) ∨
        (v l τ = v j t₀ ∧ F e l τ 2 = F e j t₀ 2) ∨
        (v l τ = v k r₀ ∧ F e l τ 2 = F e k r₀ 2) := by
    intro l τ h
    rcases he.sameParam_of_eq l τ h with h' | h' | h'
    · exact Or.inl ⟨hd h', by rw [PlaneDiagram.link_apply_eq_of_sameParam (F e) h']⟩
    · exact Or.inr (Or.inl ⟨hd h', by rw [PlaneDiagram.link_apply_eq_of_sameParam (F e) h']⟩)
    · exact Or.inr (Or.inr ⟨hd h', by rw [PlaneDiagram.link_apply_eq_of_sameParam (F e) h']⟩)
  obtain ⟨⟨v₁, z₁⟩, ⟨v₂, z₂⟩, ⟨v₃, z₃⟩⟩ : (v l₁ τ₁ = v i s₀ ∧ F e l₁ τ₁ 2 = F e i s₀ 2) ∧
      (v l₂ τ₂ = v j t₀ ∧ F e l₂ τ₂ 2 = F e j t₀ 2) ∧
        (v l₃ τ₃ = v k r₀ ∧ F e l₃ τ₃ 2 = F e k r₀ 2) := by
    rcases hcase l₁ τ₁ hx with c₁ | c₁ | c₁ <;> rcases hcase l₂ τ₂ hx₂ with c₂ | c₂ | c₂ <;>
      rcases hcase l₃ τ₃ hx₃ with c₃ | c₃ | c₃ <;>
        first
          | exact ⟨c₁, c₂, c₃⟩
          | (exfalso; linarith [c₁.2, c₂.2, c₃.2])
  have hcont : ∀ (l : Fin n) (τ : ℝ), ContinuousAt (F e l) τ := fun l τ =>
    ((F e).contDiff l).continuous.continuousAt
  have w₁ : w l₁ τ₁ = Diagram.planeRot θ (v i s₀) := by
    show deriv (fun τ => vertProj (spaceTwist κ₁ κ₂ θ (vertProj (F e i s₀)) (F e l₁ τ))) τ₁ = _
    rw [← hx, deriv_vertProj_spaceTwist_centre hr₁ hκ₁ hU₁ h1 θ
      (((F e).contDiff l₁).differentiable (by simp) τ₁) (z₁ ▸ hz₁), ← v₁]
  have w₂ : w l₂ τ₂ = v j t₀ :=
    (Diagram.deriv_vertProj_spaceTwist_of_mem hU₀ h0 _ _ (hcont l₂ τ₂) (z₂ ▸ hz₂)).trans v₂
  have w₃ : w l₃ τ₃ = v k r₀ :=
    (Diagram.deriv_vertProj_spaceTwist_of_mem hU₀ h0 _ _ (hcont l₃ τ₃) (z₃ ▸ hz₃)).trans v₃
  exact ⟨by rw [w₁, w₂], by rw [w₁, w₃], by rw [w₂, w₃]⟩

/-- **The twist.**  Near a triple time the twist by `θ` is a homotopy to an isotopy whose only
triple point has the top branch rotated by `θ`. -/
theorem hasTwistHomotopy (Bad : ℝ → ℝ → ℝ → Prop)
    (F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    {e : ℝ} {i j k : Fin n} {s₀ t₀ r₀ : ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2) (θ : ℝ)
    (hgood : ¬ Bad
      (planeDet (Diagram.planeRot θ (deriv (fun t => vertProj (F e i t)) s₀))
        (deriv (fun t => vertProj (F e j t)) t₀))
      (planeDet (Diagram.planeRot θ (deriv (fun t => vertProj (F e i t)) s₀))
        (deriv (fun t => vertProj (F e k t)) r₀))
      (planeDet (deriv (fun t => vertProj (F e j t)) t₀)
        (deriv (fun t => vertProj (F e k t)) r₀))) :
    HasTwistHomotopy Bad F e := by
  have hpos₁ := sub_pos.2 h₁₂
  have hpos₂ := sub_pos.2 h₂₃
  set g : ℝ := min (F e i s₀ 2 - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2) / 4 with hg_def
  have hg : 0 < g := by positivity
  have hg₁ : 4 * g ≤ F e i s₀ 2 - F e j t₀ 2 := by
    linarith [min_le_left (F e i s₀ 2 - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2)]
  have hg₂ : 4 * g ≤ F e j t₀ 2 - F e k r₀ 2 := by
    linarith [min_le_right (F e i s₀ 2 - F e j t₀ 2) (F e j t₀ 2 - F e k r₀ 2)]
  obtain ⟨δ, hδ, R, hR, Z, hZ, hZe, htw, hgen⟩ := he.exists_isTwistable F hF hg hg₁ hg₂
  refine ⟨δ, hδ, fun s t hs hse het ht => ?_⟩
  set z₁ : ℝ := F e i s₀ 2
  set U₁ : Set ℝ := Ioo (z₁ - g) (z₁ + g)
  set U₀ : Set ℝ := Iio (z₁ - 2 * g)
  -- the radial and the height profile of the twist
  let κ₁ : ℝ → ℝ := fun d => smoothTransition (((R / 2) ^ 2 - d) / ((R / 2) ^ 2 - (R / 4) ^ 2))
  let κ₂ : ℝ → ℝ := fun z => smoothTransition ((4 * g ^ 2 - (z - z₁) ^ 2) / (3 * g ^ 2))
  have hden : 0 < (R / 2) ^ 2 - (R / 4) ^ 2 := by nlinarith
  have hκ₁s : ContDiff ℝ ∞ κ₁ :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hκ₂s : ContDiff ℝ ∞ κ₂ := smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  have hκ₁_one : ∀ d, d < (R / 4) ^ 2 → κ₁ d = 1 := fun d hd =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ hden]; linarith)
  have hκ₁_zero : ∀ d, (R / 2) ^ 2 ≤ d → κ₁ d = 0 := fun d hd =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  have h1 : ∀ z ∈ U₁, κ₂ z = 1 := fun z hz =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; nlinarith [hz.1, hz.2])
  have h0 : ∀ z ∈ U₀, κ₂ z = 0 := fun z hz =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mem_Iio.1 hz]) (by positivity))
  -- the schedules, standing still near the ends
  let a : ℝ → ℝ := fun v => Diagram.detourBump (2 * v - 1 / 2)
  let σ : ℝ → ℝ := fun v => s + Diagram.detourStep (2 * v - 1 / 2) * (t - s)
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_const.add ((Diagram.contDiff_detourStep.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)
  have has : ContDiff ℝ ∞ a :=
    Diagram.contDiff_detourBump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hlo : ∀ v, v < 1 / 6 → a v = 0 ∧ σ v = s := fun v hv => by
    constructor
    · simp only [a, Diagram.detourBump]
      rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · simp only [σ, Diagram.detourStep]
      rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  have hhi : ∀ v, 1 - 1 / 6 < v → a v = 0 ∧ σ v = t := fun v hv => by
    constructor
    · simp only [a, Diagram.detourBump]
      rw [smoothTransition.zero_of_nonpos
        (show 3 - 3 * (2 * v - 1 / 2) ≤ 0 by linarith), mul_zero]
    · simp only [σ, Diagram.detourStep]
      rw [smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]
  have hσ_mem : ∀ v, |σ v - e| < δ := fun v => by
    have h1 := Diagram.detourStep_nonneg (2 * v - 1 / 2)
    have h2 := Diagram.detourStep_le_one (2 * v - 1 / 2)
    have h3 : s ≤ σ v := by simp only [σ]; nlinarith
    have h4 : σ v ≤ t := by simp only [σ]; nlinarith
    rw [abs_lt]
    constructor <;> linarith
  let H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    fun r v => twistLink hκ₁s hκ₂s (smoothTransition r * (θ * a v)) (Z (σ v)) (F (σ v))
  have hcen : ContDiff ℝ ∞ fun v => Z (σ v) :=
    contDiff_iff_contDiffAt.2 fun v => (hZ _ (hσ_mem v)).comp v hσs.contDiffAt
  have hH : ∀ l, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 l q.2 := fun l => by
    have hv : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.2 := contDiff_snd.comp contDiff_fst
    exact (Diagram.contDiff_spaceTwist hκ₁s hκ₂s).comp
      (((smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
          (contDiff_const.mul (has.comp hv))).prodMk
        ((hcen.comp hv).prodMk ((hF l).comp ((hσs.comp hv).prodMk contDiff_snd))))
  have hoff : ∀ r v, a v = 0 → H r v = F (σ v) := fun r v hv => Link.ext fun l τ => by
    simp only [H, hv, Diagram.twistLink_apply, mul_zero, Diagram.spaceTwist_zero]
  refine ⟨H, σ, hσs, hH,
    fun v hv => ⟨(hlo v hv).2, fun r => by rw [hoff r v (hlo v hv).1, (hlo v hv).2]⟩,
    fun v hv => ⟨(hhi v hv).2, fun r => by rw [hoff r v (hhi v hv).1, (hhi v hv).2]⟩,
    funext fun v => Link.ext fun l τ => by
      simp only [H, smoothTransition.zero, zero_mul, Diagram.twistLink_apply,
        Diagram.spaceTwist_zero], fun v _ => ?_⟩
  · have hu := hσ_mem v
    have himm : ∀ l τ, deriv (fun τ => vertProj (F (σ v) l τ)) τ ≠ 0 := fun l τ => by
      by_cases hue : σ v = e
      · rw [hue]
        exact he.deriv_ne_zero l τ
      · exact (hgen _ hu hue).deriv_ne_zero l τ
    have hM := htw _ hu
    have hmem : ∀ l τ, F (σ v) l τ ∈ range fun q : Fin n × ℝ => F (σ v) q.1 q.2 :=
      fun l τ => ⟨(l, τ), rfl⟩
    refine ⟨fun l τ => Diagram.deriv_vertProj_spaceTwist_ne_zero hκ₁s (r₂ := R / 2) (r₃ := R)
      (by linarith) (by linarith) hκ₁_zero isOpen_Ioo isOpen_Iio h1 h0 _ _
      (((F (σ v)).contDiff l).differentiable (by simp) τ) (hM.loc _ (hmem l τ)) (himm l τ),
      fun l₁ l₂ l₃ τ₁ τ₂ τ₃ hq12 hq23 hh12 hh23 hweak => ?_⟩
    simp only [H, Diagram.twistLink_apply, Diagram.spaceTwist_apply_two] at hh12 hh23
    obtain ⟨e12, e23⟩ := Diagram.vertProj_eq_of_vertProj_spaceTwist_eq (r₂ := R / 2) (r₃ := R)
      (by linarith) (by linarith) hκ₁_zero h1 h0 _ hM
      (hmem l₁ τ₁) (hmem l₂ τ₂) (hmem l₃ τ₃) hq12 hq23 (ne_of_gt hh12) (ne_of_gt hh23)
      (ne_of_gt (hh23.trans hh12))
    by_cases hue : σ v = e
    swap
    · have hne : ∀ {l l' : Fin n} {τ τ' : ℝ}, F (σ v) l' τ' 2 < F (σ v) l τ 2 →
          ¬ SameParam l l' τ τ' := fun hlt hsp => (ne_of_gt hlt)
        (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
          (PlaneDiagram.link_apply_eq_of_sameParam (F (σ v)) hsp))
      rcases (hgen _ hu hue).no_triple l₁ l₂ l₃ τ₁ τ₂ τ₃ e12 e23 with h | h | h
      exacts [hne hh12 h, hne hh23 h, hne (hh23.trans hh12) h]
    have hb : a v = 1 := by
      have hstep : Diagram.detourStep (2 * v - 1 / 2) * (t - s) = e - s := by
        simp only [σ] at hue
        linarith
      refine Diagram.detourBump_eq_one (fun h => ?_) fun h => ?_ <;> rw [h] at hstep <;> linarith
    rw [hue] at e12 e23 hh12 hh23
    obtain ⟨d₁, d₂, d₃⟩ := planeDet_twisted (κ₁ := κ₁) (κ₂ := κ₂) he h₁₂ h₂₃ (r₁ := R / 4)
      (by positivity) hκ₁_one isOpen_Ioo isOpen_Iio h1 h0 ⟨by linarith, by linarith⟩
      (show F e j t₀ 2 ∈ U₀ from mem_Iio.2 (by linarith))
      (show F e k r₀ 2 ∈ U₀ from mem_Iio.2 (by linarith)) θ e12 e23 hh12 hh23
    simp only [H, Diagram.twistLink_apply, hb, hue, hZe, smoothTransition.one, one_mul,
      mul_one] at hweak
    rw [d₁, d₂, d₃] at hweak
    exact hgood hweak

/-- A homotopy for the family turned upside down is one for the family, signs read in the other
order. -/
theorem HasTwistHomotopy.turn {Bad : ℝ → ℝ → ℝ → Prop}
    (hsymm : ∀ x y z, Bad x y z → Bad z y x)
    {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e : ℝ}
    (h : HasTwistHomotopy Bad (fun u => turnLink (F u)) e) : HasTwistHomotopy Bad F e := by
  obtain ⟨δ, hδ, hH⟩ := h
  refine ⟨δ, hδ, fun s t hs hse het ht => ?_⟩
  obtain ⟨H, σ, hσs, hH, hlo, hhi, e₀, hbad⟩ := hH s t hs hse het ht
  refine ⟨fun r v => turnLink (H r v), σ, hσs, fun l => ?_,
    fun v hv => ⟨(hlo v hv).1, fun r =>
      (congrArg turnLink ((hlo v hv).2 r)).trans (turnLink_turnLink (F s))⟩,
    fun v hv => ⟨(hhi v hv).1, fun r =>
      (congrArg turnLink ((hhi v hv).2 r)).trans (turnLink_turnLink (F t))⟩,
    funext fun v => ?_, fun v hv => ⟨fun i t h0 => ?_, fun i j k s t r h₁ h₂ z₁ z₂ hw => ?_⟩⟩
  · simp only [turnLink_apply]
    exact turnOver.contDiff.comp (hH l)
  · exact (congrArg turnLink (congrFun e₀ v)).trans (turnLink_turnLink _)
  · rw [vertProj_turnLink, deriv_reflectPlane_comp] at h0
    exact (hbad v hv).1 i t ((map_eq_zero_iff _ reflectPlane.injective).1 h0)
  · simp only [turnLink_apply, vertProj_turnOver, turnOver_apply_two, neg_lt_neg_iff] at h₁ h₂ z₁ z₂
    rw [planeDet_deriv_turnLink, planeDet_deriv_turnLink, planeDet_deriv_turnLink] at hw
    exact (hbad v hv).2 k j i r t s (reflectPlane.injective h₂).symm
      (reflectPlane.injective h₁).symm z₂ z₁ (hsymm _ _ _ hw)

variable {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e : ℝ}
  {i j k : Fin n} {s₀ t₀ r₀ : ℝ}

/-- **The positive detour.**  Where the middle branch crosses the top or the bottom one positively
there is a detour whose triple points have three positive crossings. -/
theorem hasDetour_positive (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hmid : ¬ HasNegativeMiddle
      (planeDet (deriv (fun t => vertProj (F e i t)) s₀) (deriv (fun t => vertProj (F e j t)) t₀))
      (planeDet (deriv (fun t => vertProj (F e i t)) s₀) (deriv (fun t => vertProj (F e k t)) r₀))
      (planeDet (deriv (fun t => vertProj (F e j t)) t₀)
        (deriv (fun t => vertProj (F e k t)) r₀))) :
    HasDetour HasNonpositive F e := by
  refine HasTwistHomotopy.hasDetour hF ?_
  rcases not_and_or.1 hmid with hm | hm
  · have hd := planeDet_deriv_turnLink (F e) j i t₀ s₀
    obtain ⟨θ, h₁, h₂⟩ := exists_planeRot_positive
      ((isTripleTime_turnLink he).deriv_ne_zero k r₀) (hd ▸ not_le.1 hm)
    refine HasTwistHomotopy.turn (Bad := HasNonpositive)
      (fun x y z h => by simp only [HasNonpositive] at h ⊢; tauto)
      (hasTwistHomotopy _ _ (fun l => ?_)
        (isTripleTime_turnLink he).swap₁₂.swap₂₃.swap₁₂ ?_ ?_ θ ?_)
    · simp only [turnLink_apply]
      exact turnOver.contDiff.comp (hF l)
    · simp only [turnLink_apply, turnOver_apply_two]
      linarith
    · simp only [turnLink_apply, turnOver_apply_two]
      linarith
    · simp only [HasNonpositive, not_or, not_le]
      exact ⟨h₁, h₂, hd ▸ not_le.1 hm⟩
  · obtain ⟨θ, h₁, h₂⟩ := exists_planeRot_positive (he.deriv_ne_zero i s₀) (not_le.1 hm)
    refine hasTwistHomotopy _ F hF he h₁₂ h₂₃ θ ?_
    simp only [HasNonpositive, not_or, not_le]
    exact ⟨h₁, h₂, not_le.1 hm⟩

/-- **The half detour.**  Where the middle branch crosses both others negatively there is a detour
at whose triple points it crosses one of them positively. -/
theorem hasDetour_half (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2)
    (hneg : planeDet (deriv (fun t => vertProj (F e i t)) s₀)
      (deriv (fun t => vertProj (F e j t)) t₀) ≤ 0) :
    HasDetour HasNegativeMiddle F e := by
  have hne := he.transversal i j s₀ t₀ he.eq₁₂ he.not_sameParam₁₂
  refine (hasTwistHomotopy _ F hF he h₁₂ h₂₃ π fun h => ?_).hasDetour hF
  have h' : planeDet (-deriv (fun t => vertProj (F e i t)) s₀)
      (deriv (fun t => vertProj (F e j t)) t₀) ≤ 0 := by
    rw [← Diagram.planeRot_pi]
    exact h.1
  simp only [planeDet, PiLp.neg_apply, neg_mul] at h' hneg hne
  exact hne (by linarith)

end FloerLinks.CyclicThird

end
