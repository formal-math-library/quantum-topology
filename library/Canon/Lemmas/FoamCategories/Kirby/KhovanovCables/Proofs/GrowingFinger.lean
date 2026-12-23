/-
Fingers that grow round a component of a link.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerFamily
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy

/-!
# Growing fingers

Between the parallels of a cable a thin finger is born and grows once round the core of a component,
until it closes up to two further parallels.  The cobordism swept out is isotopic to that of a
finger that is born at all angles at once.

## Main definitions

* `FoamCat.KirbyColour.IsGrowth r g`: the squared half width `g` of a growing finger.
* `FoamCat.KirbyColour.growthHeight r g`: the fingers between this one and that which is born at all
  angles at once.

## Main results

* `FoamCat.KirbyColour.IsGrowth.isFinger`: they form a family of links.
* `FoamCat.KirbyColour.IsGrowth.exists_isotopicB`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

/-- **A growing finger**: its squared half width at a time and an angle does not decrease in time,
has regular zeros, is negative at the time `0` and has the value `r ^ 2` at the time `1`. -/
structure IsGrowth (r : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  periodic : ∀ t θ, g (t, θ + 2 * Real.pi) = g (t, θ)
  monotone : ∀ θ, Monotone fun t => g (t, θ)
  neg : ∀ θ, g (0, θ) < 0
  eq_sq : ∀ t ≥ 1, ∀ θ, g (t, θ) = r ^ 2
  regular : ∀ p, g p = 0 → fderiv ℝ g p ≠ 0

/-- The squared half widths of the fingers between the growing finger, for `u = 0`, and the finger
that is born at all angles at once, for `u = 1`. -/
def growthHeight (r : ℝ) (g : ℝ × ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (1 - Real.smoothTransition p.1.1) * g (p.1.2, p.2) +
    Real.smoothTransition p.1.1 * (r ^ 2 * (2 * p.1.2 - 1))

/-- The parameters of these fingers. -/
def growthDomain : Set (ℝ × ℝ) := {q | q.2 < 2}

@[simp]
theorem growthHeight_zero (r : ℝ) (g : ℝ × ℝ → ℝ) (t θ : ℝ) :
    growthHeight r g ((0, t), θ) = g (t, θ) := by
  simp [growthHeight]

/-- A finger of negative squared half width is empty. -/
theorem mem_fingerSet_of_neg {n : ℕ} {m : Fin n → ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {i : Fin n}
    {y : Parallel m → ℝ} {v : ℝ → ℝ} (hv : ∀ θ, v θ < 0) {p : R3} :
    p ∈ fingerSet T i y v ↔ ∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (y a : ℂ)) = p :=
  or_iff_left fun ⟨θ, _, hx, _⟩ => (hv θ).not_ge (hx ▸ sq_nonneg _)

namespace IsGrowth

variable {r : ℝ} {g : ℝ × ℝ → ℝ} (hg : IsGrowth r g)
include hg

theorem contDiff_growthHeight : ContDiff ℝ ∞ (growthHeight r g) := by
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => Real.smoothTransition p.1.1 :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => p.1.2 := contDiff_snd.comp contDiff_fst
  exact ((contDiff_const.sub h1).mul (hg.contDiff.comp (h2.prodMk contDiff_snd))).add
    (h1.mul (contDiff_const.mul ((contDiff_const.mul h2).sub contDiff_const)))

/-- The differential in the time and the angle. -/
theorem fderiv_growthHeight (u t θ b s : ℝ) :
    fderiv ℝ (growthHeight r g) ((u, t), θ) ((0, b), s) =
      (1 - Real.smoothTransition u) * fderiv ℝ g (t, θ) (b, s) +
        Real.smoothTransition u * (r ^ 2 * (2 * b)) := by
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, θ) :=
    hasFDerivAt_snd
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, θ) :=
    hasFDerivAt_fst
  have h1 := ((hg.contDiff_growthHeight.differentiable (by simp) ((u, t), θ)).hasFDerivAt).comp
    (t, θ) (((hasFDerivAt_const u (t, θ)).prodMk hf).prodMk hs)
  have h2 := ((hg.contDiff.differentiable (by simp) (t, θ)).hasFDerivAt.const_mul
    (1 - Real.smoothTransition u)).add (((((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul
      (r ^ 2)).const_mul (Real.smoothTransition u) |>.hasFDerivAt.comp (t, θ) hf)
  have h3 := DFunLike.congr_fun (h1.unique h2) (b, s)
  simp at h3
  rw [h3]
  ring

/-- It does not decrease in time. -/
theorem fderiv_nonneg (t θ : ℝ) : 0 ≤ fderiv ℝ g (t, θ) (1, 0) := by
  have h := ((hg.contDiff.differentiable (by simp) (t, θ)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  exact (h.deriv ▸ (hg.monotone θ).deriv_nonneg : _)

theorem le_sq (t θ : ℝ) : g (t, θ) ≤ r ^ 2 :=
  (hg.monotone θ (le_max_left t 1)).trans_eq (hg.eq_sq _ (le_max_right t 1) θ)

theorem sq_pos : 0 < r ^ 2 := by
  refine (sq_nonneg r).lt_of_ne fun h => hg.regular (2, 0) (by rw [hg.eq_sq 2 one_le_two, ← h]) ?_
  have : g =ᶠ[𝓝 (2, 0)] fun _ => r ^ 2 := by
    filter_upwards [continuous_fst.continuousAt.eventually_const_lt
      (show (1 : ℝ) < ((2, 0) : ℝ × ℝ).1 from one_lt_two)] with p hp
    exact hg.eq_sq p.1 hp.le p.2
  rw [this.fderiv_eq, fderiv_const_apply]

/-- The zeros of the squared half widths are regular. -/
theorem exists_fderiv_ne_zero {u t θ : ℝ} (h0 : growthHeight r g ((u, t), θ) = 0) :
    ∃ b s : ℝ, fderiv ℝ (growthHeight r g) ((u, t), θ) ((0, b), s) ≠ 0 := by
  rcases (Real.smoothTransition.nonneg u).eq_or_lt with hu | hu
  · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g (t, θ) v ≠ 0 := by
      by_contra! hall
      exact hg.regular (t, θ) (by simpa [growthHeight, ← hu] using h0)
        (ContinuousLinearMap.ext hall)
    refine ⟨v.1, v.2, ?_⟩
    rw [hg.fderiv_growthHeight, ← hu]
    simpa using hv
  · refine ⟨1, 0, ?_⟩
    rw [hg.fderiv_growthHeight]
    have h1 := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one u)) (hg.fderiv_nonneg t θ)
    have h2 := mul_pos hu (mul_pos hg.sq_pos (mul_pos two_pos one_pos))
    linarith

theorem growthHeight_le {q : ℝ × ℝ} (hq : q ∈ growthDomain) (θ : ℝ) :
    growthHeight r g (q, θ) ≤ 3 * r ^ 2 := by
  have h1 := hg.le_sq q.2 θ
  have h2 := Real.smoothTransition.nonneg q.1
  have h3 := Real.smoothTransition.le_one q.1
  have h4 := hg.sq_pos
  have h5 : r ^ 2 * (2 * q.2 - 1) ≤ 3 * r ^ 2 := by
    have : q.2 < 2 := hq
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : r ^ 2 ≤ 3 * r ^ 2))
    (sub_nonneg.2 h3)
  have h7 := mul_le_mul_of_nonneg_left h5 h2
  show (1 - Real.smoothTransition q.1) * g (q.2, θ) +
    Real.smoothTransition q.1 * (r ^ 2 * (2 * q.2 - 1)) ≤ _
  linarith

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {y : Parallel m → ℝ}

/-- **The growing finger is a family of links.** -/
theorem isFinger (hy : ArePlaces y) (hr : 3 * r ^ 2 < (Real.pi / 2) ^ 2)
    (hyr : ∀ l, 3 * r ^ 2 < Real.arctan (y ⟨i, l⟩) ^ 2) :
    IsFinger growthDomain i (fun _ : ℝ × ℝ => y) (growthHeight r g) where
  isOpen := isOpen_Iio.preimage continuous_snd
  contDiff_place _ := contDiff_const
  contDiff := hg.contDiff_growthHeight
  periodic q θ := by simp only [growthHeight, hg.periodic]
  arePlaces _ _ := hy
  lt _ hq θ := (hg.growthHeight_le hq θ).trans_lt hr
  apart _ hq θ l := (hg.growthHeight_le hq θ).trans_lt (hyr l)
  regular q _ θ h0 e := by
    obtain ⟨b, s, h⟩ := hg.exists_fderiv_ne_zero h0
    exact h (DFunLike.congr_fun e _)

section Path

variable (hy : ArePlaces y) (hr : 3 * r ^ 2 < (Real.pi / 2) ^ 2)
  (hyr : ∀ l, 3 * r ^ 2 < Real.arctan (y ⟨i, l⟩) ^ 2)
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)

/-- Paths that move in time where they pass critical fingers are transversal. -/
theorem isTransversal {b h : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hh : ContDiff ℝ ∞ h)
    (hrest : ∃ ε > 0, (∀ t < ε, (b t, h t) = (b 0, h 0)) ∧ ∀ t > 1 - ε, (b t, h t) = (b 1, h 1))
    (hD : ∀ t, h t < 2)
    (hkey : ∀ t θ, growthHeight r g ((b t, h t), θ) = 0 → deriv b t = 0 ∧ deriv h t ≠ 0 ∨
      fderiv ℝ (growthHeight r g) ((b t, h t), θ) (0, 1) ≠ 0) :
    ((hg.isFinger hy hr hyr).family T).IsTransversal fun t => (b t, h t) := by
  refine (hg.isFinger hy hr hyr).isTransversal T (hb.prodMk hh) hrest hD fun t θ h0 => ?_
  rcases hkey t θ h0 with ⟨h1, h2⟩ | h1
  · obtain ⟨a, s, hs⟩ := hg.exists_fderiv_ne_zero h0
    refine ⟨(a / deriv h t, s), ?_⟩
    have e : deriv (fun t => (b t, h t)) t = (0, deriv h t) := by
      rw [((hb.differentiable (by simp) t).hasDerivAt.prodMk
        (hh.differentiable (by simp) t).hasDerivAt).deriv, h1]
    rw [e]
    simpa [h2] using hs
  · exact ⟨(0, 1), by simpa using h1⟩

/-- A function that is `1` on `[ε, 1 - ε]` and `0` near `0` and `1`. -/
def _root_.FoamCat.KirbyColour.middleBump (ε t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t / ε - 1) * Real.smoothTransition (2 * (1 - t) / ε - 1)

omit hg in
theorem _root_.FoamCat.KirbyColour.contDiff_middleBump (ε : ℝ) : ContDiff ℝ ∞ (middleBump ε) :=
  (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (((contDiff_const.mul (contDiff_const.sub
        contDiff_id)).div_const _).sub contDiff_const))

omit hg in
theorem _root_.FoamCat.KirbyColour.middleBump_eq_one {ε t : ℝ} (hε : 0 < ε) (h : ε ≤ t)
    (h' : t ≤ 1 - ε) : middleBump ε t = 1 := by
  have h1 : 1 ≤ 2 * t / ε - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
  have h2 : 1 ≤ 2 * (1 - t) / ε - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
  simp [middleBump, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

omit hg in
theorem _root_.FoamCat.KirbyColour.middleBump_eq_zero {ε t : ℝ} (hε : 0 < ε)
    (h : t ≤ ε / 2 ∨ 1 - ε / 2 ≤ t) : middleBump ε t = 0 := by
  rcases h with h | h
  · have h1 : 2 * t / ε - 1 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hε]; linarith
    simp [middleBump, Real.smoothTransition.zero_of_nonpos h1]
  · have h1 : 2 * (1 - t) / ε - 1 ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hε]; linarith
    simp [middleBump, Real.smoothTransition.zero_of_nonpos h1]

/-- **Homotopies of growing fingers**: between two monotone times, the first of which may belong to
the growing finger itself, for `c = 0`. -/
theorem exists_isotopicB_of_times {c : ℝ} {h₀ h₁ : ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀)
    (hh₁ : ContDiff ℝ ∞ h₁) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (h00 : ∀ t ≤ ε, h₀ t = 0)
    (h01 : ∀ t ≥ 1 - ε, h₀ t = 1) (h10 : ∀ t ≤ ε, h₁ t = 0) (h11 : ∀ t ≥ 1 - ε, h₁ t = 1)
    (hm₀ : ∀ t, h₀ t ≤ 1) (hm₁ : ∀ t, h₁ t ≤ 1)
    (hkey : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo ε (1 - ε), ∀ θ,
      growthHeight r g (((1 - u) * c + u, (1 - u) * h₀ t + u * h₁ t), θ) = 0 →
        (1 - u) * deriv h₀ t + u * deriv h₁ t ≠ 0 ∨
        fderiv ℝ (growthHeight r g) (((1 - u) * c + u, (1 - u) * h₀ t + u * h₁ t), θ) (0, 1) ≠ 0)
    {A B : SpaceLink} {S : Knot.LinkCobordism A.2 B.2}
    (hS : ((hg.isFinger hy hr hyr).family T).IsPathCobordism
      (fun t => (c * middleBump ε t, h₀ t)) S) :
    ∃ S' : Knot.LinkCobordism A.2 B.2, S.IsotopicB S' ∧
      ((hg.isFinger hy hr hyr).family T).IsPathCobordism (fun t => (middleBump ε t, h₁ t)) S' := by
  set W := (hg.isFinger hy hr hyr).family T
  let b := middleBump ε
  let H : ℝ → ℝ → ℝ × ℝ := fun u t => (((1 - u) * c + u) * b t, (1 - u) * h₀ t + u * h₁ t)
  have hb : ContDiff ℝ ∞ b := contDiff_middleBump ε
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2 :=
    ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add contDiff_fst).mul
      (hb.comp contDiff_snd)).prodMk (((contDiff_const.sub contDiff_fst).mul
        (hh₀.comp contDiff_snd)).add (contDiff_fst.mul (hh₁.comp contDiff_snd)))
  have hends : ∀ u t, (t < ε / 2 → H u t = H 0 0) ∧ (1 - ε / 2 < t → H u t = H 0 1) := by
    refine fun u t => ⟨fun h => ?_, fun h => ?_⟩
    · simp only [H, b, middleBump_eq_zero hε (.inl h.le), h00 t (by linarith), h10 t (by linarith),
        h00 0 hε.le, middleBump_eq_zero hε (.inl (half_pos hε).le)]
      simp
    · simp only [H, b, middleBump_eq_zero hε (.inr h.le), h01 t (by linarith), h11 t (by linarith),
        h01 1 (by linarith), middleBump_eq_zero hε (.inr (by linarith : 1 - ε / 2 ≤ 1))]
      simp
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, W.IsTransversal (H u) := by
    intro u hu
    refine hg.isTransversal hy hr hyr T (contDiff_const.mul hb)
      ((contDiff_const.mul hh₀).add (contDiff_const.mul hh₁)) ⟨ε / 2, half_pos hε, fun t ht => ?_,
        fun t ht => ?_⟩ (fun t => ?_) fun t θ h0 => ?_
    · exact ((hends u t).1 ht).trans ((hends u 0).1 (half_pos hε)).symm
    · exact ((hends u t).2 ht).trans ((hends u 1).2 (by linarith)).symm
    · have h3 := mul_le_mul_of_nonneg_left (hm₀ t) (sub_nonneg.2 hu.2)
      have h4 := mul_le_mul_of_nonneg_left (hm₁ t) hu.1
      linarith
    · have hsq := hg.sq_pos
      have hle : ∀ v : ℝ, 0 ≤ 1 - Real.smoothTransition v ∧ 0 ≤ Real.smoothTransition v := fun v =>
        ⟨sub_nonneg.2 (Real.smoothTransition.le_one v), Real.smoothTransition.nonneg v⟩
      rcases le_or_gt t ε with h1 | h1
      · -- no finger yet
        exfalso
        simp only [h00 t h1, h10 t h1, mul_zero, add_zero, growthHeight] at h0
        have h2 := hg.neg θ
        obtain ⟨h3, h4⟩ := hle (((1 - u) * c + u) * b t)
        rcases h4.eq_or_lt with h5 | h5
        · rw [← h5] at h0
          linarith
        · linarith [mul_nonpos_of_nonneg_of_nonpos h3 h2.le, mul_pos h5 hsq]
      rcases le_or_gt (1 - ε) t with h2 | h2
      · exfalso
        have e : (1 - u) * h₀ t + u * h₁ t = 1 := by rw [h01 t h2, h11 t h2]; ring
        simp only [e, growthHeight, hg.eq_sq 1 le_rfl] at h0
        linarith
      have hbt : deriv (fun t => ((1 - u) * c + u) * b t) t = 0 := by
        have : (fun t => ((1 - u) * c + u) * b t) =ᶠ[𝓝 t] fun _ => (1 - u) * c + u := by
          filter_upwards [Ioo_mem_nhds h1 h2] with s hs
          rw [show b s = 1 from middleBump_eq_one hε hs.1.le hs.2.le, mul_one]
        rw [this.deriv_eq, deriv_const]
      have hdt : deriv (fun t => (1 - u) * h₀ t + u * h₁ t) t =
          (1 - u) * deriv h₀ t + u * deriv h₁ t :=
        (((hh₀.differentiable (by simp) t).hasDerivAt.const_mul _).add
          ((hh₁.differentiable (by simp) t).hasDerivAt.const_mul _)).deriv
      rw [show b t = 1 from middleBump_eq_one hε h1.le h2.le, mul_one] at h0 ⊢
      exact (hkey u hu t ⟨h1, h2⟩ θ h0).imp (fun h3 => ⟨hbt, hdt ▸ h3⟩) id
  have hH0 : H 0 = fun t => (c * b t, h₀ t) := by funext t; simp [H]
  have hH1 : H 1 = fun t => (b t, h₁ t) := by funext t; simp [H]
  have hS0 : W.IsPathCobordism (H 0) S := by rwa [hH0]
  have hz := hS0.isLevelLink_zero (hW 0 (left_mem_Icc.2 zero_le_one))
  have ho := hS0.isLevelLink_one (hW 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism (hW 1 (right_mem_Icc.2 zero_le_one))
    (L := A) (M := B) (((hends 1 0).1 (half_pos hε)).symm ▸ hz)
    (((hends 1 1).2 (by linarith)).symm ▸ ho)
  exact ⟨S', LevelFamily.isotopicB_of_homotopy hH hW ⟨ε / 2, half_pos hε, hends⟩ S S' hS0 hS',
    by rwa [← hH1]⟩

/-- **The growing finger and a finger born at all angles at once** sweep out isotopic surfaces.  The
levels of the second one are the parallels and the fingers of the constant squared half width
`w t`. -/
theorem exists_isotopicB {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (h0 : ∀ t ≤ ε, h t = 0) (h1 : ∀ t ≥ 1 - ε, h t = 1) (hmono : Monotone h)
    (hkey : ∀ t θ, g (h t, θ) = 0 → deriv h t ≠ 0 ∨ fderiv ℝ g (h t, θ) (0, 1) ≠ 0)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t ≤ (1 / 4 : ℝ), w t = -r ^ 2)
    (hw1 : ∀ t ≥ (3 / 4 : ℝ), w t = r ^ 2) (hwd : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), 0 < deriv w t)
    {A B : SpaceLink} {S : Knot.LinkCobordism A.2 B.2}
    (hS : ((hg.isFinger hy hr hyr).family T).IsPathCobordism (fun t => (0, h t)) S) :
    ∃ S' : Knot.LinkCobordism A.2 B.2, S.IsotopicB S' ∧
      ∀ t p, (p, t) ∈ S'.carrier ↔ p ∈ fingerSet T i y fun _ => w t := by
  have hsq := hg.sq_pos
  have hr0 : r ≠ 0 := by rintro rfl; simp at hsq
  have hwdiff : Differentiable ℝ w := hw.differentiable (by simp)
  have hwdn : ∀ t, 0 ≤ deriv w t := fun t => by
    rcases le_or_gt t (1 / 4) with h2 | h2
    · exact ((uniqueDiffWithinAt_Iic t).eq_deriv _ (hwdiff t).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const t (Iic t) (-r ^ 2)).congr (fun s hs => hw0 s (hs.trans h2))
          (hw0 t h2))).ge
    rcases le_or_gt (3 / 4) t with h3 | h3
    · exact ((uniqueDiffWithinAt_Ici t).eq_deriv _ (hwdiff t).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const t (Ici t) (r ^ 2)).congr (fun s hs => hw1 s (h3.trans hs))
          (hw1 t h3))).ge
    · exact (hwd t ⟨h2, h3⟩).le
  -- the times of `w`, and these run through between `ε` and `1 - ε`
  let k : ℝ → ℝ := fun t => (w t / r ^ 2 + 1) / 2
  have hk : ContDiff ℝ ∞ k := ((hw.div_const _).add contDiff_const).div_const _
  have hkw : ∀ t, r ^ 2 * (2 * k t - 1) = w t := fun t => by
    simp only [k]
    field_simp
    ring
  have hkd : ∀ t, deriv k t = deriv w t / r ^ 2 / 2 := fun t =>
    ((((hwdiff t).hasDerivAt.div_const _).add_const 1).div_const 2).deriv
  have hk0 : ∀ t ≤ (1 / 4 : ℝ), k t = 0 := fun t ht => by
    simp only [k, hw0 t ht]
    field_simp
    ring
  have hk1 : ∀ t ≥ (3 / 4 : ℝ), k t = 1 := fun t ht => by
    simp only [k, hw1 t ht]
    field_simp
    ring
  have hkm : Monotone k := monotone_of_deriv_nonneg (hk.differentiable (by simp)) fun t => by
    rw [hkd]
    exact div_nonneg (div_nonneg (hwdn t) hsq.le) zero_le_two
  have hkle : ∀ t, k t ≤ 1 := fun t =>
    (hkm (le_max_left t (3 / 4))).trans_eq (hk1 _ (le_max_right _ _))
  have hhle : ∀ t, h t ≤ 1 := fun t =>
    (hmono (le_max_left t (1 - ε))).trans_eq (h1 _ (le_max_right _ _))
  set c : ℝ := 1 / (2 * (1 - 2 * ε)) with hc
  have hc0 : 0 < c := by rw [hc]; exact one_div_pos.2 (by linarith)
  have hcε : c * (1 - 2 * ε) = 1 / 2 := by
    have : 1 - 2 * ε ≠ 0 := by linarith
    rw [hc]
    field_simp
  let l : ℝ → ℝ := fun t => k (1 / 4 + c * (t - ε))
  have hl : ContDiff ℝ ∞ l :=
    hk.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hl0 : ∀ t ≤ ε, l t = 0 := fun t ht => hk0 _ (by nlinarith)
  have hl1 : ∀ t ≥ 1 - ε, l t = 1 := fun t ht => hk1 _ (by nlinarith)
  have hld : ∀ t ∈ Ioo ε (1 - ε), 0 < deriv l t := fun t ht => by
    have e : deriv l t = deriv k (1 / 4 + c * (t - ε)) * c := by
      have h3 := ((hk.differentiable (by simp) (1 / 4 + c * (t - ε))).hasDerivAt).comp t
        ((((hasDerivAt_id t).sub_const ε).const_mul c).const_add (1 / 4))
      rw [mul_one] at h3
      exact h3.deriv
    rw [e, hkd]
    exact mul_pos (div_pos (div_pos (hwd _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) hsq)
      two_pos) hc0
  obtain ⟨S₁, hS₁, hp₁⟩ := hg.exists_isotopicB_of_times hy hr hyr T (c := 0) hh hl hε (by linarith)
    h0 h1 hl0 hl1 hhle (fun t => hkle _) (fun u hu t ht θ hz => by
      rcases hu.1.eq_or_lt with rfl | hu0
      · simp only [sub_zero, one_mul, zero_mul, add_zero, growthHeight_zero] at hz ⊢
        refine (hkey t θ hz).imp_right fun h2 => ?_
        rw [show (((0 : ℝ × ℝ), (1 : ℝ)) : (ℝ × ℝ) × ℝ) = ((0, 0), 1) from rfl,
          hg.fderiv_growthHeight]
        simpa using h2
      · exact .inl (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) hmono.deriv_nonneg)
          (mul_pos hu0 (hld t ht))).ne') (by simpa using hS)
  obtain ⟨S₂, hS₂, hp₂⟩ := hg.exists_isotopicB_of_times hy hr hyr T (c := 1) hl hk hε (by linarith)
    hl0 hl1 (fun t ht => hk0 t (by linarith)) (fun t ht => hk1 t (by linarith)) (fun t => hkle _)
    hkle (fun u hu t ht θ hz => .inl <| by
      rcases hu.2.eq_or_lt with rfl | hu1
      · have hz' : w t = 0 := by
          rw [← hkw]
          simpa [growthHeight] using hz
        have h2 : 1 / 4 < t := not_le.1 fun h => by rw [hw0 t h] at hz'; linarith
        have h3 : t < 3 / 4 := not_le.1 fun h => by rw [hw1 t h] at hz'; linarith
        rw [hkd]
        have := div_pos (div_pos (hwd t ⟨h2, h3⟩) hsq) two_pos
        linarith
      · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu1) (hld t ht))
          (mul_nonneg hu.1 hkm.deriv_nonneg)).ne') (by simpa using hp₁)
  refine ⟨S₂, hS₁.comp hS₂, fun t p => ?_⟩
  rw [hp₂.1]
  refine ((hg.isFinger hy hr hyr).mem_family_iff T).trans ?_
  rcases le_or_gt t ε with h2 | h2
  · rw [mem_fingerSet_of_neg fun θ => ?_, mem_fingerSet_of_neg fun θ => ?_]
    · rw [hw0 t (by linarith)]
      linarith
    · simp only [growthHeight, hk0 t (by linarith)]
      have h3 := Real.smoothTransition.nonneg (middleBump ε t)
      have h4 := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 (Real.smoothTransition.le_one (middleBump ε t))) (hg.neg θ).le
      rcases h3.eq_or_lt with h5 | h5
      · rw [← h5]
        linarith [hg.neg θ]
      · linarith [mul_pos h5 hsq]
  have e : ∀ θ, growthHeight r g ((middleBump ε t, k t), θ) = w t := fun θ => by
    rcases le_or_gt (1 - ε) t with h3 | h3
    · simp only [growthHeight, hk1 t (by linarith), hg.eq_sq 1 le_rfl, hw1 t (by linarith)]
      ring
    · simp only [growthHeight, middleBump_eq_one hε h2.le h3.le, Real.smoothTransition.one, hkw]
      ring
  simp only [e]

end Path

end IsGrowth

end FoamCat.KirbyColour

end
