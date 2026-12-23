/-
Annuli born between parallels, in stages.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Storeys
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.BirthArc
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Finger
import Canon.Lemmas.FoamCategories.Kirby.TurnedIsotopy.BirthPictures

/-!
# Annuli in stages

An annulus born between two parallels of a cable is isotopic to one in three stages: the parallels
move to other places, with the core of the component between them, then the pair is born round the
core, and then all parallels move to their places in the larger cable.

## Main definitions

* `FoamCat.KirbyColour.IsPlaceMotion`: the parallels of a cable move to other places.
* `FoamCat.KirbyColour.AreStages`: the paths of the parallels in the three stages.
* `FoamCat.KirbyColour.AreStages.curves`: the curves that turn round to the annulus in stages.

## Main results

* `FoamCat.KirbyColour.IsPairBirth.exists_isotopicB_stages`.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

/-! ### Motions of the parallels -/

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}

/-- In the cobordism `R` **the parallels of a cable move to other places**. -/
def IsPlaceMotion (T : Knot.Tube L) {x x' : Parallel m → ℝ} {hx : ArePlaces x} {hx' : ArePlaces x'}
    (R : Knot.LinkCobordism (placedCable T hx) (placedCable T hx')) : Prop :=
  ∃ γ : Parallel m → ℝ → ℝ, (∀ a, ContDiff ℝ ∞ (γ a)) ∧ (∀ t, ArePlaces fun a => γ a t) ∧
    ∀ t p, (p, t) ∈ R.carrier ↔ ∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (γ a t : ℂ)) = p

/-- The cable determines the places of its parallels. -/
theorem ArePlaces.eq_of_carrier {T : Knot.Tube L} {x x' : Parallel m → ℝ} (hx : ArePlaces x)
    (hx' : ArePlaces x') (h : ∀ p, (∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (x a : ℂ)) = p) ↔
      ∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (x' a : ℂ)) = p) : x = x' := by
  funext ⟨k, l⟩
  have key {y y' : Parallel m → ℝ} (h : ∀ p, (∃ (a : Parallel m) (θ : ℝ),
      T a.1 (θ, (y a : ℂ)) = p) → ∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (y' a : ℂ)) = p) :
      range (fun l => y ⟨k, l⟩) ⊆ range fun l => y' ⟨k, l⟩ := by
    rintro _ ⟨l, rfl⟩
    obtain ⟨⟨k', l'⟩, θ, e⟩ := h _ ⟨⟨k, l⟩, 0, rfl⟩
    obtain ⟨rfl, e', -⟩ := T.injective e
    exact ⟨l', Complex.ofReal_injective e'⟩
  exact congrFun (((hx.strictMono k).range_inj (hx'.strictMono k)).1
    (subset_antisymm (key fun p => (h p).1) (key fun p => (h p).2))) l

/-- The paths of a motion of the parallels, with their ends. -/
theorem IsPlaceMotion.exists_paths {T : Knot.Tube L} {x x' : Parallel m → ℝ} {hx : ArePlaces x}
    {hx' : ArePlaces x'} {R : Knot.LinkCobordism (placedCable T hx) (placedCable T hx')}
    (h : IsPlaceMotion T R) : ∃ γ : Parallel m → ℝ → ℝ, (∀ a, ContDiff ℝ ∞ (γ a)) ∧
      (∀ t, ArePlaces fun a => γ a t) ∧
      (∀ t p, (p, t) ∈ R.carrier ↔ ∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (γ a t : ℂ)) = p) ∧
      (∀ a, ∀ t ≤ 0, γ a t = x a) ∧ ∀ a t, 1 ≤ t → γ a t = x' a := by
  obtain ⟨γ, h1, h2, h3⟩ := h
  refine ⟨γ, h1, h2, h3, fun a t ht => ?_, fun a t ht => ?_⟩
  · obtain ⟨ε, hε, hb⟩ := R.bottom'
    exact congrFun ((h2 t).eq_of_carrier (T := T) hx fun p => by
      rw [← h3, (hb t (by linarith)).1, mem_carrier_placedCable]) a
  · obtain ⟨ε, hε, hb⟩ := R.top'
    exact congrFun ((h2 t).eq_of_carrier (T := T) hx' fun p => by
      rw [← h3, (hb t (by linarith)).1, mem_carrier_placedCable]) a

/-! ### The curves of an annulus in stages -/

/-- The parallels move along the paths `γ` from the places of the cable to the places `y`, off the
segment of half width `r` round the core of the component `i`, and then with the pair born at the
ends of this segment along the paths `γ'` to the places of the larger cable. -/
structure AreStages {i : Fin n} {j : ℕ} (hj : j ≤ m i) (y : Parallel m → ℝ) (r : ℝ)
    (γ : Parallel m → ℝ → ℝ) (γ' : Parallel (addPair m i) → ℝ → ℝ) : Prop where
  pos : 0 < r
  lt : r < Real.pi / 2
  place : ∀ l : Fin (m i), if (l : ℕ) < j then Real.arctan (y ⟨i, l⟩) < -r
    else r < Real.arctan (y ⟨i, l⟩)
  contDiff : ∀ a, ContDiff ℝ ∞ (γ a)
  arePlaces : ∀ t, ArePlaces fun a => γ a t
  start : ∀ a, ∀ t ≤ 0, γ a t = copyRadius a.2
  stop : ∀ a t, 1 ≤ t → γ a t = y a
  contDiff' : ∀ b, ContDiff ℝ ∞ (γ' b)
  arePlaces' : ∀ t, ArePlaces fun b => γ' b t
  start_new : ∀ a, ∀ t ≤ 0, γ' (newParallel i j a) t = y a
  start_pair : ∀ b, ∀ t ≤ 0, γ' (pairParallel hj b) t = if b then Real.tan r else -Real.tan r
  stop' : ∀ b t, 1 ≤ t → γ' b t = copyRadius b.2

namespace AreStages

variable {i : Fin n} {j : ℕ} {hj : j ≤ m i} {y : Parallel m → ℝ} {r : ℝ}
  {γ : Parallel m → ℝ → ℝ} {γ' : Parallel (addPair m i) → ℝ → ℝ} (h : AreStages hj y r γ γ')

/-- The path of an old parallel through all stages. -/
def path (γ : Parallel m → ℝ → ℝ) (γ' : Parallel (addPair m i) → ℝ → ℝ) (j : ℕ)
    (y : Parallel m → ℝ) (a : Parallel m) (τ : ℝ) : ℝ :=
  γ a (4 * τ) + (γ' (newParallel i j a) (2 * τ - 1) - y a)

/-- The place of the arc of the pair through all stages. -/
def arc (γ' : Parallel (addPair m i) → ℝ → ℝ) (hj : j ≤ m i) (r u : ℝ) : ℝ :=
  Real.tan (r * birthArc u) +
    ((1 + birthArc u) / 2 * (γ' (pairParallel hj true) (u ^ 2 / 2 - 1 / 4) - Real.tan r) +
      (1 - birthArc u) / 2 * (γ' (pairParallel hj false) (u ^ 2 / 2 - 1 / 4) + Real.tan r))

include h

theorem path_of_le (a : Parallel m) {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    path γ γ' j y a τ = γ a (4 * τ) := by
  rw [path, h.start_new a _ (by linarith), sub_self, add_zero]

theorem path_of_ge (a : Parallel m) {τ : ℝ} (hτ : 1 / 4 ≤ τ) :
    path γ γ' j y a τ = γ' (newParallel i j a) (2 * τ - 1) := by
  rw [path, h.stop a _ (by linarith)]
  ring

theorem arc_of_le {u : ℝ} (hu : u ^ 2 ≤ 1 / 2) : arc γ' hj r u = Real.tan (r * birthArc u) := by
  rw [arc, h.start_pair true _ (by linarith), h.start_pair false _ (by linarith)]
  simp

omit h in
theorem arc_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) :
    arc γ' hj r u = γ' (pairParallel hj true) (u ^ 2 / 2 - 1 / 4) := by
  rw [arc, birthArc_of_ge hu, mul_one]
  ring

omit h in
theorem arc_of_le_neg {u : ℝ} (hu : u ≤ -(1 / 2)) :
    arc γ' hj r u = γ' (pairParallel hj false) (u ^ 2 / 2 - 1 / 4) := by
  rw [arc, birthArc_of_le hu, mul_neg_one, Real.tan_neg]
  ring

theorem abs_mul_birthArc_le (u : ℝ) : |r * birthArc u| ≤ r := by
  rw [abs_mul, abs_of_pos h.pos]
  exact mul_le_of_le_one_right h.pos.le (abs_birthArc_le u)

theorem arctan_tan_birthArc (u : ℝ) :
    Real.arctan (Real.tan (r * birthArc u)) = r * birthArc u := by
  obtain ⟨h1, h2⟩ := abs_le.1 (h.abs_mul_birthArc_le u)
  exact Real.arctan_tan (by linarith [h.lt]) (by linarith [h.lt])

theorem contDiff_arc : ContDiff ℝ ∞ (arc γ' hj r) := by
  have hs : ContDiff ℝ ∞ fun u : ℝ => u ^ 2 / 2 - 1 / 4 :=
    ((contDiff_id.pow 2).div_const _).sub contDiff_const
  refine ContDiff.add (contDiff_iff_contDiffAt.2 fun u => ?_) (ContDiff.add ?_ ?_)
  · obtain ⟨h1, h2⟩ := abs_le.1 (h.abs_mul_birthArc_le u)
    exact (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [h.lt], by linarith [h.lt]⟩).ne').comp u
      (contDiff_const.mul contDiff_birthArc).contDiffAt
  · exact ((contDiff_const.add contDiff_birthArc).div_const _).mul
      (((h.contDiff' _).comp hs).sub contDiff_const)
  · exact ((contDiff_const.sub contDiff_birthArc).div_const _).mul
      (((h.contDiff' _).comp hs).add contDiff_const)

omit h in
/-- On the late half the arc runs along the two parallels of the pair. -/
theorem arc_eq_pair {u : ℝ} (hu : 1 / 4 ≤ u ^ 2) : ∃ b : Bool, (b = true ↔ 0 < u) ∧
    arc γ' hj r u = γ' (pairParallel hj b) (u ^ 2 / 2 - 1 / 4) := by
  rcases le_or_gt u 0 with h0 | h0
  · exact ⟨false, by simpa using h0, arc_of_le_neg (by nlinarith)⟩
  · exact ⟨true, by simpa using h0, arc_of_ge (by nlinarith)⟩

/-- Opposite points of the arc are in order. -/
theorem arc_neg_lt {u : ℝ} (hu : 0 < u) : arc γ' hj r (-u) < arc γ' hj r u := by
  rcases le_total (u ^ 2) (1 / 2) with h1 | h1
  · rw [h.arc_of_le h1, h.arc_of_le (by rwa [neg_sq]), birthArc_neg, mul_neg, Real.tan_neg]
    obtain ⟨-, h2⟩ := abs_le.1 (h.abs_mul_birthArc_le u)
    linarith [Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos h.pos (birthArc_pos hu))
      (h2.trans_lt h.lt)]
  · have h2 : 1 / 2 ≤ u := by nlinarith
    rw [arc_of_ge h2, arc_of_le_neg (by linarith), neg_sq]
    exact h.arePlaces' _ _ _ rfl (by simp [pairParallel_val])

/-- The arc meets no parallel. -/
theorem arc_ne_path {a : Parallel m} (ha : a.1 = i) (u : ℝ) :
    arc γ' hj r u ≠ path γ γ' j y a (3 / 8 + u ^ 2 / 4) := by
  rcases le_total (u ^ 2) (1 / 2) with h1 | h1
  · rw [h.arc_of_le h1, h.path_of_le a (by linarith), h.stop a _ (by nlinarith [sq_nonneg u])]
    intro e
    obtain ⟨k, l⟩ := a
    obtain rfl : k = i := ha
    have h2 := h.place l
    rw [← e, h.arctan_tan_birthArc] at h2
    obtain ⟨h3, h4⟩ := abs_le.1 (h.abs_mul_birthArc_le u)
    split_ifs at h2 <;> linarith
  · obtain ⟨b, -, hb⟩ := arc_eq_pair (γ' := γ') (hj := hj) (r := r) (u := u) (by linarith)
    rw [hb, h.path_of_ge a (by linarith),
      show 2 * (3 / 8 + u ^ 2 / 4) - 1 = u ^ 2 / 2 - 1 / 4 by ring]
    exact fun e => newParallel_ne_pairParallel hj a b ((h.arePlaces' _).eq_of_eq ha e.symm)

/-- Parallels of one component do not meet. -/
theorem eq_of_path_eq {a b : Parallel m} (hab : a.1 = b.1) {τ : ℝ}
    (e : path γ γ' j y a τ = path γ γ' j y b τ) : a = b := by
  rcases le_total τ (1 / 2) with h1 | h1
  · rw [h.path_of_le a h1, h.path_of_le b h1] at e
    exact (h.arePlaces _).eq_of_eq hab e
  · rw [h.path_of_ge a (by linarith), h.path_of_ge b (by linarith)] at e
    exact injective_newParallel ((h.arePlaces' _).eq_of_eq hab e)

theorem deriv_arc_zero : deriv (arc γ' hj r) 0 ≠ 0 := by
  have e : arc γ' hj r =ᶠ[𝓝 0] fun u => Real.tan (r * birthArc u) := by
    filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const
      (show (0 : ℝ) ^ 2 < 1 / 2 by norm_num)] with u hu
    exact h.arc_of_le hu.le
  have h0 : birthArc 0 = 0 := zero_div _
  have hd : HasDerivAt (fun u => Real.tan (r * birthArc u)) _ 0 :=
    (Real.hasDerivAt_tan (by simp [h0])).comp (0 : ℝ)
      (((contDiff_birthArc.differentiable (by simp)) 0).hasDerivAt.const_mul r)
  rw [e.deriv_eq, hd.deriv]
  simp [h0, h.pos.ne', deriv_birthArc_zero.ne']

/-- The curves of an annulus in stages: the paths of the old parallels and the arc of the pair. -/
def curves (T : Knot.Tube L) : RotatedCurves T (Option (Parallel m)) where
  comp x := x.elim i Sigma.fst
  dir x := x.elim (parallelSign (j + 1)) fun a => parallelSign a.2
  place x := x.elim (arc γ' hj r) (path γ γ' j y)
  time x := x.elim (fun u => 3 / 8 + u ^ 2 / 4) fun _ => id
  dir_sq x := by cases x <;> exact parallelSign_mul_self _
  contDiff_place x := by
    cases x
    · exact h.contDiff_arc
    · exact ((h.contDiff _).comp (contDiff_const.mul contDiff_id)).add
        (((h.contDiff' _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
          contDiff_const)
  contDiff_time x := by
    cases x
    · exact contDiff_const.add ((contDiff_id.pow 2).div_const _)
    · exact contDiff_id
  regular x u := by
    cases x
    · rcases eq_or_ne u 0 with rfl | hu
      · exact Or.inl h.deriv_arc_zero
      · refine Or.inr ?_
        have hd : HasDerivAt (fun u : ℝ => 3 / 8 + u ^ 2 / 4) (2 * u / 4) u := by
          simpa using ((hasDerivAt_pow 2 u).div_const 4).const_add (3 / 8)
        simp only [Option.elim]
        rw [hd.deriv]
        positivity
    · exact Or.inr (by simp)
  injective x y u v hcomp hp ht := by
    rcases x with _ | a <;> rcases y with _ | b <;> simp only [Option.elim] at hcomp hp ht
    · refine ⟨rfl, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show u ^ 2 = v ^ 2 by linarith) with h1 | rfl
      · exact h1
      · rcases lt_trichotomy v 0 with h2 | rfl | h2
        · have := h.arc_neg_lt (neg_pos.2 h2)
          rw [neg_neg] at this
          exact absurd hp this.ne'
        · exact neg_zero
        · exact absurd hp (h.arc_neg_lt h2).ne
    · exact absurd (hp.trans (by rw [ht]; rfl)) (h.arc_ne_path hcomp.symm u)
    · exact absurd (hp.symm.trans (by rw [← ht]; rfl)) (h.arc_ne_path hcomp v)
    · obtain rfl : u = v := ht
      exact ⟨congrArg some (h.eq_of_path_eq hcomp hp), rfl⟩
  proper x := by
    cases x
    · refine tendsto_atTop_mono (fun u => ?_)
        ((tendsto_norm_cocompact_atTop (E := ℝ)).atTop_div_const (show (0 : ℝ) < 4 by norm_num))
      simp only [Option.elim]
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < 3 / 8 + u ^ 2 / 4 by positivity)]
      nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    · exact tendsto_norm_cocompact_atTop (E := ℝ)

/-- The ends of the curves are those of a picture of a birth. -/
theorem hasEnds_curves (T : Knot.Tube L) : (h.curves T).HasEnds
    (fun x => x.elim (copyRadius j) fun a => copyRadius a.2)
    (fun x => x.elim (copyRadius (j + 1))
      fun a => copyRadius (if a.1 = i then skipPair j a.2 else a.2))
    (fun x => x.elim 1 fun _ => -1) (fun _ => 1) := by
  have hpair {u : ℝ} (hu : 3 ≤ |u|) (b : Bool) :
      γ' (pairParallel hj b) (u ^ 2 / 2 - 1 / 4) = copyRadius (if b then j + 1 else j) :=
    h.stop' _ _ (by nlinarith [sq_abs u])
  have htime {u : ℝ} (hu : 3 ≤ |u|) : 0 < 3 / 8 + u ^ 2 / 4 - 1 / 2 := by nlinarith [sq_abs u]
  rintro (_ | a)
  · refine ⟨one_mul 1, one_mul 1, ?_, ?_⟩
    · filter_upwards [eventually_le_atBot (-3 : ℝ)] with u hu
      have hu' : 3 ≤ |u| := by rw [abs_of_neg (by linarith)]; linarith
      exact ⟨(arc_of_le_neg (by linarith)).trans (hpair hu' false),
        by simpa [curves] using htime hu'⟩
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with u hu
      have hu' : 3 ≤ |u| := by rwa [abs_of_pos (by linarith)]
      exact ⟨(arc_of_ge (by linarith)).trans (hpair hu' true), by simpa [curves] using htime hu'⟩
  · refine ⟨by simp, one_mul 1, ?_, ?_⟩
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
      refine ⟨(h.path_of_le a (by linarith)).trans (h.start a _ (by linarith)), ?_⟩
      simp [curves]
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      refine ⟨(h.path_of_ge a (by linarith)).trans (h.stop' _ _ (by linarith)), ?_⟩
      simp [curves]
      linarith

/-- The turned curves, by their points. -/
theorem mem_carrier_curves {T : Knot.Tube L} {p : EuclideanSpace ℝ (Fin 3)} {τ : ℝ} :
    (p, τ) ∈ (h.curves T).carrier ↔
      (∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (path γ γ' j y a τ : ℂ)) = p) ∨
        ∃ u θ : ℝ, 3 / 8 + u ^ 2 / 4 = τ ∧ T i (θ, (arc γ' hj r u : ℂ)) = p := by
  constructor
  · rintro ⟨_ | a, ⟨θ, u⟩, e⟩
    · exact Or.inr ⟨u, _, congrArg Prod.snd e, congrArg Prod.fst e⟩
    · obtain rfl : u = τ := congrArg Prod.snd e
      exact Or.inl ⟨a, _, congrArg Prod.fst e⟩
  · rintro (⟨a, θ, rfl⟩ | ⟨u, θ, rfl, rfl⟩)
    · refine ⟨some a, (parallelSign a.2 * θ, τ), Prod.ext ?_ rfl⟩
      simp [RotatedCurves.map, curves, ← mul_assoc, parallelSign_mul_self]
    · refine ⟨none, (parallelSign (j + 1) * θ, u), Prod.ext ?_ rfl⟩
      simp [RotatedCurves.map, curves, ← mul_assoc, parallelSign_mul_self]

/-- The birth of the pair round the core. -/
theorem mem_fingerSet_iff {T : Knot.Tube L} {p : EuclideanSpace ℝ (Fin 3)} {v : ℝ} :
    p ∈ fingerSet T i y (fun _ => r ^ 2 * birthLevel v) ↔
      (∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (y a : ℂ)) = p) ∨
        ∃ u θ : ℝ, u ^ 2 = v ∧ T i (θ, (Real.tan (r * birthArc u) : ℂ)) = p := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨θ, x, hx, rfl⟩
    have hx : Real.arctan x ^ 2 = r ^ 2 * birthLevel v := hx
    have hv : 0 ≤ v := not_lt.1 fun hv =>
      (mul_neg_of_pos_of_neg (pow_pos h.pos 2) (birthLevel_neg hv)).not_ge (hx ▸ sq_nonneg _)
    have h1 : Real.arctan x ^ 2 = (r * birthArc √v) ^ 2 := by
      rw [hx, mul_pow, birthArc_sq, Real.sq_sqrt hv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact ⟨√v, θ, Real.sq_sqrt hv, by rw [← h2, Real.tan_arctan]⟩
    · refine ⟨-√v, θ, by rw [neg_sq, Real.sq_sqrt hv], ?_⟩
      rw [birthArc_neg, mul_neg, ← h2, Real.tan_arctan]
  · rintro ⟨u, θ, rfl, rfl⟩
    refine ⟨θ, Real.tan (r * birthArc u), ?_, by simp⟩
    rw [h.arctan_tan_birthArc, mul_pow, birthArc_sq]

end AreStages

/-- **Annuli born between parallels in stages.**  The functions `w` of the times are constant near
the ends and increase in between. -/
theorem IsPairBirth.exists_isotopicB_stages {T : Knot.Tube L} {i : Fin n} {j : ℕ}
    {P : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    (hP : IsPairBirth T m i j P) (hj : j ≤ m i) {y : Parallel m → ℝ} (hy : ArePlaces y) {r : ℝ}
    (hr : 0 < r) (hr' : r < Real.pi / 2)
    (hyr : ∀ l : Fin (m i), if (l : ℕ) < j then Real.arctan (y ⟨i, l⟩) < -r
      else r < Real.arctan (y ⟨i, l⟩))
    {x : Parallel (addPair m i) → ℝ} (hx : ArePlaces x) (hxy : ∀ a, x (newParallel i j a) = y a)
    (hxr : ∀ b, x (pairParallel hj b) = if b then Real.tan r else -Real.tan r) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ t ≤ (1 / 4 : ℝ), w t = -r ^ 2) ∧
      (∀ t ≥ (3 / 4 : ℝ), w t = r ^ 2) ∧ (∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), 0 < deriv w t) ∧
      ∀ (R : Knot.LinkCobordism (placedCable T (arePlaces_copyRadius (m := m))) (placedCable T hy))
        (S : Knot.LinkCobordism (placedCable T hy) (placedCable T hx))
        (R' : Knot.LinkCobordism (placedCable T hx)
          (placedCable T (arePlaces_copyRadius (m := addPair m i)))),
        IsPlaceMotion T R → IsPlaceMotion T R' →
        (∀ t p, (p, t) ∈ S.carrier ↔ p ∈ fingerSet T i y fun _ => w t) →
        P.IsotopicB ((R.stack S).stack R') := by
  refine ⟨fun t => r ^ 2 * birthLevel (t - 1 / 2), contDiff_const.mul (contDiff_birthLevel.comp
    (contDiff_id.sub contDiff_const)), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun R S R' hR hR' hS => ?_⟩
  · exact (congrArg _ (birthLevel_of_le (by linarith))).trans (mul_neg_one _)
  · exact (congrArg _ (birthLevel_of_ge (by linarith))).trans (mul_one _)
  · have hd : HasDerivAt (fun t => r ^ 2 * birthLevel (t - 1 / 2))
        (r ^ 2 * deriv birthLevel (t - 1 / 2)) t :=
      ((contDiff_birthLevel.differentiable (by simp) _).hasDerivAt.comp_sub_const t _).const_mul _
    rw [hd.deriv]
    exact mul_pos (pow_pos hr 2) (deriv_birthLevel_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · obtain ⟨γ, h1, h2, h3, h4, h5⟩ := hR.exists_paths
    obtain ⟨γ', h1', h2', h3', h4', h5'⟩ := hR'.exists_paths
    have h : AreStages hj y r γ γ' := ⟨hr, hr', hyr, h1, h2, h4, h5, h1', h2',
      fun a t ht => (h4' _ t ht).trans (hxy a), fun b t ht => (h4' _ t ht).trans (hxr b), h5'⟩
    obtain ⟨-, δ, c, hp, hc⟩ := hP
    refine isotopicB_of_hasEnds (pictureCurves T hp) (h.curves T) P ((R.stack S).stack R')
      (hc.trans (carrier_pictureCurves hp).symm) ?_ rfl (hasEnds_pictureCurves hp)
      (h.hasEnds_curves T)
    ext ⟨p, τ⟩
    have hR : τ ≤ 1 / 4 → ((p, 2 * (2 * τ)) ∈ R.carrier ↔ (p, τ) ∈ (h.curves T).carrier) := by
      intro hτ
      rw [h3, h.mem_carrier_curves, or_iff_left]
      · simp only [h.path_of_le _ (show τ ≤ 1 / 2 by linarith)]
        rw [show 2 * (2 * τ) = 4 * τ by ring]
      · rintro ⟨u, -, hu, -⟩
        nlinarith [sq_nonneg u]
    have hS' : 1 / 4 ≤ τ → τ ≤ 1 / 2 →
        ((p, 2 * (2 * τ) - 1) ∈ S.carrier ↔ (p, τ) ∈ (h.curves T).carrier) := by
      intro hτ hτ'
      rw [hS, h.mem_fingerSet_iff, h.mem_carrier_curves]
      simp only [h.path_of_le _ hτ', h.stop _ (4 * τ) (by linarith)]
      refine or_congr Iff.rfl (exists_congr fun u => exists_congr fun θ => ?_)
      rw [show u ^ 2 = 2 * (2 * τ) - 1 - 1 / 2 ↔ 3 / 8 + u ^ 2 / 4 = τ by
        constructor <;> intro e <;> linarith]
      refine and_congr_right fun e => ?_
      rw [h.arc_of_le (by linarith)]
    have hR'' : 1 / 2 ≤ τ → ((p, 2 * τ - 1) ∈ R'.carrier ↔ (p, τ) ∈ (h.curves T).carrier) := by
      intro hτ
      rw [h3', h.mem_carrier_curves]
      simp only [h.path_of_ge _ (show 1 / 4 ≤ τ by linarith)]
      constructor
      · rintro ⟨b, θ, hb⟩
        rcases exists_old_or_pair hj b with ⟨a, rfl⟩ | ⟨c, rfl⟩
        · exact Or.inl ⟨a, θ, hb⟩
        · have hu : √(4 * τ - 3 / 2) ^ 2 = 4 * τ - 3 / 2 := Real.sq_sqrt (by linarith)
          have hu' : 1 / 2 ≤ √(4 * τ - 3 / 2) := Real.le_sqrt_of_sq_le (by linarith)
          have e : √(4 * τ - 3 / 2) ^ 2 / 2 - 1 / 4 = 2 * τ - 1 := by linarith
          refine Or.inr ?_
          cases c
          · refine ⟨-√(4 * τ - 3 / 2), θ, by rw [neg_sq]; linarith, ?_⟩
            rw [AreStages.arc_of_le_neg (by linarith), neg_sq, e]
            exact hb
          · refine ⟨√(4 * τ - 3 / 2), θ, by linarith, ?_⟩
            rw [AreStages.arc_of_ge hu', e]
            exact hb
      · rintro (⟨a, θ, ha⟩ | ⟨u, θ, hu, ha⟩)
        · exact ⟨newParallel i j a, θ, ha⟩
        · obtain ⟨b, -, hb⟩ := AreStages.arc_eq_pair (γ' := γ') (hj := hj) (r := r) (u := u)
            (by linarith)
          refine ⟨pairParallel hj b, θ, ?_⟩
          rw [show 2 * τ - 1 = u ^ 2 / 2 - 1 / 4 by linarith, ← hb]
          exact ha
    constructor
    · rintro (⟨ha, ⟨hb, hm⟩ | ⟨hb, hm⟩⟩ | ⟨ha, hm⟩)
      · exact (hR (by linarith)).1 hm
      · exact (hS' (by linarith) ha).1 hm
      · exact (hR'' ha).1 hm
    · intro hm
      rcases le_total τ (1 / 2) with ha | ha
      · rcases le_total (2 * τ) (1 / 2) with hb | hb
        · exact Or.inl ⟨ha, Or.inl ⟨hb, (hR (by linarith)).2 hm⟩⟩
        · exact Or.inl ⟨ha, Or.inr ⟨hb, (hS' (by linarith) ha).2 hm⟩⟩
      · exact Or.inr ⟨ha, (hR'' ha).2 hm⟩

end FoamCat.KirbyColour

end
