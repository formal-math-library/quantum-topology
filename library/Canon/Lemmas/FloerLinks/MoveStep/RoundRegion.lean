/-
Pushing the ends of the arcs in a round disc until they are transversal.
-/
import Canon.Lemmas.FloerLinks.MoveStep.ArcPair
import Canon.Lemmas.FloerLinks.MoveStep.Shrink

/-!
# Transversal ends

Two systems of curves that differ on arcs in a round disc may touch its circle at the ends of the
arcs.  A shrinking of the disc that is the identity away from these ends makes every arc enter and
leave transversally, the arcs becoming a little longer and gaining no double point.

## Main definitions

* `FloerLinks.MoveStep.LeavesTransversally`: an arc leaves the disc transversally.

## Main results

* `FloerLinks.MoveStep.IsArcPair.exists_transversal`.
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

open Diagram (SameParam)
open Diagram.PlaneDiagram (OnArc InArc)

namespace FloerLinks.MoveStep

variable {n : ℕ} {κ : Type*}

/-- The curve `γ` goes out of the disc transversally at the time `b`. -/
def LeavesTransversally (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2))
    (b : ℝ) : Prop :=
  0 < ⟪γ b - c, deriv γ b⟫

/-- Backwards the way in is the way out. -/
theorem entersTransversally_neg {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    {b : ℝ} :
    EntersTransversally (fun u => γ (-u)) c (-b) ↔ LeavesTransversally γ c b := by
  simp [EntersTransversally, LeavesTransversally, deriv_comp_neg, neg_neg, inner_neg_right]

/-- Backwards the way out is the way in. -/
theorem leavesTransversally_neg {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    {a : ℝ} :
    LeavesTransversally (fun u => γ (-u)) c (-a) ↔ EntersTransversally γ c a := by
  simp [EntersTransversally, LeavesTransversally, deriv_comp_neg, neg_neg, inner_neg_right]

namespace IsArcPair

variable {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {I : κ → Fin n} {lo hi : κ → ℝ}

/-- A smooth closed curve keeps these properties under a shrinking. -/
theorem deriv_shrink_ne (h : IsArcPair f c r I lo hi) (K : DiscShrink c r) (e : Fin 2) (i : Fin n)
    (u : ℝ) : deriv (fun t => K.map (f e i t)) u ≠ 0 := by
  intro h0
  have hd : HasDerivAt (fun t => K.map (f e i t))
      (fderiv ℝ K.map (f e i u) (deriv (f e i) u)) u :=
    ((K.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u
      ((h.contDiff e i).differentiable (by simp) u).hasDerivAt
  have he : fderiv ℝ K.map (f e i u) (deriv (f e i) u) = 0 := hd.deriv.symm.trans h0
  obtain ⟨v, hv⟩ : ∃ v, 0 < Diagram.planeDet (deriv (f e i) u) v := by
    refine ⟨!₂[-deriv (f e i) u 1, deriv (f e i) u 0], ?_⟩
    have hne := h.deriv_ne e i u
    have hsq : 0 < deriv (f e i) u 0 ^ 2 + deriv (f e i) u 1 ^ 2 := by
      by_contra hle
      refine hne (PiLp.ext fun l => ?_)
      fin_cases l <;> simp <;>
        nlinarith [sq_nonneg (deriv (f e i) u 0), sq_nonneg (deriv (f e i) u 1)]
    simp [Diagram.planeDet]
    nlinarith
  have := (K.planeDet_pos (f e i u) _ v).2 hv
  simp [he, Diagram.planeDet] at this

/-- One arc's beginning is made transversal; the other ends stay as they are, and so does what is
far from the disc. -/
theorem exists_step [Finite κ] [DecidableEq κ] (h : IsArcPair f c r I lo hi)
    (hsimple : ∀ i, IsOpen {u | IsSimpleAt f i u}) (q₀ : κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : DiscShrink c r) (a' : ℝ), a' ∈ Ioc (lo q₀ - δ) (lo q₀) ∧
      IsArcPair (fun e j u => K.map (f e j u)) c r I (Function.update lo q₀ a') hi ∧
      (∀ e, EntersTransversally (fun u => K.map (f e (I q₀) u)) c a') ∧
      (∀ q e, q ≠ q₀ → EntersTransversally (f e (I q)) c (lo q) →
        EntersTransversally (fun u => K.map (f e (I q) u)) c (lo q)) ∧
      (∀ q e, LeavesTransversally (f e (I q)) c (hi q) →
        LeavesTransversally (fun u => K.map (f e (I q) u)) c (hi q)) ∧
      ∀ y, r + δ < dist y c → K.map y = y := by
  have hlo : Function.update lo q₀ (lo q₀) = lo := Function.update_eq_self q₀ lo
  rcases lt_or_eq_of_le (show ⟪f 0 (I q₀) (lo q₀) - c, deriv (f 0 (I q₀)) (lo q₀)⟫ ≤ 0 by
      obtain ⟨d, hd, -, hd', -⟩ := h.exists_side q₀
      exact inner_deriv_nonpos ((h.contDiff 0 _).differentiable (by simp) _) hd (h.dist_lo 0 q₀)
        fun u hu => (h.closed_iff 0 _ _).2 ⟨q₀, Diagram.PlaneDiagram.onArc_of_mem
          ⟨hu.1.le, by linarith [hu.2]⟩⟩) with hneg | htan
  · refine ⟨DiscShrink.refl c r, lo q₀, ⟨by linarith, le_rfl⟩, by rw [hlo]; exact h, fun e => ?_,
      fun _ _ _ he => he, fun _ _ he => he, fun _ _ => rfl⟩
    show EntersTransversally (f e (I q₀)) c (lo q₀)
    rw [EntersTransversally, h.apply_lo e, h.deriv_lo e]
    exact hneg
  set i := I q₀
  set a := lo q₀
  -- a window round the beginning
  obtain ⟨d₁, hd₁, hside, hd₁', hd₁''⟩ := h.exists_side q₀
  obtain ⟨d₂, hd₂, hd₂'⟩ := Metric.isOpen_iff.1 (hsimple i) a (h.lo_simple q₀)
  obtain ⟨d₃, hd₃, hd₃'⟩ := Metric.eventually_nhds_iff.1
    ((continuousAt_const (y := (0 : ℝ))).eventually_lt
      ((((h.contDiff 0 i).continuous_deriv (by simp)).inner continuous_const).continuousAt (x := a))
      (show 0 < ⟪deriv (f 0 i) a, deriv (f 0 i) a⟫ from
        real_inner_self_pos.2 (h.deriv_ne 0 i a)))
  obtain ⟨δ₀, hδ₀, e1, e2, e3, e4, e5⟩ : ∃ δ₀ > 0,
      δ₀ ≤ d₁ ∧ δ₀ < d₂ ∧ δ₀ < d₃ ∧ δ₀ ≤ δ ∧ δ₀ < Real.pi :=
    ⟨min (min d₁ (d₂ / 2)) (min (min (d₃ / 2) δ) (Real.pi / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _),
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith),
      lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        (by linarith),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (by linarith [Real.pi_pos])⟩
  -- near the point there are only near parameters
  choose ρ hρ hρ' using fun e => exists_dist_le_imp_near (fun j => (h.contDiff e j).continuous)
    (h.periodic e) (a := a) hδ₀ fun j u hu => h.lo_simple q₀ e j u hu
  obtain ⟨ρ₀, hρ₀, hρδ, hρ₁⟩ : ∃ ρ₀ > 0, ρ₀ ≤ δ ∧ ∀ e, ρ₀ ≤ ρ e :=
    ⟨min δ (min (ρ 0) (ρ 1)), lt_min hδ (lt_min (hρ 0) (hρ 1)), min_le_left _ _, fun e => by
      fin_cases e
      exacts [(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)]⟩
  obtain ⟨P, a', ha', ha'', hsupp, -, hcl, hop, hwin, htr⟩ := exists_endPush (h.contDiff 0 i) h.pos
    hδ₀ hρ₀ (μ := 1) one_pos (h.dist_lo 0 q₀) (h.deriv_ne 0 i a) htan
    (fun u hu => not_le.1 fun hle =>
      hside u ⟨by linarith [hu.1], hu.2⟩ ((h.closed_iff 0 i u).1 hle))
    (fun u hu => (h.open_iff 0 i u).2 ⟨q₀, Diagram.PlaneDiagram.inArc_of_mem
      ⟨hu.1, by linarith [hu.2]⟩⟩)
    fun u hu => hd₃' (by rw [Real.dist_eq]; linarith)
  let K := DiscShrink.ofPush P hcl hop
  have hid : ∀ y, ρ₀ < dist y (f 0 i a) → K.map y = y := fun y hy =>
    P.homeo_symm_apply_of_dist_eq_zero (not_not.1 fun hne => hy.not_gt (hsupp y hne))
  -- away from the window nothing moves
  have hfix : ∀ e j u, (¬ ∃ z : ℤ, j = i ∧ |u + z * (2 * Real.pi) - a| < δ₀) →
      K.map (f e j u) = f e j u ∧ ∀ᶠ v in 𝓝 u, K.map (f e j v) = f e j v := by
    intro e j u hne
    have hlt : ρ₀ < dist (f e j u) (f e i a) := not_le.1 fun hle => by
      obtain ⟨hj, z, hz⟩ := hρ' e j u (hle.trans (hρ₁ e))
      exact hne ⟨z, hj, hz⟩
    rw [h.apply_lo e q₀] at hlt
    exact ⟨hid _ hlt, (continuousAt_const.eventually_lt
      (((h.contDiff e j).continuous.dist continuous_const).continuousAt) hlt).mono fun v => hid _⟩
  set lo' := Function.update lo q₀ a' with hlo'
  have hlo_ne : ∀ q, q ≠ q₀ → lo' q = lo q := fun q hq => by simp [lo', hq]
  have hlo_eq : lo' q₀ = a' := by simp [lo']
  have hle : ∀ q, lo' q ≤ lo q := fun q => by
    rcases eq_or_ne q q₀ with rfl | hq
    · rw [hlo_eq]; exact ha''.le
    · rw [hlo_ne q hq]
  -- the longer arcs
  have hon : ∀ j u, OnArcs I lo' hi j u ↔
      OnArcs I lo hi j u ∨ (j = i ∧ ∃ z : ℤ, u + z * (2 * Real.pi) ∈ Ico a' a) := by
    intro j u
    constructor
    · rintro ⟨q, hj, z, hz1, hz2⟩
      rcases eq_or_ne q q₀ with rfl | hq
      · rcases lt_or_ge (u + z * (2 * Real.pi)) a with hlt | hge
        · exact Or.inr ⟨hj, z, by rw [hlo_eq] at hz1; exact hz1, hlt⟩
        · exact Or.inl ⟨q, hj, z, hge, hz2⟩
      · exact Or.inl ⟨q, hj, z, by rw [hlo_ne q hq] at hz1; exact hz1, hz2⟩
    · rintro (⟨q, hj, z, hz1, hz2⟩ | ⟨hj, z, hz1, hz2⟩)
      · exact ⟨q, hj, z, (hle q).trans hz1, hz2⟩
      · exact ⟨q₀, hj, z, by rw [hlo_eq]; exact hz1, hz2.le.trans (h.lt q₀).le⟩
  have hin : ∀ j u, InArcs I lo' hi j u ↔
      InArcs I lo hi j u ∨ (j = i ∧ ∃ z : ℤ, u + z * (2 * Real.pi) ∈ Ioc a' a) := by
    intro j u
    constructor
    · rintro ⟨q, hj, z, hz1, hz2⟩
      rcases eq_or_ne q q₀ with rfl | hq
      · rcases le_or_gt (u + z * (2 * Real.pi)) a with hlt | hge
        · exact Or.inr ⟨hj, z, by rw [hlo_eq] at hz1; exact hz1, hlt⟩
        · exact Or.inl ⟨q, hj, z, hge, hz2⟩
      · exact Or.inl ⟨q, hj, z, by rw [hlo_ne q hq] at hz1; exact hz1, hz2⟩
    · rintro (⟨q, hj, z, hz1, hz2⟩ | ⟨hj, z, hz1, hz2⟩)
      · exact ⟨q, hj, z, (hle q).trans_lt hz1, hz2⟩
      · exact ⟨q₀, hj, z, by rw [hlo_eq]; exact hz1, hz2.trans_lt (h.lt q₀)⟩
  -- in the window
  have hwin' : ∀ e v, |v - a| < δ₀ → (dist (K.map (f e i v)) c ≤ r ↔ a' ≤ v) ∧
      (dist (K.map (f e i v)) c < r ↔ a' < v) := by
    intro e v hv
    rcases le_or_gt v a with hva | hva
    · have heq : f e i v = f 0 i v := by
        fin_cases e
        · rfl
        · refine (h.agree _ _ fun ⟨q, hq⟩ => ?_).symm
          rcases eq_or_lt_of_le hva with rfl | hlt
          · exact ((h.open_iff 0 _ _).2 ⟨q, hq⟩).ne (h.dist_lo 0 q₀)
          · exact hside v ⟨by linarith [(abs_lt.1 hv).1], hlt⟩ ⟨q, hq.onArc⟩
      rw [heq]
      exact hwin v ⟨by linarith [(abs_lt.1 hv).1], by linarith [(abs_lt.1 hv).2]⟩
    · have hb : f e i v ∈ ball c r := (h.open_iff e i v).2
        ⟨q₀, Diagram.PlaneDiagram.inArc_of_mem ⟨hva, by linarith [(abs_lt.1 hv).2]⟩⟩
      have hb' : dist (K.map (f e i v)) c < r := K.mem_ball _ hb
      exact ⟨iff_of_true hb'.le (by linarith), iff_of_true hb' (by linarith)⟩
  -- the two descriptions of a parameter
  have hshift : ∀ (z w : ℤ) (u : ℝ), |u + z * (2 * Real.pi) - a| < δ₀ →
      u + w * (2 * Real.pi) ∈ Icc a' a → w = z := by
    intro z w u hz hw
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (w : ℝ) + 1 ≤ z := by exact_mod_cast hlt
      nlinarith [Real.pi_pos, (abs_lt.1 hz).2, hw.1]
    · have : (z : ℝ) + 1 ≤ w := by exact_mod_cast hlt
      nlinarith [Real.pi_pos, (abs_lt.1 hz).1, hw.2]
  have hwinOn : ∀ v, |v - a| < δ₀ → (OnArcs I lo' hi i v ↔ a' ≤ v) ∧
      (InArcs I lo' hi i v ↔ a' < v) := by
    intro v hv
    have hnot : v < a → ¬ OnArcs I lo hi i v := fun hlt =>
      hside v ⟨by linarith [(abs_lt.1 hv).1], hlt⟩
    refine ⟨?_, ?_⟩
    · rw [hon]
      constructor
      · rintro (h1 | ⟨-, w, hw⟩)
        · rcases lt_or_ge v a with hlt | hge
          · exact absurd h1 (hnot hlt)
          · linarith
        · obtain rfl := hshift 0 w v (by simpa using hv) ⟨hw.1, hw.2.le⟩
          simpa using hw.1
      · intro hv'
        rcases lt_or_ge v a with hlt | hge
        · exact Or.inr ⟨rfl, 0, by simpa using ⟨hv', hlt⟩⟩
        · exact Or.inl ⟨q₀, Diagram.PlaneDiagram.onArc_of_mem
            ⟨hge, by linarith [(abs_lt.1 hv).2]⟩⟩
    · rw [hin]
      constructor
      · rintro (⟨q, h1⟩ | ⟨-, w, hw⟩)
        · rcases lt_or_ge v a with hlt | hge
          · exact absurd ⟨q, h1.onArc⟩ (hnot hlt)
          · linarith
        · obtain rfl := hshift 0 w v (by simpa using hv) ⟨hw.1.le, hw.2⟩
          simpa using hw.1
      · intro hv'
        rcases le_or_gt v a with hle' | hgt
        · exact Or.inr ⟨rfl, 0, by simpa using ⟨hv', hle'⟩⟩
        · exact Or.inl ⟨q₀, Diagram.PlaneDiagram.inArc_of_mem
            ⟨hgt, by linarith [(abs_lt.1 hv).2]⟩⟩
  have hnear : ∀ (w : ℤ) (u : ℝ), u + w * (2 * Real.pi) ∈ Icc a' a →
      |u + w * (2 * Real.pi) - a| < δ₀ := fun w u hw =>
    abs_lt.2 ⟨by linarith [hw.1, ha'], by linarith [hw.2]⟩
  have hiff : ∀ e j u, (dist (K.map (f e j u)) c ≤ r ↔ OnArcs I lo' hi j u) ∧
      (dist (K.map (f e j u)) c < r ↔ InArcs I lo' hi j u) := by
    intro e j u
    by_cases hw : ∃ z : ℤ, j = i ∧ |u + z * (2 * Real.pi) - a| < δ₀
    · obtain ⟨z, rfl, hz⟩ := hw
      have hper : ∀ v : ℝ, ∀ lo₁ : κ → ℝ, (OnArcs I lo₁ hi i (v + z * (2 * Real.pi)) ↔
          OnArcs I lo₁ hi i v) ∧ (InArcs I lo₁ hi i (v + z * (2 * Real.pi)) ↔
          InArcs I lo₁ hi i v) := by
        intro v lo₁
        refine ⟨exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩,
          exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩⟩ <;> rintro ⟨w, hw⟩
        · exact ⟨z + w, by push_cast; convert hw using 1; ring⟩
        · exact ⟨w - z, by push_cast; convert hw using 1; ring⟩
        · exact ⟨z + w, by push_cast; convert hw using 1; ring⟩
        · exact ⟨w - z, by push_cast; convert hw using 1; ring⟩
      rw [← (h.periodic e i).int_mul z u, ← (hper u lo').1, ← (hper u lo').2]
      exact ⟨(hwin' e _ hz).1.trans (hwinOn _ hz).1.symm,
        (hwin' e _ hz).2.trans (hwinOn _ hz).2.symm⟩
    · rw [(hfix e j u hw).1, h.closed_iff, h.open_iff, hon, hin]
      refine ⟨(or_iff_left ?_).symm, (or_iff_left ?_).symm⟩
      · exact fun ⟨hj, w, hw'⟩ => hw ⟨w, hj, hnear w u ⟨hw'.1, hw'.2.le⟩⟩
      · exact fun ⟨hj, w, hw'⟩ => hw ⟨w, hj, hnear w u ⟨hw'.1.le, hw'.2⟩⟩
  have hsimp : ∀ i s, IsSimpleAt f i s → IsSimpleAt (fun e j u => K.map (f e j u)) i s :=
    fun i s hs e j u hu => hs e j u (K.map.injective hu)
  have hpair : IsArcPair (fun e j u => K.map (f e j u)) c r I lo' hi := by
    refine ⟨fun e j => K.contDiff.comp (h.contDiff e j),
      fun e j u => congrArg K.map (h.periodic e j u), h.deriv_shrink_ne K, h.pos,
      fun q => (hle q).trans_lt (h.lt q), fun q => ?_, fun e j u => (hiff e j u).1,
      fun e j u => (hiff e j u).2, fun j u hu => congrArg K.map (h.agree j u fun hu' =>
        hu ((hin j u).2 (Or.inl hu'))), fun q => ?_, fun q => hsimp _ _ (h.hi_simple q), ?_⟩
    · rcases eq_or_ne q q₀ with rfl | hq
      · rw [hlo_eq]; linarith [(h.exists_side q).choose_spec]
      · rw [hlo_ne q hq]; exact h.short q
    · rcases eq_or_ne q q₀ with rfl | hq
      · rw [hlo_eq]
        refine hsimp _ _ (hd₂' ?_)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · rw [hlo_ne q hq]; exact hsimp _ _ (h.lo_simple q)
    · intro q q' j u h1 h2
      have key : ∀ p, OnArc (I p) (lo' p) (hi p) j u →
          OnArc (I p) (lo p) (hi p) j u ∨
            (p = q₀ ∧ j = i ∧ ∃ z : ℤ, u + z * (2 * Real.pi) ∈ Ico a' a) := by
        rintro p ⟨hj, z, hz1, hz2⟩
        rcases eq_or_ne p q₀ with rfl | hp
        · rw [hlo_eq] at hz1
          rcases lt_or_ge (u + z * (2 * Real.pi)) a with hlt | hge
          · exact Or.inr ⟨rfl, hj, z, hz1, hlt⟩
          · exact Or.inl ⟨hj, z, hge, hz2⟩
        · exact Or.inl ⟨hj, z, by rw [hlo_ne p hp] at hz1; exact hz1, hz2⟩
      have hex : ∀ p, OnArc (I p) (lo p) (hi p) j u → j = i →
          ∀ z : ℤ, u + z * (2 * Real.pi) ∈ Ico a' a → False := by
        rintro p ⟨hp, w, hw⟩ rfl z hz
        refine hside _ ⟨by linarith [hz.1], hz.2⟩ ⟨p, hp, w - z, ?_⟩
        push_cast
        convert hw using 1
        ring
      rcases key q h1 with h1' | ⟨rfl, hj, z, hz⟩ <;>
        rcases key q' h2 with h2' | ⟨rfl, hj', z', hz'⟩
      · exact h.disjoint q q' j u h1' h2'
      · exact (hex q h1' hj' z' hz').elim
      · exact (hex q' h2' hj z hz).elim
      · rfl
  have hkeep : ∀ e j s, (¬ ∃ z : ℤ, j = i ∧ |s + z * (2 * Real.pi) - a| < δ₀) →
      K.map (f e j s) = f e j s ∧ deriv (fun v => K.map (f e j v)) s = deriv (f e j) s :=
    fun e j s hs => ⟨(hfix e j s hs).1, Filter.EventuallyEq.deriv_eq (hfix e j s hs).2⟩
  refine ⟨K, a', ⟨by linarith, ha''.le⟩, hpair, fun e => ?_, fun q e hq he => ?_,
    fun q e he => ?_, fun y hy => hid y ?_⟩
  · have h1 := hpair.apply_lo e q₀
    have h2 := hpair.deriv_lo e q₀
    rw [hlo_eq] at h1 h2
    show ⟪K.map (f e i a') - c, deriv (fun u => K.map (f e i u)) a'⟫ < 0
    rw [h1, h2]
    exact htr
  · have hnw : ¬ ∃ z : ℤ, I q = i ∧ |lo q + z * (2 * Real.pi) - a| < δ₀ := by
      rintro ⟨z, hj, hz⟩
      have h1 : OnArcs I lo hi i (lo q + z * (2 * Real.pi)) :=
        ⟨q, hj.symm, -z, by push_cast; ring_nf; exact ⟨le_rfl, (h.lt q).le⟩⟩
      rcases lt_or_ge (lo q + z * (2 * Real.pi)) a with hlt | hge
      · exact hside _ ⟨by linarith [(abs_lt.1 hz).1], hlt⟩ h1
      · refine hq (h.disjoint q q₀ (I q) (lo q) (Diagram.PlaneDiagram.onArc_of_mem
          ⟨le_rfl, (h.lt q).le⟩) ⟨hj, z, hge, ?_⟩)
        linarith [(abs_lt.1 hz).2]
    show ⟪K.map (f e (I q) (lo q)) - c, _⟫ < 0
    rw [(hkeep e _ _ hnw).1, (hkeep e _ _ hnw).2]
    exact he
  · have hnw : ¬ ∃ z : ℤ, I q = i ∧ |hi q + z * (2 * Real.pi) - a| < δ₀ := by
      rintro ⟨z, hj, hz⟩
      have h1 : OnArcs I lo hi i (hi q + z * (2 * Real.pi)) :=
        ⟨q, hj.symm, -z, by push_cast; ring_nf; exact ⟨(h.lt q).le, le_rfl⟩⟩
      rcases lt_or_ge (hi q + z * (2 * Real.pi)) a with hlt | hge
      · exact hside _ ⟨by linarith [(abs_lt.1 hz).1], hlt⟩ h1
      · obtain rfl := h.disjoint q q₀ (I q) (hi q) (Diagram.PlaneDiagram.onArc_of_mem
          ⟨(h.lt q).le, le_rfl⟩) ⟨hj, z, hge, by linarith [(abs_lt.1 hz).2]⟩
        rcases eq_or_ne z 0 with rfl | hz0
        · simp only [Int.cast_zero, zero_mul, add_zero] at hz
          linarith [(abs_lt.1 hz).2]
        · rcases lt_or_gt_of_ne hz0 with hz1 | hz1
          · have : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
            nlinarith [Real.pi_pos, (abs_lt.1 hz).1]
          · have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
            nlinarith [Real.pi_pos, h.lt q, (abs_lt.1 hz).2]
    show 0 < ⟪K.map (f e (I q) (hi q)) - c, _⟫
    rw [(hkeep e _ _ hnw).1, (hkeep e _ _ hnw).2]
    exact he
  · have := dist_triangle y (f 0 i a) c
    rw [h.dist_lo 0 q₀] at this
    linarith

/-- The beginnings of the arcs of a set are made transversal, the ends staying as they are. -/
theorem exists_starts_transversal [Finite κ] [DecidableEq κ] (S : Finset κ)
    (h : IsArcPair f c r I lo hi) (hsimple : ∀ i, IsOpen {u | IsSimpleAt f i u}) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (K : DiscShrink c r) (lo' : κ → ℝ), (∀ q, lo' q ∈ Ioc (lo q - δ) (lo q)) ∧
      IsArcPair (fun e j u => K.map (f e j u)) c r I lo' hi ∧
      (∀ q ∈ S, ∀ e, EntersTransversally (fun u => K.map (f e (I q) u)) c (lo' q)) ∧
      (∀ q, q ∉ S → lo' q = lo q) ∧
      (∀ q e, LeavesTransversally (f e (I q)) c (hi q) →
        LeavesTransversally (fun u => K.map (f e (I q) u)) c (hi q)) ∧
      ∀ y, r + δ < dist y c → K.map y = y := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨DiscShrink.refl c r, lo, fun q => ⟨by linarith, le_rfl⟩, h, by simp, fun q _ => rfl,
      fun q e he => he, fun _ _ => rfl⟩
  | insert q₀ S hq₀ ih =>
    obtain ⟨K, lo₁, hmem, hpair, hS, hout, hhi, hfar⟩ := ih
    have hsimple' : ∀ i, IsOpen {u | IsSimpleAt (fun e j u => K.map (f e j u)) i u} := fun i => by
      have : {u | IsSimpleAt (fun e j u => K.map (f e j u)) i u} = {u | IsSimpleAt f i u} :=
        Set.ext fun u => forall_congr' fun e => forall_congr' fun j => forall_congr' fun v => by
          simp only [K.map.injective.eq_iff]
      rw [this]
      exact hsimple i
    obtain ⟨K', a', ha', hpair', htr, hkeep, hkeep', hfar'⟩ := hpair.exists_step hsimple' q₀ hδ
    rw [hout q₀ hq₀] at ha'
    refine ⟨K.trans K', Function.update lo₁ q₀ a', fun q => ?_, hpair', fun q hq e => ?_,
      fun q hq => ?_, fun q e he => hkeep' q e (hhi q e he), fun y hy => ?_⟩
    · rcases eq_or_ne q q₀ with rfl | hne
      · simpa using ha'
      · simpa [hne] using hmem q
    · rcases eq_or_ne q q₀ with rfl | hne
      · rw [Function.update_self]
        exact htr e
      · rw [Function.update_of_ne hne]
        exact hkeep q e hne (hS q (Finset.mem_of_mem_insert_of_ne hq hne) e)
    · simp only [Finset.mem_insert, not_or] at hq
      rw [Function.update_of_ne hq.1]
      exact hout q hq.2
    · exact (congrArg K'.map (hfar y hy)).trans (hfar' y hy)

/-- **Transversal ends.**  A shrinking of the disc makes all arcs of a pair enter and leave
transversally, each becoming longer by less than `δ` at either end; it keeps what is farther than
`δ` from the disc. -/
theorem exists_transversal [Fintype κ] [DecidableEq κ] (h : IsArcPair f c r I lo hi)
    (hsimple : ∀ i, IsOpen {u | IsSimpleAt f i u}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : DiscShrink c r) (lo' hi' : κ → ℝ), (∀ q, lo' q ∈ Ioc (lo q - δ) (lo q)) ∧
      (∀ q, hi' q ∈ Ico (hi q) (hi q + δ)) ∧
      IsArcPair (fun e j u => K.map (f e j u)) c r I lo' hi' ∧
      (∀ q e, EntersTransversally (fun u => K.map (f e (I q) u)) c (lo' q) ∧
        LeavesTransversally (fun u => K.map (f e (I q) u)) c (hi' q)) ∧
      ∀ y, r + δ < dist y c → K.map y = y := by
  obtain ⟨K₁, lo₁, hlo₁, h₁, htr₁, -, -, hfar₁⟩ :=
    h.exists_starts_transversal Finset.univ hsimple hδ
  have hsimple₁ : ∀ i, IsOpen
      {u | IsSimpleAt (fun e j u => K₁.map (f e j (-u))) i u} := fun i => by
    have : {u | IsSimpleAt (fun e j u => K₁.map (f e j (-u))) i u} =
        Neg.neg ⁻¹' {u | IsSimpleAt f i u} := by
      ext u
      simp only [mem_ofPred_eq, mem_preimage, IsSimpleAt, K₁.map.injective.eq_iff]
      refine forall_congr' fun e => forall_congr' fun j => ?_
      constructor <;> intro hs v hv <;>
        [obtain ⟨hj, z, hz⟩ := hs (-v) (by simpa using hv);
         obtain ⟨hj, z, hz⟩ := hs (-v) hv] <;> exact ⟨hj, -z, by push_cast; linarith⟩
    rw [this]
    exact (hsimple i).preimage continuous_neg
  obtain ⟨K₂, lo₂, hlo₂, h₂, htr₂, -, hkeep₂, hfar₂⟩ :=
    h₁.neg.exists_starts_transversal Finset.univ hsimple₁ hδ
  refine ⟨K₁.trans K₂, lo₁, fun q => -lo₂ q, hlo₁, fun q => ?_, ?_, fun q e => ⟨?_, ?_⟩,
    fun y hy => (congrArg K₂.map (hfar₁ y hy)).trans (hfar₂ y hy)⟩
  · have := hlo₂ q
    simp only [mem_Ioc] at this
    exact ⟨by linarith, by linarith⟩
  · have := h₂.neg
    simp only [neg_neg] at this
    exact this
  · have := hkeep₂ q e (leavesTransversally_neg.2 (htr₁ q (Finset.mem_univ q) e))
    exact leavesTransversally_neg.1 this
  · have := htr₂ q (Finset.mem_univ q) e
    rw [show lo₂ q = -(-lo₂ q) from (neg_neg _).symm] at this
    exact entersTransversally_neg.1 this

end IsArcPair

end FloerLinks.MoveStep

end
