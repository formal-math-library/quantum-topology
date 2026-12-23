/-
Buildings of discs of the model with two positive chords between a thin knot and the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NarrowEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Point.TrivialClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.BuildingTrails

/-!
# Buildings with two positive chords

A building of discs of the model with a chord from the origin to a thin knot on top, and one back to
the origin at its last end, consists of short chords near the top and of one disc with two positive
chords, if the last end is at a narrow slice.

## Main definitions

* `KnotContact.LinkChord.LeavesKnot`: the ends where the boundary leaves the knot.
* `KnotContact.LinkChord.action`: the length of a chord with the sign of its end.
* `KnotContact.Thin.IsModelTrail`: the letters of a building at their places.
* `KnotContact.Thin.IsProductTrail`: those of a disc with two positive chords.

## Main results

* `KnotContact.IsDisc.sum_action_le`
* `KnotContact.Thin.IsTame.eventually_isTurned_trail`
* `KnotContact.Thin.IsTame.eventually_product_trail`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness LinkCoordinates

section Ends

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {J : Phase → Phase →L[ℝ] Phase}
  {F : LinkChord K p → S.FramedChord} {c : LinkChord K p × Bool} {k : ℕ}
  {e : Fin k → LinkChord K p × Bool} {A : Fin (k + 1) → Fin 3 → ℤ}

/-- At this end the boundary of a disc goes from the knot to the fibre. -/
def LinkChord.LeavesKnot (x : LinkChord K p × Bool) : Prop :=
  if x.2 then x.1.IsFromKnot else x.1.IsToKnot

theorem LinkChord.LeavesKnot.not_isPure {x : LinkChord K p × Bool} (h : LeavesKnot x)
    (hp : ∀ s, K 0 s ≠ p) : ¬ x.1.IsPure := fun h' => by
  obtain ⟨x, _ | _⟩ := x
  · obtain ⟨s, hs, -⟩ := h'.1
    exact hp s (hs.trans h.1.1)
  · obtain ⟨s, hs, -⟩ := h'.2
    exact hp s (hs.trans h.2.1)

/-- The ends of a disc on a link, if the boundary leaves the knot at one of them at most and does
not come back. -/
theorem LinkCoordinates.IsLinkClass.ends (hF : ∀ c, (F c).IsOver (c.cylinder false))
    (h : S.IsLinkClass J F c k e A) (he : ∀ i, (e i).1.IsPure ∨ LinkChord.LeavesKnot (e i))
    (he' : ∀ i j, i < j → (e i).1.IsPure ∨ (e j).1.IsPure) :
    c.1.IsPure ∧ (∀ i, (e i).1.IsPure) ∨ LinkChord.LeavesKnot c ∧ ∃ (l : ℕ) (h : l + 1 = k),
      LinkChord.LeavesKnot (e (Fin.cast h (Fin.last l))) ∧
        ∀ i : Fin l, (e (Fin.cast h i.castSucc)).1.IsPure := by
  obtain ⟨x, u, hu, hA⟩ := h
  have h1 := hA.mem_or (hu.isFramedDisc (isOver_endFraming hF c) fun i =>
    isOver_endFraming hF (e i)) hu.strictMono
  have hp : p ∉ range (K 0) := fun ⟨s, hs⟩ => S.ne s hs
  have hmem {q : Phase} (hq : q ∈ unitConormal K) : q.1 ∈ range (K 0) := by
    obtain ⟨s, hs, -⟩ := hq
    exact ⟨s, hs⟩
  -- the left and the right end of a chord
  have hL (x : LinkChord K p × Bool) : ((endFraming F x).curve Real.pi).1 =
      (bif x.2 then x.1.start else x.1.finish).1 := by
    rw [(isOver_endFraming hF x).curve_ends.1]
  have hR (x : LinkChord K p × Bool) : ((endFraming F x).curve 0).1 =
      (bif x.2 then x.1.finish else x.1.start).1 := by
    rw [(isOver_endFraming hF x).curve_ends.2]
  have hpure {x : LinkChord K p × Bool} (hx : x.1.IsPure) :
      ((endFraming F x).curve Real.pi).1 ∈ range (K 0) ∧
        ((endFraming F x).curve 0).1 ∈ range (K 0) := by
    rw [hL, hR]
    cases x.2
    exacts [⟨hmem hx.2, hmem hx.1⟩, ⟨hmem hx.1, hmem hx.2⟩]
  have hleave {x : LinkChord K p × Bool} (hx : LinkChord.LeavesKnot x) :
      ((endFraming F x).curve Real.pi).1 ∈ range (K 0) ∧ ((endFraming F x).curve 0).1 = p := by
    obtain ⟨x, _ | _⟩ := x
    · rw [hL, hR]
      exact ⟨hmem hx.2, hx.1.1⟩
    · rw [hL, hR]
      exact ⟨hmem hx.1, hx.2.1⟩
  have henter {x : LinkChord K p × Bool} (hx : ¬ x.1.IsPure) (hx' : ¬ LinkChord.LeavesKnot x) :
      ((endFraming F x).curve Real.pi).1 = p ∧ ((endFraming F x).curve 0).1 ∈ range (K 0) := by
    obtain ⟨x, _ | _⟩ := x
    · rw [hL, hR]
      obtain h2 := (x.isPure_or.resolve_left hx).resolve_left hx'
      exact ⟨h2.2.1, hmem h2.1⟩
    · rw [hL, hR]
      obtain h2 := (x.isPure_or.resolve_left hx).resolve_right hx'
      exact ⟨h2.1.1, hmem h2.2⟩
  have hleft (i) : ((endFraming F (e i)).curve Real.pi).1 ∈ range (K 0) :=
    (he i).elim (fun h => (hpure h).1) fun h => (hleave h).1
  by_cases hc : c.1.IsPure
  · refine .inl ⟨hc, fun i => (he i).resolve_right fun h2 => ?_⟩
    have h3 := h1 i.succ
    simp only [Fin.cons_succ, (hleave h2).2, hp, false_and, false_or] at h3
    obtain ⟨j, hj⟩ | hj := i.succ.eq_castSucc_or_eq_last
    · rw [hj, Fin.snoc_castSucc] at h3
      exact hp (h3.2.1 ▸ hleft j)
    · rw [hj, Fin.snoc_last] at h3
      exact hp (h3.2.1 ▸ (hpure hc).2)
  by_cases hc' : LinkChord.LeavesKnot c
  · have h2 := h1 (Fin.last k)
    simp only [Fin.snoc_last, (hleave hc').2, hp, and_false, false_or] at h2
    obtain _ | l := k
    · exact absurd (h2.1 ▸ (hleave hc').1) hp
    · have h3 : ((endFraming F (e (Fin.last l))).curve 0).1 = p := h2.1
      have h4 : ¬ (e (Fin.last l)).1.IsPure := fun h => hp (h3 ▸ (hpure h).2)
      exact .inr ⟨hc', l, rfl, (he _).resolve_left h4, fun i =>
        (he' i.castSucc (Fin.last l) (Fin.castSucc_lt_last i)).resolve_right h4⟩
  · have h2 := h1 0
    simp only [Fin.cons_zero, (henter hc hc').1, hp, false_and, false_or] at h2
    obtain _ | l := k
    · exact absurd (h2.2.1 ▸ (henter hc hc').2) hp
    · exact absurd (h2.2.1 ▸ hleft 0) hp

/-- The length of a chord, with the sign of its end. -/
def LinkChord.action (x : LinkChord K p × Bool) : ℝ :=
  bif x.2 then -x.1.length else x.1.length

/-- **Lengths at the ends of a disc**, with their signs, for structures that are standard far
away. -/
theorem IsDisc.sum_action_le (hJ : IsCylindrical J) {R : ℝ}
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R) (hK : HasMorseLinkChords K p)
    {x : Fin k → ℝ} {u : ℂ → Phase} (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u
      (c.1.cylinder c.2) fun i => (e i).1.cylinder (e i).2) :
    ∑ i, LinkChord.action (e i) ≤ LinkChord.action c := by
  have h₀ : 0 ≤ R := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Space)
    exact (norm_nonneg p).trans (hR (p, v) (.inr ⟨rfl, hv⟩))
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h1 := (hasCylinderEnds_of_isDisc hT hR h₀ hstd (c := (.ofLinkChord c.1, c.2))
    (e := fun i => (.ofLinkChord (e i).1, (e i).2)) hu
    (e' := Function.extend x (fun i => (.ofLinkChord (e i).1, (e i).2)) fun _ =>
      (.ofLinkChord c.1, c.2)) fun j => hu.strictMono.injective.extend_apply _ _ j).sum_action_le
      (isSetting_cylindricalTargets hJ (isLagrangianCone_union hK.notMem) hR (finite_chord_union hK)
        (Chord.isNondegenerate_union hK)) hT
  rw [Finset.sum_image hu.strictMono.injective.injOn] at h1
  simp only [hu.strictMono.injective.extend_apply, chordCylinders] at h1
  exact h1

end Ends

namespace Thin

variable {n m : ℕ}

/-- The ends of a pure chord have different places on the knot. -/
theorem ne_left_of_isPure {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {c : LinkChord K p}
    (hc : c.IsPure) {f : S.FramedChord} (hf : f.IsOver (c.cylinder false)) (a : Fin 3 → ℤ) :
    (f.right + turns a) 0 ≠ f.left 0 := fun h => by
  obtain ⟨h1, h2⟩ := torusPoint_ends (c := .ofReebChord (c.toReebChord hc)) hf
  have h3 : K 0 (f.right 0 + a 0 * (2 * Real.pi)) = c.finish.1 := by
    refine Eq.trans (congrArg (K 0) (.trans ?_ h)) (congrArg Prod.fst h2)
    simp [turns]
    ring
  rw [((K.periodic 0).int_mul (a 0)) _] at h3
  have h4 : c.start.1 = c.start.1 + c.length • c.start.2 := (congrArg Prod.fst h1).symm.trans h3
  have h5 : ‖c.start.2‖ = 1 := (Chord.ofLinkChord c).norm_start
  rw [left_eq_add, smul_eq_zero, or_iff_right c.length_pos.ne'] at h4
  simp [h4] at h5

/-- The letters of a building of discs of the model, with the changes of the angle round the axis
and of the angle of the covector on the way to them. -/
def IsModelTrail {K : SpaceKnot} {S : LinkCoordinates K 0} (n : ℕ) (Θ : (Fin 3 → ℝ) → ℝ)
    (F : LinkChord K 0 → S.FramedChord) : LinkChord K 0 × Bool →
      List ((ℝ × ℝ) × (LinkChord K 0 × Bool)) → ℝ × ℝ → Prop :=
  IsBuildingTrail (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
    (fun x => (endFraming F x).right) (S.IsLinkClass modelStructure F)

/-- **Buildings with pure chords only.** -/
theorem IsTame.eventually_isTurned_trail (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ ≤ 3) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∃ ψ : LinkChord K 0 × Bool → ℝ, (∀ x, |ψ x| ≤ 1 / 8) ∧
      ∀ x L g, IsModelTrail n Θ F x L g → (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false) →
        (x.1.IsPure ∧ x.2 = false) ∧
        IsTurned (fun x => 1 ≤ x.1.length)
          (fun x => Real.cos (2 * m * (n * (endFraming F x).left 0)) < 0) ψ (Real.pi / (2 * m))
          x L g ∧ (x.1.length < 1 → L ≠ []) := by
  filter_upwards [IsTame.eventually_isTurnedDisc (n := n) hm C
      (k₀ := fun a => Real.smoothTransition (5 - a)) (by fun_prop) (fun a =>
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
        fun a ha => Real.smoothTransition.one_of_one_le (by linarith)] with ε hturn ρ r z h K i₀ hK
          hnd hK3 S Θ hΘ hΘ' F hF
  let F' (c : Chord (conormalCone K)) : S.FramedChord := F (c.toReebChord.toLinkChord 0)
  have hF' (c : Chord (conormalCone K)) : (F' c).IsOver (stripCylinder (c, false)) := hF _
  obtain ⟨ψ, hψ, hturn⟩ := hturn h K 0 i₀ hK S Θ hΘ hΘ' F' hF'
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · exact hs ▸ hK3 s
    · rw [hx.1, norm_zero]
      norm_num
  have hpure₀ {x y : LinkChord K 0} (hx : x.IsPure) (hy : y.IsPure)
      (hxy : Chord.ofReebChord (x.toReebChord hx) = .ofReebChord (y.toReebChord hy)) : x = y :=
    LinkChord.ext (congrArg Chord.start hxy) (congrArg Chord.length hxy)
  classical
  set ψ' : LinkChord K 0 × Bool → ℝ := fun x =>
    if hx : x.1.IsPure then ψ (.ofReebChord (x.1.toReebChord hx)) else 0 with hψ₀
  have hψ' {x : LinkChord K 0} (hx : x.IsPure) :
      ψ' (x, false) = ψ (.ofReebChord (x.toReebChord hx)) := dif_pos hx
  refine ⟨ψ', fun x => ?_, fun x L g hL => ?_⟩
  · rw [hψ₀]
    dsimp only
    split_ifs
    · exact hψ _
    · norm_num
  unfold IsModelTrail at hL
  induction hL with
  | letter x =>
    intro hx
    refine ⟨hx (0, x) (by simp), ?_, by simp⟩
    by_cases hc : 1 ≤ x.1.length
    · exact .inl ⟨.inl ⟨hc, _, List.mem_singleton_self _, hc, by simp⟩, rfl, by simp; positivity,
        fun _ => ⟨0, rfl⟩⟩
    · exact .inl ⟨.inr ⟨hc, by simpa using hc, rfl⟩, rfl, by simp; positivity, fun _ => ⟨0, rfl⟩⟩
  | @disc x k e A l g mem trail ih =>
    intro hx
    have h2 (i : Fin k) (q) (hq : q ∈ l i) : q.2.1.IsPure ∧ q.2.2 = false :=
      hx (Prod.map _ id q)
        (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_map_of_mem hq⟩)
    have h3 (i : Fin k) := ih i (h2 i)
    have hx1 : x.1.IsPure := by
      obtain h4 | ⟨-, k', rfl, h4, -⟩ := mem.ends hF (fun i => .inl (h3 i).1.1)
        fun i _ _ => .inl (h3 i).1.1
      · exact h4.1
      · exact absurd (h3 _).1.1 (h4.not_isPure S.ne)
    have hx2 : x.2 = false := by
      by_contra h4
      obtain ⟨y, u, hu, -⟩ := mem
      have h5 := hu.sum_action_le isCylindrical_modelStructure (fun y hy hy' =>
        modelStructure_apply hy hy'.le) hR hnd
      have h6 : 0 ≤ ∑ i, LinkChord.action (e i) := Finset.sum_nonneg fun i _ => by
        rw [LinkChord.action, (h3 i).1.2]
        exact (e i).1.length_pos.le
      rw [Bool.not_eq_false] at h4
      rw [LinkChord.action, h4, cond_true] at h5
      linarith [x.1.length_pos]
    obtain ⟨x, _⟩ := x
    obtain rfl : _ = false := hx2
    obtain ⟨e', rfl⟩ : ∃ e' : Fin k → LinkChord K 0, e = fun i => (e' i, false) :=
      ⟨fun i => (e i).1, funext fun i => Prod.ext rfl (h3 i).1.2⟩
    have hA : S.IsNegativeClass modelStructure F x k e' A := mem
    have h4 := hturn _ k _ A (isDiscClass_of_isPure hF hA hx1 fun i => (h3 i).1.1) _ rfl
    refine ⟨⟨hx1, rfl⟩, IsTurnedDisc.isTurned (by positivity) ?_ fun i => (h3 i).2.1, fun hx3 => ?_⟩
    · obtain ⟨h5, h6, h7, h8⟩ | ⟨h5, h6, σ, δ, h7, h8⟩ := h4
      · refine .inl ⟨?_, h6, h7, fun hn => (h8 hn).imp id fun h9 i => ?_⟩
        · simp only [hψ' hx1, hψ' (h3 _).1.1]
          exact h5
        · exact congrArg (·, false) (hpure₀ (h3 i).1.1 hx1 (h9 i))
      · refine .inr ⟨h5, h6, σ, δ, ?_, h8⟩
        simp only [hψ' hx1]
        exact h7
    · obtain ⟨h5, h6, -⟩ | ⟨h5, -⟩ := h4
      · obtain _ | k := k
        · exfalso
          refine ne_left_of_isPure hx1 (hF x) (A 0) (mul_left_cancel₀
            (Nat.cast_ne_zero.2 i₀.pos.ne') (sub_eq_zero.1 (Eq.trans ?_ h6)))
          rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
          rfl
        · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ ((h3 0).2.2
            (not_le.1 ((h5.resolve_left fun h => hx3.not_ge h.1).2.1 0)))
          exact List.ne_nil_of_mem (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨0, rfl⟩,
            List.mem_map_of_mem hq⟩)
      · exact absurd h5 hx3.not_ge

/-- **Discs with a chord from the origin on top and another one at the last end.** -/
theorem IsTame.eventually_mixed_disc (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ),
      Continuous Θ → (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c : LinkChord K 0) (l : ℕ) (e : Fin (l + 1) → LinkChord K 0) (A : Fin (l + 2) → Fin 3 → ℤ),
      S.IsNegativeClass modelStructure F c (l + 1) e A → c.IsToKnot →
      (∀ i : Fin l, (e i.castSucc).IsPure) → (e (Fin.last l)).IsToKnot → ∀ P : Fin (l + 1) → ℝ × ℝ,
      (P = fun i => ∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ))
        (fun x => (endFraming F x).left) (fun x => (endFraming F x).right) (c, false)
        (fun i => (e i, false)) A j) →
      (∀ i : Fin l, (e i.castSucc).length < 1) ∧
      (∀ i, |(P i).1| ≤ Real.pi / (2 * m) ∧ ((P i).1 = 0 ∨
        (Real.cos (2 * m * (n * (F (e i)).left 0)) < 0 ↔
          ¬ Real.cos (2 * m * (n * (F c).left 0)) < 0))) ∧ |(P (Fin.last l)).2| < 1 ∧
      (Real.cos (2 * m * (n * (F c).left 0)) < 0 → l = 0 ∧ ∀ i, e i = c) ∧
      (l = 0 → (P (Fin.last l)).1 = 0 → ∀ i, e i = c) := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) := by fun_prop
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [hB, IsTame.eventually_eq_mixed_top (n := n) hm C hk hk₀ h1,
    IsSteep.eventually_ends (n := n) hm C one_pos] with ε hturn htop hends ρ r z h hwave hsteep
      hcrit K i₀ hK hnd S Θ hΘ hΘ' F hF c l e A hA hc hpure hlast P hP
  obtain ⟨x, v, hv, hA⟩ := LinkCoordinates.isNegativeClass_iff.1 hA
  obtain ⟨_, _, _, _, -, -, h2, -, -, h3, -⟩ := hturn h.toIsSteep hcrit K i₀ hK S Θ hΘ hΘ' l x v c e
    (fun _ => false) hv hc (fun i => ⟨hpure i, rfl⟩) hlast (F c) (fun i => F (e i)) A (hF c)
    (fun i => hF (e i)) hA _ _ rfl rfl
  obtain ⟨h4, h5, h6, -⟩ := h3 (.inl rfl)
  have harc (j : Fin (l + 1)) : arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ))
      (fun x => (endFraming F x).left) (fun x => (endFraming F x).right) (c, false)
      (fun i => (e i, false)) A j.castSucc =
        (n * ((F (e j)).left + turns (A j.castSucc)) 0, Θ ((F (e j)).left + turns (A j.castSucc))) -
        (n * (Fin.cons (F c).left fun i : Fin l => (F (e i.castSucc)).right :
            Fin (l + 1) → Fin 3 → ℝ) j 0, Θ ((Fin.cons (F c).left fun i : Fin l =>
              (F (e i.castSucc)).right : Fin (l + 1) → Fin 3 → ℝ) j)) := by
    rw [arcChange, Fin.snoc_castSucc]
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hIic (f : Fin (l + 2) → ℝ × ℝ) (i : Fin (l + 1)) :
      ∑ j ∈ Finset.Iic i.castSucc, f j = ∑ j ∈ Finset.Iic i, f j.castSucc := by
    rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map]
    rfl
  have hP₁ (i : Fin (l + 1)) : (P i).1 = ∑ j ∈ Finset.Iic i,
      n * (((F (e j)).left + turns (A j.castSucc)) 0 - (Fin.cons (F c).left fun i : Fin l =>
        (F (e i.castSucc)).right : Fin (l + 1) → Fin 3 → ℝ) j 0) := by
    subst hP
    dsimp only
    rw [hIic, Prod.fst_sum]
    exact Finset.sum_congr rfl fun j _ => (congrArg Prod.fst (harc j)).trans (mul_sub _ _ _).symm
  have hjump (i : Fin l) : ((n * (F (e i.castSucc)).left 0 : ℝ) : Real.Angle) =
      (n * (F (e i.castSucc)).right 0 : ℝ) := by
    obtain ⟨k, ⟨q, hq⟩, h2 | h2⟩ := hends h.toIsSteep K 0 i₀ hK S Θ hΘ'
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i))) (F (e i.castSucc)) (hF _)
    · obtain ⟨-, ⟨q', hq'⟩, -⟩ := h2
      refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨q' - q, ?_⟩
      push_cast
      linarith
    · exact absurd (h4 rfl i) (not_lt.2 (one_le_two.trans h2.1.1))
  have hmod (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) :
      ((n * (v + turns a) 0 : ℝ) : Real.Angle) = (n * v 0 : ℝ) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n * a 0, by simp [turns]; ring⟩
  refine ⟨h4 rfl, fun i => ?_, ?_, fun hn => ?_, fun hl hP0 => ?_⟩
  · rw [hP₁]
    refine ⟨h6 i, eq_zero_or_cos_iff hm (h2 0).1 ?_ (h6 i) ?_⟩
    · have h8 := (h2 i).2
      rwa [show 2 * m * (n * ((F (e i)).left + turns (A i.castSucc)) 0) =
        2 * m * (n * (F (e i)).left 0) + (2 * m * n * A i.castSucc 0 : ℤ) * (2 * Real.pi) by
          simp [turns]; ring, Real.sin_add_int_mul_two_pi] at h8
    · have h8 := Blocks.coe_eq_add_sum
        (S := fun j => n * (Fin.cons (F c).left fun i : Fin l => (F (e i.castSucc)).right :
          Fin (l + 1) → Fin 3 → ℝ) j 0)
        (E := fun j => n * ((F (e j)).left + turns (A j.castSucc)) 0)
        (w := fun _ => (n * (F c).left 0 : ℝ)) rfl (fun i => by
          rw [hmod, hjump i, Fin.cons_succ, sub_self, sub_self]) i
      rw [hmod] at h8
      simpa only [mul_sub] using h8
  · subst hP
    dsimp only
    rw [hIic, Prod.snd_sum, Finset.sum_congr (show Finset.Iic (Fin.last l) = Finset.univ by
      ext i; simp [Fin.le_last]) fun j _ => congrArg Prod.snd (harc j)]
    exact h5
  · exact htop h hwave hsteep K i₀ hK hnd S l x v c e hv hc hpure hlast (F c) (fun i => F (e i)) A
      (hF c) (fun i => hF (e i)) hA hn
  · subst hl
    rw [hP₁, show Finset.Iic (Fin.last 0) = {0} from rfl, Finset.sum_singleton, mul_eq_zero,
      or_iff_right (Nat.cast_ne_zero.2 i₀.pos.ne'), sub_eq_zero] at hP0
    have h7 {x : LinkChord K 0} (hx : x.IsToKnot) (a : Fin 3 → ℤ) :
        K 0 (((F x).left + turns a) 0) = x.finish.1 := by
      refine congrArg Prod.fst (((F x).torusPoint_left ?_ a).trans (hF x).curve_ends.1)
      rw [(hF x).curve_ends.1]
      obtain ⟨q, hq, -⟩ := hx.2
      exact hq ▸ S.ne q
    refine fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine eq_of_finish hlast hc
      ((h7 hlast (A (Fin.castSucc 0))).symm.trans (Eq.trans ?_ (h7 hc 0)))
    rw [turns_zero, add_zero]
    exact congrArg (K 0) hP0

/-- The letters of a disc of the model that has the chord `v` to the knot at infinity and a chord
back to the origin at the last puncture, both positive, with buildings at its other punctures. -/
def IsProductTrail {K : SpaceKnot} {S : LinkCoordinates K 0} (n : ℕ) (Θ : (Fin 3 → ℝ) → ℝ)
    (F : LinkChord K 0 → S.FramedChord) (v : LinkChord K 0)
    (L : List ((ℝ × ℝ) × (LinkChord K 0 × Bool))) : Prop :=
  ∃ (l : ℕ) (e : Fin (l + 1) → LinkChord K 0 × Bool) (A : Fin (l + 2) → Fin 3 → ℤ)
    (M : Fin (l + 1) → List ((ℝ × ℝ) × (LinkChord K 0 × Bool))) (g : Fin (l + 1) → ℝ × ℝ),
    S.IsLinkClass modelStructure F (v, false) (l + 1) e A ∧
    (∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false ∧
      IsModelTrail n Θ F (e i.castSucc) (M i.castSucc) (g i.castSucc)) ∧
    (e (Fin.last l)).1.IsFromKnot ∧ (e (Fin.last l)).2 = true ∧
      M (Fin.last l) = [(0, e (Fin.last l))] ∧
    L = (List.ofFn fun i => (M i).map (Prod.map (∑ j ∈ Finset.Iic i.castSucc,
      arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
        (fun x => (endFraming F x).right) (v, false) e A j + ∑ j ∈ Finset.Iio i, g j + ·)
          id)).flatten

/-- There is a chord among them that is not pure. -/
theorem IsProductTrail.exists_mem {K : SpaceKnot} {S : LinkCoordinates K 0} {Θ : (Fin 3 → ℝ) → ℝ}
    {F : LinkChord K 0 → S.FramedChord} {v : LinkChord K 0}
    {L : List ((ℝ × ℝ) × (LinkChord K 0 × Bool))} (h : IsProductTrail n Θ F v L) :
    ∃ q ∈ L, ¬ q.2.1.IsPure := by
  obtain ⟨l, e, A, M, g, -, -, h1, h2, h3, rfl⟩ := h
  have h4 : LinkChord.LeavesKnot (e (Fin.last l)) := by
    rw [LinkChord.LeavesKnot, h2]
    exact h1
  exact ⟨Prod.map _ id (0, e (Fin.last l)), List.mem_flatten.2 ⟨_,
    List.mem_ofFn.2 ⟨Fin.last l, rfl⟩, List.mem_map_of_mem (h3 ▸ List.mem_singleton_self _)⟩,
    h4.not_isPure S.ne⟩

/-- **Buildings with a chord from the origin on top and one back to it at the end**, at a narrow
slice.  The letters are short chords near the top, and then those of one disc with both positive
chords.  For a top at a narrow slice there are only the latter. -/
theorem IsTame.eventually_product_trail (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ ≤ 3) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c : LinkChord K 0) L g, c.IsToKnot → IsModelTrail n Θ F (c, false) L g →
      (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false ∨ q.2.1.IsFromKnot ∧ q.2.2 = true ∧
        ∀ s, K 0 s = q.2.1.start.1 → Real.cos (2 * m * (n * s)) < 0) →
      L.Pairwise (fun q q' => q.2.1.IsPure ∨ q'.2.1.IsPure) →
      ∃ (v : LinkChord K 0) (L₀ L₁ : List ((ℝ × ℝ) × (LinkChord K 0 × Bool))) (d : ℝ × ℝ),
        v.IsToKnot ∧ IsProductTrail n Θ F v L₁ ∧ L = L₀ ++ L₁.map (Prod.map (d + ·) id) ∧
        (∀ q ∈ L₀, q.2.1.length < 1 ∧ |q.1.1| ≤ Real.pi / (2 * m)) ∧ |d.1| ≤ Real.pi / (2 * m) ∧
        (L₀ = [] → |d.2| < 1) ∧
        (Real.cos (2 * m * (n * (F c).left 0)) < 0 → L₀ = [] ∧ d = 0 ∧ v = c) := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) := by fun_prop
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [IsTame.eventually_isTurned_trail (n := n) hm C,
    IsTame.eventually_mixed_disc (n := n) hm C,
    IsTame.eventually_eq_mixed_end (n := n) hm C hk hk₀ h1] with ε hpure hmix hend ρ r z h hwave
      hsteep hcrit K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF c L g hc hL hL₁ hL₂
  obtain ⟨ψ, -, hpure⟩ := hpure h K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · exact hs ▸ hK3 s
    · rw [hx.1, norm_zero]
      norm_num
  obtain ⟨φ, hφ, -⟩ := exists_periods_prod S.isSeifertNormal hΘ hΘ'
  have harc₀ {x : LinkChord K 0 × Bool} {A : Fin 2 → Fin 3 → ℤ}
      (hA : S.IsLinkClass modelStructure F x 1 (fun _ => x) A) :
      arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
        (fun x => (endFraming F x).right) x (fun _ : Fin 1 => x) A 0 = 0 := by
    have h2 := hA.eq_zero isCylindrical_modelStructure 0
    have h3 : φ (A 0 0, A 0 1) = 0 := by rw [h2.1, h2.2]; exact map_zero φ
    rw [arcChange, hφ, h3, add_zero]
    exact sub_self _
  have key (x L g) (hL : IsModelTrail n Θ F x L g) : (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false ∨
      q.2.1.IsFromKnot ∧ q.2.2 = true ∧
        ∀ s, K 0 s = q.2.1.start.1 → Real.cos (2 * m * (n * s)) < 0) →
      L.Pairwise (fun q q' => q.2.1.IsPure ∨ q'.2.1.IsPure) →
      (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false) ∨ x.1.IsFromKnot ∧ x.2 = true ∧ L = [(0, x)] ∨
      x.1.IsToKnot ∧ x.2 = false ∧
      ∃ (v : LinkChord K 0) (L₀ L₁ : List ((ℝ × ℝ) × (LinkChord K 0 × Bool))) (d : ℝ × ℝ),
        v.IsToKnot ∧ IsProductTrail n Θ F v L₁ ∧ L = L₀ ++ L₁.map (Prod.map (d + ·) id) ∧
        (∀ q ∈ L₀, q.2.1.length < 1 ∧ |q.1.1| ≤ Real.pi / (2 * m)) ∧ |d.1| ≤ Real.pi / (2 * m) ∧
        (L₀ = [] → |d.2| < 1) ∧
        (Real.cos (2 * m * (n * (F x.1).left 0)) < 0 → L₀ = [] ∧ d = 0 ∧ v = x.1) := by
    unfold IsModelTrail at hL
    induction hL with
    | letter x =>
      intro h2 _
      obtain h2 | h2 := h2 (0, x) (by simp)
      · exact .inl (by simpa using h2)
      · exact .inr (.inl ⟨h2.1, h2.2.1, rfl⟩)
    | @disc x k e A l g mem trail ih =>
      intro h2 h3
      rw [List.pairwise_flatten] at h3
      have h4 (i : Fin k) : ∀ q ∈ l i, q.2.1.IsPure ∧ q.2.2 = false ∨ q.2.1.IsFromKnot ∧
          q.2.2 = true ∧ ∀ s, K 0 s = q.2.1.start.1 → Real.cos (2 * m * (n * s)) < 0 := fun q hq =>
        h2 (Prod.map _ id q)
          (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_map_of_mem hq⟩)
      have h5 (i : Fin k) : (l i).Pairwise fun q q' => q.2.1.IsPure ∨ q'.2.1.IsPure := by
        have h5 := h3.1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        rw [List.pairwise_map] at h5
        exact h5
      have h6 (i j : Fin k) (hij : i < j) (q) (hq : q ∈ l i) (q') (hq' : q' ∈ l j) :
          q.2.1.IsPure ∨ q'.2.1.IsPure :=
        List.pairwise_ofFn.1 h3.2 hij (Prod.map _ id q) (List.mem_map_of_mem hq) (Prod.map _ id q')
          (List.mem_map_of_mem hq')
      have h7 (i : Fin k) := ih i (h4 i) (h5 i)
      have h8 (i : Fin k) : (e i).1.IsPure ∧ (∀ q ∈ l i, q.2.1.IsPure ∧ q.2.2 = false) ∨
          LinkChord.LeavesKnot (e i) ∧ ∃ q ∈ l i, ¬ q.2.1.IsPure := by
        obtain h8 | ⟨h8, h9, h10⟩ | ⟨h8, h9, v, L₀, L₁, d, -, h10, h11, -⟩ := h7 i
        · exact .inl ⟨(hpure _ _ _ (trail i) h8).1.1, h8⟩
        · have h11 : LinkChord.LeavesKnot (e i) := by
            rw [LinkChord.LeavesKnot, h9]
            exact h8
          exact .inr ⟨h11, (0, e i), by simp [h10], h11.not_isPure S.ne⟩
        · have h12 : LinkChord.LeavesKnot (e i) := by
            rw [LinkChord.LeavesKnot, h9]
            exact h8
          obtain ⟨q, hq, hq'⟩ := h10.exists_mem
          exact .inr ⟨h12, Prod.map (d + ·) id q,
            h11 ▸ List.mem_append_right _ (List.mem_map_of_mem hq), hq'⟩
      obtain ⟨h9, h10⟩ | ⟨h9, l', rfl, h10, h11⟩ := mem.ends hF
        (fun i => (h8 i).imp And.left And.left) fun i j hij => by
          obtain h9 | ⟨-, q, hq, hq'⟩ := h8 i
          · exact .inl h9.1
          · obtain h9 | ⟨-, q', hq₁, hq₂⟩ := h8 j
            · exact .inr h9.1
            · exact absurd (h6 i j hij q hq q' hq₁) (by simp [hq', hq₂])
      · refine .inl fun q hq => ?_
        obtain ⟨_, h11, h12⟩ := List.mem_flatten.1 hq
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h11
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h12
        exact ((h8 i).resolve_right fun h => h.1.not_isPure S.ne (h10 i)).2 q' hq'
      replace h10 : LinkChord.LeavesKnot (e (Fin.last l')) := h10
      replace h11 (i : Fin l') : (e i.castSucc).1.IsPure := h11 i
      have h12 (i : Fin l') := hpure _ _ _ (trail i.castSucc)
        ((h8 i.castSucc).resolve_right fun h => h.1.not_isPure S.ne (h11 i)).2
      obtain ⟨x, _ | _⟩ := x
      · refine .inr (.inr ⟨h9, rfl, ?_⟩)
        replace h9 : x.IsToKnot := h9
        obtain h13 | ⟨h13, h14, h15⟩ | ⟨h13, h14, v, L₀, L₁, d, hv, h15, h16, h17, h18, h19, h20⟩ :=
          h7 (Fin.last l')
        · exact absurd (hpure _ _ _ (trail _) h13).1.1 (h10.not_isPure S.ne)
        · refine ⟨x, [], _, 0, h9, ⟨l', e, A, l, g, mem, fun i => ⟨(h12 i).1.1, (h12 i).1.2,
            trail _⟩, h13, h14, h15, rfl⟩, ?_, by simp, by simp; positivity, by simp,
            fun _ => ⟨rfl, rfl, rfl⟩⟩
          simp only [List.nil_append, zero_add]
          exact (List.map_id _).symm
        · obtain ⟨e, rfl⟩ : ∃ e' : Fin (l' + 1) → LinkChord K 0, e = fun i => (e' i, false) :=
            ⟨fun i => (e i).1, funext fun i => Prod.ext rfl <| by
              induction i using Fin.lastCases with
              | last => exact h14
              | cast i => exact (h12 i).1.2⟩
          have hA : S.IsNegativeClass modelStructure F x (l' + 1) e A := mem
          set a : Fin (l' + 2) → ℝ × ℝ := arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ))
            (fun x => (endFraming F x).left) (fun x => (endFraming F x).right) (x, false)
            (fun i => (e i, false)) A with ha
          obtain ⟨m1, m2, m3, m4, m5⟩ := hmix h hwave hsteep hcrit K i₀ hK hnd S Θ hΘ hΘ' F hF x l'
            e A hA h9 (fun i => (h12 i).1.1) h13 (fun i => ∑ j ∈ Finset.Iic i.castSucc, a j) rfl
          have h21 (i : Fin l') := (h12 i).2.1.of_not_long (not_le.2 (m1 i))
          have h22 (i : Fin (l' + 1)) : ∑ j ∈ Finset.Iio i, g j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2
              ((Finset.mem_Iio.1 hj).trans_le (Fin.le_last i)).ne
            exact (h21 j).2.1
          simp only [h22, add_zero]
          have h23 : (∑ j ∈ Finset.Iic (Fin.last l').castSucc, a j).1 = 0 ∨
              Real.cos (2 * m * (n * (F (e (Fin.last l'))).left 0)) < 0 := by
            refine (m2 (Fin.last l')).2.imp_right fun h24 => ?_
            by_cases hn : Real.cos (2 * m * (n * (F x).left 0)) < 0
            · rwa [(m4 hn).2]
            · exact h24.2 hn
          have h24 : l' = 0 → (∀ i, e i = x) →
              ∑ j ∈ Finset.Iic (Fin.last l').castSucc, a j = 0 := by
            rintro rfl h24
            obtain rfl : e = fun _ => x := funext h24
            exact (Finset.sum_singleton a 0).trans (harc₀ mem)
          refine ⟨v, (List.ofFn fun i : Fin l' => (l i.castSucc).map
              (Prod.map (∑ j ∈ Finset.Iic i.castSucc.castSucc, a j + ·) id)).flatten ++
                L₀.map (Prod.map (∑ j ∈ Finset.Iic (Fin.last l').castSucc, a j + ·) id), L₁,
              ∑ j ∈ Finset.Iic (Fin.last l').castSucc, a j + d, hv, h15, ?_, fun q hq => ?_, ?_,
              fun hL₀ => ?_, fun hn => ?_⟩
          · rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
              h16, List.map_append, List.append_assoc, List.map_map]
            congr 3
            funext q
            exact Prod.ext (add_assoc _ _ _).symm rfl
          · obtain hq | hq := List.mem_append.1 hq
            · obtain ⟨_, h25, h26⟩ := List.mem_flatten.1 hq
              obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h25
              obtain ⟨q, hq', rfl⟩ := List.mem_map.1 h26
              obtain ⟨h27, -, h28, h29⟩ := h21 i
              refine ⟨not_le.1 (h27 q hq'), ?_⟩
              have h30 := m2 i.castSucc
              by_cases hn : Real.cos (2 * m * (n * (F (e i.castSucc)).left 0)) < 0
              · obtain ⟨t, ht⟩ := h29 hn
                rw [ht, List.mem_singleton] at hq'
                subst hq'
                simpa using h30.1
              · obtain h31 | h31 := h30.2
                · simpa [h31] using h28 q hq'
                · exact (Fin.cast (m4 (by_contra fun h => hn (h31.2 h))).1 i).elim0
            · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
              refine ⟨(h17 q hq').1, ?_⟩
              have h25 := h23.resolve_right fun h25 => by simp [(h20 h25).1] at hq'
              simpa [h25] using (h17 q hq').2
          · obtain h25 | h25 := h23
            · simpa [h25] using h18
            · simpa [(h20 h25).2.1] using (m2 (Fin.last l')).1
          · obtain ⟨h25, h26⟩ := List.append_eq_nil_iff.1 hL₀
            rw [List.map_eq_nil_iff] at h26
            have h27 : l' = 0 := by
              by_contra h27
              obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h27
              have h28 := List.flatten_eq_nil_iff.1 h25 _ (List.mem_ofFn.2 ⟨0, rfl⟩)
              exact (h12 0).2.2 (m1 0) (List.map_eq_nil_iff.1 h28)
            obtain h28 | h28 := h23
            · rw [h24 h27 (m5 h27 h28), zero_add]
              exact h19 h26
            · rw [(h20 h28).2.1, add_zero]
              exact m3
          · obtain ⟨h25, h26⟩ := m4 hn
            obtain ⟨h27, h28, h29⟩ := h20 (by simpa only [h26] using hn)
            subst h25
            exact ⟨by simp [h27], by rw [h24 rfl h26, h28, add_zero], h29.trans (h26 _)⟩
      · refine .inr (.inl ⟨h9, rfl, ?_⟩)
        replace h9 : x.IsFromKnot := h9
        have hmem := mem
        obtain ⟨y, u, hu, -⟩ := mem
        have h13 := hu.sum_action_le isCylindrical_modelStructure (fun y hy hy' =>
          modelStructure_apply hy hy'.le) hR hnd
        have h14 (i : Fin l') : 0 ≤ LinkChord.action (e i.castSucc) := by
          rw [LinkChord.action, (h12 i).1.2]
          exact (e i.castSucc).1.length_pos.le
        have h15 : (e (Fin.last l')).2 = true := by
          by_contra h15
          rw [Bool.not_eq_true] at h15
          rw [Fin.sum_univ_castSucc, LinkChord.action, LinkChord.action, h15, cond_false,
            cond_true] at h13
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h14 i, x.length_pos,
            (e (Fin.last l')).1.length_pos]
        obtain h16 | ⟨h16, -, h17⟩ | ⟨-, h16, -⟩ := h7 (Fin.last l')
        · exact absurd (hpure _ _ _ (trail _) h16).1.1 (h10.not_isPure S.ne)
        · have h18 := ((h4 (Fin.last l') (0, e (Fin.last l')) (by simp [h17])).resolve_left
            fun h => h10.not_isPure S.ne h.1).2.2
          obtain ⟨rfl, h19⟩ := hend h hwave hsteep K i₀ hK hnd S l' y u x (fun i => (e i).1)
            (fun i => (e i).2) hu h9 (fun i => (h12 i).1) h16 h15 h18
          obtain rfl : e = fun _ => (x, true) := funext fun i => by
            obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
            exact Prod.ext (h19 _) h15
          have h20 : l 0 = [(0, (x, true))] := h17
          have h21 := harc₀ hmem
          simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, h20,
            List.append_nil, List.map_cons, List.map_nil]
          rw [show Finset.Iic (Fin.castSucc (0 : Fin 1)) = {0} from rfl, Finset.sum_singleton, h21,
            show Finset.Iio (0 : Fin 1) = ∅ from rfl]
          simp
        · exact absurd (h15.symm.trans h16) (by simp)
  obtain h2 | ⟨-, h2, -⟩ | ⟨-, -, h2⟩ := key _ L g hL hL₁ hL₂
  · exact absurd (hpure _ _ _ hL h2).1.1 (LinkChord.LeavesKnot.not_isPure (x := (c, false)) hc S.ne)
  · exact absurd h2 (by simp)
  · exact h2

end Thin

end KnotContact

end
