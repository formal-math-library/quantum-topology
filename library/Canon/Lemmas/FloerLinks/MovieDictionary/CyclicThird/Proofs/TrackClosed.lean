/-
Tracks of isotopies from positive moves.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.CyclicStable
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.MoveEvent

/-!
# Positive moves suffice for tracks

A property of cobordisms between links that passes along isotopies and to stacks and holds of the
tracks through links in general position and of positive moves holds of the track of every
isotopy between links with diagrams.  The isotopy is made generic; each triple point that is not
positive is replaced by a detour, first to triple points whose middle branch crosses another one
positively, then to positive ones, and a generic isotopy close to a detour is of the same kind.

## Main definitions

* `FloerLinks.CyclicThird.IsTrackStable`, `FloerLinks.CyclicThird.IsTrackClosed`: the
  hypotheses on the property, without and with positive moves.
* `FloerLinks.CyclicThird.HoldsNear`: the property holds near a singular time.

## Main results

* `FloerLinks.CyclicThird.IsTrackStable.track`: the property holds of all tracks if it does near
  positive events.
* `FloerLinks.CyclicThird.IsTrackClosed.track`: the property holds of all tracks.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Knot
open Diagram (PlaneDiagram planeDet vertProj)

namespace FloerLinks.CyclicThird

variable {n : ℕ}

/-- The property passes along isotopies and to stacks at a link in general position, and holds of
the tracks through links in general position. -/
structure IsTrackStable
    (Q : ∀ L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      LinkCobordism L₀ L₁ → Prop) : Prop where
  /-- It passes along isotopies. -/
  isotopic : ∀ {L₀ L₁} {S S' : LinkCobordism L₀ L₁}, S.IsotopicB S' → Q L₀ L₁ S' → Q L₀ L₁ S
  /-- It passes to stacks. -/
  stack : ∀ {L₀ L₁ L₂} {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    {D : PlaneDiagram n}, D.IsProjectionOf L₁ → Q L₀ L₁ S → Q L₁ L₂ S' → Q L₀ L₂ (S.stack S')
  /-- It holds of the tracks through links in general position. -/
  regular : ∀ {L₀ L₁ Φ} (h : IsIsotopyPath L₀ L₁ Φ),
    (∀ w ∈ Icc (0 : ℝ) 1, ∃ E : PlaneDiagram n, E.IsProjectionOf (Φ w)) →
    Q L₀ L₁ (LinkCobordism.track Φ h)

/-- The property is stable and holds of the tracks of positive moves. -/
structure IsTrackClosed
    (Q : ∀ L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      LinkCobordism L₀ L₁ → Prop) : Prop extends IsTrackStable Q where
  /-- It holds of the tracks of positive moves. -/
  move : ∀ {L₀ L₁ Φ} (h : IsIsotopyPath L₀ L₁ Φ) {D H : PlaneDiagram n},
    D.IsProjectionOf L₀ → H.IsProjectionOf L₁ → IsMoveFamily Φ D H →
    Q L₀ L₁ (LinkCobordism.track Φ h)

/-- The property holds of the track of the family over every short interval about the time `e`
without another singular time. -/
def HoldsNear (Q : ∀ L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      LinkCobordism L₀ L₁ → Prop)
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (e : ℝ) : Prop :=
  ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
    (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (G u)) →
    ∀ h : IsIsotopyPath (G s) (G t) fun w => G (s + (t - s) * smoothStep (1 / 3) (2 / 3) w),
      Q _ _ (LinkCobordism.track _ h)

variable {Q : ∀ L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    LinkCobordism L₀ L₁ → Prop}

/-- A stable property holds of the track of a generic family once it does near each of its
events. -/
theorem IsTrackStable.of_finite_events (hQ : IsTrackStable Q)
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {T : Set ℝ} (hT : T.Finite)
    (hTsub : T ⊆ Ioo 0 1)
    (hgen : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ T →
      Reidemeister.IsGeneric (2 * π) fun i τ => vertProj (G u i τ))
    (hev : ∀ e ∈ T, HoldsNear Q G e)
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h' : IsIsotopyPath L₀ L₁ fun w => G (smoothStep (1 / 3) (2 / 3) w)) :
    Q L₀ L₁ (LinkCobordism.track _ h') := by
  set β : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  have hβ0 : ∀ w ≤ 1 / 3, β w = 0 := fun w hw => smoothStep_of_le (by norm_num) hw
  have hβ1 : ∀ w, 2 / 3 ≤ w → β w = 1 := fun w hw => smoothStep_of_ge (by norm_num) hw
  suffices main : ∀ S : Finset ℝ, ∀ a b, 0 ≤ a → a < b → b ≤ 1 → a ∉ T → b ∉ T →
      (∀ u ∈ T, u ∈ Ioo a b → u ∈ S) → ∀ A B (h : IsIsotopyPath A B fun w => G (a + (b - a) * β w)),
        Q _ _ (LinkCobordism.track _ h) by
    have h2 := main hT.toFinset 0 1 le_rfl one_pos le_rfl (fun h => lt_irrefl _ (hTsub h).1)
      (fun h => lt_irrefl _ (hTsub h).2) (fun u hu _ => hT.mem_toFinset.2 hu) L₀ L₁
      (by simpa using h')
    simpa [β] using h2
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a b ha hab hb haT hbT hS A B h
    refine hQ.regular h fun w _ => Diagram.exists_isProjectionOf_of_isGeneric _
      (hgen _ ?_ fun hw => ?_)
    · constructor <;> nlinarith [smoothStep_nonneg (1 / 3) (2 / 3) w,
        smoothStep_le_one (1 / 3) (2 / 3) w]
    · have h0 : a ≤ a + (b - a) * β w := by nlinarith [smoothStep_nonneg (1 / 3) (2 / 3) w]
      have h1 : a + (b - a) * β w ≤ b := by nlinarith [smoothStep_le_one (1 / 3) (2 / 3) w]
      exact Finset.notMem_empty _ (hS _ hw ⟨lt_of_le_of_ne h0 fun e => haT (by rw [e]; exact hw),
        lt_of_le_of_ne h1 fun e => hbT (by rw [← e]; exact hw)⟩)
  | insert e S _ ih =>
    intro a b ha hab hb haT hbT hS A B h
    by_cases he : e ∈ T ∧ e ∈ Ioo a b
    swap
    · exact ih a b ha hab hb haT hbT (fun u hu hu' =>
        (Finset.mem_insert.1 (hS u hu hu')).resolve_left fun h => he ⟨h ▸ hu, h ▸ hu'⟩) A B h
    obtain ⟨heT, heab⟩ := he
    obtain ⟨δ₁, hδ₁, hstep⟩ := hev e heT
    obtain ⟨δ₂, hδ₂, hfree⟩ := Metric.isOpen_iff.1
      (hT.sdiff (t := {e})).isClosed.isOpen_compl e (by simp)
    obtain ⟨d, hd, hd₁, hd₂, hd₃, hd₄⟩ : ∃ d > 0, d < δ₁ ∧ d < δ₂ ∧ d < e - a ∧ d < b - e :=
      ⟨min (min δ₁ δ₂) (min (e - a) (b - e)) / 2, by
        have := heab.1; have := heab.2; positivity, by
        have := heab.1; have := heab.2
        have h1 := min_le_left (min δ₁ δ₂) (min (e - a) (b - e))
        have h2 := min_le_right (min δ₁ δ₂) (min (e - a) (b - e))
        have := min_le_left δ₁ δ₂; have := min_le_right δ₁ δ₂
        have := min_le_left (e - a) (b - e); have := min_le_right (e - a) (b - e)
        have hp : 0 < min (min δ₁ δ₂) (min (e - a) (b - e)) :=
          lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith) (by linarith))
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hnot : ∀ u ∈ Icc (e - d) (e + d), u ≠ e → u ∉ T := fun u hu hne hT' =>
      hfree (show u ∈ Metric.ball e δ₂ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
        ⟨hT', hne⟩
    have hex : ∀ u ∈ Icc a b, u ∉ T → ∃ D : PlaneDiagram n, D.IsProjectionOf (G u) :=
      fun u hu hne => Diagram.exists_isProjectionOf_of_isGeneric _
        (hgen u ⟨ha.trans hu.1, hu.2.trans hb⟩ hne)
    have hsT : e - d ∉ T := hnot _ ⟨le_rfl, by linarith⟩ (by linarith)
    have htT : e + d ∉ T := hnot _ ⟨by linarith, le_rfl⟩ (by linarith)
    obtain ⟨Ds, hDs⟩ := hex (e - d) ⟨by linarith, by linarith⟩ hsT
    obtain ⟨Dt, hDt⟩ := hex (e + d) ⟨by linarith, by linarith⟩ htT
    have hpath : ∀ c c', IsIsotopyPath (G c) (G c') fun w => G (c + (c' - c) * β w) := fun c c' =>
      ⟨fun i => (hG i).comp
          (((contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).comp
        contDiff_fst).prodMk contDiff_snd), 1 / 3, by norm_num,
        fun w hw => by simp [hβ0 w hw.le], fun w hw => by simp [hβ1 w (by linarith)]⟩
    have hl := ih a (e - d) ha (by linarith) (by linarith) haT hsT (fun u hu hu' =>
      (Finset.mem_insert.1 (hS u hu ⟨hu'.1, by linarith [hu'.2]⟩)).resolve_left fun h => by
        linarith [hu'.2]) _ _ (hpath a (e - d))
    have hm := hstep (e - d) (e + d) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun u hu hne => hex u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (hnot u hu hne))
      (hpath (e - d) (e + d))
    have hr := ih (e + d) b (by linarith) (by linarith) hb htT hbT (fun u hu hu' =>
      (Finset.mem_insert.1 (hS u hu ⟨by linarith [hu'.1], hu'.2⟩)).resolve_left fun h => by
        linarith [hu'.1]) _ _ (hpath (e + d) b)
    have key := hQ.stack hDt (hQ.stack hDs hl hm) hr
    rw [LinkCobordism.stack_track, LinkCobordism.stack_track] at key
    obtain rfl : A = G a := by
      obtain ⟨-, ε', hε', h0, -⟩ := h
      rw [← h0 0 hε']
      simp [hβ0]
    obtain rfl : B = G b := by
      obtain ⟨-, ε', hε', -, h1⟩ := h
      rw [← h1 1 (by linarith)]
      simp [hβ1 1 (by norm_num)]
    let σ : ℝ → ℝ := fun w => a + (e - d - a) * β (4 * w) + (2 * d) * β (4 * w - 1) +
      (b - (e + d)) * β (2 * w - 1)
    have hσ : ContDiff ℝ ∞ σ :=
      ((contDiff_const.add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
        (contDiff_const.mul contDiff_id)))).add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))).add
        (contDiff_const.mul ((contDiff_smoothStep _ _).comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    have eσ : (IsotopyPath.comp (IsotopyPath.comp (fun w => G (a + (e - d - a) * β w))
        (fun w => G (e - d + (e + d - (e - d)) * β w))) fun w => G (e + d + (b - (e + d)) * β w)) =
        fun w => G (σ w) := funext fun w => by
      simp only [IsotopyPath.comp, σ]
      split_ifs with h₁ h₂
      · rw [hβ0 (4 * w - 1) (by linarith), hβ0 (2 * w - 1) (by linarith)]
        ring_nf
      · rw [hβ1 (4 * w) (by linarith), hβ0 (2 * w - 1) (by linarith)]
        ring_nf
      · rw [hβ1 (4 * w) (by linarith), hβ1 (4 * w - 1) (by linarith)]
        ring_nf
    simp only [β] at key eσ
    simp only [eσ] at key
    refine hQ.isotopic (LinkCobordism.isotopicB_track_comp hG hσ
      (contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _)))
      (by norm_num : (0 : ℝ) < 1 / 12) (fun w hw => ?_) _ h).symm key
    rcases hw with hw | hw
    · show σ w = a + (b - a) * β w
      simp only [σ, hβ0 w (by linarith), hβ0 (4 * w) (by linarith), hβ0 (4 * w - 1) (by linarith),
        hβ0 (2 * w - 1) (by linarith)]
      ring
    · show σ w = a + (b - a) * β w
      simp only [σ, hβ1 w (by linarith), hβ1 (4 * w) (by linarith), hβ1 (4 * w - 1) (by linarith),
        hβ1 (2 * w - 1) (by linarith)]
      ring

/-- The track of an isotopy is isotopic to that of a generic nearby family at standard speed. -/
theorem exists_generic_track
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n} (h₀ : D₀.IsProjectionOf L₀)
    (h₁ : D₁.IsProjectionOf L₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (T : Set ℝ)
      (h : IsIsotopyPath L₀ L₁ fun w => G (smoothStep (1 / 3) (2 / 3) w)),
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ T.Finite ∧ T ⊆ Ioo 0 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u ∉ T →
        Reidemeister.IsGeneric (2 * π) fun i τ => vertProj (G u i τ)) ∧
      (∀ e ∈ T, ∃ x, Diagram.IsEventTimeAt (fun u i τ => vertProj (G u i τ)) e x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
        ‖G u i t - Φ u i t‖ ≤ ε ∧ ‖deriv (G u i) t - deriv (Φ u i) t‖ ≤ ε) ∧
      (LinkCobordism.track Φ hΦ).IsotopicB (LinkCobordism.track _ h) := by
  obtain ⟨hs, η, hη, hb, hb'⟩ := id hΦ
  obtain ⟨ε₁, hε₁, hclose⟩ := LinkCobordism.exists_isotopicB_track hΦ
  obtain ⟨G, hG, hG0, hG1, hGc, T, hT, hTsub, hgen, hev⟩ := Diagram.exists_generic_isotopy Φ hs
    (by rw [hb 0 hη]; exact Reidemeister.isGeneric_of_isProjectionOf h₀)
    (by rw [hb' 1 (by linarith)]; exact Reidemeister.isGeneric_of_isProjectionOf h₁)
    (lt_min hε hε₁)
  rw [hb 0 hη] at hG0
  rw [hb' 1 (by linarith)] at hG1
  obtain ⟨h', hiso⟩ := hclose G hG hG0 hG1
    (fun u hu i θ => ⟨(hGc u hu i θ).1.trans (min_le_right _ _),
      (hGc u hu i θ).2.1.trans (min_le_right _ _)⟩)
    (smoothStep (1 / 3) (2 / 3)) (contDiff_smoothStep _ _)
    (fun w => ⟨smoothStep_nonneg _ _ w, smoothStep_le_one _ _ w⟩) (1 / 3) (by norm_num)
    (fun w hw => smoothStep_of_le (by norm_num) hw.le)
    fun w hw => smoothStep_of_ge (by norm_num) (by linarith)
  exact ⟨G, T, h', hG, hT, hTsub, hgen, hev, fun u hu i θ =>
    ⟨(hGc u hu i θ).1.trans (min_le_left _ _), (hGc u hu i θ).2.1.trans (min_le_left _ _)⟩, hiso⟩

/-- Near an event at a positive triple point, or of another kind, the property holds of the
track. -/
theorem IsTrackClosed.near_event (hQ : IsTrackClosed Q)
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : Diagram.IsEventTimeAt (fun u i τ => vertProj (G u i τ)) e x)
    (hpos : IsPositiveAt G e x) : HoldsNear Q G e := by
  obtain ⟨δ, hδ, hsplit⟩ := exists_track_event G hG he hpos one_pos
  refine ⟨δ, hδ, fun s t h1 h2 h3 h4 hgen h => ?_⟩
  obtain ⟨M, Ψ₁, Ψ₂, hp₁, hp₂, D, H, r, hD, hH, hmove, hkind, hreg, hiso⟩ :=
    hsplit s t h1 h2 h3 h4 hgen h
  exact hQ.isotopic hiso (hQ.stack hH
    (hQ.move hp₁ hD hH (hmove.isMoveFamily (hkind.imp_right fun h => h.2.1)))
    (hQ.regular hp₂ fun w _ => hreg w))

/-- The property holds of the track of an isotopy that avoids `Bad` if it holds near all triple
events with other signs. -/
theorem IsTrackStable.track_of_avoidsTriples (hQ : IsTrackStable Q) {Bad : ℝ → ℝ → ℝ → Prop}
    (hBad : IsClosed {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2})
    (hnear : ∀ (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) → ∀ e x,
      Diagram.IsEventTimeAt (fun u i t => vertProj (G u i t)) e x →
      (∀ i j k s t r, Diagram.IsTripleTime (fun u i t => vertProj (G u i t)) e i j k s t r →
        G e j t 2 < G e i s 2 → G e k r 2 < G e j t 2 →
        ¬ Bad
          (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e j τ)) t))
          (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e k τ)) r))
          (planeDet (deriv (fun τ => vertProj (G e j τ)) t)
            (deriv (fun τ => vertProj (G e k τ)) r))) →
      HoldsNear Q G e)
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : IsIsotopyPath L₀ L₁ Φ) (hno : AvoidsTriples Bad Φ) {D₀ D₁ : PlaneDiagram n}
    (h₀ : D₀.IsProjectionOf L₀) (h₁ : D₁.IsProjectionOf L₁) :
    Q L₀ L₁ (LinkCobordism.track Φ hΦ) := by
  obtain ⟨ε, hε, hrob⟩ := hno.exists_pos_forall_close hBad hΦ.1
  obtain ⟨G, T, h, hG, hT, hTsub, hgen, hev, hclose, hiso⟩ := exists_generic_track hΦ h₀ h₁ hε
  have hGno := hrob G hclose
  refine hQ.isotopic hiso (hQ.of_finite_events G hG hT hTsub hgen (fun e he => ?_) h)
  obtain ⟨x, hx⟩ := hev e he
  exact hnear G hG e x hx fun i j k s t r ht h₁₂ h₂₃ =>
    (hGno e (Ioo_subset_Icc_self (hTsub he))).2 i j k s t r ht.eq₁₂ ht.eq₂₃ h₁₂ h₂₃

/-- A detour of a triple event gives the property of its track. -/
theorem IsTrackStable.of_hasDetour (hQ : IsTrackStable Q) {Bad : ℝ → ℝ → ℝ → Prop}
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {e : ℝ}
    (hdet : HasDetour Bad G e)
    (htrack : ∀ {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      (hΦ : IsIsotopyPath L₀ L₁ Φ), AvoidsTriples Bad Φ → ∀ {D₀ D₁ : PlaneDiagram n},
      D₀.IsProjectionOf L₀ → D₁.IsProjectionOf L₁ → Q L₀ L₁ (LinkCobordism.track Φ hΦ)) :
    HoldsNear Q G e := by
  obtain ⟨δ, hδ, hdet⟩ := hdet
  refine ⟨δ, hδ, fun s t h1 h2 h3 h4 hreg h => ?_⟩
  obtain ⟨Ψ, hΨ, hno, hiso⟩ := hdet s t h1 h2 h3 h4 h
  obtain ⟨Ds, hDs⟩ := hreg s ⟨le_rfl, by linarith⟩ h2.ne
  obtain ⟨Dt, hDt⟩ := hreg t ⟨by linarith, le_rfl⟩ h3.ne'
  exact hQ.isotopic hiso (htrack hΨ hno hDs hDt)

section

variable (hQ : IsTrackStable Q)
  (hnear : ∀ G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) → ∀ e x,
    Diagram.IsEventTimeAt (fun u i τ => vertProj (G u i τ)) e x → IsPositiveAt G e x →
    HoldsNear Q G e)
  {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  (hΦ : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n}

include hQ hnear

/-- The property holds of the track of an isotopy whose triple points are positive. -/
private theorem track_of_positive (hno : AvoidsTriples HasNonpositive Φ)
    (h₀ : D₀.IsProjectionOf L₀) (h₁ : D₁.IsProjectionOf L₁) :
    Q L₀ L₁ (LinkCobordism.track Φ hΦ) :=
  hQ.track_of_avoidsTriples isClosed_hasNonpositive
    (fun G hG _ _ he hsigns => hnear G hG _ _ he fun i j k s t r ht _ h₁₂ h₂₃ =>
      isPositiveSigns_of_not_hasNonpositive (hsigns i j k s t r ht h₁₂ h₂₃)) hΦ hno h₀ h₁

/-- The property holds of the track of an isotopy at whose triple points the middle branch crosses
another one positively. -/
private theorem track_of_positiveMiddle (hno : AvoidsTriples HasNegativeMiddle Φ)
    (h₀ : D₀.IsProjectionOf L₀) (h₁ : D₁.IsProjectionOf L₁) :
    Q L₀ L₁ (LinkCobordism.track Φ hΦ) := by
  refine hQ.track_of_avoidsTriples isClosed_hasNegativeMiddle (fun G hG e x he hsigns => ?_)
    hΦ hno h₀ h₁
  by_cases hb : IsPositiveAt G e x
  · exact hnear G hG e x he hb
  simp only [IsPositiveAt, not_forall] at hb
  obtain ⟨i, j, k, s₀, t₀, r₀, ht, -, h₁₂, h₂₃, -⟩ := hb
  exact hQ.of_hasDetour G (hasDetour_positive hG ht h₁₂ h₂₃ (hsigns i j k s₀ t₀ r₀ ht h₁₂ h₂₃))
    fun hΦ hno _ _ => track_of_positive hQ hnear hΦ hno

/-- A stable property that holds near positive events holds of the track of every isotopy between
links with diagrams. -/
theorem IsTrackStable.track (h₀ : D₀.IsProjectionOf L₀) (h₁ : D₁.IsProjectionOf L₁) :
    Q L₀ L₁ (LinkCobordism.track Φ hΦ) := by
  obtain ⟨G, T, h, hG, hT, hTsub, hgen, hev, -, hiso⟩ := exists_generic_track hΦ h₀ h₁ one_pos
  refine hQ.isotopic hiso (hQ.of_finite_events G hG hT hTsub hgen (fun e he => ?_) h)
  obtain ⟨x, hx⟩ := hev e he
  by_cases hb : IsPositiveAt G e x
  · exact hnear G hG e x hx hb
  simp only [IsPositiveAt, not_forall] at hb
  obtain ⟨i, j, k, s₀, t₀, r₀, ht, -, h₁₂, h₂₃, -⟩ := hb
  by_cases hmid : HasNegativeMiddle
      (planeDet (deriv (fun t => vertProj (G e i t)) s₀) (deriv (fun t => vertProj (G e j t)) t₀))
      (planeDet (deriv (fun t => vertProj (G e i t)) s₀) (deriv (fun t => vertProj (G e k t)) r₀))
      (planeDet (deriv (fun t => vertProj (G e j t)) t₀) (deriv (fun t => vertProj (G e k t)) r₀))
  · exact hQ.of_hasDetour G (hasDetour_half hG ht h₁₂ h₂₃ hmid.1)
      fun hΦ hno _ _ => track_of_positiveMiddle hQ hnear hΦ hno
  · exact hQ.of_hasDetour G (hasDetour_positive hG ht h₁₂ h₂₃ hmid)
      fun hΦ hno _ _ => track_of_positive hQ hnear hΦ hno

end

/-- The property holds of the track of every isotopy between links with diagrams. -/
theorem IsTrackClosed.track (hQ : IsTrackClosed Q)
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n}
    (h₀ : D₀.IsProjectionOf L₀) (h₁ : D₁.IsProjectionOf L₁) :
    Q L₀ L₁ (LinkCobordism.track Φ hΦ) :=
  hQ.toIsTrackStable.track (fun G hG _ _ => hQ.near_event G hG) hΦ h₀ h₁

end FloerLinks.CyclicThird

end
