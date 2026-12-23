import Canon.Lemmas.FoamCategories.WebDrawing.OfPlane
import Canon.Lemmas.KhovanovRozansky.GraphDrawing.Web

/-!
# Planar marked graphs are the drawn ones

The condition `KhovanovRozansky.IsPlanar` on the wide edges and arcs of a marked graph is Euler's
formula. It holds exactly when the graph is drawn in the disc without crossings, with the sides left
and right at the wide edges that the graph gives them.

## Main results

* `KhovanovRozansky.isPlanar_iff_exists_isDrawing`
* `KhovanovRozansky.ClosedGraph.exists_isDrawing`
-/

open Set Filter Topology

namespace KhovanovRozansky

variable {M : Type} {wide : List (Fin 4 → M)} {arcs : List (M × M)}

namespace Segment

variable [Finite M] {after before : M → Segment wide arcs}
  (ha : ∀ s m, start s = .inl m ↔ s = after m) (hb : ∀ s m, stop s = .inl m ↔ s = before m)

/-- A marked graph is drawn when its web lies in the disc. -/
theorem exists_isDrawing (h : (web ha hb).IsPlane) : ∃ p γ, IsDrawing wide arcs p γ := by
  obtain ⟨γ, θ, h⟩ := h.exists_isDrawing
  have hne : ∀ x, ∃ e, e ∈ (web ha hb).star (Finite.equivFin _ x) := fun x => by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ ((web ha hb).outs_ne_nil (Finite.equivFin _ x))
    exact ⟨(s, true), (web ha hb).mem_star.2 (.inl ⟨rfl, hs⟩)⟩
  choose e he using hne
  have hstart := fun s : Segment wide arcs => (mem_star_web_true ha hb (s := s)).2 rfl
  have hstop := fun s : Segment wide arcs => (mem_star_web_false ha hb (s := s)).2 rfl
  have key : ∀ v e₁ e₂ e₃, (web ha hb).star v = [e₁, e₂, e₃] → LeaveAnticlockwise
      ![(web ha hb).fromEnd γ e₁, (web ha hb).fromEnd γ e₂, (web ha hb).fromEnd γ e₃] := by
    intro v e₁ e₂ e₃ hv
    have h1 := h.order v
    have h2 := h.direction v
    rw [hv] at h1 h2
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h1 h2
    refine ⟨![θ e₁, θ e₂, θ e₃], Fin.strictMono_iff_lt_succ.2 fun i => ?_, h1.1.2.2, fun i => ?_⟩
    · fin_cases i
      · exact h1.1.1.1
      · exact h1.2.1.1
    · fin_cases i
      · exact h2.1
      · exact h2.2.1
      · exact h2.2.2
  refine ⟨fun x => (web ha hb).fromEnd γ (e x) 0, fun s => γ (.inr s), fun x y hxy => ?_,
    fun s => h.continuousOn _, fun s t ht => ?_, fun s => ?_, fun s => ?_,
    fun s s' t ht t' ht' hst => ?_, fun k => ?_, fun k => ?_⟩
  · exact (Finite.equivFin _).injective
      ((web ha hb).eq_of_mem_star (((h.vertex _ _ (he y)).2 _).1 hxy) (he x)).symm
  · rcases ht.1.eq_or_lt with rfl | h0
    · exact (h.vertex _ _ (hstart s)).1
    · rcases ht.2.eq_or_lt with rfl | h1
      · simpa [FoamCat.MarkedWeb.fromEnd] using (h.vertex _ _ (hstop s)).1
      · exact h.norm_lt _ t ⟨h0, h1⟩
  · simpa [FoamCat.MarkedWeb.fromEnd] using ((h.vertex _ _ (he (start s))).2 _).2 (hstart s)
  · simpa [FoamCat.MarkedWeb.fromEnd] using ((h.vertex _ _ (he (stop s))).2 _).2 (hstop s)
  · obtain ⟨h1, h2⟩ := h.eq_of_eq _ _ t ht t' ht' hst
    exact ⟨Sum.inr_injective h1, h2⟩
  · refine key (Finite.equivFin _ (.inr (k, true))) (.inr (.inr (k, some 1)), true)
      (.inr (.inr (k, some 0)), true) (.inr (.inr (k, none)), false) ?_
    rw [star_web]
    rfl
  · refine key (Finite.equivFin _ (.inr (k, false))) (.inr (.inr (k, none)), true)
      (.inr (.inr (k, some 3)), false) (.inr (.inr (k, some 2)), false) ?_
    rw [star_web]
    rfl

/-- The web of a drawn marked graph lies in the disc. -/
theorem isPlane_web {p : M ⊕ Fin wide.length × Bool → ℂ} {γ : Segment wide arcs → ℝ → ℂ}
    (h : IsDrawing wide arcs p γ) : (web ha hb).IsPlane := by
  classical
  set η := (web ha hb).fromEnd (Sum.elim (fun e => e.elim) γ) with hη
  have hpt : ∀ e, ‖η e 0‖ < 1 ∧ ∃ x, η e 0 = p x ∧
      ∀ y, e ∈ (web ha hb).star (Finite.equivFin _ y) ↔ x = y := by
    rintro ⟨e | s, _ | _⟩
    · exact e.elim
    · exact e.elim
    · have h1 : η (.inr s, false) 0 = γ s 1 := by simp [hη, FoamCat.MarkedWeb.fromEnd]
      rw [h1]
      exact ⟨h.norm_lt s 1 (by simp), _, h.stop s, fun y => mem_star_web_false ha hb⟩
    · have h1 : η (.inr s, true) 0 = γ s 0 := by simp [hη, FoamCat.MarkedWeb.fromEnd]
      rw [h1]
      exact ⟨h.norm_lt s 0 (by simp), _, h.start s, fun y => mem_star_web_true ha hb⟩
  have hturn : ∀ v e₁ e₂ e₃, (web ha hb).star v = [e₁, e₂, e₃] →
      LeaveAnticlockwise ![η e₁, η e₂, η e₃] → ∃ θ : (web ha hb).End → ℝ,
        (∀ e ∈ (web ha hb).star v, Tendsto (fun t => (η e t - η e 0) / ‖η e t - η e 0‖)
          (𝓝[>] 0) (𝓝 (Complex.exp (θ e * Complex.I)))) ∧
        ((web ha hb).star v).Pairwise fun e e' => θ e < θ e' ∧ θ e' < θ e + 2 * Real.pi := by
    rintro v e₁ e₂ e₃ hv ⟨θ, hθ, hθ', hd⟩
    have hnd := (web ha hb).nodup_star v
    rw [hv] at hnd ⊢
    obtain ⟨φ, h1, h2, h3⟩ : ∃ φ : (web ha hb).End → ℝ, φ e₁ = θ 0 ∧ φ e₂ = θ 1 ∧ φ e₃ = θ 2 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact ⟨fun e => if e = e₁ then θ 0 else if e = e₂ then θ 1 else θ 2, if_pos rfl,
        (if_neg (Ne.symm hnd.1.1)).trans (if_pos rfl),
        (if_neg (Ne.symm hnd.1.2)).trans (if_neg (Ne.symm hnd.2.1))⟩
    have h01 : θ 0 < θ 1 := hθ (by decide)
    have h12 : θ 1 < θ 2 := hθ (by decide)
    refine ⟨φ, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h1, h2, h3]
      exact ⟨hd 0, hd 1, hd 2⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, h1, h2, h3]
      refine ⟨⟨⟨h01, by linarith⟩, h01.trans h12, hθ'⟩, ⟨h12, by linarith⟩, by simp⟩
  refine FoamCat.MarkedWeb.isPlane_of_curves (γ := Sum.elim (fun e => e.elim) γ) ?_ ?_ ?_
    (fun v e he => ?_) (fun e he => ?_) fun v hv => ?_
  · rintro (e | s)
    · exact e.elim
    · exact h.continuousOn s
  · rintro (e | s) t ht
    · exact e.elim
    · exact h.norm_lt s t ⟨ht.1.le, ht.2.le⟩
  · rintro (e | s) (e' | s') t ht t' ht' hst
    · exact e.elim
    · exact e.elim
    · exact e'.elim
    · obtain ⟨rfl, rfl⟩ := h.eq_of_eq s s' t ht t' ht' hst
      exact ⟨rfl, rfl⟩
  · obtain ⟨y, rfl⟩ := (Finite.equivFin _).surjective v
    obtain ⟨h1, x, h2, h3⟩ := hpt e
    refine ⟨h1, fun e' => ?_⟩
    obtain ⟨-, x', h2', h3'⟩ := hpt e'
    rw [← hη, h2, h2', h.injective.eq_iff, h3', (h3 y).1 he]
  · obtain ⟨-, x, -, h3⟩ := hpt e
    exact absurd ((h3 x).2 rfl) (he _)
  · obtain ⟨m | ⟨k, _ | _⟩, rfl⟩ := (Finite.equivFin _).surjective v
    · rw [star_web] at hv
      simp [leaving, entering] at hv
    · refine hturn _ (.inr (.inr (k, none)), true) (.inr (.inr (k, some 3)), false)
        (.inr (.inr (k, some 2)), false) ?_ (h.entering k)
      rw [star_web]
      rfl
    · refine hturn _ (.inr (.inr (k, some 1)), true) (.inr (.inr (k, some 0)), true)
        (.inr (.inr (k, none)), false) ?_ (h.leaving k)
      rw [star_web]
      rfl

end Segment

/-- **Planar marked graphs are the drawn ones.** Let the wide edges and arcs of a marked graph be
such that at every mark one piece ends and one piece starts. They are planar exactly when the graph
is drawn in the disc without crossings, with the sides left and right at the wide edges as listed.
-/
theorem isPlanar_iff_exists_isDrawing (h₁ : (headMarks wide arcs).Nodup)
    (h₂ : ∀ m, m ∈ headMarks wide arcs) (h₃ : (tailMarks wide arcs).Nodup)
    (h₄ : ∀ m, m ∈ tailMarks wide arcs) :
    IsPlanar wide arcs ↔ ∃ p γ, IsDrawing wide arcs p γ := by
  classical
  obtain ⟨after, ha⟩ := Segment.exists_after h₃ h₄
  obtain ⟨before, hb⟩ := Segment.exists_before h₁ h₂
  let _ : Fintype M := ⟨(headMarks wide arcs).toFinset, fun m => List.mem_toFinset.2 (h₂ m)⟩
  have hM : Nat.card M = 2 * wide.length + arcs.length := by
    rw [Nat.card_eq_fintype_card]
    refine (List.toFinset_card_of_nodup h₁).trans ?_
    simp [headMarks, mul_comm]
  rw [← Segment.isPlane_web_iff ha hb hM]
  exact ⟨Segment.exists_isDrawing ha hb, fun ⟨_, _, h⟩ => Segment.isPlane_web ha hb h⟩

/-- **Every closed graph is drawn in the disc.** -/
theorem ClosedGraph.exists_isDrawing (Γ : ClosedGraph M) : ∃ p γ, IsDrawing Γ.wide Γ.arcs p γ :=
  (isPlanar_iff_exists_isDrawing Γ.nodup_headMarks Γ.mem_headMarks Γ.nodup_tailMarks
    Γ.mem_tailMarks).1 Γ.isPlanar

end KhovanovRozansky
