/-
Lemmas only: pushes of tongues keep the first level an embedded surface of squares.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant

/-!
# The first level as a surface

The squares of level `0` of a state form a surface bounded by the curve if every edge of the curve
has one of them, every other edge none or two of opposite signs, and the squares at a vertex hold
no loop: every set of them that is not all of them, or any set at a vertex of the curve, has a
side at the vertex with one square of the set.  Pushes keep this.

## Main definitions

* `FloerLinks.GrigsbyNi.IsLevelSurface`

## Main results

* `FloerLinks.GrigsbyNi.IsLevelSurface.of_push`
* `FloerLinks.GrigsbyNi.IsLevelSurface.of_path`
-/

open Grid.Cubical

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

variable {ι : Type*}

/-- The squares of level `0` of the state form a surface bounded by the curve. -/
structure IsLevelSurface (sq : ι → Square) (a : TongueState ι) : Prop where
  /-- An edge of the curve has one square, along it. -/
  one : ∀ x y, curveChain a.S a.next x y ≠ 0 → ∃ t, a.lev t = 0 ∧
    edgeSign sq a.τ t x y = curveChain a.S a.next x y ∧
      ∀ r, a.lev r = 0 → edgeSign sq a.τ r x y ≠ 0 → r = t
  /-- An edge off the curve has none or two, of opposite signs. -/
  two : ∀ x y t, curveChain a.S a.next x y = 0 → a.lev t = 0 → edgeSign sq a.τ t x y ≠ 0 →
    ∃ r, r ≠ t ∧ a.lev r = 0 ∧ edgeSign sq a.τ r x y = -edgeSign sq a.τ t x y ∧
      ∀ e, a.lev e = 0 → edgeSign sq a.τ e x y ≠ 0 → e = t ∨ e = r
  /-- The squares at a vertex hold no loop, unless they are one loop off the curve. -/
  loopFree : ∀ (v : Vertex) (B : Finset ι), B.Nonempty →
    (∀ t ∈ B, a.lev t = 0 ∧ v ∈ squareVertices (sq t)) →
    (v ∈ a.S ∨ ∃ t, a.lev t = 0 ∧ v ∈ squareVertices (sq t) ∧ t ∉ B) →
      ∃ t ∈ B, ∃ w, (sq t).boundary v w ≠ 0 ∧ ∀ r ∈ B, (sq r).boundary v w ≠ 0 → r = t

variable {sq : ι → Square} {a b : TongueState ι} {t : ι} {u p q : Vertex}

/-- **A push keeps the first level a surface.** -/
theorem IsLevelSurface.of_push (ha : IsLevelSurface sq a) (hc : IsCurve a.S a.next)
    (h : IsPush sq a t u p q b) : IsLevelSurface sq b := by
  classical
  obtain ⟨hlev, hlev'⟩ := h.lev_eq
  obtain ⟨hsign, hsign'⟩ := h.sign_eq
  have hchain := (h.curve hc).2
  have hne : ∀ r x y, r ≠ t → edgeSign sq b.τ r x y = edgeSign sq a.τ r x y := fun r x y hr => by
    rw [edgeSign, edgeSign, hsign' r hr]
  have hnew : ∀ x y, edgeSign sq b.τ t x y = -edgeSign sq a.τ t x y := fun x y => by
    rw [edgeSign, edgeSign, hsign, Units.val_neg, neg_mul]
  have hnz : ∀ r x y, edgeSign sq b.τ r x y ≠ 0 ↔ edgeSign sq a.τ r x y ≠ 0 := fun r x y => by
    rw [edgeSign_ne_zero_iff, edgeSign_ne_zero_iff]
  have hfour : ∀ x y, edgeSign sq a.τ t x y ≠ 0 → ((x = u ∧ y = a.next u) ∨
      (x = a.next u ∧ y = u)) ∨ (curveChain a.S a.next x y = 0 ∧ (x = p ∨ x = q ∨ y = p ∨ y = q)) :=
    fun x y hxy => by
    rcases h.edge_cases hxy with h' | h' | h'
    · exact .inl h'
    · exact .inr ⟨(h.new_edge hc h').1, by tauto⟩
    · exact .inr ⟨by rw [curveChain_swap a.S a.next y x, (h.new_edge hc h').1, neg_zero], by tauto⟩
  have hold : ∀ x y, (x = u ∧ y = a.next u) ∨ (x = a.next u ∧ y = u) →
      edgeSign sq a.τ t x y = curveChain a.S a.next x y ∧ curveChain a.S a.next x y ≠ 0 := by
    rintro x y (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩) <;> rw [e₁, e₂]
    · rw [(h.old_edge hc).1, (h.edgeSign_sides hc).1]
      simp
    · rw [curveChain_swap a.S a.next u (a.next u), edgeSign_swap, (h.old_edge hc).1,
        (h.edgeSign_sides hc).1]
      simp
  have hS : ∀ {v}, v ∈ b.S → v = p ∨ v = q ∨ v ∈ a.S := fun {v} hv => by
    rw [h.curve_eq.1] at hv
    simpa [Finset.mem_insert] using hv
  by_cases h0 : a.lev t = 0
  · -- the square leaves the first level
    rw [if_pos h0] at hlev
    have hA : ∀ r, b.lev r = 0 ↔ r ≠ t ∧ a.lev r = 0 := fun r => by
      rcases eq_or_ne r t with rfl | hr
      · simp [hlev]
      · simp [hr, hlev' r hr]
    refine ⟨fun x y hxy => ?_, fun x y e hxy he hes => ?_, fun v B hB hBv hv => ?_⟩
    · rw [hchain] at hxy ⊢
      by_cases ht : edgeSign sq a.τ t x y = 0
      · rw [ht, sub_zero] at hxy ⊢
        obtain ⟨r, hr0, hrs, huniq⟩ := ha.one x y hxy
        have hrt : r ≠ t := fun e => hxy (by rw [← hrs, e, ht])
        exact ⟨r, (hA r).2 ⟨hrt, hr0⟩, by rw [hne r x y hrt, hrs],
          fun e he hes => huniq e ((hA e).1 he).2 ((hnz e x y).1 hes)⟩
      · rcases hfour x y ht with h' | ⟨hz, -⟩
        · exact absurd (by rw [(hold x y h').1, sub_self]) hxy
        rw [hz, zero_sub]
        obtain ⟨r, hrt, hr0, hrs, huniq⟩ := ha.two x y t hz h0 ht
        exact ⟨r, (hA r).2 ⟨hrt, hr0⟩, by rw [hne r x y hrt, hrs],
          fun e he hes =>
            (huniq e ((hA e).1 he).2 ((hnz e x y).1 hes)).resolve_left ((hA e).1 he).1⟩
    · obtain ⟨het, he0⟩ := (hA e).1 he
      have hes' := (hnz e x y).1 hes
      have ht : edgeSign sq a.τ t x y = 0 := by
        by_contra ht
        rw [hchain] at hxy
        rcases hfour x y ht with h' | ⟨hz, -⟩
        · obtain ⟨r, -, -, huniq⟩ := ha.one x y (hold x y h').2
          exact het ((huniq e he0 hes').trans (huniq t h0 ht).symm)
        · exact ht (by rwa [hz, zero_sub, neg_eq_zero] at hxy)
      rw [hchain, ht, sub_zero] at hxy
      obtain ⟨r, hre, hr0, hrs, huniq⟩ := ha.two x y e hxy he0 hes'
      have hrt : r ≠ t := fun e' => hes' (by rw [e', ht] at hrs; omega)
      exact ⟨r, hre, (hA r).2 ⟨hrt, hr0⟩, by rw [hne r x y hrt, hne e x y het, hrs],
        fun e' he' hes' => huniq e' ((hA e').1 he').2 ((hnz e' x y).1 hes')⟩
    · refine ha.loopFree v B hB (fun r hr => ⟨((hA r).1 (hBv r hr).1).2, (hBv r hr).2⟩) ?_
      have htB : t ∉ B := fun e => ((hA t).1 (hBv t e).1).1 rfl
      have hsides := h.edgeSign_sides hc
      rcases hv with hv | ⟨r, hr, hrv, hrB⟩
      · rcases hS hv with rfl | rfl | hv
        · exact .inr ⟨t, h0, mem_squareVertices_of_boundary_ne_zero (v := u)
            ((edgeSign_ne_zero_iff a.τ t _ _).1 (by rw [hsides.2.2.2]; norm_num)), htB⟩
        · exact .inr ⟨t, h0, mem_squareVertices_of_boundary_ne_zero (v := p)
            ((edgeSign_ne_zero_iff a.τ t _ _).1 (by rw [hsides.2.2.1]; norm_num)), htB⟩
        · exact .inl hv
      · exact .inr ⟨r, ((hA r).1 hr).2, hrv, hrB⟩
  · -- the square joins the first level
    rw [if_neg h0] at hlev
    have hA : ∀ r, b.lev r = 0 ↔ r = t ∨ a.lev r = 0 := fun r => by
      rcases eq_or_ne r t with rfl | hr
      · simp [hlev]
      · simp [hr, hlev' r hr]
    have hfree : ∀ r x y, a.lev r = 0 → (x = p ∨ x = q ∨ y = p ∨ y = q) →
        (sq r).boundary x y = 0 := fun r x y hr hxy => by
      obtain ⟨hp, hq⟩ := h.fresh h0 r hr
      by_contra hne
      have h1 := mem_squareVertices_of_boundary_ne_zero hne
      have h2 : y ∈ squareVertices (sq r) := mem_squareVertices_of_boundary_ne_zero (u := y)
        (v := x) (by rw [boundary_swap]; exact neg_ne_zero.2 hne)
      rcases hxy with rfl | rfl | rfl | rfl <;> contradiction
    refine ⟨fun x y hxy => ?_, fun x y e hxy he hes => ?_, fun v B hB hBv hv => ?_⟩
    · rw [hchain] at hxy ⊢
      by_cases ht : edgeSign sq a.τ t x y = 0
      · rw [ht, sub_zero] at hxy ⊢
        obtain ⟨r, hr0, hrs, huniq⟩ := ha.one x y hxy
        have hrt : r ≠ t := fun e => hxy (by rw [← hrs, e, ht])
        refine ⟨r, (hA r).2 (.inr hr0), by rw [hne r x y hrt, hrs], fun e he hes => ?_⟩
        rcases (hA e).1 he with rfl | he
        · exact absurd ((hnz e x y).1 hes) (not_not.2 ht)
        · exact huniq e he ((hnz e x y).1 hes)
      · rcases hfour x y ht with h' | ⟨hz, hpq⟩
        · exact absurd (by rw [(hold x y h').1, sub_self]) hxy
        rw [hz, zero_sub]
        refine ⟨t, hlev, hnew x y, fun e he hes => ?_⟩
        rcases (hA e).1 he with rfl | he
        · rfl
        · exact absurd (hfree e x y he hpq) ((edgeSign_ne_zero_iff _ _ _ _).1 hes)
    · have hes' := (hnz e x y).1 hes
      by_cases ht : edgeSign sq a.τ t x y = 0
      · rw [hchain, ht, sub_zero] at hxy
        have het : e ≠ t := fun e' => hes' (by rw [e', ht])
        obtain ⟨r, hre, hr0, hrs, huniq⟩ := ha.two x y e hxy (((hA e).1 he).resolve_left het) hes'
        have hrt : r ≠ t := fun e' => hes' (by rw [e', ht] at hrs; omega)
        refine ⟨r, hre, (hA r).2 (.inr hr0), by rw [hne r x y hrt, hne e x y het, hrs],
          fun e' he' hes'' => ?_⟩
        rcases (hA e').1 he' with rfl | he'
        · exact absurd ((hnz e' x y).1 hes'') (not_not.2 ht)
        · exact huniq e' he' ((hnz e' x y).1 hes'')
      rcases hfour x y ht with h' | ⟨hz, -⟩
      swap
      · exact absurd hxy (by rw [hchain, hz, zero_sub]; exact neg_ne_zero.2 ht)
      obtain ⟨r, hr0, hrs, huniq⟩ := ha.one x y (hold x y h').2
      have hrt : r ≠ t := fun e' => h0 (e' ▸ hr0)
      have key : edgeSign sq b.τ r x y = -edgeSign sq b.τ t x y := by
        rw [hne r x y hrt, hnew, neg_neg, hrs, (hold x y h').1]
      have htwo : ∀ e', b.lev e' = 0 → edgeSign sq b.τ e' x y ≠ 0 → e' = t ∨ e' = r :=
        fun e' he' hes'' => ((hA e').1 he').imp_right fun h'' => huniq e' h'' ((hnz e' x y).1 hes'')
      rcases htwo e he hes with rfl | rfl
      · exact ⟨r, hrt, (hA r).2 (.inr hr0), key, htwo⟩
      · exact ⟨t, hrt.symm, hlev, by rw [key, neg_neg],
          fun e' he' hes'' => (htwo e' he' hes'').symm⟩
    · by_cases htB : t ∈ B
      · -- a side of the new square at a new vertex is free
        have side : ∀ w, edgeSign sq a.τ t v w ≠ 0 → (v = p ∨ v = q ∨ w = p ∨ w = q) →
            ∃ s ∈ B, ∃ w', (sq s).boundary v w' ≠ 0 ∧
              ∀ r ∈ B, (sq r).boundary v w' ≠ 0 → r = s := fun w hw hpq =>
          ⟨t, htB, w, (edgeSign_ne_zero_iff _ _ _ _).1 hw, fun r hr hrw =>
            ((hA r).1 (hBv r hr).1).resolve_right fun hr0 => hrw (hfree r v w hr0 hpq)⟩
        obtain ⟨s₁, s₂, s₃, s₄⟩ := h.edgeSign_sides hc
        rcases h.mem_four (hBv t htB).2 with rfl | rfl | rfl | rfl
        · exact side p (by rw [edgeSign_swap, s₄]; norm_num) (.inr (.inr (.inl rfl)))
        · exact side q (by rw [s₂]; norm_num) (.inr (.inr (.inr rfl)))
        · exact side u (by rw [s₄]; norm_num) (.inl rfl)
        · exact side p (by rw [s₃]; norm_num) (.inr (.inl rfl))
      have hB0 : ∀ r ∈ B, a.lev r = 0 ∧ v ∈ squareVertices (sq r) := fun r hr =>
        ⟨((hA r).1 (hBv r hr).1).resolve_left (fun e => htB (e ▸ hr)), (hBv r hr).2⟩
      obtain ⟨r₀, hr₀⟩ := hB
      have hvpq : v ≠ p ∧ v ≠ q := by
        obtain ⟨hp, hq⟩ := h.fresh h0 r₀ (hB0 r₀ hr₀).1
        exact ⟨fun e => hp (e ▸ (hB0 r₀ hr₀).2), fun e => hq (e ▸ (hB0 r₀ hr₀).2)⟩
      refine ha.loopFree v B ⟨r₀, hr₀⟩ hB0 ?_
      rcases hv with hv | ⟨r, hr, hrv, hrB⟩
      · rcases hS hv with rfl | rfl | hv
        exacts [absurd rfl hvpq.1, absurd rfl hvpq.2, .inl hv]
      · rcases (hA r).1 hr with rfl | hr
        · rcases h.mem_four hrv with rfl | rfl | rfl | rfl
          exacts [.inl h.mem, .inl (h.next_mem hc).1, absurd rfl hvpq.1, absurd rfl hvpq.2]
        · exact .inr ⟨r, hr, hrv, hrB⟩

/-- **A tongue path keeps the first level a surface.** -/
theorem IsLevelSurface.of_path [Fintype ι] {l : List ι} (ha : IsLevelSurface sq a)
    (hr : a.IsReady sq) (h : IsTonguePath sq a l b) : IsLevelSurface sq b := by
  induction h with
  | nil => exact ha
  | cons hp _ ih => exact ih (ha.of_push hr.curve hp) (hp.isReady hr.curve hr)

end FloerLinks.GrigsbyNi
