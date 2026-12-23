/-
Cutting segments in a disc, in every completion of what is inside.
-/
import Canon.Lemmas.FloerLinks.SmallMove.Subdivision
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Mathlib.Algebra.CharP.Invertible

/-!
# Cuts in a disc in other surroundings

A subdivision of a diagram that keeps it outside a disc cuts only segments in the disc and keeps
the numbers of the crossings outside.  So two diagrams that are these two inside the disc and
agree outside are a subdivision too, with the same renumbering inside, whose sign is that of the
given one on choices that agree inside.

## Main results

* `FloerLinks.InnerMoves.exists_cut_lift`: the subdivision in other surroundings.
* `FloerLinks.InnerMoves.renumberSign_lift`: its sign.
-/

open Set GlFoam FoamCat

namespace FloerLinks.InnerMoves

variable {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}
  {p : Fin D'.numEdges → Fin D.numEdges} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- The choice at a crossing inside. -/
theorem innerState_sub (D : DrawnDiagram) (r : D.State) {c : Fin D.numCrossings}
    (hc : m ≤ (c : ℕ)) : innerState D m r ((c : ℕ) - m) = r c := by
  have hlt : m + ((c : ℕ) - m) < D.numCrossings := by omega
  rw [innerState, dif_pos hlt, show (⟨m + ((c : ℕ) - m), hlt⟩ : Fin D.numCrossings) = c from
    Fin.ext (by simp; exact Nat.add_sub_of_le hc)]

section Cut

variable (hA : AgreeOutside D D' U m) (h : IsSegmentSubdivision D D' p σ)
include hA h

/-- A piece is in the disc exactly if its segment is. -/
theorem inDisc_parent_iff (e : Fin D'.numEdges) : InDisc D U (p e) ↔ InDisc D' U e := by
  obtain ⟨hU, -, -, -, -, hD, -, -, -⟩ := hA
  refine ⟨fun hin => ⟨hU.convex.segment_subset hin.1 hin.2 (h.tail_mem e),
    hU.convex.segment_subset hin.1 hin.2 (h.head_mem e)⟩, fun hin =>
    (hD.2.1 (p e)).resolve_right fun hout => ?_⟩
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (D'.tail e) (D'.head e)
  exact eq_empty_iff_forall_notMem.1 hout _
    ⟨h.segment_subset e (openSegment_subset_segment ℝ _ _ hm),
      hU.openSegment_subset hin.1 hin.2 (D'.tail_ne_head e) hm⟩

/-- A crossing outside keeps its number. -/
theorem crossing_outer {c : Fin D.numCrossings} (hc : (c : ℕ) < m) : (σ c : ℕ) = c := by
  obtain ⟨-, -, -, -, -, -, hD', -, hcross⟩ := hA
  obtain ⟨q, -⟩ := hcross c ⟨c, hc.trans_le hD'.1⟩ rfl hc
  have he := tail_injective D' ((h.over c).2.1.trans q)
  exact congrArg Fin.val (Sum.inl.inj (D'.crossing_injective
    (a₁ := .inl (σ c)) (a₂ := .inl ⟨c, hc.trans_le hD'.1⟩) he))

/-- A crossing inside goes to one inside. -/
theorem crossing_inner {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) : m ≤ (σ c : ℕ) := by
  obtain ⟨hU, -, hne, -, -, hD, hD', -, -⟩ := hA
  by_contra hlt
  refine (not_inDisc_of_outer hU.convex hne hD' (not_le.1 hlt)).1 ?_
  obtain ⟨-, h₁, h₂⟩ := h.over c
  show D'.tail _ ∈ U ∧ D'.head _ ∈ U
  rw [h₁, h₂]
  exact (hD.2.2.2 c hc).1

variable (hA' : AgreeOutside E E' U m') (hs : SameInside D E U m m')
  (hs' : SameInside D' E' U m m')
include hA' hs hs'

/-- **The cut in other surroundings.** -/
theorem exists_cut_lift :
    ∃ (q : Fin E'.numEdges → Fin E.numEdges) (τ : Fin E.numCrossings ≃ Fin E'.numCrossings),
      IsSegmentSubdivision E E' q τ ∧ (∀ c : Fin E.numCrossings, (c : ℕ) < m' → (τ c : ℕ) = c) ∧
      ∀ (c : Fin E.numCrossings) (c₀ : Fin D.numCrossings), m ≤ (c₀ : ℕ) →
        (c : ℕ) + m = c₀ + m' → (τ c : ℕ) + m = σ c₀ + m' := by
  classical
  obtain ⟨hU, -, hne, -, -, hD, hD', -, -⟩ := id hA
  obtain ⟨-, -, -, -, -, hE, hE', -, hcross⟩ := id hA'
  -- crossings
  have hτ : ∀ c : Fin E.numCrossings, ∃ c' : Fin E'.numCrossings,
      ((c : ℕ) < m' → (c' : ℕ) = c) ∧ ∀ c₀ : Fin D.numCrossings, m ≤ (c₀ : ℕ) →
        (c : ℕ) + m = c₀ + m' → (c' : ℕ) + m = σ c₀ + m' := fun c => by
    by_cases hc : (c : ℕ) < m'
    · exact ⟨⟨c, hc.trans_le hE'.1⟩, fun _ => rfl, fun c₀ h₀ e => absurd hc (by omega)⟩
    · have h₁ := hs.2.1
      have h₂ := hs'.2.1
      have h₃ := c.2
      let c₀ : Fin D.numCrossings := ⟨(c : ℕ) + m - m', by omega⟩
      have h₄ := crossing_inner hA h (c := c₀) (by simp [c₀]; omega)
      have h₅ := (σ c₀).2
      refine ⟨⟨(σ c₀ : ℕ) + m' - m, by omega⟩, fun h' => absurd h' hc, fun d hd e => ?_⟩
      obtain rfl : d = c₀ := Fin.ext (by simp [c₀]; omega)
      show (σ c₀ : ℕ) + m' - m + m = _
      omega
  choose τ hout hin using hτ
  have hτi : Function.Injective τ := fun a b hab => by
    have e := congrArg Fin.val hab
    have h₁ := hs.2.1
    have ha := a.2
    have hb := b.2
    have value : ∀ c : Fin E.numCrossings, ¬(c : ℕ) < m' → ∃ c₀ : Fin D.numCrossings,
        (c : ℕ) + m = c₀ + m' ∧ (τ c : ℕ) + m = σ c₀ + m' ∧ m ≤ (σ c₀ : ℕ) := fun c hc => by
      have h₃ := c.2
      refine ⟨⟨(c : ℕ) + m - m', by omega⟩, by simp; omega, ?_, ?_⟩
      · exact hin c _ (by simp; omega) (by simp; omega)
      · exact crossing_inner hA h (by simp; omega)
    by_cases ha' : (a : ℕ) < m' <;> by_cases hb' : (b : ℕ) < m'
    · exact Fin.ext (by rw [← hout a ha', ← hout b hb', e])
    · obtain ⟨d, -, hd, hd'⟩ := value b hb'
      have := hout a ha'
      omega
    · obtain ⟨d, -, hd, hd'⟩ := value a ha'
      have := hout b hb'
      omega
    · obtain ⟨d, hd₀, hd, hd'⟩ := value a ha'
      obtain ⟨d', hd₀', hd₁, hd₂⟩ := value b hb'
      obtain rfl : d = d' := σ.injective (Fin.ext (by omega))
      exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin E.numCrossings) = Fintype.card (Fin E'.numCrossings) := by
    have := Fintype.card_congr σ
    have h₁ := hs.2.1
    have h₂ := hs'.2.1
    simp only [Fintype.card_fin] at this ⊢
    omega
  -- segments
  have hq : ∀ e : Fin E'.numEdges, ∃ a : Fin E.numEdges,
      (¬InDisc E' U e → E.tail a = E'.tail e ∧ E.head a = E'.head e) ∧
      (InDisc E' U e → ∃ f, D'.tail f = E'.tail e ∧ D'.head f = E'.head e ∧
        E.tail a = D.tail (p f) ∧ E.head a = D.head (p f)) := fun e => by
    by_cases he : InDisc E' U e
    · obtain ⟨f, hf, f₁, f₂⟩ := exists_inDisc_of_sameInside (sameInside_symm hs') he
      obtain ⟨a, -, a₁, a₂⟩ :=
        exists_inDisc_of_sameInside hs ((inDisc_parent_iff hA h f).2 hf)
      exact ⟨a, fun q => absurd he q, fun _ => ⟨f, f₁.symm, f₂.symm, a₁.symm, a₂.symm⟩⟩
    · obtain ⟨a, -, a₁, a₂⟩ := hA'.symm.exists_not_inDisc he
      exact ⟨a, fun _ => ⟨a₁.symm, a₂.symm⟩, fun q => absurd q he⟩
  choose q qout qin using hq
  -- a segment of the first completion is found from one of the second
  have first : ∀ {a : Fin E.numEdges} {e : Fin E'.numEdges} {f : Fin D'.numEdges},
      InDisc D' U f → E'.tail e = D'.tail f → E'.head e = D'.head f →
      E.tail a = D.tail (p f) → q e = a := fun {a e f} hf et eh ea => by
    obtain ⟨f', f₁, -, a₁, -⟩ := qin e (by unfold InDisc; rw [et, eh]; exact hf)
    obtain rfl : f' = f := tail_injective D' (f₁.trans et)
    exact tail_injective E (a₁.trans ea.symm)
  have outer : ∀ {a : Fin E.numEdges} {e : Fin E'.numEdges}, ¬InDisc E' U e →
      E.tail a = E'.tail e → q e = a := fun {a e} he ea =>
    tail_injective E ((qout e he).1.trans ea.symm)
  have cross : ∀ {a : Fin E.numEdges} {e : Fin E'.numEdges} {a₀ : Fin D.numEdges}
      {e₀ : Fin D'.numEdges}, InDisc D U a₀ →
      p e₀ = a₀ ∧ D'.tail e₀ = D.tail a₀ ∧ D'.head e₀ = D.head a₀ →
      D.tail a₀ = E.tail a → D.head a₀ = E.head a → D'.tail e₀ = E'.tail e →
      D'.head e₀ = E'.head e →
      q e = a ∧ E'.tail e = E.tail a ∧ E'.head e = E.head a := fun {a e a₀ e₀} ha hp at' ah et eh =>
    ⟨first ((inDisc_parent_iff hA h e₀).1 (hp.1.symm ▸ ha)) et.symm eh.symm (by rw [hp.1, at']),
      by rw [← et, hp.2.1, at'], by rw [← eh, hp.2.2, ah]⟩
  refine ⟨q, Equiv.ofBijective τ ((Fintype.bijective_iff_injective_and_card τ).2 ⟨hτi, hcard⟩),
    ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun a => ?_, fun a => ?_, fun c => ?_, fun c => ?_⟩,
    hout, fun c c₀ h₀ e => hin c c₀ h₀ e⟩
  · by_cases he : InDisc E' U e
    · obtain ⟨f, f₁, -, a₁, a₂⟩ := qin e he
      rw [a₁, a₂, ← f₁]
      exact h.tail_mem f
    · rw [(qout e he).1, (qout e he).2]
      exact left_mem_segment ℝ _ _
  · by_cases he : InDisc E' U e
    · obtain ⟨f, -, f₂, a₁, a₂⟩ := qin e he
      rw [a₁, a₂, ← f₂]
      exact h.head_mem f
    · rw [(qout e he).1, (qout e he).2]
      exact right_mem_segment ℝ _ _
  · by_cases he : InDisc E' U e
    · obtain ⟨f, f₁, f₂, a₁, a₂⟩ := qin e he
      rw [a₁, a₂, ← f₁, ← f₂]
      exact h.forward f
    · rw [(qout e he).1, (qout e he).2]
      exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
  · by_cases ha : InDisc E U a
    · obtain ⟨a₀, ha₀, t₀, -⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) ha
      obtain ⟨f, rfl, hf⟩ := h.exists_first a₀
      have hf' := (inDisc_parent_iff hA h f).1 ha₀
      obtain ⟨e, -, e₁, e₂⟩ := exists_inDisc_of_sameInside hs' hf'
      exact ⟨e, first hf' e₁.symm e₂.symm t₀, e₁.symm.trans (hf.trans t₀.symm)⟩
    · obtain ⟨e, he, e₁, -⟩ := hA'.exists_not_inDisc ha
      exact ⟨e, outer he e₁, e₁.symm⟩
  · by_cases ha : InDisc E U a
    · obtain ⟨a₀, ha₀, t₀, h₀⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) ha
      obtain ⟨f, rfl, hf⟩ := h.exists_last a₀
      have hf' := (inDisc_parent_iff hA h f).1 ha₀
      obtain ⟨e, -, e₁, e₂⟩ := exists_inDisc_of_sameInside hs' hf'
      exact ⟨e, first hf' e₁.symm e₂.symm t₀, e₂.symm.trans (hf.trans h₀.symm)⟩
    · obtain ⟨e, he, e₁, e₂⟩ := hA'.exists_not_inDisc ha
      exact ⟨e, outer he e₁, e₂.symm⟩
  all_goals
    simp only [Equiv.ofBijective_apply]
    by_cases hc : (c : ℕ) < m'
    · obtain ⟨o₁, o₂, u₁, u₂⟩ := hcross c (τ c) (hout c hc).symm hc
      have hlt : (τ c : ℕ) < m' := by rw [hout c hc]; exact hc
      obtain ⟨no, nu⟩ := not_inDisc_of_outer hU.convex hne hE' hlt
      first
      | exact ⟨outer no o₁, o₁.symm, o₂.symm⟩
      | exact ⟨outer nu u₁, u₁.symm, u₂.symm⟩
    · have h₁ := hs.2.1
      have h₃ := c.2
      let c₀ : Fin D.numCrossings := ⟨(c : ℕ) + m - m', by omega⟩
      have h₄ : m ≤ (c₀ : ℕ) := by simp [c₀]; omega
      have h₅ := hin c c₀ h₄ (by simp [c₀]; omega)
      obtain ⟨o₁, o₂, u₁, u₂⟩ := hs.2.2 c₀ c h₄ (by simp [c₀]; omega)
      obtain ⟨o₁', o₂', u₁', u₂'⟩ := hs'.2.2 (σ c₀) (τ c) (crossing_inner hA h h₄) (by omega)
      first
      | exact cross (hD.2.2.2 c₀ h₄).1 (h.over c₀) o₁ o₂ o₁' o₂'
      | exact cross (hD.2.2.2 c₀ h₄).2 (h.under c₀) u₁ u₂ u₁' u₂'

omit hA' hs' in
/-- **Renumbering in other surroundings has the sign of renumbering, for equal choices inside.** -/
theorem renumberSign_lift {τ : Fin E.numCrossings ≃ Fin E'.numCrossings}
    (hout : ∀ c : Fin E.numCrossings, (c : ℕ) < m' → (τ c : ℕ) = c)
    (hin : ∀ (c : Fin E.numCrossings) (c₀ : Fin D.numCrossings), m ≤ (c₀ : ℕ) →
      (c : ℕ) + m = c₀ + m' → (τ c : ℕ) + m = σ c₀ + m')
    {r : E.State} {r₀ : D.State} (hr : innerState D m r₀ = innerState E m' r) :
    renumberSign τ r = renumberSign σ r₀ := by
  classical
  have h₁ := hs.2.1
  have value : ∀ c : Fin E.numCrossings, ¬(c : ℕ) < m' → ∃ c₀ : Fin D.numCrossings,
      (c : ℕ) + m = c₀ + m' ∧ m ≤ (c₀ : ℕ) ∧ (τ c : ℕ) + m = σ c₀ + m' ∧ m ≤ (σ c₀ : ℕ) ∧
        (r₀ c₀ : ℕ) = r c := fun c hc => by
    have h₃ := c.2
    have h₀ : m ≤ ((⟨(c : ℕ) + m - m', by omega⟩ : Fin D.numCrossings) : ℕ) := by simp; omega
    refine ⟨_, by simp; omega, h₀, hin c _ h₀ (by simp; omega), crossing_inner hA h h₀, ?_⟩
    rw [← innerState_sub D r₀ h₀, hr, ← innerState_sub E r (not_lt.1 hc)]
    congr 1
    simp
    omega
  have inner : ∀ x : Fin E.numCrossings × Fin E.numCrossings, x.1 < x.2 ∧ τ x.2 < τ x.1 →
      ¬(x.1 : ℕ) < m' ∧ ¬(x.2 : ℕ) < m' := fun x ⟨hx, hx'⟩ => by
    have hlt : (x.1 : ℕ) < x.2 := hx
    have hlt' : (τ x.2 : ℕ) < τ x.1 := hx'
    have key : ¬(x.1 : ℕ) < m' := fun hx1 => by
      have := hout _ hx1
      by_cases hx2 : (x.2 : ℕ) < m'
      · have := hout _ hx2
        omega
      · obtain ⟨d, -, -, hd, hd', -⟩ := value _ hx2
        omega
    exact ⟨key, fun hx2 => key (by omega)⟩
  choose! sh s₁ s₂ s₃ s₄ s₅ using value
  unfold renumberSign
  congr 2
  refine Finset.sum_bij (fun x hx => (sh x.1 (inner x (Finset.mem_filter.1 hx).2).1,
    sh x.2 (inner x (Finset.mem_filter.1 hx).2).2)) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun y hy => ?_) (fun x hx => ?_)
  · obtain ⟨hx1, hx2⟩ := inner x (Finset.mem_filter.1 hx).2
    obtain ⟨hl, hl'⟩ := (Finset.mem_filter.1 hx).2
    have hl : (x.1 : ℕ) < x.2 := hl
    have hl' : (τ x.2 : ℕ) < τ x.1 := hl'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · show (sh x.1 hx1 : ℕ) < sh x.2 hx2
      have := s₁ _ hx1
      have := s₁ _ hx2
      omega
    · show (σ (sh x.2 hx2) : ℕ) < σ (sh x.1 hx1)
      have := s₃ _ hx1
      have := s₃ _ hx2
      omega
  · obtain ⟨hx1, hx2⟩ := inner x (Finset.mem_filter.1 hx).2
    obtain ⟨hy1, hy2⟩ := inner y (Finset.mem_filter.1 hy).2
    simp only [Prod.mk.injEq] at hxy
    have := s₁ _ hx1
    have := s₁ _ hx2
    have := s₁ _ hy1
    have := s₁ _ hy2
    have := congrArg Fin.val hxy.1
    have := congrArg Fin.val hxy.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · obtain ⟨hl, hl'⟩ := (Finset.mem_filter.1 hy).2
    have hl : (y.1 : ℕ) < y.2 := hl
    have hl' : (σ y.2 : ℕ) < σ y.1 := hl'
    have hy1 : m ≤ (y.1 : ℕ) := by
      by_contra hlt
      have := crossing_outer hA h (c := y.1) (not_le.1 hlt)
      by_cases hy2 : (y.2 : ℕ) < m
      · have := crossing_outer hA h hy2
        omega
      · have := crossing_inner hA h (not_lt.1 hy2)
        omega
    have hy2 : m ≤ (y.2 : ℕ) := by omega
    have := y.1.2
    have := y.2.2
    let x : Fin E.numCrossings × Fin E.numCrossings :=
      (⟨(y.1 : ℕ) + m' - m, by omega⟩, ⟨(y.2 : ℕ) + m' - m, by omega⟩)
    have e₁ := hin x.1 y.1 hy1 (by simp [x]; exact Nat.sub_add_cancel (Nat.le_add_right_of_le hy1))
    have e₂ := hin x.2 y.2 hy2 (by simp [x]; exact Nat.sub_add_cancel (Nat.le_add_right_of_le hy2))
    have hx : x ∈ Finset.univ.filter (fun x : Fin E.numCrossings × Fin E.numCrossings =>
        x.1 < x.2 ∧ τ x.2 < τ x.1) := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (by simp [x]; omega), (show (τ x.2 : ℕ) < τ x.1 by omega)⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨hx1, hx2⟩ := inner x (Finset.mem_filter.1 hx).2
    have := s₁ _ hx1
    have := s₁ _ hx2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (sh x.1 hx1 : ℕ) = y.1
      simp [x] at *
      omega
    · show (sh x.2 hx2 : ℕ) = y.2
      simp [x] at *
      omega
  · obtain ⟨hx1, hx2⟩ := inner x (Finset.mem_filter.1 hx).2
    show (((r x.1 : ℕ) * (r x.2 : ℕ) : ℕ) : ℤ) = _
    rw [← s₅ _ hx1, ← s₅ _ hx2]

end Cut

end FloerLinks.InnerMoves
