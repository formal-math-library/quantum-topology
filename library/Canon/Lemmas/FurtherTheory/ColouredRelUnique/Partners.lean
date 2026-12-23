/-
The centre lines of two systems of curves that join the same ends correspond.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CoreLines
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Times

/-!
# Partners of centre lines

Two systems of curves that join the same ends of strands in every cell pass the same marked points
in the same order: a rectangle of the one has a partner in the other with the same ends, and a
closed band a partner with the same walk through the cells from one of its marked points on.

## Main results

* `FurtherTheory.ColouredRelUnique.IsFlatParam.exists_arc_partner`.
* `FurtherTheory.ColouredRelUnique.IsFlatParam.exists_loop_partner`.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.StripGraph

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {k n m n' m' : ℕ}
  {ξ : Fin k → ℝ → F × ℝ} {b : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F}
  {b' : Fin n' → ℝ × ℝ → F} {a' : Fin m' → ℝ × ℝ → F} {C C' : Set F} {N N' : ℕ}
  {t : Fin (N + 1) → ℝ} {t' : Fin (N' + 1) → ℝ} {cell : Fin N → Fin nV ⊕ Fin nE}
  {cell' : Fin N' → Fin nV ⊕ Fin nE} {γ γ' : ℝ → F}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A walk of at least one step has its first point in its first cell. -/
theorem IsFullWalk.zero_mem (hw : IsFullWalk G colour C t cell γ) (hN : 0 < N) :
    γ 0 ∈ closedCell G (cell ⟨0, hN⟩) := by
  have h : t (Fin.castSucc ⟨0, hN⟩) = 0 := hw.zero
  have h1 := hw.mem_closed ⟨0, hN⟩ _ (left_mem_Icc.2 (hw.strictMono Fin.castSucc_lt_succ).le)
  rwa [h] at h1

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A walk from a coloured point starts in the strip of its edge. -/
theorem IsFullWalk.first_cell (hw : IsFullWalk G colour C t cell γ) (hN : 0 < N) {e : Fin nE}
    {d : Bool} {i : Fin (colour e)} (hx : γ 0 = G.endPoint colour e d i)
    (hv : (G.halfEdges (G.ends e d)).card = 1) : cell ⟨0, hN⟩ = .inr e := by
  have h1 := mem_cellMarks ⟨e, d, i, hx⟩ (hw.zero_mem hN)
  have h2 := hw.inSurface ⟨0, hN⟩
  rcases hc : cell ⟨0, hN⟩ with v | e'
  · rw [hc] at h1 h2
    obtain ⟨⟨e₁, d₁⟩, hh, i₁, hi⟩ := h1
    obtain ⟨he, -⟩ := (G.endPoint_eq_iff colour).1 (hi.trans hx)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact absurd ((Finset.mem_filter.1 hh).2 ▸ hv) h2
  · rw [hc] at h1
    obtain ⟨i₁ | i₁, hi⟩ := h1 <;> obtain ⟨he, -⟩ := (G.endPoint_eq_iff colour).1 (hi.trans hx)
    all_goals exact congrArg Sum.inr (congrArg Prod.fst he)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The cells of an itinerary are no points. -/
theorem IsFullWalk.cell_disc (hw : IsFullWalk G colour C t cell γ) (l : Fin N) (v : Fin nV)
    (hv : cell l = .inl v) : (G.halfEdges v).card ≠ 1 := by
  have h := hw.inSurface l
  rw [hv] at h
  exact h

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The marked points of an itinerary are its points at the times. -/
theorem IsFullWalk.image_inter_marks (hw : IsFullWalk G colour C t cell γ) :
    γ '' Icc 0 1 ∩ marks G colour = range fun l => γ (t l) := by
  refine Subset.antisymm ?_ (range_subset_iff.2 fun l => ?_)
  · rintro _ ⟨⟨s, hs, rfl⟩, hm⟩
    obtain ⟨l, rfl⟩ := hw.complete s hs hm
    exact ⟨l, rfl⟩
  · refine ⟨mem_image_of_mem γ ⟨?_, ?_⟩, ?_⟩
    · exact hw.zero.symm.le.trans (hw.strictMono.monotone (Fin.zero_le l))
    · exact (hw.strictMono.monotone (Fin.le_last l)).trans hw.last.le
    · obtain ⟨e, d, i, h⟩ := hw.gate l
      exact ⟨e, d, i, h⟩

/-- The curve `γ'`, read through a smooth change of time `φ`, has the walk of the curve `γ`, and
passes the same marked points. -/
structure IsMatch (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (t : Fin (N + 1) → ℝ)
    (cell : Fin N → Fin nV ⊕ Fin nE) (γ γ' : ℝ → F) (φ : ℝ → ℝ) : Prop where
  /-- The change of time is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- It increases. -/
  deriv_pos : ∀ s, 0 < deriv φ s
  /-- It descends to the circle. -/
  map_add_one : ∀ s, φ (s + 1) = φ s + 1
  /-- It fixes the beginning. -/
  map_zero : φ 0 = 0
  /-- It fixes the end. -/
  map_one : φ 1 = 1
  /-- The first curve has the walk. -/
  walk : IsGateWalk G colour t cell γ
  /-- The second has the same walk. -/
  walk' : IsGateWalk G colour t cell fun s => γ' (φ s)
  /-- They pass the same gates. -/
  same : ∀ l, γ (t l) = γ' (φ (t l))
  /-- The cells are no points. -/
  cell_disc : ∀ l v, cell l = .inl v → (G.halfEdges v).card ≠ 1
  /-- They pass the same marked points. -/
  marks_eq : γ '' Icc 0 1 ∩ marks G colour = γ' '' Icc 0 1 ∩ marks G colour
  /-- They have the same end. -/
  end_eq : γ 1 = γ' 1

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- **Two itineraries with one start are one walk**, if neither ends inside the other. -/
theorem exists_isMatch (hC : IsPaired G colour C C') (hN : 0 < N) (hN' : 0 < N')
    (hw : IsFullWalk G colour C t cell γ) (hw' : IsFullWalk G colour C' t' cell' γ')
    (h0 : γ 0 = γ' 0) (hc0 : cell ⟨0, hN⟩ = cell' ⟨0, hN'⟩) (hend : γ 1 ∉ γ' '' Ioo 0 1)
    (hend' : γ' 1 ∉ γ '' Ioo 0 1) : ∃ φ, IsMatch G colour t cell γ γ' φ := by
  have ha := hw.agree hC hw' h0 fun _ _ => hc0
  obtain rfl : N = N' := by
    rcases lt_trichotomy N N' with h | h | h
    · obtain ⟨he, -⟩ := ha N (by omega) (by omega)
      rw [show t ⟨N, _⟩ = 1 from hw.last] at he
      refine absurd ⟨_, ⟨?_, ?_⟩, he.symm⟩ hend
      · exact hw'.zero ▸ hw'.strictMono (show (0 : Fin (N' + 1)) < ⟨N, _⟩ from hN)
      · exact hw'.last ▸ hw'.strictMono (show (⟨N, _⟩ : Fin (N' + 1)) < Fin.last N' from h)
    · exact h
    · obtain ⟨he, -⟩ := ha N' (by omega) (by omega)
      rw [show t' ⟨N', _⟩ = 1 from hw'.last] at he
      refine absurd ⟨_, ⟨?_, ?_⟩, he⟩ hend'
      · exact hw.zero ▸ hw.strictMono (show (0 : Fin (N + 1)) < ⟨N', _⟩ from hN')
      · exact hw.last ▸ hw.strictMono (show (⟨N', _⟩ : Fin (N + 1)) < Fin.last N from h)
  obtain rfl : cell = cell' := funext fun l => (ha l (by omega) (by omega)).2 l.2 l.2
  have hpt : ∀ l, γ (t l) = γ' (t' l) := fun l => (ha l l.2 l.2).1
  obtain ⟨φ, hφ, hd, hp, ht⟩ :=
    exists_timeChange hw.strictMono hw'.strictMono hw.zero hw'.zero hw.last hw'.last
  have hmono : StrictMono φ := strictMono_of_deriv_pos hd
  have he1 : γ 1 = γ' 1 := by
    have := hpt (Fin.last N)
    rwa [hw.last, hw'.last] at this
  refine ⟨φ, hφ, hd, hp, ?_, ?_, hw.toIsGateWalk, ⟨hw.strictMono, hw.zero, hw.last,
    fun l => ?_, fun l s hs => ?_, fun l l' hl => ?_⟩, fun l => by rw [ht]; exact hpt l,
    hw.cell_disc, ?_, he1⟩
  · have := ht 0
    rwa [hw.zero, hw'.zero] at this
  · have := ht (Fin.last N)
    rwa [hw.last, hw'.last] at this
  · simp only [ht]
    exact hw'.gate l
  · exact hw'.mem l _ ⟨ht l.castSucc ▸ hmono hs.1, ht l.succ ▸ hmono hs.2⟩
  · simp only [ht]
    exact hw'.turn l l' hl
  · rw [hw.image_inter_marks, hw'.image_inter_marks, funext hpt]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Of two turns at one point with other last cells the first cell of one is the last of the
other. -/
theorem turns_swap {c c' d d' : Fin nV ⊕ Fin nE} {x : F} (h : Turns G colour c d x)
    (h' : Turns G colour c' d' x) (hne : d' ≠ d) : c' = d := by
  obtain ⟨e, b, l, hx, -, h1⟩ := h
  obtain ⟨e', b', l', hx', -, h1'⟩ := h'
  obtain ⟨he, -⟩ := (G.endPoint_eq_iff colour).1 (hx.symm.trans hx')
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
  rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rcases h1' with ⟨hc', hd'⟩ | ⟨hc', hd'⟩
  · exact absurd (hd'.trans hd.symm) hne
  · rw [hc', hd]
  · rw [hc', hd]
  · exact absurd (hd'.trans hd.symm) hne

namespace IsFlatParam

/-- **The partner of a rectangle.** -/
theorem exists_arc_partner (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a)
    (h' : IsFlatParam G ξ b' a') (hC : IsPaired G colour (coreSet b a) (coreSet b' a'))
    (j : Fin m) :
    ∃ (j' : Fin m') (r : Bool) (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE)
      (φ : ℝ → ℝ),
      IsMatch G colour t cell (fun s => a j (s, 0))
          (fun s => a' j' (KRel.rectFlip r (s, 0))) φ ∧
        a j (0, 0) = a' j' (KRel.rectFlip r (0, 0)) := by
  obtain ⟨e, d, i, hv, hx⟩ := (h.rect_end hξ j).1
  obtain ⟨j', hj'⟩ := h'.exists_end hξ ⟨e, d, i, hv, hx⟩
  obtain ⟨r, hr⟩ : ∃ r, a j (0, 0) = a' j' (KRel.rectFlip r (0, 0)) := by
    rcases hj' with hj' | hj'
    exacts [⟨false, by simpa using hj'.symm⟩, ⟨true, by simpa using hj'.symm⟩]
  have hγ : IsCore G colour (coreSet b a) fun s => a j (s, 0) := by
    simpa using h.arc_isCore hξ rfl j false
  have hγ' := h'.arc_isCore hξ rfl j' r
  obtain ⟨N, t, cell, hN, hw⟩ := exists_isFullWalk hC.left hγ
  obtain ⟨N', t', cell', hN', hw'⟩ := exists_isFullWalk hC.right hγ'
  refine (exists_isMatch hC hN hN' hw hw'
    hr ((hw.first_cell hN hx hv).trans (hw'.first_cell hN' (hr.symm.trans hx) hv).symm) ?_ ?_).elim
    fun φ hM => ⟨j', r, N, t, cell, φ, hM, hr⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨e₁, d₁, i₁, hv₁, hx₁⟩ := (h.rect_end hξ j).2
    exact hγ'.card_ne s hs e₁ d₁ i₁ (he.trans hx₁) hv₁
  · rintro ⟨s, hs, he⟩
    obtain ⟨e₁, d₁, i₁, hv₁, hx₁⟩ : IsColoured G colour (a' j' (KRel.rectFlip r (1, 0))) := by
      cases r
      · simpa using (h'.rect_end hξ j').2
      · simpa using (h'.rect_end hξ j').1
    exact hγ.card_ne s hs e₁ d₁ i₁ (he.trans hx₁) hv₁

/-- **The partner of a closed band.** -/
theorem exists_loop_partner (hξ : G.IsPointCable colour ξ) (h : IsFlatParam G ξ b a)
    (h' : IsFlatParam G ξ b' a') (hC : IsPaired G colour (coreSet b a) (coreSet b' a'))
    (i : Fin n) :
    ∃ (i' : Fin n') (c₀ c σ : ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ)
      (cell : Fin N → Fin nV ⊕ Fin nE) (φ : ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ 2 ≤ N ∧
        IsMatch G colour t cell (fun s => b i (c₀ + s, 0))
          (fun s => b' i' (c + σ * s, 0)) φ ∧
        (∀ l l' : Fin N, (l : ℕ) + 1 = N → (l' : ℕ) = 0 →
          Turns G colour (cell l) (cell l') (b i (c₀, 0))) ∧
        range (fun s => b i (s, 0)) ∩ marks G colour =
          range (fun s => b' i' (s, 0)) ∩ marks G colour := by
  obtain ⟨c₀, hc₀⟩ := h.exists_loop_mark rfl hC.left i
  obtain ⟨e, d, l, hx⟩ := hc₀
  have hv : (G.halfEdges (G.ends e d)).card ≠ 1 := fun hv =>
    h.band_not_coloured hξ i c₀ ⟨e, d, l, hv, hx⟩
  obtain ⟨i', c, hc⟩ : ∃ i' c, b' i' (c, 0) = b i (c₀, 0) := by
    rcases hx ▸ hC.right.endPoint_mem e d l with ⟨i', s, hs⟩ | ⟨j', s, hs0, hs1, hs⟩
    · exact ⟨i', s, hs⟩
    · obtain ⟨j, r, N, t, cell, φ, hM, -⟩ := h'.exists_arc_partner hξ h hC.symm j'
      have hm : b i (c₀, 0) ∈ (fun s => a' j' (s, 0)) '' Icc 0 1 ∩ marks G colour :=
        ⟨⟨s, ⟨hs0, hs1⟩, hs⟩, e, d, l, hx⟩
      rw [hM.marks_eq, rectFlip_line_image] at hm
      obtain ⟨u, hu, he⟩ := hm.1
      exact absurd he.symm (h.band_ne_rect i c₀ hu)
  obtain ⟨hper, himg⟩ := h.loop_line i (Or.inl rfl) c₀
  simp only [one_mul] at hper himg
  have hγ : IsCore G colour (coreSet b a) fun s => b i (c₀ + s, 0) := by
    simpa only [one_mul] using h.loop_isCore hξ rfl i (Or.inl rfl) ⟨e, d, l, hx⟩
  have hx0 : (fun s => b i (c₀ + s, 0)) 0 = G.endPoint colour e d l := by simpa using hx
  have hcm : b' i' (c, 0) ∈ marks G colour := hc ▸ ⟨e, d, l, hx⟩
  obtain ⟨N, t, cell, hN, hw⟩ := exists_isFullWalk hC.left hγ
  obtain ⟨hN2, hturn⟩ := hw.turns_base hC.left (fun s => hper s) hγ (k₀ := ⟨0, hN⟩)
    (kl := ⟨N - 1, by omega⟩) rfl (by simp only; omega) hx0 hv
  obtain ⟨σ, hσ, N', t', cell', hN', hw', hfirst⟩ : ∃ (σ : ℝ) (_ : σ = 1 ∨ σ = -1) (N' : ℕ)
      (t' : Fin (N' + 1) → ℝ) (cell' : Fin N' → Fin nV ⊕ Fin nE) (hN' : 0 < N'),
      IsFullWalk G colour (coreSet b' a') t' cell' (fun s => b' i' (c + σ * s, 0)) ∧
        cell ⟨0, hN⟩ = cell' ⟨0, hN'⟩ := by
    have hplus := h'.loop_isCore hξ rfl i' (Or.inl rfl) hcm
    have hminus := h'.loop_isCore hξ rfl i' (Or.inr rfl) hcm
    obtain ⟨N₁, t₁, cell₁, hN₁, hw₁⟩ := exists_isFullWalk hC.right hplus
    by_cases hcell : cell ⟨0, hN⟩ = cell₁ ⟨0, hN₁⟩
    · exact ⟨1, Or.inl rfl, N₁, t₁, cell₁, hN₁, hw₁, hcell⟩
    obtain ⟨N₂, t₂, cell₂, hN₂, hw₂⟩ := exists_isFullWalk hC.right hminus
    refine ⟨-1, Or.inr rfl, N₂, t₂, cell₂, hN₂, hw₂, ?_⟩
    have hper₁ := (h'.loop_line i' (σ := 1) (Or.inl rfl) c).1
    obtain ⟨-, hturn₁⟩ := hw₁.turns_base hC.right (fun s => hper₁ s) hplus (k₀ := ⟨0, hN₁⟩)
      (kl := ⟨N₁ - 1, by omega⟩) rfl (by simp only; omega) (by simpa using hc.trans hx) hv
    simp only [add_zero, mul_zero, hc] at hturn₁
    simp only [add_zero] at hturn
    have hlast : cell₁ ⟨N₁ - 1, by omega⟩ = cell ⟨0, hN⟩ :=
      turns_swap hturn hturn₁ fun he => hcell he.symm
    rw [← hlast]
    have h2 : 0 < t₂ (Fin.succ ⟨0, hN₂⟩) :=
      hw₂.zero ▸ hw₂.strictMono (Fin.succ_pos _)
    have h1 : t₁ (Fin.castSucc ⟨N₁ - 1, by omega⟩) < 1 :=
      hw₁.last ▸ hw₁.strictMono (Fin.castSucc_lt_last _)
    obtain ⟨s, hs0, hs⟩ := exists_between (lt_min h2 (sub_pos.2 h1))
    rw [lt_min_iff] at hs
    have hs₁ : 1 - s ∈ Ioo (t₁ (Fin.castSucc ⟨N₁ - 1, by omega⟩))
        (t₁ (Fin.succ ⟨N₁ - 1, by omega⟩)) := by
      have hl : Fin.succ (⟨N₁ - 1, by omega⟩ : Fin N₁) = Fin.last N₁ :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      rw [hl, hw₁.last]
      exact ⟨by linarith [hs.2], by linarith⟩
    have hs₂ : s ∈ Ioo (t₂ (Fin.castSucc ⟨0, hN₂⟩)) (t₂ (Fin.succ ⟨0, hN₂⟩)) :=
      ⟨(show t₂ (Fin.castSucc ⟨0, hN₂⟩) = 0 from hw₂.zero).symm ▸ hs0, hs.1⟩
    have heq : b' i' (c + 1 * (1 - s), 0) = b' i' (c + -1 * s, 0) := by
      rw [← h'.periodic i' (c + -1 * s) 0]
      ring_nf
    refine cell_unique hC.right ?_ (hw₁.not_mark _ _ hs₁) ?_ (heq ▸ ?_)
    · exact Or.inl ⟨i', _, rfl⟩
    · exact hw₁.mem_closed _ _ (Ioo_subset_Icc_self hs₁)
    · exact hw₂.mem_closed _ _ (Ioo_subset_Icc_self hs₂)
  obtain ⟨hper', himg'⟩ := h'.loop_line i' hσ c
  have hγ' := h'.loop_isCore hξ rfl i' hσ hcm
  have h00 : b i (c₀ + 0, 0) = b' i' (c + σ * 0, 0) := by simpa using hc.symm
  refine (exists_isMatch hC hN hN' hw hw'
    h00 hfirst ?_ ?_).elim fun φ hM => ?_
  · rintro ⟨s, hs, he⟩
    refine hs.1.ne' (hγ'.injOn_left ⟨hs.1.le, hs.2⟩ ⟨le_rfl, one_pos⟩ ?_)
    exact he.trans (((by simpa using hper 0 : b i (c₀ + 1, 0) = b i (c₀ + 0, 0))).trans h00)
  · rintro ⟨s, hs, he⟩
    refine hs.1.ne' (hγ.injOn_left ⟨hs.1.le, hs.2⟩ ⟨le_rfl, one_pos⟩ ?_)
    exact he.trans (((by simpa using hper' 0 :
      b' i' (c + σ * 1, 0) = b' i' (c + σ * 0, 0))).trans h00.symm)
  · refine ⟨i', c₀, c, σ, N, t, cell, φ, hσ, hN2, hM, fun u u' hu hu' => ?_, ?_⟩
    · rw [show u = ⟨N - 1, by omega⟩ from Fin.ext (by simp only; omega),
        show u' = ⟨0, hN⟩ from Fin.ext hu']
      simpa using hturn
    · rw [← himg, ← himg']
      exact hM.marks_eq

end IsFlatParam

end FurtherTheory.ColouredRelUnique

end
