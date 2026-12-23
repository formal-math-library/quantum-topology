/-
The sign of the round trip of a membrane at a crossing of strands of colour one.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CircleSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddle

/-!
# The signed round trip at a crossing

Up and down again at a smoothed crossing of strands of colour one multiplies by the difference of
their pigments, with a sign: the pigment that enters at the lower right less the one at the lower
left.  The crossings of positive arcs above are those below and, for one order of the two
pigments, the two ends of the thick upright, which the step joins along that upright.

* `KhovanovStudies.LasagnaBraid.mem_crossings_membrane`: the crossings above and below.
* `KhovanovStudies.LasagnaBraid.roundTrip_membrane`: the product of the two entries.
-/

namespace KhovanovStudies.LasagnaBraid

open GlFoam GlFoam.DrawnDiagram Triangulation LinkPoly.FoamEvaluation

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram} {N : ℕ} {c : Fin D.numCrossings} {r r' : D.State} {a p q : Fin N}
  {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
  {γ' : Fin (D.resolution r').numEdges → Finset (Fin N)}

/-- At the inner points of a smoothed crossing nothing splits or merges. -/
theorem notMem_crossings_smooth (hD : D.IsUncoloured) (h0 : (r c : ℕ) = 0) {k : Fin 8}
    (hk : 4 ≤ k) (i j : Fin N) :
    D.node c k ∉ (D.resolution r).upCrossings γ i j ∧
      D.node c k ∉ (D.resolution r).downCrossings γ i j := by
  have table : ∀ k l l' : Fin 8, 4 ≤ k → (![1, 1, 1, 1, 0, 0, 1, 1] : Fin 8 → ℕ) l ≠ 0 →
      (![1, 1, 1, 1, 0, 0, 1, 1] : Fin 8 → ℕ) l' ≠ 0 →
      ladderSource l = k ∧ ladderSource l' = k ∨ ladderTarget l = k ∧ ladderTarget l' = k →
      l = l' := by
    decide
  have piece : ∀ e, (D.resolution r).tail e = D.node c k ∨ (D.resolution r).head e = D.node c k →
      ∃ l, D.pieceAt r e = .inr (c, l) ∧ (![1, 1, 1, 1, 0, 0, 1, 1] : Fin 8 → ℕ) l ≠ 0 := by
    intro e he
    obtain ⟨l, hl, -⟩ := D.exists_ladder_of_end hk (x := D.pieceAt r e) he
    refine ⟨l, hl, ?_⟩
    have hp := D.pieceThickness_pieceAt r e
    rwa [hl, pieceThickness_smooth hD h0] at hp
  constructor <;> rintro ⟨x, y, w, -, hy, hw, -, -, ht⟩
  · obtain ⟨l, hl, hl0⟩ := piece y (.inl hy)
    obtain ⟨m, hm, hm0⟩ := piece w (.inl hw)
    replace hy : D.pieceTail (D.pieceAt r y) = D.node c k := hy
    replace hw : D.pieceTail (D.pieceAt r w) = D.node c k := hw
    rw [hl] at hy
    rw [hm] at hw
    obtain rfl := table k l m hk hl0 hm0 (.inl ⟨D.node_injective c hy, D.node_injective c hw⟩)
    obtain rfl := D.pieceAt_injective r (hl.trans hm.symm)
    exact not_turnsLeft_self _ _ ht
  · obtain ⟨l, hl, hl0⟩ := piece y (.inr hy)
    obtain ⟨m, hm, hm0⟩ := piece w (.inr hw)
    replace hy : D.pieceHead (D.pieceAt r y) = D.node c k := hy
    replace hw : D.pieceHead (D.pieceAt r w) = D.node c k := hw
    rw [hl] at hy
    rw [hm] at hw
    obtain rfl := table k l m hk hl0 hm0 (.inr ⟨D.node_injective c hy, D.node_injective c hw⟩)
    obtain rfl := D.pieceAt_injective r (hl.trans hm.symm)
    exact not_turnsLeft_self _ _ ht

/-- Where no piece changes its thickness the crossings stay. -/
theorem mem_crossings_of_change
    (hs : D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') (D.pieceColour r γ)
      (D.pieceColour r' γ'))
    {v : ℝ × ℝ} (hv : ∀ x, D.pieceTail x = v ∨ D.pieceHead x = v →
      D.pieceThickness r' x = D.pieceThickness r x) (i j : Fin N) :
    (v ∈ (D.resolution r).upCrossings γ i j → v ∈ (D.resolution r').upCrossings γ' i j) ∧
      (v ∈ (D.resolution r).downCrossings γ i j →
        v ∈ (D.resolution r').downCrossings γ' i j) := by
  have key : ∀ e, (D.resolution r).tail e = v ∨ (D.resolution r).head e = v →
      ∃ e', ((D.resolution r').tail e' = (D.resolution r).tail e ∧
        (D.resolution r').head e' = (D.resolution r).head e) ∧ γ' e' = γ e := by
    intro e he
    have ht : D.pieceThickness r' (D.pieceAt r e) = D.pieceThickness r (D.pieceAt r e) :=
      hv _ he
    obtain ⟨e', he'⟩ := D.exists_pieceAt (r := r') (x := D.pieceAt r e)
      (ht ▸ D.pieceThickness_pieceAt r e)
    refine ⟨e', ⟨congrArg D.pieceTail he', congrArg D.pieceHead he'⟩, ?_⟩
    rw [← D.pieceColour_pieceAt γ' e', he', hs.eq_of_eq ht, D.pieceColour_pieceAt]
  constructor <;> rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
  · obtain ⟨x', ⟨xt, xh⟩, -⟩ := key x (.inr hx)
    obtain ⟨y', ⟨yt, yh⟩, yc⟩ := key y (.inl hy)
    obtain ⟨w', ⟨wt, wh⟩, wc⟩ := key w (.inl hw)
    refine ⟨x', y', w', xh.trans hx, yt.trans hy, wt.trans hw, yc ▸ hi, wc ▸ hj, ?_⟩
    rwa [xt, yh, wh]
  · obtain ⟨x', ⟨xt, xh⟩, -⟩ := key x (.inl hx)
    obtain ⟨y', ⟨yt, yh⟩, yc⟩ := key y (.inr hy)
    obtain ⟨w', ⟨wt, wh⟩, wc⟩ := key w (.inr hw)
    refine ⟨x', y', w', xt.trans hx, yh.trans hy, wh.trans hw, yc ▸ hi, wc ▸ hj, ?_⟩
    rwa [xh, yt, wt]

/-- **The crossings above a step.**  They are those below and, if the first pigment is that of
the left strand and the second that of the right, the two ends of the thick upright. -/
theorem mem_crossings_membrane (hD : D.IsUncoloured) (hne : ∀ x, x ≠ c → r' x = r x)
    (h0 : (r c : ℕ) = 0) (h1 : (r' c : ℕ) = 1)
    (hγ' : (D.resolution r').IsColouring γ')
    (hs : D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') (D.pieceColour r γ)
      (D.pieceColour r' γ'))
    (hp : D.pieceColour r' γ' (.inr (c, 1)) = {p}) (hq : D.pieceColour r' γ' (.inr (c, 0)) = {q})
    (i j : Fin N) (v : ℝ × ℝ) :
    (v ∈ (D.resolution r').upCrossings γ' i j ↔
        v ∈ (D.resolution r).upCrossings γ i j ∨ i = q ∧ j = p ∧ v = D.node c 7) ∧
      (v ∈ (D.resolution r').downCrossings γ' i j ↔
        v ∈ (D.resolution r).downCrossings γ i j ∨ i = q ∧ j = p ∧ v = D.node c 4) := by
  have κ : D.IsPieceColouring (D.pieceThickness r') (D.pieceColour r' γ') := by
    rw [← webColour_pieceThickness]
    exact (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r')).2 hγ'
  have k3 : D.pieceThickness r' (.inr (c, 3)) = 0 := by simp [pieceThickness_crossing hD h1]
  obtain ⟨hdis, -, e4, -⟩ := κ.disjoint k3
  -- the pigments at the upper rung and the upper left end
  have e57 : D.pieceColour r' γ' (.inr (c, 5)) = {p} ∧
      D.pieceColour r' γ' (.inr (c, 7)) = {q} := by
    have new : ∀ l : Fin 8, l = 4 ∨ l = 5 → D.pieceColour r' γ' (.inr (c, l)) = {a} := by
      intro l hl
      rw [(hs.of_succ (x := .inr (c, l)) _).2, D.pieceColour_of_absent _ _, insert_empty_eq]
      all_goals rcases hl with rfl | rfl <;>
        simp [pieceThickness_smooth hD h0, pieceThickness_crossing hD h1]
    have c4 := new 4 (.inl rfl)
    have c5 := new 5 (.inr rfl)
    obtain rfl : a = p := Finset.singleton_injective (c4.symm.trans (e4.trans hp))
    refine ⟨c5, ?_⟩
    have d : ∀ t, t ∈ D.pieceColour r' γ' (.inr (c, 7)) ↔ t = q := fun t => by
      have h := κ.crossing c t
      simp only [hp, hq, c4, c5, κ.eq_empty k3, Finset.notMem_empty, if_false,
        Finset.mem_singleton] at h
      rw [hp, hq, Finset.disjoint_singleton] at hdis
      split_ifs at h <;> simp_all
    ext t
    rw [d t, Finset.mem_singleton]
  have tableS : ∀ l l' : Fin 8, (![1, 1, 2, 0, 1, 1, 1, 1] : Fin 8 → ℕ) l ≠ 0 →
      (![1, 1, 2, 0, 1, 1, 1, 1] : Fin 8 → ℕ) l' ≠ 0 → l ≠ l' → 4 ≤ ladderSource l →
      ladderSource l' = ladderSource l →
        ladderSource l = 7 ∧ (l = 5 ∧ l' = 7 ∨ l = 7 ∧ l' = 5) := by
    decide
  have tableT : ∀ l l' : Fin 8, (![1, 1, 2, 0, 1, 1, 1, 1] : Fin 8 → ℕ) l ≠ 0 →
      (![1, 1, 2, 0, 1, 1, 1, 1] : Fin 8 → ℕ) l' ≠ 0 → l ≠ l' → 4 ≤ ladderTarget l →
      ladderTarget l' = ladderTarget l →
        ladderTarget l = 4 ∧ (l = 0 ∧ l' = 4 ∨ l = 4 ∧ l' = 0) := by
    decide
  have unique : ∀ l : Fin 8, (![1, 1, 2, 0, 1, 1, 1, 1] : Fin 8 → ℕ) l ≠ 0 →
      (ladderTarget l = 7 → l = 2) ∧ (ladderSource l = 4 → l = 2) := by
    decide
  have piece : ∀ {k : Fin 8}, 4 ≤ k → ∀ e,
      (D.resolution r').tail e = D.node c k ∨ (D.resolution r').head e = D.node c k →
      ∃ l, D.pieceAt r' e = .inr (c, l) ∧ (![1, 1, 2, 0, 1, 1, 1, 1] : Fin 8 → ℕ) l ≠ 0 := by
    intro k hk e he
    obtain ⟨l, hl, -⟩ := D.exists_ladder_of_end hk (x := D.pieceAt r' e) he
    refine ⟨l, hl, ?_⟩
    have hp := D.pieceThickness_pieceAt r' e
    rwa [hl, pieceThickness_crossing hD h1] at hp
  have ends : ∀ {e : Fin (D.resolution r').numEdges} {l : Fin 8},
      D.pieceAt r' e = .inr (c, l) →
      (D.resolution r').tail e = D.node c (ladderSource l) ∧
      (D.resolution r').head e = D.node c (ladderTarget l) ∧
      γ' e = D.pieceColour r' γ' (.inr (c, l)) := fun {e l} hl =>
    ⟨congrArg D.pieceTail hl, congrArg D.pieceHead hl,
      (D.pieceColour_pieceAt γ' e).symm.trans (congrArg (D.pieceColour r' γ') hl)⟩
  have away : (∀ k : Fin 8, 4 ≤ k → v ≠ D.node c k) → ∀ x,
      D.pieceTail x = v ∨ D.pieceHead x = v →
      D.pieceThickness r' x = D.pieceThickness r x := by
    intro hv x hx
    by_cases hcx : ∃ l, x = .inr (c, l)
    · obtain ⟨l, rfl⟩ := hcx
      have keep : ∀ l : Fin 8, (![1, 1, 2, 0, 1, 1, 1, 1] : Fin 8 → ℕ) l =
          (![1, 1, 1, 1, 0, 0, 1, 1] : Fin 8 → ℕ) l ∨
            4 ≤ ladderSource l ∧ 4 ≤ ladderTarget l := by
        decide
      rcases keep l with e | ⟨e₁, e₂⟩
      · rw [pieceThickness_smooth hD h0, pieceThickness_crossing hD h1, e]
      · exact hx.elim (fun e => absurd e.symm (hv _ e₁)) fun e => absurd e.symm (hv _ e₂)
    · exact D.pieceThickness_congr fun d k hd => hne d fun e => hcx ⟨k, by rw [hd, e]⟩
  by_cases hv : ∀ k : Fin 8, 4 ≤ k → v ≠ D.node c k
  · obtain ⟨u₁, d₁⟩ := mem_crossings_of_change hs (away hv) i j
    obtain ⟨u₂, d₂⟩ :=
      mem_crossings_of_change hs.symm (fun x hx => (away hv x hx).symm) i j
    constructor
    · exact ⟨fun h => .inl (u₂ h), fun h => h.elim u₁ fun ⟨_, _, e⟩ => absurd e (hv 7 (by decide))⟩
    · exact ⟨fun h => .inl (d₂ h), fun h => h.elim d₁ fun ⟨_, _, e⟩ => absurd e (hv 4 (by decide))⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k : Fin 8, 4 ≤ k ∧ v = D.node c k := by simpa using hv
  obtain ⟨n₁, n₂⟩ := notMem_crossings_smooth (γ := γ) hD h0 hk i j
  have colour4 : D.pieceColour r' γ' (.inr (c, 4)) = {p} := e4.trans hp
  constructor
  · rw [or_iff_right n₁]
    constructor
    · rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
      simp only [Bool.false_eq_true, if_false] at ht
      obtain ⟨l, hl, l0⟩ := piece hk y (.inl hy)
      obtain ⟨m, hm, m0⟩ := piece hk w (.inl hw)
      obtain ⟨yt, yh, yc⟩ := ends hl
      obtain ⟨wt, wh, wc⟩ := ends hm
      have hlm : l ≠ m := fun e => by
        subst e
        obtain rfl := D.pieceAt_injective r' (hl.trans hm.symm)
        exact not_turnsLeft_self _ _ ht
      obtain rfl := D.node_injective c (yt.symm.trans hy)
      obtain ⟨hk7, hcase⟩ :=
        tableS l m l0 m0 hlm hk (D.node_injective c (wt.symm.trans hw))
      rw [hk7] at hk hx ht ⊢
      obtain ⟨z, hz, z0⟩ := piece hk x (.inr hx)
      obtain ⟨xt, xh, -⟩ := ends hz
      obtain rfl := (unique z z0).1 (D.node_injective c (xh.symm.trans hx))
      rw [xt, yh, wh] at ht
      rw [yc] at hi
      rw [wc] at hj
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ht (D.turnsLeft_node_seven (c := c)).rotate.not_swap
      · rw [e57.2, Finset.mem_singleton] at hi
        rw [e57.1, Finset.mem_singleton] at hj
        exact ⟨hi, hj, rfl⟩
    · rintro ⟨rfl, rfl, e⟩
      rw [e]
      obtain ⟨x, hx⟩ := D.exists_pieceAt (r := r') (x := .inr (c, 2))
        (by simp [pieceThickness_crossing hD h1])
      obtain ⟨y, hy⟩ := D.exists_pieceAt (r := r') (x := .inr (c, 7))
        (by simp [pieceThickness_crossing hD h1])
      obtain ⟨w, hw⟩ := D.exists_pieceAt (r := r') (x := .inr (c, 5))
        (by simp [pieceThickness_crossing hD h1])
      obtain ⟨xt, xh, -⟩ := ends hx
      obtain ⟨yt, yh, yc⟩ := ends hy
      obtain ⟨wt, wh, wc⟩ := ends hw
      refine ⟨x, y, w, xh, yt, wt, ?_, ?_, ?_⟩
      · rw [yc, e57.2, Finset.mem_singleton]
      · rw [wc, e57.1, Finset.mem_singleton]
      · simp only [Bool.false_eq_true, if_false]
        rw [xt, yh, wh]
        exact (D.turnsLeft_node_seven (c := c)).rotate
  · rw [or_iff_right n₂]
    constructor
    · rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
      simp only [if_true] at ht
      obtain ⟨l, hl, l0⟩ := piece hk y (.inr hy)
      obtain ⟨m, hm, m0⟩ := piece hk w (.inr hw)
      obtain ⟨yt, yh, yc⟩ := ends hl
      obtain ⟨wt, wh, wc⟩ := ends hm
      have hlm : l ≠ m := fun e => by
        subst e
        obtain rfl := D.pieceAt_injective r' (hl.trans hm.symm)
        exact not_turnsLeft_self _ _ ht
      obtain rfl := D.node_injective c (yh.symm.trans hy)
      obtain ⟨hk4, hcase⟩ :=
        tableT l m l0 m0 hlm hk (D.node_injective c (wh.symm.trans hw))
      rw [hk4] at hk hx ht ⊢
      obtain ⟨z, hz, z0⟩ := piece hk x (.inl hx)
      obtain ⟨xt, xh, -⟩ := ends hz
      obtain rfl := (unique z z0).2 (D.node_injective c (xt.symm.trans hx))
      rw [xh, yt, wt] at ht
      rw [yc] at hi
      rw [wc] at hj
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hq, Finset.mem_singleton] at hi
        rw [colour4, Finset.mem_singleton] at hj
        exact ⟨hi, hj, rfl⟩
      · exact absurd ht (D.turnsLeft_node_four (c := c)).rotate.rotate.not_swap
    · rintro ⟨rfl, rfl, e⟩
      rw [e]
      obtain ⟨x, hx⟩ := D.exists_pieceAt (r := r') (x := .inr (c, 2))
        (by simp [pieceThickness_crossing hD h1])
      obtain ⟨y, hy⟩ := D.exists_pieceAt (r := r') (x := .inr (c, 0))
        (by simp [pieceThickness_crossing hD h1])
      obtain ⟨w, hw⟩ := D.exists_pieceAt (r := r') (x := .inr (c, 4))
        (by simp [pieceThickness_crossing hD h1])
      obtain ⟨xt, xh, -⟩ := ends hx
      obtain ⟨yt, yh, yc⟩ := ends hy
      obtain ⟨wt, wh, wc⟩ := ends hw
      refine ⟨x, y, w, xt, yh, wh, ?_, ?_, ?_⟩
      · rw [yc, hq, Finset.mem_singleton]
      · rw [wc, colour4, Finset.mem_singleton]
      · simp only [if_true]
        rw [xh, yt, wt]
        exact (D.turnsLeft_node_four (c := c)).rotate.rotate

open Classical in
/-- **Up and down again with its sign.**  At a smoothed crossing the product of the two entries
is the pigment from the lower right less that from the lower left. -/
theorem roundTrip_membrane (hD : D.IsUncoloured) (hne : ∀ x, x ≠ c → r' x = r x)
    (hc : (r' c : ℕ) = r c + 1) (h0 : (r c : ℕ) = 0)
    (h₁ : SlabFoam.colourMatrix N (riseSlab hne hc) γ γ' ≠ 0)
    (hp : D.pieceColour r γ (.inr (c, 1)) = {p}) (hq : D.pieceColour r γ (.inr (c, 0)) = {q}) :
    SlabFoam.colourMatrix N (riseSlab hne hc) γ γ' *
        SlabFoam.colourMatrix N (fallSlab hne hc) γ' γ =
      algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X p - MvPolynomial.X q) := by
  have h1 : (r' c : ℕ) = 1 := by omega
  have gr := D.isThinning_pieceThickness r
  have gr' := D.isThinning_pieceThickness r'
  obtain ⟨hγ, hγ', a, ha⟩ := (isPieceStep_riseSlab (N := N) hD hne hc).1.exists_of_ne_zero h₁
  have hγr : (D.resolution r).IsColouring γ := hγ
  have hγr' : (D.resolution r').IsColouring γ' := hγ'
  have hst := ha
  erw [webColour_pieceThickness, webColour_pieceThickness] at hst
  have κ : D.IsPieceColouring (D.pieceThickness r) (D.pieceColour r γ) := by
    rw [← webColour_pieceThickness]
    exact (isPieceColouring_webColour_iff gr).2 hγ
  obtain ⟨-, -, s2, s3⟩ := κ.straight (c := c) (by simp [pieceThickness_smooth hD h0])
    (by simp [pieceThickness_smooth hD h0])
  rw [hq] at s2
  rw [hp] at s3
  obtain rfl : p = a := (Finset.mem_singleton.1 (s3 ▸ hst.mem_of_pred (x := .inr (c, 3))
    (by simp [pieceThickness_smooth hD h0, pieceThickness_crossing hD h1]))).symm
  have hp' : D.pieceColour r' γ' (.inr (c, 1)) = {p} := (hst.eq_of_eq
    (by simp [pieceThickness_smooth hD h0, pieceThickness_crossing hD h1])).trans hp
  have hq' : D.pieceColour r' γ' (.inr (c, 0)) = {q} := (hst.eq_of_eq
    (by simp [pieceThickness_smooth hD h0, pieceThickness_crossing hD h1])).trans hq
  have hpq : p ≠ q := by
    have κ' : D.IsPieceColouring (D.pieceThickness r') (D.pieceColour r' γ') := by
      rw [← webColour_pieceThickness]
      exact (isPieceColouring_webColour_iff gr').2 hγ'
    have hd := (κ'.disjoint (c := c) (by simp [pieceThickness_crossing hD h1])).1
    rw [hp', hq', Finset.disjoint_singleton] at hd
    exact hd.symm
  -- the membrane as a cycle step
  set P : Fin 4 → ℝ × ℝ := ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] with hP
  obtain ⟨left, k⟩ := (D.isSquareStep_resolution hne hc).exists_isCycleStep
  have hv : ∀ l, D.IsValidPiece (.inr (c, l)) := fun l e h => nomatch h
  have ex : HasExits (D.resolution r) (D.resolution r') P :=
    hasExits_pieceWeb gr gr' (i := 1) (j := 3) (hv 2) (hv 3)
      (by simp [hP, pieceTail, pieceHead, ladderSource, ladderTarget])
      (by simp [hP, pieceTail, pieceHead, ladderSource, ladderTarget])
  have ex' : HasExits (D.resolution r') (D.resolution r) (P ∘ Fin.rev) :=
    hasExits_pieceWeb gr' gr (i := 3) (j := 1) (hv 3) (hv 2)
      (by simp [hP, pieceTail, pieceHead, ladderSource, ladderTarget])
      (by simp [hP, pieceTail, pieceHead, ladderSource, ladderTarget])
  have erev : P ∘ Fin.rev = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] := by
    funext x
    fin_cases x <;> rfl
  rw [k.colourMatrix_membrane (D.isSquareStep_resolution hne hc) (fun _ _ => rfl) ex,
    k.symm.colourMatrix_membrane (D.isSquareStep_resolution_symm hne hc)
      (fun _ _ => by rw [erev]) ex']
  have hstep : IsPigmentStep γ γ' {p} P := (isPigmentStep_iff gr gr' k γ γ').2 ha
  obtain ⟨y, yb, yt, ym⟩ := k.exists_colouring 1 hγr hγr' (Finset.card_singleton p) hstep
  obtain ⟨y', yb', yt', -⟩ :=
    k.symm.exists_colouring 1 hγr' hγr (Finset.card_singleton p) hstep.rev
  have v₁ := k.colourMatrix_eq 1 y
  have v₂ := k.symm.colourMatrix_eq 1 y'
  rw [yb, yt] at v₁
  rw [yb', yt'] at v₂
  rw [v₁, v₂]
  simp only [OneMemClass.coe_one, map_one, one_mul]
  -- the flows along the square, and the surfaces
  have side : ∀ (l : Fin 8) (i : Fin N),
      (D.resolution r).pigmentFlow γ i (D.node c (ladderSource l)) (D.node c (ladderTarget l)) =
        if i ∈ D.pieceColour r γ (.inr (c, l)) then 1 else 0 := fun l i => by
    rw [pigmentFlow_pieces]
    exact D.sum_pieceSign (x := .inr (c, l)) (fun z hz => by
      simp [D.pieceColour_of_absent _ (D.pieceThickness_of_not_valid hz)]) (hv l)
  have turn : ∀ i, ∀ t : Fin 4, turnFlow (D.resolution r) γ P i t =
      (![-(if i = p then 1 else 0), -(if i = q then 1 else 0), (if i = q then 1 else 0),
        (if i = p then 1 else 0)] : Fin 4 → ℤ) t := by
    intro i t
    have f2 := side 2 i
    have f3 := side 3 i
    have f4 := side 4 i
    have f5 := side 5 i
    simp only [s2, s3, D.pieceColour_of_absent γ (x := .inr (c, 4))
      (by simp [pieceThickness_smooth hD h0]), D.pieceColour_of_absent γ (x := .inr (c, 5))
      (by simp [pieceThickness_smooth hD h0]), Finset.mem_singleton, Finset.notMem_empty,
      if_false, ladderSource, ladderTarget] at f2 f3 f4 f5
    simp at f2 f3 f4 f5
    have f3' : (D.resolution r).pigmentFlow γ i (D.node c 6) (D.node c 5) =
        -(if i = p then 1 else 0) := by rw [PlaneWeb.pigmentFlow_swap, f3]
    fin_cases t <;> simp [turnFlow, hP, f2, f3', f4, f5]
  have legs : (Finset.univ.filter fun t => turnFlow (D.resolution r) γ P p t ≠ 0).card = 2 := by
    simp [turn, Finset.card_filter, Fin.sum_univ_four, hpq]
  have legs' : ∀ j, j ≠ p → (Finset.univ.filter fun t => turnFlow (D.resolution r) γ P p t ≠
      turnFlow (D.resolution r) γ P j t).card = if j = q then 4 else 2 := fun j hj => by
    by_cases hjq : j = q
    · subst hjq
      simp [turn, Finset.card_filter, Fin.sum_univ_four, hpq, hpq.symm]
    · simp [turn, Finset.card_filter, Fin.sum_univ_four, hpq, hj, hjq]
  have mono : ∀ i, eulerChar (k.slab 1).vertex (y.monochrome i) = 0 := fun i => by
    have e := k.two_mul_eulerChar_monochrome 1 y i
    rw [ym, yb] at e
    split_ifs at e with hi
    · rw [Finset.mem_singleton.1 hi, legs] at e
      rw [Finset.mem_singleton.1 hi]
      push_cast at e
      linarith
    · linarith
  have bi : ∀ i j, i < j → eulerChar (k.slab 1).vertex (y.bichrome i j) =
      if (i, j) = (min p q, max p q) then -1 else 0 := by
    intro i j hij
    have e := k.two_mul_eulerChar_bichrome 1 y i j
    rw [ym, yb] at e
    simp only [Finset.mem_singleton] at e
    by_cases hi : i = p
    · subst hi
      rw [if_neg (by simp [hij.ne']), legs' j hij.ne'] at e
      by_cases hj : j = q
      · subst hj
        rw [if_pos rfl] at e
        rw [if_pos (by rw [min_eq_left hij.le, max_eq_right hij.le])]
        push_cast at e
        linarith
      · rw [if_neg hj] at e
        rw [if_neg]
        · push_cast at e
          linarith
        · simp only [Prod.mk.injEq]
          rintro ⟨e₁, e₂⟩
          exact hj (by rw [e₂, max_eq_right (e₁.le.trans (min_le_right _ _))])
    by_cases hj : j = p
    · subst hj
      rw [if_neg (by simp [hij.ne]), Finset.filter_congr fun t _ => ne_comm, legs' i hij.ne] at e
      by_cases hi' : i = q
      · subst hi'
        rw [if_pos rfl] at e
        rw [if_pos (by rw [min_eq_right hij.le, max_eq_left hij.le])]
        push_cast at e
        linarith
      · rw [if_neg hi'] at e
        rw [if_neg]
        · push_cast at e
          linarith
        · simp only [Prod.mk.injEq]
          rintro ⟨e₁, e₂⟩
          exact hi' (by rw [e₁, min_eq_right ((le_max_right _ _).trans e₂.ge)])
    rw [if_pos (iff_of_false hi hj)] at e
    rw [if_neg]
    · linarith
    · simp only [Prod.mk.injEq]
      rintro ⟨e₁, e₂⟩
      rcases le_total p q with h | h
      · exact hi (e₁.trans (min_eq_left h))
      · exact hj (e₂.trans (max_eq_left h))
  -- the data at the two levels
  have hb : FoamBetween.IsFillable γ := gr.isFillable γ hγ
  have ht : FoamBetween.IsFillable γ' := gr'.isFillable γ' hγ'
  choose E hE using fun i j : Fin N => FoamCat.exists_eventLevel hb i j
  let L₀ : LevelData N := ⟨fun i j => eventRefs (E i j),
    fun i => ((D.resolution r).circlesOf (Finset.univ.filter fun e => i ∈ γ e) : ℤ),
    fun i j => ((D.resolution r).circlesOf
      (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)) : ℤ)⟩
  let R : Fin N → Fin N → Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fun i j =>
    eventRefs (E i j) ∪ if i = q ∧ j = p then {(D.node c 7, D.node c 4)} else ∅
  let L₁ : LevelData N := ⟨R,
    fun i => ((D.resolution r').circlesOf (Finset.univ.filter fun e => i ∈ γ' e) : ℤ),
    fun i j => ((D.resolution r').circlesOf
      (Finset.univ.filter fun e => ¬ (i ∈ γ' e ↔ j ∈ γ' e)) : ℤ)⟩
  have cross := mem_crossings_membrane hD hne h0 h1 hγr' hst hp' hq'
  have fresh : ∀ {i j : Fin N} {t : Fin 8}, 4 ≤ t →
      D.node c t ∉ (D.resolution r).upCrossings γ i j ∧
      D.node c t ∉ (D.resolution r).downCrossings γ i j :=
    fun {i j t} h => notMem_crossings_smooth hD h0 h i j
  have memR : ∀ i j x, x ∈ R i j ↔
      x ∈ eventRefs (E i j) ∨ i = q ∧ j = p ∧ x = (D.node c 7, D.node c 4) := fun i j x => by
    simp only [R, Finset.mem_union]
    split_ifs with h
    · simp [h]
    · simp only [Finset.notMem_empty, or_false, iff_self_or]
      exact fun h' => absurd ⟨h'.1, h'.2.1⟩ h
  have hR : ∀ i j, IsLevelReference (R i j) ((D.resolution r').upCrossings γ' i j)
      ((D.resolution r').downCrossings γ' i j) := fun i j => by
    have e := (hE i j).refs
    refine ⟨?_, ?_, fun v => ?_, fun v => ?_⟩
    · intro x hx z hz hxz
      rcases (memR i j x).1 hx with hx | ⟨-, -, rfl⟩ <;>
        rcases (memR i j z).1 hz with hz | ⟨-, -, rfl⟩
      · exact e.fst_injOn hx hz hxz
      · exact absurd ((e.mem_up _).2 ⟨x, hx, hxz⟩) (fresh (t := 7) (by decide)).1
      · exact absurd ((e.mem_up _).2 ⟨z, hz, hxz.symm⟩) (fresh (t := 7) (by decide)).1
      · rfl
    · intro x hx z hz hxz
      rcases (memR i j x).1 hx with hx | ⟨-, -, rfl⟩ <;>
        rcases (memR i j z).1 hz with hz | ⟨-, -, rfl⟩
      · exact e.snd_injOn hx hz hxz
      · exact absurd ((e.mem_down _).2 ⟨x, hx, hxz⟩) (fresh (t := 4) (by decide)).2
      · exact absurd ((e.mem_down _).2 ⟨z, hz, hxz.symm⟩) (fresh (t := 4) (by decide)).2
      · rfl
    · rw [(cross i j v).1, e.mem_up]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨hi, hj, rfl⟩)
        · exact ⟨x, (memR i j x).2 (.inl hx), rfl⟩
        · exact ⟨(D.node c 7, D.node c 4), (memR i j _).2 (.inr ⟨hi, hj, rfl⟩), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases (memR i j x).1 hx with hx | ⟨hi, hj, rfl⟩
        exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨hi, hj, rfl⟩]
    · rw [(cross i j v).2, e.mem_down]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨hi, hj, rfl⟩)
        · exact ⟨x, (memR i j x).2 (.inl hx), rfl⟩
        · exact ⟨(D.node c 7, D.node c 4), (memR i j _).2 (.inr ⟨hi, hj, rfl⟩), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases (memR i j x).1 hx with hx | ⟨hi, hj, rfl⟩
        exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨hi, hj, rfl⟩]
  have cardR : ∀ i j, (R i j).card = (eventRefs (E i j)).card + if i = q ∧ j = p then 1 else 0 :=
    fun i j => by
    simp only [R]
    rw [Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs with h
      · rw [Finset.disjoint_singleton_right]
        exact fun hm => (fresh (t := 7) (by decide)).1 (((hE i j).refs.mem_up _).2 ⟨_, hm, rfl⟩)
      · exact Finset.disjoint_empty_right _
  have fit₀ : L₀.Fits γ :=
    ⟨fun i j _ => (hE i j).refs, fun _ => Even.add_self _, fun _ _ _ => Even.add_self _⟩
  have fit₁ : L₁.Fits γ' :=
    ⟨fun i j _ => hR i j, fun _ => Even.add_self _, fun _ _ _ => Even.add_self _⟩
  -- both steps have the same circles
  have count : ∀ i j : Fin N,
      y.openCircleCount i j (L₀.refs i j) (L₁.refs i j) =
        y'.openCircleCount i j (L₁.refs i j) (L₀.refs i j) := by
    intro i j
    set U := (D.resolution r).upCrossings γ i j
    set V := (D.resolution r).downCrossings γ i j
    let sP : (↥U ⊕ ↥V) ⊕ {_u : Unit // i = q ∧ j = p} → (ℝ × ℝ) × ℝ :=
      Sum.elim (Sum.elim (fun v => (v.1, 0)) fun v => (v.1, 1)) fun _ => (D.node c 4, 1)
    let tP : (↥U ⊕ ↥V) ⊕ {_u : Unit // i = q ∧ j = p} → (ℝ × ℝ) × ℝ :=
      Sum.elim (Sum.elim (fun v => (v.1, 1)) fun v => (v.1, 0)) fun _ => (D.node c 7, 1)
    have n4 : D.node c 4 ∉ V := (fresh (by decide)).2
    have n7 : D.node c 7 ∉ U := (fresh (by decide)).1
    refine k.openCircleCount_symm 1 1 y y' (yb'.trans yt.symm) (yt'.trans yb.symm) ex ex'
      (yb ▸ hb) (yt ▸ ht) (yb ▸ (hE i j).refs) (yt ▸ hR i j) (sP := sP) (tP := tP)
      ?_ ?_ ?_ ?_ ?_
    · rintro ((x | x) | x) ((z | z) | z) e <;> simp [sP, Subtype.ext_iff] at e ⊢
      · exact e
      · exact e
      · exact n4 (e ▸ x.2)
      · exact n4 (e ▸ z.2)
    · rintro ((x | x) | x) ((z | z) | z) e <;> simp [tP, Subtype.ext_iff] at e ⊢
      · exact e
      · exact n7 (e ▸ x.2)
      · exact e
      · exact n7 (e ▸ z.2)
    · rw [yb, yt, ym]
      have low : ∀ v, v ∈ U ∨ v ∈ V → Parted ((D.resolution r).coloursAt γ v) i j :=
        fun v => FoamCat.parted_coloursAt_of_mem_crossings hγr
      have high : ∀ v, v ∈ (D.resolution r').upCrossings γ' i j ∨
          v ∈ (D.resolution r').downCrossings γ' i j →
          Parted ((D.resolution r').coloursAt γ' v) i j :=
        fun v => FoamCat.parted_coloursAt_of_mem_crossings hγr'
      rintro ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨-, hi, hj⟩)
      · exact SlabFoam.eqvGen_stepArc_lower_upper (low v (.inl hv))
          (high v (.inl ((cross i j v).1.2 (.inl hv)))) (.refl _)
      · exact (SlabFoam.eqvGen_stepArc_lower_upper (low v (.inr hv))
          (high v (.inr ((cross i j v).2.2 (.inl hv)))) (.refl _)).symm _ _
      · refine SlabFoam.eqvGen_stepArc_upper_upper
          (high _ (.inr ((cross i j _).2.2 (.inr ⟨hi, hj, rfl⟩))))
          (high _ (.inl ((cross i j _).1.2 (.inr ⟨hi, hj, rfl⟩)))) (.rel _ _ ?_)
        obtain ⟨e, he⟩ := D.exists_pieceAt (r := r) (x := .inr (c, 2))
          (by simp [pieceThickness_smooth hD h0])
        subst hi hj
        refine ⟨⟨{i}, .inl ⟨e, ?_, ?_⟩, Finset.mem_singleton_self _, ?_⟩,
          ⟨{j}, .inr (.inr ⟨⟨1, ?_⟩, rfl⟩), Finset.mem_singleton_self _, ?_⟩⟩
        · show s(D.pieceTail (D.pieceAt r e), D.pieceHead (D.pieceAt r e)) = _
          rw [he]
          rfl
        · rw [← D.pieceColour_pieceAt γ e, he, s2]
        · simpa using hpq
        · rfl
        · simpa using hpq.symm
    · intro v
      rw [yb, yt]
      constructor
      · rintro ⟨(x | x) | ⟨-, hi, hj⟩, rfl⟩
        · exact .inl ⟨rfl, x.2⟩
        · exact .inr ⟨rfl, (cross i j _).2.2 (.inl x.2)⟩
        · exact .inr ⟨rfl, (cross i j _).2.2 (.inr ⟨hi, hj, rfl⟩)⟩
      · rintro (⟨e, hv⟩ | ⟨e, hv⟩)
        · exact ⟨.inl (.inl ⟨_, hv⟩), Prod.ext rfl e.symm⟩
        · rcases (cross i j _).2.1 hv with hv | ⟨hi, hj, hv⟩
          · exact ⟨.inl (.inr ⟨_, hv⟩), Prod.ext rfl e.symm⟩
          · exact ⟨.inr ⟨(), hi, hj⟩, Prod.ext hv.symm e.symm⟩
    · intro v
      rw [yb, yt]
      constructor
      · rintro ⟨(x | x) | ⟨-, hi, hj⟩, rfl⟩
        · exact .inr ⟨rfl, (cross i j _).1.2 (.inl x.2)⟩
        · exact .inl ⟨rfl, x.2⟩
        · exact .inr ⟨rfl, (cross i j _).1.2 (.inr ⟨hi, hj, rfl⟩)⟩
      · rintro (⟨e, hv⟩ | ⟨e, hv⟩)
        · exact ⟨.inl (.inr ⟨_, hv⟩), Prod.ext rfl e.symm⟩
        · rcases (cross i j _).1.1 hv with hv | ⟨hi, hj, hv⟩
          · exact ⟨.inl (.inl ⟨_, hv⟩), Prod.ext rfl e.symm⟩
          · exact ⟨.inr ⟨(), hi, hj⟩, Prod.ext hv.symm e.symm⟩
  refine (k.transferWeight_mul_symm_of_fits 1 1 y y' (yb'.trans yt.symm) (yt'.trans yb.symm)
    (yb ▸ hb) (yt ▸ ht) (yb ▸ fit₀) (yt ▸ fit₁) fun x _ => count x.1 x.2).trans ?_
  have hsum : (∑ x ∈ pigmentPairs N,
        (((L₀.refs x.1 x.2).card : ℤ) + (L₁.refs x.1 x.2).card)) =
      2 * (∑ x ∈ pigmentPairs N, ((eventRefs (E x.1 x.2)).card : ℤ)) +
        if q < p then 1 else 0 := by
    have one : (∑ x ∈ pigmentPairs N, (if x.1 = q ∧ x.2 = p then 1 else 0 : ℤ)) =
        if q < p then 1 else 0 := by
      rw [Finset.sum_congr rfl fun x (_ : x ∈ pigmentPairs N) => show
          (if x.1 = q ∧ x.2 = p then 1 else 0 : ℤ) = if x = (q, p) then 1 else 0 by
        simp [Prod.ext_iff], Finset.sum_ite_eq']
      simp [pigmentPairs]
    rw [← one, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [L₀, L₁, cardR]
    push_cast
    ring
  have hden : (∏ x ∈ pigmentPairs N, diagonal ℤ x.1 x.2 ^
        eulerChar (k.slab 1).vertex (y.bichrome x.1 x.2)) =
      (diagonal ℤ (min p q) (max p q))⁻¹ := by
    have hmem : (min p q, max p q) ∈ pigmentPairs N :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, min_lt_max.2 hpq⟩
    rw [Finset.prod_eq_single (min p q, max p q) (fun x hx hxne => by
        rw [bi _ _ (Finset.mem_filter.1 hx).2, if_neg hxne, zpow_zero])
      fun h => absurd hmem h,
      bi _ _ (min_lt_max.2 hpq), if_pos rfl, zpow_neg_one]
  rw [hden, hsum]
  simp only [mono, mul_zero, Finset.sum_const_zero, zero_add]
  rw [zpow_add₀ (by norm_num), zpow_mul,
    show (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ (2 : ℤ) = 1 from
      Even.neg_one_zpow ⟨1, rfl⟩, one_zpow, one_mul, div_inv_eq_mul]
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [if_neg h.not_gt, zpow_zero, one_mul, min_eq_left h.le, max_eq_right h.le]
    rfl
  · rw [if_pos h, zpow_one, min_eq_right h.le, max_eq_left h.le, neg_one_mul,
      LinkPoly.FoamEvaluation.diagonal, ← map_neg, neg_sub]

end KhovanovStudies.LasagnaBraid
