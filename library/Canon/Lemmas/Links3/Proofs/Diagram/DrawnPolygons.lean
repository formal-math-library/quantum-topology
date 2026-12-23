/-
Polygons that follow a drawing of a code have this code as their official diagram.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LinkPolygon
import Canon.Lemmas.Diagram.PolygonStrands

/-!
# Polygons along a drawing

The proofs on the tower of a triangulation keep polygons that follow a drawing of a code in
`LowDimensionalTopology.Tower.IsDrawnAlong`.  Such polygons exist for a code without further circles exactly
when the polygons have the code as their official diagram, `Diagram.PD.IsDiagramOfPolygons`, and
cross in the middles of their edges.

## Main results

* `Published3.Links.isDiagramOfPolygons_of_isDrawnAlong`: the official notion holds.
* `Published3.Links.exists_isDrawnAlong_iff`: the two agree.
-/

open Set Diagram Diagram.PD Reidemeister LowDimensionalTopology.Tower

namespace Published3.Links

variable {k M : ℕ} {P : PD} {v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)}

/-- The points of the polygons, in the two parametrisations. -/
private theorem polygonPoint_eq (x : Σ _ : Fin k, Fin (M + 1)) (s : ℝ) :
    polygonPoint (m := fun _ : Fin k => M) (fun j i => v (j, i)) (x, s) =
      edgePoint (cyclicNext (Fin k) (M + 1)) v (x.1, x.2) s :=
  AffineMap.lineMap_apply_module _ _ _

/-- **Polygons along a drawing.**  A code without further circles is the official diagram of the
polygons that follow a drawing of it. -/
theorem isDiagramOfPolygons_of_isDrawnAlong {o : P.Orientation} {path : P.Dart → List (ℝ × ℝ)}
    {e : P.Dart → Fin k × ZMod (M + 1)} (h : IsDrawnAlong P o path v e) (hl : P.loops = 0) :
    P.IsDiagramOfPolygons (m := fun _ : Fin k => M) (fun j i => v (j, i)) := by
  obtain ⟨hinj, hc, hall, hnext, -, -⟩ := h.diagram
  refine ⟨fun p hp q hq hpq => ?_, _, _, _, hinj, hc, hall, hnext, ?_⟩
  · obtain ⟨x, s⟩ := p
    obtain ⟨y, t⟩ := q
    rw [polygonPoint_eq, polygonPoint_eq] at hpq
    obtain ⟨hxy, rfl⟩ := h.embedded _ _ s hp.2 t hq.2 hpq
    exact Prod.ext (Sigma.ext (Prod.mk.inj hxy).1 (heq_of_eq (Prod.mk.inj hxy).2)) rfl
  · rw [hl, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨c, hc | hc⟩ := h.meets j
    exacts [(hj c).1 hc, (hj c).2 hc]

/-- **The two notions agree.**  Let `P` be a code without further circles.  The polygons with
vertices `v` follow a drawing of `P` exactly when `P` is their official diagram and they cross in
the middles of their edges. -/
theorem exists_isDrawnAlong_iff (hl : P.loops = 0) :
    (∃ (o : P.Orientation) (path : P.Dart → List (ℝ × ℝ)) (e : P.Dart → Fin k × ZMod (M + 1)),
      IsDrawnAlong P o path v e) ↔
      P.IsDiagramOfPolygons (m := fun _ : Fin k => M) (fun j i => v (j, i)) ∧
        ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
          polygonShadow (polygonPoint (m := fun _ : Fin k => M) (fun j i => v (j, i)) p) =
            polygonShadow (polygonPoint (m := fun _ : Fin k => M) (fun j i => v (j, i)) q) →
          p.2 = 1 / 2 := by
  constructor
  · rintro ⟨o, path, e, h⟩
    refine ⟨isDiagramOfPolygons_of_isDrawnAlong h hl, fun p hp q hq hpq hs => ?_⟩
    obtain ⟨-, -, hall, -⟩ := h.diagram
    obtain ⟨c, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hall p hp q hq hpq hs <;> rfl
  rintro ⟨⟨hemb, a, b, ε, hinj, hc, hall, hnext, hloops⟩, hmid⟩
  set w : (j : Fin k) → Fin ((fun _ : Fin k => M) j + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun j i => v (j, i)
  have hturn : ∀ c, polygonTurn w (a c).1 (b c).1 ≠ 0 := fun c => (hc c).2.2.2.1
  have hne : ∀ c, a c ≠ b c := fun c h =>
    Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c) h)
  have hmem : ∀ c, a c ∈ univ ×ˢ Ico (0 : ℝ) 1 ∧ b c ∈ univ ×ˢ Ico (0 : ℝ) 1 := fun c =>
    ⟨⟨mem_univ _, (hc c).1.1.le, (hc c).1.2⟩, mem_univ _, (hc c).2.1.1.le, (hc c).2.1.2⟩
  have ha : ∀ c, (a c).2 = 1 / 2 := fun c =>
    hmid _ (hmem c).1 _ (hmem c).2 (hne c) (hc c).2.2.1
  have hb : ∀ c, (b c).2 = 1 / 2 := fun c =>
    hmid _ (hmem c).2 _ (hmem c).1 (hne c).symm (hc c).2.2.1.symm
  have hone := dartDirection_eq_one_or (v := w) (ε := ε) hturn
  let o : P.Orientation :=
    { out := fun d => decide (dartDirection w a b ε d = 1)
      out_edge := fun d => by
        rw [(hnext d).2.1]
        rcases hone d with h | h <;> simp [h]
      out_opp := fun d => by
        rw [opp, dartDirection_add_two]
        rcases hone d with h | h <;> simp [h]
      loopDir := fun _ => true }
  have hout : ∀ d, o.out d = true ↔ dartDirection w a b ε d = 1 := fun d => decide_eq_true_iff
  let next := cyclicNext (Fin k) (M + 1)
  let e : P.Dart → Fin k × ZMod (M + 1) := fun d =>
    ((dartPassage a b d).1.1, (dartPassage a b d).1.2)
  let path : P.Dart → List (ℝ × ℝ) := fun d => if o.out d = true then
    polygonShadow (v (next (e d))) :: polygonShadow (v (next (next (e d)))) ::
      (Finset.univ : Finset (Fin k × ZMod (M + 1))).toList.map fun x => polygonShadow (v x)
    else [polygonShadow (v (e d)), polygonShadow (v ((e d).1, (e d).2 - 1))]
  have hmeets : ∀ j, ∃ c, (e (c, 0)).1 = j ∨ (e (c, 1)).1 = j := fun j => by
    rw [hl, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hloops
    by_contra! h
    exact hloops (Finset.mem_univ j) h
  have hpass : ∀ d, dartPassage a b d = (⟨(e d).1, (e d).2⟩, 1 / 2) := fun d => by
    refine Prod.ext rfl ?_
    rcases dartPassage_eq_or a b d with h | h <;> rw [h]
    exacts [ha _, hb _]
  have ea : (fun c : P.Crossing => ((⟨(e (c, 0)).1, (e (c, 0)).2⟩, 1 / 2) :
      (Σ j : Fin k, Fin ((fun _ : Fin k => M) j + 1)) × ℝ)) = a :=
    funext fun c => (hpass (c, 0)).symm
  have eb : (fun c : P.Crossing => ((⟨(e (c, 1)).1, (e (c, 1)).2⟩, 1 / 2) :
      (Σ j : Fin k, Fin ((fun _ : Fin k => M) j + 1)) × ℝ)) = b :=
    funext fun c => (hpass (c, 1)).symm
  have eε : (fun c : P.Crossing => if o.out (c, 0) = true then (1 : ℤˣ) else -1) = ε :=
    funext fun c => by
      simp only [hout, dartDirection_zero]
      rcases Int.units_eq_one_or (ε c) with h | h <;> simp [h]
  let pt : Fin k × ZMod (M + 1) → ℝ → (Σ j : Fin k, Fin ((fun _ : Fin k => M) j + 1)) × ℝ :=
    fun x s => (⟨x.1, x.2⟩, s)
  have hpt : ∀ x s, edgePoint next v x s = polygonPoint w (pt x s) := fun x s =>
    (polygonPoint_eq ⟨x.1, x.2⟩ s).symm
  have hinjpt : ∀ {x y s t}, pt x s = pt y t → x = y ∧ s = t := fun h =>
    ⟨Prod.ext (Sigma.mk.inj (Prod.mk.inj h).1).1 (eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).1).2),
      (Prod.mk.inj h).2⟩
  have hcross : ∀ {x y s t}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → pt x s ≠ pt y t →
      ShadowEq (edgePoint next v x s) (edgePoint next v y t) →
        ∃ c, (pt x s = a c ∧ pt y t = b c) ∨ (pt x s = b c ∧ pt y t = a c) :=
    fun {x y s t} hs ht hne h => by
      rw [hpt, hpt] at h
      exact hall _ ⟨mem_univ _, hs⟩ _ ⟨mem_univ _, ht⟩ hne (Prod.ext h.1 h.2)
  have hone' : ∀ A B : ℝ × ℝ, B = segPoint A B 1 := fun A B => by simp [segPoint]
  refine ⟨o, path, e, ⟨?_, ⟨?_, ?_⟩, ?_, hmeets, ?_, ?_, ?_, ?_⟩⟩
  · intro x y s hs t ht h
    exact hinjpt (hemb ⟨mem_univ _, hs⟩ ⟨mem_univ _, ht⟩ (by rw [← hpt, ← hpt]; exact h))
  · intro x y s hs t ht h
    by_cases hxy : pt x s = pt y t
    · exact Or.inl (hinjpt hxy)
    refine Or.inr ?_
    have hdet : ∀ x y : Fin k × ZMod (M + 1), hdet (edgeVec next v x) (edgeVec next v y) =
        polygonTurn w ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ := fun x y => rfl
    have hpos : ∀ {x s c}, pt x s = a c ∨ pt x s = b c → 0 < s := fun {x s c} h => by
      show 0 < (pt x s).2
      rcases h with h | h <;> rw [h]
      exacts [(hc c).1.1, (hc c).2.1.1]
    rw [hdet]
    obtain ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hcross hs ht hxy h
    · refine ⟨hpos (Or.inl h1), hpos (Or.inr h2), ?_⟩
      have := hturn c
      rwa [← h1, ← h2] at this
    · refine ⟨hpos (Or.inr h1), hpos (Or.inl h2), ?_⟩
      have := hturn c
      rw [← h1, ← h2, polygonTurn_swap] at this
      exact neg_ne_zero.1 this
  · intro x y z s hs t ht u hu h h'
    by_contra! hne
    obtain ⟨hxy, hxz, hyz⟩ := hne
    obtain ⟨c, hc₁⟩ := hcross hs ht (fun e => hxy (hinjpt e).1) h
    obtain ⟨c', hc₂⟩ := hcross hs hu (fun e => hxz (hinjpt e).1) h'
    have hyz' : pt y t ≠ pt z u := fun e => hyz (hinjpt e).1
    rcases hc₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := Sum.inl.inj (hinj (a₁ := Sum.inl c) (a₂ := Sum.inl c') (h1.symm.trans h3))
      exact hyz' (by rw [h2, h4, this])
    · exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c') (h1.symm.trans h3))
    · exact Sum.inr_ne_inl (hinj (a₁ := Sum.inr c) (a₂ := Sum.inl c') (h1.symm.trans h3))
    · have := Sum.inr.inj (hinj (a₁ := Sum.inr c) (a₂ := Sum.inr c') (h1.symm.trans h3))
      exact hyz' (by rw [h2, h4, this])
  · intro m' w' a' b' ε'
    rw [show a' = a from ea, show b' = b from eb, show ε' = ε from eε]
    exact ⟨hinj, hc, hall, hnext, hout, hpass⟩
  · intro x
    obtain ⟨c, -⟩ := hmeets x.1
    obtain ⟨d, hd⟩ : ∃ d, o.out d = true := by
      cases h : o.out (c, 0)
      · exact ⟨P.opp (c, 0), by rw [o.out_opp, h]; rfl⟩
      · exact ⟨_, h⟩
    refine Or.inl ⟨d, ?_⟩
    simp only [path, hd, if_true, List.mem_cons, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨x, rfl⟩)
  · intro d hd
    simp only [path, hd, if_true]
    exact ⟨rfl, 1, ⟨one_pos, le_rfl⟩, hone' _ _⟩
  · intro d hd
    simp only [path, hd]
    exact ⟨rfl, 1, ⟨one_pos, le_rfl⟩, hone' _ _⟩
  · intro d
    show ((dartPassage a b (d.1, d.2 + 2)).1.1, (dartPassage a b (d.1, d.2 + 2)).1.2) = _
    rw [dartPassage_add_two]
    rfl

end Published3.Links
