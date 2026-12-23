/-
The shape of the smoothing of a crossing of two arcs.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.LiftSmoothing

/-!
# Shaped smoothings

In a normal form let the arc to `q` rise and the arc to `q'` fall.  At a crossing `c` of the two
arcs the oriented smoothing exchanges the exits of the parts before `c`.  Placing these parts
after the others gives places with which the smoothing is shaped, whatever the over strands are.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.liftPlace`: the places of the smoothing, on the darts of the code.
* `LinkPoly.Mutation.MarkedCode.liftBlock`: the beginnings of its blocks.

## Main statements

* `LinkPoly.Mutation.MarkedCode.Meets.exists_isStacking_smoothAt`: the closed strands keep their
  heights.
* `LinkPoly.Mutation.MarkedCode.Meets.liftPlace_inj`: different passages have different places.
* `LinkPoly.Mutation.MarkedCode.Meets.shape_liftPlace`: every passage has a lower neighbour or is
  the lowest of its block.
* `LinkPoly.Mutation.MarkedCode.Meets.keyOver_liftPlace`: the over strands given by the keys.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking exists_isStacking)

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-- The places of the smoothing at `c`: the parts before the crossing come after the others. -/
noncomputable def liftPlace (φ : ZMod N → Bool) (q q' : ZMod N) (c : T.code.Crossing)
    (d : T.code.Dart) : ℕ :=
  if T.liftExit q q' c d = T.exitPoint d then T.place φ d else T.depth + 1 + T.place φ d

/-- The beginnings of the blocks of a smoothing `C`: two for the arc to `q'`, inside for a new arc
to `q` with passages. -/
noncomputable def liftBlock (C : MarkedCode N) (φ : ZMod N → Bool) (q q' Q : ZMod N) : ZMod 4 :=
  if Q = q' then 2 else if Q = q then C.blockStart (fun _ => true) Q else T.blockStart φ Q

variable {T} {φ : ZMod N → Bool} {q q' : ZMod N} {c : T.code.Crossing}

/-- The passages do not exceed the depth. -/
theorem toExit_le_depth (d : T.code.Dart) : T.toExit d ≤ T.depth :=
  Finset.le_sup (Finset.mem_univ d)

/-- A passage at a crossing inside is not at the exit. -/
theorem Meets.passageTo_pos (h : T.Meets q q' c) (Q : ZMod N) : 0 < T.passageTo Q c := by
  unfold passageTo
  split_ifs
  · exact toExit_pos (d := (c, 0)) h.1 h.2.1
  · exact toExit_pos (d := (c, 1)) h.1 h.2.2.1

/-- The five kinds of darts: on either arc before or after the crossing, and on other arcs. -/
theorem Meets.liftPlace_cases (h : T.Meets q q' c) (hne : q ≠ q') (hφ : φ q = false)
    (hφ' : φ q' = true) {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d)
    (hdc : d.1 ≠ c) :
    (T.exitPoint d = q ∧ T.passageTo q c < T.toExit d ∧ T.liftExit q q' c d = q' ∧
      T.place φ d = T.depth - T.toExit d ∧
      T.liftPlace φ q q' c d = T.depth + 1 + (T.depth - T.toExit d)) ∨
    (T.exitPoint d = q ∧ T.toExit d < T.passageTo q c ∧ T.liftExit q q' c d = q ∧
      T.place φ d = T.depth - T.toExit d ∧ T.liftPlace φ q q' c d = T.depth - T.toExit d) ∨
    (T.exitPoint d = q' ∧ T.passageTo q' c < T.toExit d ∧ T.liftExit q q' c d = q ∧
      T.place φ d = T.toExit d ∧ T.liftPlace φ q q' c d = T.depth + 1 + T.toExit d) ∨
    (T.exitPoint d = q' ∧ T.toExit d < T.passageTo q' c ∧ T.liftExit q q' c d = q' ∧
      T.place φ d = T.toExit d ∧ T.liftPlace φ q q' c d = T.toExit d) ∨
    (T.exitPoint d ≠ q ∧ T.exitPoint d ≠ q' ∧ T.liftExit q q' c d = T.exitPoint d ∧
      T.liftPlace φ q q' c d = T.place φ d) := by
  have hn := fun hq => h.toExit_ne hne hd ha hdc hq
  by_cases e : T.exitPoint d = q
  · have hn := hn (Or.inl e)
    rw [e] at hn
    have hP : T.place φ d = T.depth - T.toExit d := by
      simp only [place, e, hφ, Bool.false_eq_true, if_false]
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hL : T.liftExit q q' c d = q := by
        unfold liftExit
        rw [if_neg (fun hh => by omega), if_neg (fun hh => hne (e.symm.trans hh.1)), e]
      exact Or.inr (Or.inl ⟨e, hl, hL, hP, (if_pos (hL.trans e.symm)).trans hP⟩)
    · have hL : T.liftExit q q' c d = q' := if_pos ⟨e, hl⟩
      refine Or.inl ⟨e, hl, hL, hP, ?_⟩
      rw [liftPlace, if_neg (by rw [hL, e]; exact hne.symm), hP]
  by_cases e' : T.exitPoint d = q'
  · have hn := hn (Or.inr e')
    rw [e'] at hn
    have hP : T.place φ d = T.toExit d := by simp only [place, e', hφ', if_true]
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hL : T.liftExit q q' c d = q' := by
        unfold liftExit
        rw [if_neg (fun hh => e hh.1), if_neg (fun hh => by omega), e']
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨e', hl, hL, hP, (if_pos (hL.trans e'.symm)).trans hP⟩)))
    · have hL : T.liftExit q q' c d = q := by
        unfold liftExit
        rw [if_neg (fun hh => e hh.1), if_pos ⟨e', hl⟩]
      refine Or.inr (Or.inr (Or.inl ⟨e', hl, hL, hP, ?_⟩))
      rw [liftPlace, if_neg (by rw [hL, e']; exact hne), hP]
  · have hL : T.liftExit q q' c d = T.exitPoint d := by
      unfold liftExit
      rw [if_neg (fun hh => e hh.1), if_neg (fun hh => e' hh.1)]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, e', hL, if_pos hL⟩)))

/-- The two darts of a passage have one place. -/
theorem liftPlace_opp (φ : ZMod N → Bool) (q q' : ZMod N) (c : T.code.Crossing)
    (d : T.code.Dart) : T.liftPlace φ q q' c (T.code.opp d) = T.liftPlace φ q q' c d := by
  unfold liftPlace liftExit place
  rw [(toExit_opp d).1, (toExit_opp d).2]

/-- **Different passages of an arc of the smoothing have different places.** -/
theorem Meets.liftPlace_inj (h : T.Meets q q' c) (hne : q ≠ q') (hφ : φ q = false)
    (hφ' : φ q' = true) {d e : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d)
    (hdc : d.1 ≠ c) (he : T.region e = some true) (ha' : T.OnArc e) (hec : e.1 ≠ c)
    (hq : T.liftExit q q' c d = T.liftExit q q' c e)
    (hg : T.liftPlace φ q q' c d = T.liftPlace φ q q' c e) :
    T.exitPoint d = T.exitPoint e ∧ T.toExit d = T.toExit e := by
  have := toExit_le_depth d
  have := toExit_le_depth e
  rcases h.liftPlace_cases hne hφ hφ' hd ha hdc with ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ |
      ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ | ⟨n1, n1', L1, G1⟩ <;>
    rcases h.liftPlace_cases hne hφ hφ' he ha' hec with ⟨e2, b2, L2, -, G2⟩ |
      ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨n2, n2', L2, G2⟩ <;>
    rw [L1, L2] at hq <;> rw [G1, G2] at hg
  case inr.inr.inr.inr.inr.inr.inr.inr =>
    refine ⟨hq, ?_⟩
    simp only [place, hq] at hg
    split_ifs at hg <;> omega
  all_goals first
    | exact absurd hq hne
    | exact absurd hq hne.symm
    | exact absurd hq.symm n2
    | exact absurd hq.symm n2'
    | exact absurd hq n1
    | exact absurd hq n1'
    | exact ⟨e1.trans e2.symm, by omega⟩
    | omega

/-- A dart of the smoothing at a crossing inside, on an arc. -/
theorem Meets.smoothAt_dart (h : T.Meets q q' c) (hne : q ≠ q')
    {x : (T.smoothAt c h.1.1).code.Dart} (hs : (T.smoothAt c h.1.1).OnSide true x.1)
    (ha : (T.smoothAt c h.1.1).OnArc x) :
    T.OnSide true (PD.skip c x.1) ∧ T.region (PD.skip c x.1, x.2) = some true ∧
      T.OnArc (PD.skip c x.1, x.2) ∧
      (T.smoothAt c h.1.1).exitPoint x = T.liftExit q q' c (PD.skip c x.1, x.2) := by
  have hr := (T.smoothAt c h.1.1).region_of_onSide hs
  exact ⟨(T.onSide_smoothAt_iff h.1.1 true x.1).1 hs, (T.region_smoothAt h.1.1 x).symm.trans hr,
    (h.onArc_smoothAt_iff hne hr).1 ha, h.exitPoint_smoothAt hne hr ha⟩

/-- Past the crossing the strand turns to the other arc. -/
theorem Meets.resolveEdge_turn (h : T.Meets q q' c) (hne : q ≠ q') {d : T.code.Dart}
    (hdc : d.1 ≠ c) (hec : (T.code.edge d).1 = c) :
    ∃ k, T.code.resolveEdge c (T.code.orientedState T.ori c) d = T.code.edge (c, k) ∧
      T.ori.out (c, k) = T.ori.out d ∧ T.exitPoint (c, k) ≠ T.exitPoint (T.code.edge d) := by
  obtain ⟨j, hj⟩ : ∃ j, T.code.edge d = (c, j) := ⟨_, Prod.ext hec rfl⟩
  obtain ⟨sf, so, se⟩ := h.smooth hne j
  obtain ⟨k, hk⟩ : ∃ k, T.code.smooth (fun _ => T.code.orientedState T.ori c) (c, j) = (c, k) :=
    ⟨_, Prod.ext sf rfl⟩
  rw [hk, ← hj] at so se
  refine ⟨k, ?_, by rw [so, T.ori.out_edge, Bool.not_not], se⟩
  unfold PD.resolveEdge
  rw [if_neg hdc, if_neg (not_not.2 hec), hj, hk, if_pos (h.edge_fst_ne hne k)]

/-- The closed strands of the smoothing keep their heights. -/
theorem Meets.exists_isStacking_smoothAt (h : T.Meets q q' c) (hne : q ≠ q')
    {f : T.code.Dart → ℕ} (hf : IsStacking T.code f) :
    ∃ f' : (T.smoothAt c h.1.1).code.Dart → ℕ, IsStacking (T.smoothAt c h.1.1).code f' ∧
      ∀ x ∈ (T.smoothAt c h.1.1).freeDarts, f' x = f (PD.skip c x.1, x.2) := by
  classical
  let C := T.smoothAt c h.1.1
  let res : C.code.Dart → T.code.Dart := fun x => (PD.skip c x.1, x.2)
  have hinj : Function.Injective res := fun x x' e =>
    T.code.resolveDart_injective c (T.code.orientedState T.ori c) e
  obtain ⟨k, hk⟩ := exists_isStacking C.code
  have hmem : ∀ {x}, x ∈ C.freeDarts ↔ res x ∈ T.freeDarts := fun {x} =>
    h.mem_freeDarts_smoothAt hne (x := x)
  have hcomp : ∀ x x', C.code.componentOf x = C.code.componentOf x' →
      (x ∈ C.freeDarts ↔ x' ∈ C.freeDarts) := fun x x' e => decide_eq_decide.1
    (C.code.eq_of_componentOf_eq (fun y => decide (y ∈ C.freeDarts))
      (fun y => decide_eq_decide.2 edge_mem_freeDarts)
      (fun y => decide_eq_decide.2 opp_mem_freeDarts_iff) e)
  have hiff : ∀ {x x'}, x ∈ C.freeDarts → x' ∈ C.freeDarts →
      (C.code.componentOf x = C.code.componentOf x' ↔
        T.code.componentOf (res x) = T.code.componentOf (res x')) := fun {x x'} hx hx' =>
    h.componentOf_smoothAt_free_iff hne hx hx'
  let B := Finset.univ.sup f + 1
  have hB : ∀ d, f d < B := fun d => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ d))
  refine ⟨fun x => if x ∈ C.freeDarts then f (res x) else B + k x,
    ⟨fun x => ?_, fun x x' e => ?_, fun x => ?_, fun x₁ x₂ x' h12 h' hh => ?_⟩,
    fun x hx => if_pos hx⟩
  · exact if_congr opp_mem_freeDarts_iff (hf.opp (res x))
      (congrArg (B + ·) (hk.opp x))
  · by_cases hx : x ∈ C.freeDarts <;> by_cases hx' : x' ∈ C.freeDarts <;>
      simp only [hx, hx', if_true, if_false] at e
    · exact (hf.injective _ _ e).imp (fun e' => hinj e')
        fun e' => hinj (e'.trans rfl : res x' = res (C.code.opp x))
    · have := hB (res x); omega
    · have := hB (res x'); omega
    · exact hk.injective _ _ (by omega)
  · by_cases hx : x ∈ C.freeDarts
    · have he : ∀ y ∈ C.freeDarts, res (C.code.edge y) = T.code.edge (res y) := fun y hy =>
        (T.code.resolveDart_edge _ _ _).trans (h.resolveEdge_free hne (hmem.1 hy))
      rw [if_pos hx, if_pos (edge_mem_freeDarts.2 hx),
        if_pos (edge_mem_freeDarts.2 (opp_mem_freeDarts hx)), he x hx,
        he _ (opp_mem_freeDarts hx)]
      refine (hf.unimodal (res x)).imp id (Or.imp id fun l x' e => ?_)
      have hx' := (hcomp x' x e).2 hx
      rw [if_pos hx']
      exact l _ ((hiff hx' hx).1 e)
    · have h1 : C.code.edge x ∉ C.freeDarts := fun e => hx (edge_mem_freeDarts.1 e)
      have h2 : C.code.edge (C.code.opp x) ∉ C.freeDarts := fun e =>
        hx (opp_mem_freeDarts_iff.1 (edge_mem_freeDarts.1 e))
      rw [if_neg hx, if_neg h1, if_neg h2]
      refine (hk.unimodal x).imp (Nat.add_lt_add_left · B)
        (Or.imp (Nat.add_lt_add_left · B) fun l x' e => ?_)
      rw [if_neg fun e' => hx ((hcomp x' x e).1 e')]
      have := l x' e
      omega
  · by_cases hx : x₁ ∈ C.freeDarts
    · have hx2 := (hcomp x₂ x₁ h12).2 hx
      simp only [if_pos hx, if_pos hx2] at hh ⊢
      by_cases hx' : x' ∈ C.freeDarts
      · simp only [if_pos hx'] at hh ⊢
        exact hf.separated _ _ _ ((hiff hx2 hx).1 h12)
          (fun e => h' ((hiff hx' hx).2 e)) hh
      · rw [if_neg hx']
        have := hB (res x₂)
        omega
    · have hx2 : x₂ ∉ C.freeDarts := fun e => hx ((hcomp x₂ x₁ h12).1 e)
      simp only [if_neg hx, if_neg hx2] at hh ⊢
      by_cases hx' : x' ∈ C.freeDarts
      · simp only [if_pos hx'] at hh ⊢
        have := hB (res x')
        omega
      · simp only [if_neg hx'] at hh ⊢
        have := hk.separated _ _ _ h12 h' (by omega)
        omega

/-- The stackings do not depend on the over strands. -/
theorem isStacking_setOver {f : T.code.Dart → ℕ} (hf : IsStacking T.code f) (b : Bool)
    (o : T.code.Crossing → Bool) : IsStacking (T.setOver b o).code f := by
  have hiff : ∀ d d', (T.setOver b o).code.componentOf d = (T.setOver b o).code.componentOf d' ↔
      T.code.componentOf d = T.code.componentOf d' := fun d d' =>
    ((T.setOver b o).code.componentOf_eq_iff_rel d d').trans
      (T.code.componentOf_eq_iff_rel d d').symm
  exact ⟨hf.opp, hf.injective,
    fun d => (hf.unimodal d).imp id (Or.imp id fun l d' e => l d' ((hiff _ _).1 e)),
    fun d₁ d₂ d' h12 h' hlt =>
      hf.separated d₁ d₂ d' ((hiff _ _).1 h12) (fun e => h' ((hiff _ _).2 e)) hlt⟩

/-- A block of the smoothing that begins inside has passages inside. -/
theorem Meets.not_isMarked_edge_liftBlock (h : T.Meets q q' c) (hne : q ≠ q') {Q : ZMod N}
    (hQ : (T.smoothAt c h.1.1).dir Q = false)
    (hs : T.liftBlock (T.smoothAt c h.1.1) φ q q' Q = 1) :
    ¬ (T.smoothAt c h.1.1).IsMarked
      ((T.smoothAt c h.1.1).code.edge ((T.smoothAt c h.1.1).mark Q, 0)).1 := by
  unfold liftBlock at hs
  by_cases e2 : Q = q'
  · rw [if_pos e2] at hs
    exact absurd hs (by decide)
  by_cases e1 : Q = q
  · rw [if_neg e2, if_pos e1, blockStart] at hs
    split_ifs at hs with hm
    · exact hm.2
    · exact absurd hs (by decide)
  rw [if_neg e2, if_neg e1, blockStart] at hs
  split_ifs at hs with hm
  swap
  · exact absurd hs (by decide)
  have hQ' : T.dir Q = false := (T.dir_smoothAt c h.1.1 Q).symm.trans hQ
  have hec : (T.code.edge (T.mark Q, 0)).1 ≠ c := fun e => by
    obtain ⟨j, hj⟩ : ∃ j, T.code.edge (T.mark Q, 0) = (c, j) := ⟨_, Prod.ext e rfl⟩
    have he := (exitPoint_edge (region_mark_zero (T := T) Q) (onArc_mark Q)).trans
      (toExit_mark hQ').2
    rw [hj] at he
    rcases (h.dart hne j).2.1 with e' | e'
    · exact e1 (he.symm.trans e')
    · exact e2 (he.symm.trans e')
  have hedge : T.code.resolveDart c (T.code.orientedState T.ori c)
      ((T.smoothAt c h.1.1).code.edge ((T.smoothAt c h.1.1).mark Q, 0)) =
        T.code.edge (T.mark Q, 0) := by
    refine (T.code.resolveDart_edge _ _ _).trans ?_
    rw [resolveDart_mark_smoothAt h.1.1 Q 0]
    exact T.code.resolveEdge_of_ne c _ _ (fun e => h.1.1 ⟨Q, e⟩) hec
  intro hk
  exact hm.2 (congrArg Prod.fst hedge ▸ (T.isMarked_smoothAt_iff h.1.1 _).1 hk)

/-- The neighbour of a passage of the smoothing in a given direction. -/
theorem Meets.exists_neighbour (h : T.Meets q q' c) (hne : q ≠ q')
    {x : (T.smoothAt c h.1.1).code.Dart} (hs : (T.smoothAt c h.1.1).OnSide true x.1)
    (ha : (T.smoothAt c h.1.1).OnArc x) (fwd : Bool) :
    ∃ y : (T.smoothAt c h.1.1).code.Dart, (y = x ∨ y = (T.smoothAt c h.1.1).code.opp x) ∧
      T.ori.out (PD.skip c y.1, y.2) = fwd ∧ T.OnArc (PD.skip c y.1, y.2) ∧
      T.region (PD.skip c y.1, y.2) = some true ∧
      T.exitPoint (PD.skip c y.1, y.2) = T.exitPoint (PD.skip c x.1, x.2) ∧
      T.toExit (PD.skip c y.1, y.2) = T.toExit (PD.skip c x.1, x.2) ∧
      T.code.resolveDart c (T.code.orientedState T.ori c) ((T.smoothAt c h.1.1).code.edge y) =
        T.code.resolveEdge c (T.code.orientedState T.ori c) (PD.skip c y.1, y.2) ∧
      (T.smoothAt c h.1.1).exitPoint ((T.smoothAt c h.1.1).code.edge y) =
        (T.smoothAt c h.1.1).exitPoint x ∧
      (T.smoothAt c h.1.1).OnArc ((T.smoothAt c h.1.1).code.edge y) ∧
      (T.smoothAt c h.1.1).region ((T.smoothAt c h.1.1).code.edge y) = some true := by
  obtain ⟨hs', hr', ha', -⟩ := h.smoothAt_dart hne hs ha
  have hr := (T.smoothAt c h.1.1).region_of_onSide hs
  obtain ⟨y, hy, hyo, h2, h3, h4⟩ : ∃ y : (T.smoothAt c h.1.1).code.Dart,
      (y = x ∨ y = (T.smoothAt c h.1.1).code.opp x) ∧
      T.ori.out (PD.skip c y.1, y.2) = fwd ∧ (T.smoothAt c h.1.1).OnArc y ∧
      (T.smoothAt c h.1.1).exitPoint y = (T.smoothAt c h.1.1).exitPoint x ∧
      (T.smoothAt c h.1.1).region y = some true := by
    by_cases ho : T.ori.out (PD.skip c x.1, x.2) = fwd
    · exact ⟨x, Or.inl rfl, ho, ha, rfl, hr⟩
    · refine ⟨(T.smoothAt c h.1.1).code.opp x, Or.inr rfl, ?_, (onArc_opp x).2 ha,
        (toExit_opp x).2, region_opp hs⟩
      show T.ori.out (T.code.opp (PD.skip c x.1, x.2)) = fwd
      rw [T.ori.out_opp]
      cases fwd <;> cases hh : T.ori.out (PD.skip c x.1, x.2) <;> simp_all
  refine ⟨y, hy, hyo, (h.onArc_smoothAt_iff hne h4).1 h2,
    (T.region_smoothAt h.1.1 y).symm.trans h4, ?_, ?_, T.code.resolveDart_edge _ _ _,
    (exitPoint_edge h4 h2).trans h3, (onArc_edge y).2 h2,
    ((T.smoothAt c h.1.1).region_edge y).trans h4⟩ <;> rcases hy with rfl | rfl
  · rfl
  · exact (toExit_opp (T := T) (PD.skip c x.1, x.2)).2
  · rfl
  · exact (toExit_opp (T := T) (PD.skip c x.1, x.2)).1

variable {κ' : ZMod N → ℕ}

/-- A rising passage of the smoothing. -/
theorem Meets.shape_rising (h : T.Meets q q' c) (hne : q ≠ q') (hφ : φ q = false)
    (hφ' : φ q' = true) {f' : (T.smoothAt c h.1.1).code.Dart → ℕ}
    {x : (T.smoothAt c h.1.1).code.Dart} (hs : (T.smoothAt c h.1.1).OnSide true x.1)
    (ha : (T.smoothAt c h.1.1).OnArc x)
    (hrise : T.exitPoint (PD.skip c x.1, x.2) = q ∨
      T.exitPoint (PD.skip c x.1, x.2) ≠ q' ∧ φ (T.exitPoint (PD.skip c x.1, x.2)) = false) :
    (∃ y, (y = x ∨ y = (T.smoothAt c h.1.1).code.opp x) ∧
      (T.smoothAt c h.1.1).innerKey κ' (T.liftBlock (T.smoothAt c h.1.1) φ q q')
          (fun x => T.liftPlace φ q q' c (PD.skip c x.1, x.2)) f'
          ((T.smoothAt c h.1.1).code.edge y) <
        stackKey 1 (κ' ((T.smoothAt c h.1.1).exitPoint x))
          ((1 : ZMod 4) - T.liftBlock (T.smoothAt c h.1.1) φ q q'
            ((T.smoothAt c h.1.1).exitPoint x)).val
          (T.liftPlace φ q q' c (PD.skip c x.1, x.2))) ∨
    ((T.smoothAt c h.1.1).exitPoint x = q ∧ ∀ x', (T.smoothAt c h.1.1).OnSide true x'.1 →
      (T.smoothAt c h.1.1).OnArc x' → (T.smoothAt c h.1.1).exitPoint x' = q →
      T.liftPlace φ q q' c (PD.skip c x.1, x.2) ≤
        T.liftPlace φ q q' c (PD.skip c x'.1, x'.2)) := by
  obtain ⟨hs1, hr, har, hE⟩ := h.smoothAt_dart hne hs ha
  obtain ⟨y, hy, hyo, ya, yr, yq, yt, ye, yE, yA, yR⟩ := h.exists_neighbour hne hs ha false
  have hzr : T.region (T.code.edge (PD.skip c y.1, y.2)) = some true := (T.region_edge _).trans yr
  have hza : T.OnArc (T.code.edge (PD.skip c y.1, y.2)) := (onArc_edge _).2 ya
  obtain ⟨z1, z2⟩ := toExit_edge hzr hza (by rw [T.ori.out_edge, hyo]; rfl)
  rw [T.code.edge_edge] at z1 z2
  rw [yt] at z1
  rw [yq] at z2
  have := toExit_le_depth (T := T) (PD.skip c x.1, x.2)
  have := toExit_le_depth (T.code.edge (PD.skip c y.1, y.2))
  have hx := h.liftPlace_cases hne hφ hφ' hr har (PD.skip_ne c x.1)
  by_cases hc' : (T.code.edge (PD.skip c y.1, y.2)).1 = c
  · -- the passage before was the crossing
    obtain ⟨j, hj⟩ : ∃ j, T.code.edge (PD.skip c y.1, y.2) = (c, j) := ⟨_, Prod.ext hc' rfl⟩
    obtain ⟨-, hjQ, hjT, -⟩ := h.dart hne j
    rw [hj] at z1 z2
    rw [← z2] at hjQ
    have hx1 : T.exitPoint (PD.skip c x.1, x.2) = q := by
      rcases hjQ with e | e
      · exact e
      · exact hrise.resolve_right fun hh => hh.1 e
    rw [← z2, hx1] at hjT
    rcases hx with ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ |
      ⟨e1, b1, L1, -, G1⟩ | ⟨n1, n1', L1, G1⟩
    · omega
    · refine Or.inr ⟨hE.trans L1, fun x' hs' ha' hq => ?_⟩
      obtain ⟨-, hr2, har2, hE2⟩ := h.smoothAt_dart hne hs' ha'
      have := toExit_le_depth (T := T) (PD.skip c x'.1, x'.2)
      rcases h.liftPlace_cases hne hφ hφ' hr2 har2 (PD.skip_ne c x'.1) with
        ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ |
        ⟨n2, n2', L2, G2⟩
      · exact absurd ((L2.symm.trans hE2.symm).trans hq) hne.symm
      · omega
      · omega
      · exact absurd ((L2.symm.trans hE2.symm).trans hq) hne.symm
      · exact absurd ((L2.symm.trans hE2.symm).trans hq) n2
    · exact absurd (hx1.symm.trans e1) hne
    · exact absurd (hx1.symm.trans e1) hne
    · exact absurd hx1 n1
  · have hz : T.code.resolveDart c (T.code.orientedState T.ori c)
        ((T.smoothAt c h.1.1).code.edge y) = T.code.edge (PD.skip c y.1, y.2) :=
      ye.trans ((if_neg (PD.skip_ne c y.1)).trans (if_pos hc'))
    refine Or.inl ⟨y, hy, ?_⟩
    rcases eq_mark_or_onSide yR with hs' | ⟨p, hp⟩
    · rw [innerKey_onSide hs' yA, yE, stackKey_lt_iff]
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
      show T.liftPlace φ q q' c (T.code.resolveDart c (T.code.orientedState T.ori c) _) < _
      rw [hz]
      rcases hx with ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ |
        ⟨e1, b1, L1, -, G1⟩ | ⟨n1, n1', L1, G1⟩ <;>
        rcases h.liftPlace_cases hne hφ hφ' hzr hza hc' with ⟨e2, b2, L2, -, G2⟩ |
          ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨n2, n2', L2, G2⟩ <;>
        rw [G1, G2] <;> first
        | omega
        | exact absurd (e1.symm.trans (z2.trans e2)) hne
        | exact absurd (e1.symm.trans (hrise.resolve_right fun hh => hh.1 e1)) hne.symm
        | exact absurd (z2.trans e2) n1
        | exact absurd (z2.trans e2) n1'
        | exact absurd (z2.symm.trans e1) n2
        | exact absurd (z2.symm.trans e1) n2'
        | (simp only [place, ← z2, (hrise.resolve_left n1).2, Bool.false_eq_true, if_false]
           omega)
    · have hzm : T.code.edge (PD.skip c y.1, y.2) = (T.mark p, 0) :=
        hz.symm.trans ((congrArg _ hp).trans (resolveDart_mark_smoothAt h.1.1 p 0))
      have hpdir : T.dir p = true := by
        show T.ori.out (T.mark p, 0) = true
        rw [← hzm, T.ori.out_edge, hyo]; rfl
      rw [hp] at yE ⊢
      rw [innerKey_mark, yE, if_pos ((T.dir_smoothAt c h.1.1 p).trans hpdir), stackKey_lt_iff]
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
      have hs0 : T.liftBlock (T.smoothAt c h.1.1) φ q q' ((T.smoothAt c h.1.1).exitPoint x) = 2 ∨
          T.liftBlock (T.smoothAt c h.1.1) φ q q' ((T.smoothAt c h.1.1).exitPoint x) = 0 := by
        rw [hE]
        rcases hx with ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ |
          ⟨e1, b1, L1, -, G1⟩ | ⟨n1, n1', L1, G1⟩
        · exact Or.inl (by rw [L1]; exact if_pos rfl)
        · exfalso
          have hmq : T.exitPoint (T.mark p, 0) = q := by rw [← hzm, ← z2, e1]
          obtain ⟨i, hi⟩ : ∃ i, T.exitPoint (c, i) = q := by
            rcases h.2.2.2 with ⟨u, -⟩ | ⟨-, u⟩
            exacts [⟨0, u⟩, ⟨1, u⟩]
          obtain ⟨hai, -, hti, -⟩ := h.dart hne i
          have h5 := toExit_le_mark hpdir (T.region_of_onSide (d := (c, i)) h.1) hai
            (hi.trans hmq.symm)
          have h6 := h.toExit_ne hne (region_mark_zero p) (onArc_mark p)
            (fun e => h.1.1 ⟨p, e⟩) (Or.inl hmq)
          rw [hmq, ← hzm] at h6
          rw [hti, hi, ← hzm] at h5
          omega
        · exact absurd (e1.symm.trans (hrise.resolve_right fun hh => hh.1 e1)) hne.symm
        · exact absurd (e1.symm.trans (hrise.resolve_right fun hh => hh.1 e1)) hne.symm
        · refine Or.inr ?_
          rw [L1, liftBlock, if_neg n1', if_neg n1, blockStart,
            if_neg (by simp [(hrise.resolve_left n1).2])]
      rcases hs0 with e | e <;> rw [e] <;> decide

/-- A falling passage of the smoothing. -/
theorem Meets.shape_falling (h : T.Meets q q' c) (hne : q ≠ q') (hφ : φ q = false)
    (hφ' : φ q' = true) {f' : (T.smoothAt c h.1.1).code.Dart → ℕ}
    {x : (T.smoothAt c h.1.1).code.Dart} (hs : (T.smoothAt c h.1.1).OnSide true x.1)
    (ha : (T.smoothAt c h.1.1).OnArc x) (hq1 : T.exitPoint (PD.skip c x.1, x.2) ≠ q)
    (hfall : T.exitPoint (PD.skip c x.1, x.2) ≠ q' → φ (T.exitPoint (PD.skip c x.1, x.2)) = true) :
    (∃ y, (y = x ∨ y = (T.smoothAt c h.1.1).code.opp x) ∧
      (T.smoothAt c h.1.1).innerKey κ' (T.liftBlock (T.smoothAt c h.1.1) φ q q')
          (fun x => T.liftPlace φ q q' c (PD.skip c x.1, x.2)) f'
          ((T.smoothAt c h.1.1).code.edge y) <
        stackKey 1 (κ' ((T.smoothAt c h.1.1).exitPoint x))
          ((1 : ZMod 4) - T.liftBlock (T.smoothAt c h.1.1) φ q q'
            ((T.smoothAt c h.1.1).exitPoint x)).val
          (T.liftPlace φ q q' c (PD.skip c x.1, x.2))) ∨
    (T.liftBlock (T.smoothAt c h.1.1) φ q q' ((T.smoothAt c h.1.1).exitPoint x) = 1 ∧
      ∀ x', (T.smoothAt c h.1.1).OnSide true x'.1 → (T.smoothAt c h.1.1).OnArc x' →
        (T.smoothAt c h.1.1).exitPoint x' = (T.smoothAt c h.1.1).exitPoint x →
        T.liftPlace φ q q' c (PD.skip c x.1, x.2) ≤
          T.liftPlace φ q q' c (PD.skip c x'.1, x'.2)) := by
  obtain ⟨hs1, hr, har, hE⟩ := h.smoothAt_dart hne hs ha
  obtain ⟨y, hy, hyo, ya, yr, yq, yt, ye, yE, yA, yR⟩ := h.exists_neighbour hne hs ha true
  obtain ⟨z1, z2⟩ := toExit_edge yr ya hyo
  rw [yt] at z1
  rw [yq] at z2
  have := toExit_le_depth (T := T) (PD.skip c x.1, x.2)
  have hx := h.liftPlace_cases hne hφ hφ' hr har (PD.skip_ne c x.1)
  by_cases hc' : (T.code.edge (PD.skip c y.1, y.2)).1 = c
  · obtain ⟨k, hk, hko, hkne⟩ := h.resolveEdge_turn hne (PD.skip_ne c y.1) hc'
    obtain ⟨j, hj⟩ : ∃ j, T.code.edge (PD.skip c y.1, y.2) = (c, j) := ⟨_, Prod.ext hc' rfl⟩
    obtain ⟨-, hjQ, hjT, -⟩ := h.dart hne j
    rw [← hj, z2] at hjQ hjT
    have hx2 : T.exitPoint (PD.skip c x.1, x.2) = q' := hjQ.resolve_left hq1
    rw [hx2] at hjT
    obtain ⟨hkA, hkQ, hkT, -⟩ := h.dart hne k
    have hk1 : T.exitPoint (c, k) = q :=
      hkQ.resolve_right fun e => hkne (e.trans (hx2.symm.trans z2.symm))
    have hkr : T.region (c, k) = some true := T.region_of_onSide (d := (c, k)) h.1
    rw [hyo] at hko
    obtain ⟨u1, u2⟩ := toExit_edge hkr hkA hko
    rw [hk1] at u2
    rw [hkT, hk1] at u1
    obtain ⟨b1, L1, G1⟩ : T.passageTo q' c < T.toExit (PD.skip c x.1, x.2) ∧
        T.liftExit q q' c (PD.skip c x.1, x.2) = q ∧
        T.liftPlace φ q q' c (PD.skip c x.1, x.2) =
          T.depth + 1 + T.toExit (PD.skip c x.1, x.2) := by
      rcases hx with ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ |
        ⟨e1, b1, L1, -, G1⟩ | ⟨n1, n1', L1, G1⟩
      exacts [absurd e1 hq1, absurd e1 hq1, ⟨b1, L1, G1⟩, (by omega), absurd hx2 n1']
    rcases eq_mark_or_onSide yR with hs' | ⟨p, hp⟩
    · refine Or.inl ⟨y, hy, ?_⟩
      rw [innerKey_onSide hs' yA, yE, stackKey_lt_iff]
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
      show T.liftPlace φ q q' c (T.code.resolveDart c (T.code.orientedState T.ori c) _) < _
      rw [ye.trans hk]
      have := toExit_le_depth (T.code.edge (c, k))
      rcases h.liftPlace_cases hne hφ hφ' ((T.region_edge _).trans hkr) ((onArc_edge _).2 hkA)
          (h.edge_fst_ne hne k) with ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ |
          ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨n2, n2', L2, G2⟩
      exacts [(by omega), (by omega), absurd (u2.symm.trans e2) hne,
        absurd (u2.symm.trans e2) hne, absurd u2 n2]
    · have hkm : T.code.edge (c, k) = (T.mark p, 0) :=
        (ye.trans hk).symm.trans ((congrArg _ hp).trans (resolveDart_mark_smoothAt h.1.1 p 0))
      have hp0 : T.dir p = false := by
        show T.ori.out (T.mark p, 0) = false
        rw [← hkm, T.ori.out_edge, hko]; rfl
      rw [hkm, (toExit_mark hp0).1] at u1
      refine Or.inr ⟨?_, fun x' hs' ha' hq => ?_⟩
      · have := not_isMarked_edge_exit (T := T.smoothAt c h.1.1) _ x rfl hs ha
        rw [hE, L1] at this ⊢
        rw [liftBlock, if_neg hne, if_pos rfl, blockStart, if_pos ⟨rfl, this⟩]
      · obtain ⟨hs2, hr2, har2, hE2⟩ := h.smoothAt_dart hne hs' ha'
        rw [hE, L1] at hq
        have := toExit_pos (d := (PD.skip c x'.1, x'.2)) hs2 har2
        rcases h.liftPlace_cases hne hφ hφ' hr2 har2 (PD.skip_ne c x'.1) with
          ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ |
          ⟨e2, b2, L2, -, G2⟩ | ⟨n2, n2', L2, G2⟩
        · exact absurd ((L2.symm.trans hE2.symm).trans hq) hne.symm
        · omega
        · omega
        · exact absurd ((L2.symm.trans hE2.symm).trans hq) hne.symm
        · exact absurd ((L2.symm.trans hE2.symm).trans hq) n2
  · have hz : T.code.resolveDart c (T.code.orientedState T.ori c)
        ((T.smoothAt c h.1.1).code.edge y) = T.code.edge (PD.skip c y.1, y.2) :=
      ye.trans ((if_neg (PD.skip_ne c y.1)).trans (if_pos hc'))
    have hzr : T.region (T.code.edge (PD.skip c y.1, y.2)) = some true :=
      (T.region_edge _).trans yr
    have hza : T.OnArc (T.code.edge (PD.skip c y.1, y.2)) := (onArc_edge _).2 ya
    rcases eq_mark_or_onSide yR with hs' | ⟨p, hp⟩
    · refine Or.inl ⟨y, hy, ?_⟩
      rw [innerKey_onSide hs' yA, yE, stackKey_lt_iff]
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
      show T.liftPlace φ q q' c (T.code.resolveDart c (T.code.orientedState T.ori c) _) < _
      rw [hz]
      rcases hx with ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ |
        ⟨e1, b1, L1, -, G1⟩ | ⟨n1, n1', L1, G1⟩ <;>
        rcases h.liftPlace_cases hne hφ hφ' hzr hza hc' with ⟨e2, b2, L2, -, G2⟩ |
          ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨n2, n2', L2, G2⟩ <;>
        rw [G1, G2] <;> first
        | omega
        | exact absurd e1 hq1
        | exact absurd ((e2.symm.trans z2).trans e1) hne
        | exact absurd (z2.symm.trans e2) n1
        | exact absurd (z2.symm.trans e2) n1'
        | exact absurd (z2.trans e1) n2
        | exact absurd (z2.trans e1) n2'
        | (simp only [place, z2, hfall n1', if_true]
           omega)
    · have hzm : T.code.edge (PD.skip c y.1, y.2) = (T.mark p, 0) :=
        hz.symm.trans ((congrArg _ hp).trans (resolveDart_mark_smoothAt h.1.1 p 0))
      have hp0 : T.dir p = false := by
        show T.ori.out (T.mark p, 0) = false
        rw [← hzm, T.ori.out_edge, hyo]; rfl
      rw [hzm, (toExit_mark hp0).1] at z1
      rcases hx with ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ | ⟨e1, b1, L1, -, G1⟩ |
        ⟨e1, b1, L1, -, G1⟩ | ⟨n1, n1', L1, G1⟩
      · exact absurd e1 hq1
      · exact absurd e1 hq1
      · have := h.passageTo_pos q'
        omega
      · refine Or.inl ⟨y, hy, ?_⟩
        rw [hp] at yE ⊢
        rw [innerKey_mark, yE, if_neg (by rw [T.dir_smoothAt, hp0]; simp), stackKey_lt_iff]
        refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
        rw [hE, L1, show T.liftBlock (T.smoothAt c h.1.1) φ q q' q' = 2 from if_pos rfl]
        decide
      · refine Or.inr ⟨?_, fun x' hs' ha' hq => ?_⟩
        · have := not_isMarked_edge_exit (T := T) _ (PD.skip c x.1, x.2) rfl hs1 har
          rw [hE, L1, liftBlock, if_neg n1', if_neg n1, blockStart,
            if_pos ⟨hfall n1', this⟩]
        · obtain ⟨hs2, hr2, har2, hE2⟩ := h.smoothAt_dart hne hs' ha'
          rw [hE, L1] at hq
          have := toExit_pos (d := (PD.skip c x'.1, x'.2)) hs2 har2
          rcases h.liftPlace_cases hne hφ hφ' hr2 har2 (PD.skip_ne c x'.1) with
            ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ | ⟨e2, b2, L2, -, G2⟩ |
            ⟨e2, b2, L2, -, G2⟩ | ⟨n2, n2', L2, G2⟩ <;> rw [hE2, L2] at hq <;> first
            | exact absurd hq.symm n1
            | exact absurd hq.symm n1'
            | (rw [G1, G2]
               simp only [place, hq, hfall n1', if_true]
               omega)

/-- **The shape of the smoothing.** -/
theorem Meets.shape_liftPlace (h : T.Meets q q' c) (hne : q ≠ q') (hφ : φ q = false)
    (hφ' : φ q' = true) {f' : (T.smoothAt c h.1.1).code.Dart → ℕ}
    {x : (T.smoothAt c h.1.1).code.Dart} (hs : (T.smoothAt c h.1.1).OnSide true x.1)
    (ha : (T.smoothAt c h.1.1).OnArc x) :
    let C := T.smoothAt c h.1.1
    let g := fun x : C.code.Dart => T.liftPlace φ q q' c (PD.skip c x.1, x.2)
    C.innerKey κ' (T.liftBlock C φ q q') g f' (C.code.edge x) <
        C.innerKey κ' (T.liftBlock C φ q q') g f' x ∨
      C.innerKey κ' (T.liftBlock C φ q q') g f' (C.code.edge (C.code.opp x)) <
        C.innerKey κ' (T.liftBlock C φ q q') g f' x ∨
      (T.liftBlock C φ q q' (C.exitPoint x) = 1 ∧ ∀ x', C.OnSide true x'.1 → C.OnArc x' →
        C.exitPoint x' = C.exitPoint x → g x ≤ g x') := by
  intro C g
  rw [innerKey_onSide (d := x) hs ha]
  obtain ⟨hs1, hr, har, hE⟩ := h.smoothAt_dart hne hs ha
  by_cases hrise : T.exitPoint (PD.skip c x.1, x.2) = q ∨
      T.exitPoint (PD.skip c x.1, x.2) ≠ q' ∧ φ (T.exitPoint (PD.skip c x.1, x.2)) = false
  · rcases h.shape_rising (κ' := κ') (f' := f') hne hφ hφ' hs ha hrise with
      ⟨y, rfl | rfl, hlt⟩ | ⟨hq, hmin⟩
    · exact Or.inl hlt
    · exact Or.inr (Or.inl hlt)
    · refine Or.inr (Or.inr ⟨?_, fun x' a b e => hmin x' a b (e.trans hq)⟩)
      have := not_isMarked_edge_exit (T := C) _ x rfl hs ha
      rw [hq] at this ⊢
      rw [liftBlock, if_neg hne, if_pos rfl, blockStart, if_pos ⟨rfl, this⟩]
  · rcases h.shape_falling (κ' := κ') (f' := f') hne hφ hφ' hs ha (fun e => hrise (Or.inl e))
      (fun e => by_contra fun hh => hrise (Or.inr ⟨e, Bool.eq_false_of_not_eq_true hh⟩)) with
      ⟨y, rfl | rfl, hlt⟩ | hmin
    · exact Or.inl hlt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inr (Or.inr hmin)

/-- Where two arcs cross, the arc of smaller number is on top, and on one arc the smaller place. -/
theorem keyOver_eq_decide {κ : ZMod N → ℕ} {f : T.code.Dart → ℕ} {s : ZMod N → ZMod 4}
    {g : T.code.Dart → ℕ}
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q') {c : T.code.Crossing}
    (hc : T.OnSide true c) (h0 : T.OnArc (c, 0)) (h1 : T.OnArc (c, 1)) :
    T.keyOver κ s g f c = decide (κ (T.exitPoint (c, 1)) < κ (T.exitPoint (c, 0)) ∨
      κ (T.exitPoint (c, 1)) = κ (T.exitPoint (c, 0)) ∧ g (c, 1) < g (c, 0)) := by
  unfold keyOver
  rw [decide_eq_decide, innerKey_onSide (d := (c, 1)) hc h1, innerKey_onSide (d := (c, 0)) hc h0,
    stackKey_lt_iff]
  by_cases e : κ (T.exitPoint (c, 1)) = κ (T.exitPoint (c, 0))
  · have := hκ _ _ (exitPoint_spec (T.region_of_onSide (d := (c, 1)) hc) h1).1
      (exitPoint_spec (T.region_of_onSide (d := (c, 0)) hc) h0).1 e
    rw [this]
    omega
  · omega

/-- The exchanged numbers are different on different exits. -/
theorem injOn_comp_swap {κ : ZMod N → ℕ} {q₁ q₂ : ZMod N}
    (h₁ : T.dir q₁ = false) (h₂ : T.dir q₂ = false)
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q') :
    ∀ q q', T.dir q = false → T.dir q' = false →
      (κ ∘ Equiv.swap q₁ q₂) q = (κ ∘ Equiv.swap q₁ q₂) q' → q = q' := by
  have hd : ∀ q, T.dir q = false → T.dir (Equiv.swap q₁ q₂ q) = false := fun q hq => by
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  exact fun q q' hq hq' e => (Equiv.swap q₁ q₂).injective (hκ _ _ (hd q hq) (hd q' hq') e)

open Classical in
/-- **The over strands of the smoothing**: with the numbers exchanged they are lifted at the
crossings of the two arcs that follow `c` on the arc to `q'`. -/
theorem Meets.keyOver_liftPlace (h : T.Meets q q' c) {κ : ZMod N → ℕ}
    {f : T.code.Dart → ℕ} (hκ : ∀ Q Q', T.dir Q = false → T.dir Q' = false → κ Q = κ Q' → Q = Q')
    (hd : T.dir q = false) (hd' : T.dir q' = false) (hlt : κ q < κ q')
    (hnb : ∀ Q, T.dir Q = false → Q ≠ q → Q ≠ q' → κ Q < κ q ∨ κ q' < κ Q)
    (hφ : φ q = false) (hφ' : φ q' = true) {f' : (T.smoothAt c h.1.1).code.Dart → ℕ}
    (hf' : ∀ x ∈ (T.smoothAt c h.1.1).freeDarts, f' x = f (PD.skip c x.1, x.2))
    {x : (T.smoothAt c h.1.1).code.Crossing} (hs : (T.smoothAt c h.1.1).OnSide true x) :
    (T.smoothAt c h.1.1).keyOver (κ ∘ Equiv.swap q q') (T.liftBlock (T.smoothAt c h.1.1) φ q q')
        (fun x => T.liftPlace φ q q' c (PD.skip c x.1, x.2)) f' x =
      if T.Meets q q' (PD.skip c x) ∧ T.passageTo q' (PD.skip c x) < T.passageTo q' c then
        T.keyOver (κ ∘ Equiv.swap q q') (T.blockStart φ) (T.place φ) f (PD.skip c x)
      else T.keyOver κ (T.blockStart φ) (T.place φ) f (PD.skip c x) := by
  have hne : q ≠ q' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  let C := T.smoothAt c h.1.1
  have hs' : T.OnSide true (PD.skip c x) := (T.onSide_smoothAt_iff h.1.1 true x).1 hs
  have hr : ∀ i, C.region (x, i) = some true := fun i => C.region_of_onSide (d := (x, i)) hs
  have hk : ∀ i, C.OnArc (x, i) ↔ T.OnArc (PD.skip c x, i) := fun i =>
    h.onArc_smoothAt_iff hne (hr i)
  by_cases hb : T.OnArc (PD.skip c x, 0) ∧ T.OnArc (PD.skip c x, 1)
  · obtain ⟨a0, a1⟩ := hb
    rw [keyOver_eq_decide (T := C) (fun Q Q' u v => injOn_comp_swap hd hd' hκ Q Q'
        ((T.dir_smoothAt c h.1.1 Q).symm.trans u) ((T.dir_smoothAt c h.1.1 Q').symm.trans v))
        hs ((hk 0).2 a0) ((hk 1).2 a1),
      keyOver_eq_decide (injOn_comp_swap hd hd' hκ) hs' a0 a1, keyOver_eq_decide hκ hs' a0 a1,
      show C.exitPoint (x, 1) = T.liftExit q q' c (PD.skip c x, 1) from
        h.exitPoint_smoothAt hne (hr 1) ((hk 1).2 a1),
      show C.exitPoint (x, 0) = T.liftExit q q' c (PD.skip c x, 0) from
        h.exitPoint_smoothAt hne (hr 0) ((hk 0).2 a0)]
    have d0 := (exitPoint_spec (T.region_of_onSide (d := (PD.skip c x, 0)) hs') a0).1
    have d1 := (exitPoint_spec (T.region_of_onSide (d := (PD.skip c x, 1)) hs') a1).1
    have hM : T.Meets q q' (PD.skip c x) ↔
        (κ (T.exitPoint (PD.skip c x, 0)) = κ q ∧ κ (T.exitPoint (PD.skip c x, 1)) = κ q' ∨
          κ (T.exitPoint (PD.skip c x, 0)) = κ q' ∧ κ (T.exitPoint (PD.skip c x, 1)) = κ q) :=
      ⟨fun hh => hh.2.2.2.imp (fun e => ⟨congrArg κ e.1, congrArg κ e.2⟩)
          fun e => ⟨congrArg κ e.1, congrArg κ e.2⟩,
        fun hh => ⟨hs', a0, a1, hh.imp (fun e => ⟨hκ _ _ d0 hd e.1, hκ _ _ d1 hd' e.2⟩)
          fun e => ⟨hκ _ _ d0 hd' e.1, hκ _ _ d1 hd e.2⟩⟩⟩
    have hp0 : κ (T.exitPoint (PD.skip c x, 0)) = κ q' →
        T.passageTo q' (PD.skip c x) = T.toExit (PD.skip c x, 0) := fun e =>
      if_pos (hκ _ _ d0 hd' e)
    have hp1 : κ (T.exitPoint (PD.skip c x, 0)) ≠ κ q' →
        T.passageTo q' (PD.skip c x) = T.toExit (PD.skip c x, 1) := fun e =>
      if_neg fun e' => e (congrArg κ e')
    have := toExit_le_depth (T := T) (PD.skip c x, 0)
    have := toExit_le_depth (T := T) (PD.skip c x, 1)
    have hnum : ∀ d : T.code.Dart, T.region d = some true → T.OnArc d → d.1 ≠ c →
        κ (T.exitPoint d) = κ q ∧ T.passageTo q c < T.toExit d ∧
          (κ ∘ Equiv.swap q q') (T.liftExit q q' c d) = κ q ∧
          (κ ∘ Equiv.swap q q') (T.exitPoint d) = κ q' ∧ T.place φ d = T.depth - T.toExit d ∧
          T.liftPlace φ q q' c d = T.depth + 1 + (T.depth - T.toExit d) ∨
        κ (T.exitPoint d) = κ q ∧ T.toExit d < T.passageTo q c ∧
          (κ ∘ Equiv.swap q q') (T.liftExit q q' c d) = κ q' ∧
          (κ ∘ Equiv.swap q q') (T.exitPoint d) = κ q' ∧ T.place φ d = T.depth - T.toExit d ∧
          T.liftPlace φ q q' c d = T.depth - T.toExit d ∨
        κ (T.exitPoint d) = κ q' ∧ T.passageTo q' c < T.toExit d ∧
          (κ ∘ Equiv.swap q q') (T.liftExit q q' c d) = κ q' ∧
          (κ ∘ Equiv.swap q q') (T.exitPoint d) = κ q ∧ T.place φ d = T.toExit d ∧
          T.liftPlace φ q q' c d = T.depth + 1 + T.toExit d ∨
        κ (T.exitPoint d) = κ q' ∧ T.toExit d < T.passageTo q' c ∧
          (κ ∘ Equiv.swap q q') (T.liftExit q q' c d) = κ q ∧
          (κ ∘ Equiv.swap q q') (T.exitPoint d) = κ q ∧ T.place φ d = T.toExit d ∧
          T.liftPlace φ q q' c d = T.toExit d ∨
        (κ (T.exitPoint d) < κ q ∨ κ q' < κ (T.exitPoint d)) ∧
          (κ ∘ Equiv.swap q q') (T.liftExit q q' c d) = κ (T.exitPoint d) ∧
          (κ ∘ Equiv.swap q q') (T.exitPoint d) = κ (T.exitPoint d) ∧
          T.liftPlace φ q q' c d = T.place φ d := by
      intro d hdr hda hdc
      rcases h.liftPlace_cases hne hφ hφ' hdr hda hdc with ⟨e, b, L, P, G⟩ | ⟨e, b, L, P, G⟩ |
        ⟨e, b, L, P, G⟩ | ⟨e, b, L, P, G⟩ | ⟨n, n', L, G⟩
      · exact Or.inl ⟨congrArg κ e, b, by simp [L], by simp [e], P, G⟩
      · exact Or.inr (Or.inl ⟨congrArg κ e, b, by simp [L], by simp [e], P, G⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨congrArg κ e, b, by simp [L], by simp [e], P, G⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg κ e, b, by simp [L], by simp [e], P, G⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hnb _ (exitPoint_spec hdr hda).1 n n', ?_, ?_, G⟩)))
        <;> simp [L, Equiv.swap_apply_of_ne_of_ne n n']
    simp only [hM]
    rcases hnum _ (T.region_of_onSide (d := (PD.skip c x, 0)) hs') a0 (PD.skip_ne c x) with
        ⟨k0, b0, L0, K0, P0, G0⟩ | ⟨k0, b0, L0, K0, P0, G0⟩ | ⟨k0, b0, L0, K0, P0, G0⟩ |
        ⟨k0, b0, L0, K0, P0, G0⟩ | ⟨k0, L0, K0, G0⟩ <;>
      rcases hnum _ (T.region_of_onSide (d := (PD.skip c x, 1)) hs') a1 (PD.skip_ne c x) with
        ⟨k1, b1, L1, K1, P1, G1⟩ | ⟨k1, b1, L1, K1, P1, G1⟩ | ⟨k1, b1, L1, K1, P1, G1⟩ |
        ⟨k1, b1, L1, K1, P1, G1⟩ | ⟨k1, L1, K1, G1⟩ <;>
      split_ifs with hc <;> rw [decide_eq_decide] <;>
      simp only [L0, L1, K0, K1, G0, G1, lt_irrefl, false_or, true_and] <;> omega
  · rw [if_neg fun hh => hb ⟨hh.1.2.1, hh.1.2.2.1⟩]
    have hfree : ∀ i, ¬ T.OnArc (PD.skip c x, i) →
        C.innerKey (κ ∘ Equiv.swap q q') (T.liftBlock C φ q q')
            (fun x => T.liftPlace φ q q' c (PD.skip c x.1, x.2)) f' (x, i) =
          stackKey 2 0 0 (f (PD.skip c x, i)) ∧
        T.innerKey κ (T.blockStart φ) (T.place φ) f (PD.skip c x, i) =
          stackKey 2 0 0 (f (PD.skip c x, i)) := fun i hi => by
      refine ⟨?_, innerKey_free
        (by rw [T.region_of_onSide (d := (PD.skip c x, i)) hs']; simp) hi⟩
      rw [innerKey_free (by rw [hr i]; simp) fun e => hi ((hk i).1 e),
        hf' (x, i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr i, fun e => hi ((hk i).1 e)⟩)]
    have harc : ∀ i, T.OnArc (PD.skip c x, i) →
        (∃ u v w, C.innerKey (κ ∘ Equiv.swap q q') (T.liftBlock C φ q q')
          (fun x => T.liftPlace φ q q' c (PD.skip c x.1, x.2)) f' (x, i) = stackKey 1 u v w) ∧
        ∃ u v w, T.innerKey κ (T.blockStart φ) (T.place φ) f (PD.skip c x, i) =
          stackKey 1 u v w := fun i hi =>
      ⟨⟨_, _, _, innerKey_onSide (d := (x, i)) hs ((hk i).2 hi)⟩,
        ⟨_, _, _, innerKey_onSide (d := (PD.skip c x, i)) hs' hi⟩⟩
    unfold keyOver
    rw [decide_eq_decide]
    by_cases h0 : T.OnArc (PD.skip c x, 0) <;> by_cases h1 : T.OnArc (PD.skip c x, 1)
    · exact absurd ⟨h0, h1⟩ hb
    · obtain ⟨⟨u, v, w, k0⟩, u', v', w', k0'⟩ := harc 0 h0
      rw [k0, k0', (hfree 1 h1).1, (hfree 1 h1).2, stackKey_lt_iff, stackKey_lt_iff]
      omega
    · obtain ⟨⟨u, v, w, k1⟩, u', v', w', k1'⟩ := harc 1 h1
      rw [k1, k1', (hfree 0 h0).1, (hfree 0 h0).2, stackKey_lt_iff, stackKey_lt_iff]
      omega
    · rw [(hfree 0 h0).1, (hfree 0 h0).2, (hfree 1 h1).1, (hfree 1 h1).2]

end MarkedCode

end Mutation

end LinkPoly
