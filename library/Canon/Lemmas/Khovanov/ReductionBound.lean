/-
The reductions of marked codes are bounded.
-/
import Canon.Lemmas.Diagram.StraightSmoothing
import Canon.Lemmas.Khovanov.WeightedCodeCube
import Canon.Lemmas.Reidemeister.GaussPD
import Canon.Lemmas.Reidemeister.Weighted.Marked
import Canon.Lemmas.Reidemeister.Weighted.SkipHead

/-!
# The circles of a reduced code have weights `-1`, `0`, `1`

The link strands of a marked code and a state of its reduction give circles of main strands of the
marked code, which run straight through the meetings with the auxiliary components.  The weight
of a circle of the reduction is the alternating sum along the path over this circle, so it is
`-1`, `0` or `1`.

## Main result

* `Reidemeister.Markers.IsReduction.isBounded`.
-/

namespace Reidemeister

open Diagram

/-- The entries of a path are the iterates of its start. -/
theorem IsPath.getElem_eq {α : Type*} {σ : Equiv.Perm α} {s e : α} {l : List α}
    (h : IsPath σ s e l) (i : ℕ) (hi : i < l.length) : l[i] = σ^[i + 1] s := by
  induction l generalizing s i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero => exact h1.symm
    | succ i =>
      rw [Function.iterate_succ_apply, h1]
      exact ih h2 i (by simpa using hi)

/-- A sum against the alternating signs of a list. -/
theorem sum_mul_altSign {α : Type*} [Fintype α] [DecidableEq α] (φ : α → ℤ) {l : List α}
    (hl : l.Nodup) :
    ∑ p, φ p * altSign l p = ∑ i : Fin l.length, (-1) ^ (i : ℕ) * φ l[(i : ℕ)] := by
  induction l with
  | nil => simp [altSign]
  | cons a l ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.1 hl
    have e : ∀ p, φ p * altSign (a :: l) p =
        (if p = a then φ a else 0) - φ p * altSign l p := by
      intro p
      by_cases hp : p = a
      · subst hp
        simp [altSign, altSign_of_notMem ha]
      · simp [altSign, hp]
    rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_sub_distrib, ih hnd,
      Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
    change _ = ∑ i : Fin (l.length + 1), _
    rw [Fin.sum_univ_succ]
    simp [pow_succ, sub_eq_add_neg, Finset.sum_neg_distrib]

namespace Markers

open KhovanovB.CircleWeight GaussCode

variable {Λ : Type*} {μ : Markers Λ} [DecidableEq Λ]

/-- The darts of the link. -/
def linkDart (μ : Markers Λ) (X : LabelledCode Λ) (d : Fin X.n × ZMod 4) : Bool :=
  decide (μ.IsLink (X.label (dartPassage d)))

variable {X : LabelledCode Λ}

/-- The arcs keep the darts of the link. -/
theorem linkDart_edge (d : Fin X.n × ZMod 4) :
    μ.linkDart X (X.code.edge d) = μ.linkDart X d := by
  have hsymm : ∀ p, X.label (X.code.nxt.symm p) = X.label p := fun p => by
    conv_rhs => rw [← X.code.nxt.apply_symm_apply p, X.label_nxt]
  cases h : X.code.dartOut d
  · rw [← X.code.inDart_dartPassage d h]
    simp [linkDart, hsymm]
  · rw [← X.code.outDart_dartPassage d h]
    simp [linkDart, X.label_nxt]

/-- Opposite darts are both on the link or both off it. -/
theorem linkDart_opp [X.code.Planar] (d : Fin X.n × ZMod 4) :
    μ.linkDart X (X.code.toPD.opp d) = μ.linkDart X d := by
  cases h : X.code.dartOut d
  · rw [← X.code.inDart_dartPassage d h, opp_inDart]
    simp [linkDart]
  · rw [← X.code.outDart_dartPassage d h, opp_outDart]
    simp [linkDart]

/-- Both strands at a dart are of the link exactly at the crossings of the link. -/
theorem linkDart_and_rot [X.code.Planar] (d : Fin X.n × ZMod 4) :
    μ.linkDart X d = true ∧ μ.linkDart X (X.code.toPD.rot d) = true ↔
      μ.IsLinkCrossing X.label d.1 := by
  obtain ⟨c, i⟩ := d
  have key : ∀ i : ZMod 4, slotUpper (i + 1) = !slotUpper i := by decide
  have hu : ∀ k, μ.linkDart X (c, k) = true ↔ μ.IsLink (X.label (c, slotUpper k)) := fun k => by
    unfold linkDart
    exact decide_eq_true_iff
  rw [PD.rot, hu, hu, key, IsLinkCrossing]
  rcases Bool.eq_false_or_eq_true (slotUpper i) with h | h <;> rw [h]
  · rfl
  · exact and_comm

/-- The arc of a dart, named by the passage that it leaves. -/
def arcStart {n : ℕ} (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) : Fin n × Bool :=
  if G.dartOut d then dartPassage d else G.nxt.symm (dartPassage d)

/-- The two darts of an arc name it by the same passage. -/
theorem arcStart_edge {n : ℕ} (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) :
    arcStart G (G.edge d) = arcStart G d := by
  cases h : G.dartOut d
  · rw [← G.inDart_dartPassage d h]
    simp [arcStart]
  · rw [← G.outDart_dartPassage d h]
    simp [arcStart]

/-- At the crossings with the auxiliary components the link strands run straight on. -/
theorem mainCircleRel_straight [X.code.Planar] {p : Fin X.n × Bool}
    (hp : ¬ μ.IsLinkCrossing X.label p.1) (ŝ : X.code.toPD.State) :
    X.code.toPD.MainCircleRel (μ.linkDart X) ŝ (X.code.inDart p) (X.code.outDart p) := by
  refine Relation.EqvGen.rel _ _ (Or.inr ?_)
  rw [show X.code.toPD.mainPair (μ.linkDart X) ŝ (X.code.inDart p) =
      X.code.toPD.opp (X.code.inDart p) from
    if_neg fun hc => hp ((linkDart_and_rot (X.code.inDart p)).1 hc), opp_inDart]

/-- The link passages over one circle of link strands carry weights whose sum is `-1`, `0` or
`1`. -/
theorem abs_sum_hitWeight_le_one [X.code.Planar] (hX : μ.Marks X) {l : List (Fin X.n × Bool)}
    (hl : μ.IsHitPath X l) (ŝ : X.code.toPD.State) {d₀ : X.code.toPD.Dart}
    (hd₀ : μ.linkDart X d₀ = true)
    [DecidablePred (X.code.toPD.MainCircleRel (μ.linkDart X) ŝ d₀)] :
    |∑ p, if X.code.toPD.MainCircleRel (μ.linkDart X) ŝ d₀ (X.code.outDart p) then
      (μ.hitWeight X l p).1 else 0| ≤ 1 := by
  classical
  let M : X.code.toPD.Dart → Bool := μ.linkDart X
  have hMe : ∀ d, M (X.code.toPD.edge d) = M d := linkDart_edge
  have hMo : ∀ d, M (X.code.toPD.opp d) = M d := linkDart_opp
  let R := X.code.toPD.MainCircleRel M ŝ
  have hstraight : ∀ p : Fin X.n × Bool, ¬ μ.IsLinkCrossing X.label p.1 →
      R (X.code.inDart p) (X.code.outDart p) := fun p hp =>
    mainCircleRel_straight hp ŝ
  obtain ⟨a, b, ⟨ha, -⟩, -, hpath, hbl, hlink⟩ := hl
  have hnd : l.Nodup := hpath.nodup hbl
  let u : ℕ → X.code.toPD.Dart := fun i => X.code.outDart (X.code.nxt^[i] (a, false))
  have hua : M (u 0) = false := by
    simp only [M, u, linkDart, Function.iterate_zero, id_eq, dartPassage_outDart,
      decide_eq_false_iff_not]
    rcases hX.kind a with h | h | h
    · exact absurd (ha ▸ h.1) fun h' => h'.2.1 rfl
    · exact absurd (ha ▸ h.1) fun h' => h'.2.1 rfl
    · exact fun h' => h'.1 h.2
  have hnext : ∀ i < l.length, u (i + 1) = X.code.toPD.opp (X.code.toPD.edge (u i)) := by
    intro i _
    simp only [u, Function.iterate_succ_apply', edge_outDart, opp_inDart]
  have hrot : ∀ i (hi : i < l.length),
      dartPassage (X.code.toPD.rot (X.code.toPD.edge (u i))) = ((l[i]).1, !(l[i]).2) := by
    intro i hi
    have key : ∀ k : ZMod 4, slotUpper (k + 1) = !slotUpper k := by decide
    simp only [u, edge_outDart, ← Function.iterate_succ_apply', ← hpath.getElem_eq i hi]
    simp [dartPassage, PD.rot, inDart, key, slotUpper_inSlot]
  have hlow : ∀ p ∈ l, p.2 = false := by
    have hall : ∀ i (hi : i < l.length), X.label l[i] = μ.U := by
      intro i hi
      rw [hpath.getElem_eq i hi]
      have hit : ∀ j, X.label (X.code.nxt^[j] (a, false)) = X.label (a, false) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', X.label_nxt, ih]
      rw [hit]
      rcases hX.kind a with h | h | h
      · exact absurd (ha ▸ h.1) fun h' => h'.2.1 rfl
      · exact absurd (ha ▸ h.1) fun h' => h'.2.1 rfl
      · exact h.2
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    by_contra hc
    have h2 := hlink _ hp
    have e := hall i hi
    rw [← show ((l[i]).1, true) = l[i] from
      Prod.ext rfl (by simpa using (Bool.eq_true_of_not_eq_false hc).symm)] at e
    exact h2.1 e
  have hmain : ∀ i < l.length, M (X.code.toPD.rot (X.code.toPD.edge (u i))) = true := by
    intro i hi
    have hm := List.getElem_mem hi
    simp only [M, linkDart, hrot i hi, hlow _ hm, Bool.not_false, decide_eq_true_eq]
    exact hlink _ hm
  have hmem : ∀ i (hi : i < l.length),
      R d₀ (X.code.toPD.rot (X.code.toPD.edge (u i))) ↔ R d₀ (X.code.outDart ((l[i]).1, true)) := by
    intro i hi
    have hm := List.getElem_mem hi
    have hp : ¬ μ.IsLinkCrossing X.label (l[i]).1 := by
      intro hc
      have e : X.label (l[i]) = μ.U := by
        rw [hpath.getElem_eq i hi]
        have hit : ∀ j, X.label (X.code.nxt^[j] (a, false)) = X.label (a, false) := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih => rw [Function.iterate_succ_apply', X.label_nxt, ih]
        rw [hit]
        rcases hX.kind a with h | h | h
        · exact absurd (ha ▸ h.1) fun h' => h'.2.1 rfl
        · exact absurd (ha ▸ h.1) fun h' => h'.2.1 rfl
        · exact h.2
      rw [show l[i] = ((l[i]).1, false) from Prod.ext rfl (hlow _ hm)] at e
      exact hc.2.1 e
    have e := hrot i hi
    rw [hlow _ hm, Bool.not_false] at e
    cases ho : X.code.dartOut (X.code.toPD.rot (X.code.toPD.edge (u i)))
    · have h1 := X.code.inDart_dartPassage _ ho
      rw [e] at h1
      rw [← h1]
      exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (hstraight _ hp),
        fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (hstraight _ hp))⟩
    · have h1 := X.code.outDart_dartPassage _ ho
      rw [e] at h1
      rw [← h1]
  have hb := X.code.isPlanar_toPD.abs_alternatingSum_le_one X.code.orientation hMe hMo ŝ hd₀
    (N := l.length) u hua hnext hmain
  refine le_trans (le_of_eq ?_) hb
  congr 1
  let φ : Fin X.n × Bool → ℤ := fun p => if R d₀ (X.code.outDart (p.1, true)) then 1 else 0
  have hsum : ∑ p, (if R d₀ (X.code.outDart p) then (μ.hitWeight X l p).1 else 0) =
      ∑ p, φ p * altSign l p := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have hf : (μ.hitWeight X l (c, false)).1 = 0 := by
      simp only [hitWeight]
      split_ifs <;> simp_all
    have ht : altSign l (c, true) = 0 :=
      altSign_of_notMem fun hm => by simpa using hlow _ hm
    by_cases hc : μ.IsLink (X.label (c, true))
    · simp [φ, hitWeight, hc, ht]
    · have hz : altSign l (c, false) = 0 :=
        altSign_of_notMem fun hm => hc (hlink _ hm)
      simp [φ, hitWeight, hc, ht, hz]
  rw [hsum, sum_mul_altSign φ hnd, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases hK : R d₀ (X.code.toPD.rot (X.code.toPD.edge (u i)))
  · exact (if_pos ((hmem i.1 i.2).1 hK)).trans (if_pos hK).symm
  · exact (if_neg fun h => hK ((hmem i.1 i.2).2 h)).trans (if_neg hK).symm

/-- A point is joined to its head along straight link strands, and has its label. -/
theorem mainCircleRel_outDart_head [X.code.Planar] {l : List (Fin X.n × Bool)}
    {hd : Fin X.n × Bool → Fin X.n × Bool}
    (H : IsSkipHead X.code.nxt (μ.hitWeight X l) (passagesOf (μ.auxList X)) hd)
    (ŝ : X.code.toPD.State) (p : Fin X.n × Bool) :
    X.code.toPD.MainCircleRel (μ.linkDart X) ŝ (X.code.outDart p) (X.code.outDart (hd p)) ∧
      X.label p = X.label (hd p) := by
  suffices key : ∀ a b,
      Relation.EqvGen (fun a b => X.code.nxt a = b ∧ b ∈ passagesOf (μ.auxList X)) a b →
      X.code.toPD.MainCircleRel (μ.linkDart X) ŝ (X.code.outDart a) (X.code.outDart b) ∧
        X.label a = X.label b from key p (hd p) (H.linked p)
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨rfl, hb⟩ := hab
    rw [mem_passagesOf, μ.mem_auxList] at hb
    refine ⟨Relation.EqvGen.trans _ _ _ ?_ (mainCircleRel_straight hb ŝ), (X.label_nxt a).symm⟩
    exact Relation.EqvGen.rel _ _ (Or.inl (X.code.edge_outDart a).symm)
  | refl a => exact ⟨Relation.EqvGen.refl _, rfl⟩
  | symm a b _ ih => exact ⟨Relation.EqvGen.symm _ _ ih.1, ih.2.symm⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨Relation.EqvGen.trans _ _ _ ih.1 ih'.1, ih.2.trans ih'.2⟩

/-- The arcs between crossings are the arcs out of the passages. -/
theorem circleWeight_dartCircle (Y : WeightedCode ℤ) {w : Y.code.toPD.Edge → ℤ}
    (hw : Y.IsEdgeWeight w) (s : Y.code.toPD.State) (d₁ : Y.code.toPD.Dart) :
    circleWeight (Y.code.toPD.circleOf s) w (Y.code.toPD.dartCircle s d₁) =
      ∑ q, if Y.code.toPD.dartCircle s (Y.code.outDart q) = Y.code.toPD.dartCircle s d₁ then
        Y.weight q else 0 := by
  have hinr : ∀ j, Y.code.toPD.circleOf s (Sum.inr j) ≠ Y.code.toPD.dartCircle s d₁ := fun j e =>
    Y.code.toPD.dartCircle_ne_loopCircle s d₁ j e.symm
  unfold circleWeight
  let eq : Fin Y.n × Bool → Quotient Y.code.toPD.edgeSetoid := fun q =>
    Quotient.mk _ (Y.code.outDart q)
  have hbij : Function.Bijective eq := by
    refine ⟨fun q q' e => ?_, fun z => ?_⟩
    · rcases (Y.code.toPD.edgeSetoid_iff _ _).1 (Quotient.exact e) with e | e
      · exact (Y.code.outDart_injective e).symm
      · rw [show Y.code.toPD.edge (Y.code.outDart q) = _ from Y.code.edge_outDart q] at e
        exact absurd e.symm (Y.code.inDart_ne_outDart _ _)
    · induction z using Quotient.inductionOn with | h d => ?_
      refine ⟨arcStart Y.code d, Quotient.sound ?_⟩
      cases ho : Y.code.dartOut d
      · have h1 := Y.code.inDart_dartPassage d ho
        refine Or.inr ?_
        simp only [arcStart, ho, Bool.false_eq_true, if_false]
        conv_lhs => rw [← h1]
        change _ = Y.code.edge _
        rw [edge_outDart, Equiv.apply_symm_apply]
      · refine Or.inl ?_
        simp [arcStart, ho, Y.code.outDart_dartPassage d ho]
  refine (Fintype.sum_of_injective (κ := Y.code.toPD.Edge) (fun q => Sum.inl (eq q))
    (Sum.inl_injective.comp hbij.1) _ _ ?_ fun q => ?_).symm
  · rintro (z | j) hz
    · obtain ⟨q, rfl⟩ := hbij.2 z
      exact absurd ⟨q, rfl⟩ hz
    · exact if_neg (hinr j)
  · rw [← hw.1 q]
    rfl

/-- The sum over the circle of link strands above a circle of the reduction is its weight. -/
theorem exists_mainCircle [X.code.Planar] {l : List (Fin X.n × Bool)} {Y : WeightedCode ℤ}
    {g : Fin Y.n → Fin X.n} (hR : X.code.IsReduct (μ.hitWeight X l) (μ.auxList X) Y g)
    (s : Y.code.toPD.State) (d₁ : Y.code.toPD.Dart)
    [∀ ŝ d₀, DecidablePred (X.code.toPD.MainCircleRel (μ.linkDart X) ŝ d₀)] :
    ∃ ŝ d₀, μ.linkDart X d₀ = true ∧
      (∑ q, if Y.code.toPD.dartCircle s (Y.code.outDart q) = Y.code.toPD.dartCircle s d₁ then
        Y.weight q else 0) =
      ∑ p, if X.code.toPD.MainCircleRel (μ.linkDart X) ŝ d₀ (X.code.outDart p) then
        (μ.hitWeight X l p).1 else 0 := by
  set P := passagesOf (μ.auxList X) with hP
  set ω := μ.hitWeight X l with hω
  obtain ⟨hd, H⟩ := exists_skipHead X.code.nxt ω (nodup_passagesOf (μ.nodup_auxList X))
  have hmemP : ∀ p : Fin X.n × Bool, p ∈ P ↔ ¬ μ.IsLinkCrossing X.label p.1 := fun p => by
    rw [hP, mem_passagesOf, μ.mem_auxList]
  -- the darts of the reduction among those of the marked code
  let gp : Fin Y.n × Bool → Fin X.n × Bool := fun q => (g q.1, q.2)
  have hgp : Function.Injective gp := fun q q' e =>
    Prod.ext (hR.injective (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hgP : ∀ q, gp q ∉ P := fun q hq =>
    (hmemP _).1 hq (by
      by_contra hc
      exact hR.name_notMem q.1 (μ.mem_auxList.2 hc))
  have hτ : ∀ q, skipList X.code.nxt P (gp q) = gp (Y.code.nxt q) := fun q => by
    rw [← killList_nxt]
    exact hR.nxt q
  have hweight : ∀ q, Y.weight q = ∑ p with hd p = gp q, (ω p).1 := fun q => by
    have e := congrArg Prod.fst (H.weight (gp q) (hgP q))
    rw [show skipListWeight X.code.nxt ω (passagesOf (μ.auxList X)) (gp q) =
      (Y.weight q, 0) from hR.weight q, Prod.fst_sum] at e
    exact e
  let Φ : Fin Y.n × ZMod 4 → Fin X.n × ZMod 4 := fun d => (g d.1, d.2)
  have hΦin : ∀ q, Φ (Y.code.inDart q) = X.code.inDart (gp q) := fun q => by
    simp [Φ, gp, inDart, hR.sgn]
  have hΦout : ∀ q, Φ (Y.code.outDart q) = X.code.outDart (gp q) := fun q => by
    simp [Φ, gp, outDart, hR.sgn]
  -- the state and its circles of link strands
  let ŝ : X.code.toPD.State := Function.extend g s fun _ => false
  let M : X.code.toPD.Dart → Bool := μ.linkDart X
  have hMe : ∀ d, M (X.code.toPD.edge d) = M d := linkDart_edge
  have hMo : ∀ d, M (X.code.toPD.opp d) = M d := linkDart_opp
  let R := X.code.toPD.MainCircleRel M ŝ
  have hRedge : ∀ d, R d (X.code.edge d) := fun d => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hRpair : ∀ d, R d (X.code.toPD.mainPair M ŝ d) := fun d =>
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hstraight : ∀ p ∈ P, R (X.code.inDart p) (X.code.outDart p) := fun p hp =>
    mainCircleRel_straight ((hmemP p).1 hp) ŝ
  have hlinked := mainCircleRel_outDart_head H ŝ
  have hlabel : ∀ q, μ.IsLink (X.label (gp q)) := by
    intro q
    have hc : μ.IsLinkCrossing X.label (g q.1) := by
      by_contra hc
      exact hR.name_notMem q.1 (μ.mem_auxList.2 hc)
    obtain ⟨c, b⟩ := q
    cases b
    · exact hc.2
    · exact hc.1
  let q₁ := arcStart Y.code d₁
  have hd₀ : M (X.code.outDart (gp q₁)) = true := by
    simp [M, linkDart, hlabel q₁]
  let T : X.code.toPD.Dart → Prop := fun d =>
    ∃ q, Y.code.toPD.dartCircle s (Y.code.outDart q) = Y.code.toPD.dartCircle s d₁ ∧
      hd (arcStart X.code d) = gp q
  have hcirc : ∀ d', Y.code.toPD.dartCircle s (Y.code.outDart (arcStart Y.code d')) =
      Y.code.toPD.dartCircle s d' := by
    intro d'
    cases ho : Y.code.dartOut d'
    · have h1 := Y.code.inDart_dartPassage d' ho
      conv_rhs => rw [← h1, ← Y.code.toPD.dartCircle_edge s]
      simp [arcStart, ho]
    · simp [arcStart, ho, Y.code.outDart_dartPassage d' ho]
  have hstart : ∀ d', hd (arcStart X.code (Φ d')) = gp (arcStart Y.code d') := by
    intro d'
    cases ho : Y.code.dartOut d'
    · have h1 := Y.code.inDart_dartPassage d' ho
      set r := dartPassage d'
      rw [← h1, hΦin]
      simp only [arcStart, dartOut_inDart, dartPassage_inDart, Bool.false_eq_true, if_false]
      refine (skipList X.code.nxt P).injective ?_
      rw [H.succ_head _ (by rw [Equiv.apply_symm_apply]; exact hgP r), hτ,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · have h1 := Y.code.outDart_dartPassage d' ho
      rw [← h1, hΦout]
      simp only [arcStart, dartOut_outDart, dartPassage_outDart, if_true]
      exact H.apply_of_notMem _ (hgP _)
  have hsmooth : ∀ d', X.code.toPD.mainPair M ŝ (Φ d') = Φ (Y.code.toPD.smooth s d') := by
    intro d'
    have hc : μ.IsLinkCrossing X.label (g d'.1) := by
      by_contra hc
      exact hR.name_notMem d'.1 (μ.mem_auxList.2 hc)
    rw [show X.code.toPD.mainPair M ŝ (Φ d') = X.code.toPD.smooth ŝ (Φ d') from
      if_pos ((linkDart_and_rot (Φ d')).2 hc)]
    unfold PD.smooth
    rw [show ŝ (Φ d').1 = s d'.1 from hR.injective.extend_apply s _ d'.1, toPD_isOver,
      toPD_isOver]
    split_ifs <;> rfl
  -- the circle of link strands lies over the circle of the reduction
  have hKT : ∀ d, R (X.code.outDart (gp q₁)) d → T d := by
    have hT₀ : T (X.code.outDart (gp q₁)) := by
      refine ⟨q₁, hcirc d₁, ?_⟩
      simp only [arcStart, dartOut_outDart, dartPassage_outDart, if_true]
      exact H.apply_of_notMem _ (hgP _)
    intro d hd'
    suffices key : ∀ x y, R x y → (T x ↔ T y) from (key _ _ hd').1 hT₀
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · simp only [T]
        rw [arcStart_edge]
      · by_cases hx : μ.IsLinkCrossing X.label x.1
        · obtain ⟨a, ha⟩ := hR.exists_name (c := x.1) fun hc => (μ.mem_auxList.1 hc) hx
          obtain ⟨d', rfl⟩ : ∃ d', Φ d' = x := ⟨(a, x.2), Prod.ext ha rfl⟩
          rw [hsmooth]
          simp only [T, hstart, hgp.eq_iff, exists_eq_right', hcirc]
          rw [Y.code.toPD.dartCircle_smooth]
        · rw [show X.code.toPD.mainPair M ŝ x = X.code.toPD.opp x from
            if_neg fun hc => hx ((linkDart_and_rot x).1 hc)]
          have hp : dartPassage x ∈ P := (hmemP _).2 hx
          have e : hd (X.code.nxt.symm (dartPassage x)) = hd (dartPassage x) := by
            have e := H.head_succ (X.code.nxt.symm (dartPassage x))
              (by rw [Equiv.apply_symm_apply]; exact hp)
            rw [Equiv.apply_symm_apply] at e
            exact e.symm
          cases ho : X.code.dartOut x
          · have h1 := X.code.inDart_dartPassage x ho
            set p := dartPassage x
            rw [← h1, opp_inDart]
            simp [T, arcStart, e]
          · have h1 := X.code.outDart_dartPassage x ho
            set p := dartPassage x
            rw [← h1, opp_outDart]
            simp [T, arcStart, e]
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have hYK : ∀ x y, Y.code.toPD.dartCircle s x = Y.code.toPD.dartCircle s y →
      R (Φ x) (Φ y) := by
    intro x y hxy
    have hout : ∀ q, R (Φ (Y.code.outDart q)) (Φ (Y.code.inDart (Y.code.nxt q))) := by
      intro q
      rw [hΦout, hΦin]
      set x := X.code.nxt.symm (gp (Y.code.nxt q)) with hx
      have h1 : hd x = gp q := (skipList X.code.nxt P).injective (by
        rw [H.succ_head x (by rw [hx, Equiv.apply_symm_apply]; exact hgP _), hτ, hx,
          Equiv.apply_symm_apply])
      refine Relation.EqvGen.trans _ (X.code.outDart x) _
        (h1 ▸ Relation.EqvGen.symm _ _ (hlinked x).1) ?_
      have e := hRedge (X.code.outDart x)
      rwa [edge_outDart, hx, Equiv.apply_symm_apply] at e
    have hrel := (Y.code.toPD.dartCircle_eq_iff_circleSetoid s x y).1 hxy
    clear hxy
    induction hrel with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · cases ho : Y.code.dartOut a
        · have h1 := Y.code.inDart_dartPassage a ho
          rw [← h1, show Y.code.toPD.edge (Y.code.inDart (dartPassage a)) = _ from
            Y.code.edge_inDart _]
          have e := hout (Y.code.nxt.symm (dartPassage a))
          rw [Equiv.apply_symm_apply] at e
          exact Relation.EqvGen.symm _ _ e
        · have h1 := Y.code.outDart_dartPassage a ho
          rw [← h1, show Y.code.toPD.edge (Y.code.outDart (dartPassage a)) = _ from
            Y.code.edge_outDart _]
          exact hout _
      · rw [← hsmooth]
        exact hRpair _
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  have hiff : ∀ p, R (X.code.outDart (gp q₁)) (X.code.outDart p) ↔
      ∃ q, Y.code.toPD.dartCircle s (Y.code.outDart q) = Y.code.toPD.dartCircle s d₁ ∧
        hd p = gp q := by
    intro p
    constructor
    · intro hp
      obtain ⟨q, h1, h2⟩ := hKT _ hp
      exact ⟨q, h1, by simpa [arcStart] using h2⟩
    · rintro ⟨q, h1, h2⟩
      have e := hYK (Y.code.outDart q₁) (Y.code.outDart q) ((hcirc d₁).trans h1.symm)
      rw [hΦout, hΦout, ← h2] at e
      exact Relation.EqvGen.trans _ _ _ e (Relation.EqvGen.symm _ _ (hlinked p).1)
  refine ⟨ŝ, X.code.outDart (gp q₁), hd₀, ?_⟩
  calc (∑ q, if Y.code.toPD.dartCircle s (Y.code.outDart q) = Y.code.toPD.dartCircle s d₁
        then Y.weight q else 0)
      = ∑ q, ∑ p, if Y.code.toPD.dartCircle s (Y.code.outDart q) =
          Y.code.toPD.dartCircle s d₁ ∧ hd p = gp q then (ω p).1 else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hweight q, Finset.sum_filter]
        by_cases hq : Y.code.toPD.dartCircle s (Y.code.outDart q) =
            Y.code.toPD.dartCircle s d₁
        · exact (if_pos hq).trans (Finset.sum_congr rfl fun p _ => by simp [hq])
        · exact (if_neg hq).trans (Finset.sum_eq_zero fun p _ => if_neg fun h => hq h.1).symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : R (X.code.outDart (gp q₁)) (X.code.outDart p)
        · obtain ⟨q, h1, h2⟩ := (hiff p).1 hp
          rw [if_pos hp, Finset.sum_eq_single q (fun q' _ hne => if_neg fun h =>
            hne (hgp (h.2.symm.trans h2))) (fun h => absurd (Finset.mem_univ q) h),
            if_pos ⟨h1, h2⟩]
        · rw [if_neg hp, Finset.sum_eq_zero fun q _ => if_neg fun h => hp ((hiff p).2 ⟨q, h⟩)]

/-- The weights that the forgotten crossings leave behind are `-1`, `0` or `1`. -/
theorem abs_loopWeight_le_one [X.code.Planar] (hX : μ.Marks X) {l : List (Fin X.n × Bool)}
    (hl : μ.IsHitPath X l) {x : ℤ × ℤ}
    (hx : x ∈ X.code.killListLoopWeight (μ.hitWeight X l) (μ.auxList X)) : |x.1| ≤ 1 := by
  classical
  set P := passagesOf (μ.auxList X) with hP
  set ω := μ.hitWeight X l with hω
  obtain ⟨hd, H⟩ := exists_skipHead X.code.nxt ω (nodup_passagesOf (μ.nodup_auxList X))
  have hmemP : ∀ p : Fin X.n × Bool, p ∈ P ↔ ¬ μ.IsLinkCrossing X.label p.1 := fun p => by
    rw [hP, mem_passagesOf, μ.mem_auxList]
  let ŝ : X.code.toPD.State := fun _ => false
  let M : X.code.toPD.Dart → Bool := μ.linkDart X
  let R := X.code.toPD.MainCircleRel M ŝ
  have hlinked := mainCircleRel_outDart_head H ŝ
  obtain ⟨r, hr, hxr⟩ := H.loopWeight x hx
  rw [hxr, Prod.fst_sum]
  by_cases hnone : ∀ p, hd p = r → ¬ μ.IsLink (X.label p)
  · rw [Finset.sum_eq_zero fun p hp => ?_]
    · simp
    · have hp' := hnone p (Finset.mem_filter.1 hp).2
      obtain ⟨c, b⟩ := p
      simp only [hω, hitWeight]
      cases b
      · split_ifs <;> simp_all
      · rw [if_neg hp']
  push Not at hnone
  obtain ⟨p₀, hp₀, hp₀l⟩ := hnone
  have hsucc : ∀ p, hd p = r → X.code.nxt p ∈ P := by
    intro p hp
    by_contra hc
    have e := H.succ_head p hc
    rw [hp, H.fixed r hr] at e
    exact hc (e ▸ hr)
  have hself : ∀ p, hd p = r → p ∈ P := by
    intro p hp
    by_contra hc
    rw [H.apply_of_notMem p hc] at hp
    exact hc (hp ▸ hr)
  have hd₀ : M (X.code.outDart p₀) = true := by simp [M, linkDart, hp₀l]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_sum_hitWeight_le_one hX hl ŝ hd₀)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : R (X.code.outDart p₀) (X.code.outDart p) ↔ hd p = r := by
    constructor
    · intro hp
      suffices key : ∀ x y, R x y →
          (hd (arcStart X.code x) = r ↔ hd (arcStart X.code y) = r) by
        have e := (key _ _ hp).1 (by simpa [arcStart] using hp₀)
        simpa [arcStart] using e
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · rw [arcStart_edge]
        · by_cases hx : μ.IsLinkCrossing X.label x.1
          · have hnot : ∀ z : Fin X.n × ZMod 4, z.1 = x.1 → hd (arcStart X.code z) ≠ r := by
              intro z hz e
              have hzP : dartPassage z ∉ P := fun hc => (hmemP _).1 hc (hz ▸ hx)
              cases ho : X.code.dartOut z
              · simp only [arcStart, ho, Bool.false_eq_true, if_false] at e
                exact hzP (by simpa using hsucc _ e)
              · simp only [arcStart, ho, if_true] at e
                exact hzP (hself _ e)
            exact iff_of_false (hnot x rfl) (hnot _ (by
              rw [show X.code.toPD.mainPair M ŝ x = X.code.toPD.smooth ŝ x from
                if_pos ((linkDart_and_rot x).2 hx)]
              exact X.code.toPD.smooth_fst ŝ x))
          · rw [show X.code.toPD.mainPair M ŝ x = X.code.toPD.opp x from
              if_neg fun hc => hx ((linkDart_and_rot x).1 hc)]
            have hp' : dartPassage x ∈ P := (hmemP _).2 hx
            have e : hd (X.code.nxt.symm (dartPassage x)) = hd (dartPassage x) := by
              have e := H.head_succ (X.code.nxt.symm (dartPassage x))
                (by rw [Equiv.apply_symm_apply]; exact hp')
              rw [Equiv.apply_symm_apply] at e
              exact e.symm
            cases ho : X.code.dartOut x
            · have h1 := X.code.inDart_dartPassage x ho
              set p' := dartPassage x
              rw [← h1, opp_inDart]
              simp [arcStart, e]
            · have h1 := X.code.outDart_dartPassage x ho
              set p' := dartPassage x
              rw [← h1, opp_outDart]
              simp [arcStart, e]
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    · intro hp
      have e := (hlinked p₀).1
      rw [hp₀, ← hp] at e
      exact Relation.EqvGen.trans _ _ _ e (Relation.EqvGen.symm _ _ (hlinked p).1)
  by_cases hp : hd p = r
  · rw [if_pos hp, if_pos (hiff.2 hp)]
  · rw [if_neg hp, if_neg fun h => hp (hiff.1 h)]

/-- **The reductions of marked codes are bounded.** -/
theorem IsReduction.isBounded {Y : WeightedCode ℤ} (h : μ.IsReduction Y) : Y.IsBounded := by
  classical
  obtain ⟨X, hX, l, g, hl, hR⟩ := h
  have := X.planar
  intro w hw s C
  rcases Y.code.toPD.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d₁, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨ŝ, d₀, hd₀, e⟩ := exists_mainCircle hR s d₁
    rw [circleWeight_dartCircle Y hw, e]
    exact abs_sum_hitWeight_le_one hX hl ŝ hd₀
  · have hval : circleWeight (Y.code.toPD.circleOf s) w (Y.code.toPD.loopCircle s j) =
        w (Sum.inr j) := by
      unfold circleWeight
      refine (Finset.sum_eq_single (show Y.code.toPD.Edge from Sum.inr j)
        (fun z _ hz => if_neg fun e => hz ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
      rotate_left
      · exact if_pos rfl
      induction z using Y.code.toPD.edge_cases with
      | dart d => exact absurd e (Y.code.toPD.dartCircle_ne_loopCircle s d j)
      | loop i => exact congrArg Sum.inr (Y.code.toPD.loopCircle_injective s e)
    rw [hval]
    have hmemL : w (Sum.inr j) ∈ Y.loopWeight := by
      rw [← hw.2]
      exact Multiset.mem_map.2 ⟨j, Finset.mem_univ (α := Fin Y.code.toPD.loops) j, rfl⟩
    rw [hR.loopWeight, Multiset.mem_add] at hmemL
    rcases hmemL with h0 | hk
    · rw [Multiset.eq_of_mem_replicate h0]
      simp
    unfold keptWeights at hk
    obtain ⟨x, hx, hxv⟩ := Multiset.mem_map.1 hk
    rw [← hxv]
    exact abs_loopWeight_le_one hX hl (Multiset.mem_filter.1 hx).1

end Markers

end Reidemeister
