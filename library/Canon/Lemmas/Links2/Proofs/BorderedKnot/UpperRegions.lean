/-
The regions of the upper part of a marked knot diagram as the components of a forest.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Counting
import Canon.Lemmas.Links2.Proofs.BorderedKnot.ForestOrientation
import Canon.Published2.BorderedKnot.UpperState

/-!
# The regions above a line

A line between two rows cuts off the upper part of a marked knot diagram.  The rows above it cut
their slabs into slab regions, which meet along the intervals of the lines between them.  This graph
is a forest, and its components are the official regions of the upper part.

## Main definitions

* `Published2.Links.UpperKauffman.UpperNode`, `Published2.Links.UpperKauffman.UpperEdge`: the graph.
* `Published2.Links.UpperKauffman.nodeRegion`: the region of a slab region.

## Main results

* `Published2.Links.UpperKauffman.eq_zero_of_divergence_eq_zero`: the graph is a forest.
* `Published2.Links.UpperKauffman.eq_of_nodeRegion_eq`: the regions are its components.
-/

open BorderedKnot BorderedKnot.MarkedSlicedDiagram BorderedKnot.Regions BorderedKnot.StateSum
open Diagram Finset
open Published2.BorderedKnot (UpperRegion upperRegionOf)

namespace Published2.Links.UpperKauffman

variable (D : MarkedSlicedDiagram) (j : ℕ)

/-- The slab regions above the line `j`. -/
abbrev UpperNode : Type := Σ i : Fin j, Fin (slabCount D.word i.val)

/-- The intervals of the lines between the first line and the line `j`. -/
abbrev UpperEdge : Type := Σ i : Fin (j - 1), Fin (lineCount D.word (i.val + 1) + 1)

variable {D} {j}

/-- Intervals of neighbouring lines at one slab region are glued. -/
theorem isGlued_of_node_eq {p q : D.LineInterval} (hp : p.1.1 < D.word.length)
    (hq : q.1.1 = p.1.1 + 1)
    (h : topNode (piece D.word p.1.1) (place D.word p.1.1) p.1.2 =
      botNode (piece D.word p.1.1) (place D.word p.1.1) q.1.2) : D.IsGlued p q := by
  refine ⟨hp, hq, ?_⟩
  obtain ⟨⟨i, a⟩, hp'⟩ := p
  obtain ⟨⟨i', b⟩, hq'⟩ := q
  dsimp only at hp hq h ⊢
  obtain ⟨r, hr⟩ := D.isRowDiagram.shape hp
  have hne := hr.ne_id
  unfold piece place at h
  simp only [pieceKind_eq_turnPiece, pieceIndex_eq_turnAt]
  cases he : turnPiece (Sliced.layer D.word i) <;> rw [he] at h hne <;>
    simp only [ne_eq, not_true, topNode, botNode, turnNode, plainNode] at hne h
  · refine ⟨a, ?_, rfl, ?_⟩ <;> split_ifs at h <;> omega
  · refine ⟨a, ?_, rfl, ?_⟩ <;> split_ifs at h <;> omega
  · refine ⟨b, ?_, rfl, ?_⟩ <;> (try simp only [mergeInterval]) <;> split_ifs at h ⊢ <;> omega
  · refine ⟨a, ?_, rfl, ?_⟩ <;> (try simp only [mergeInterval]) <;> split_ifs at h ⊢ <;> omega

/-- The region of an interval of the upper part. -/
theorem upperRegionOf_eq_mk {i a : ℕ} (h : i ≤ D.word.length ∧ a ≤ lineCount D.word i)
    (hi : i ≤ j) : upperRegionOf D j (i, a) = Quot.mk _ ⟨⟨(i, a), h⟩, hi⟩ :=
  dif_pos ⟨h, hi⟩

/-- Intervals above the line `j` at one slab region lie in one region. -/
theorem upperRegionOf_eq_of_node_eq {i a b : ℕ} (hi : i < j) (hj : j ≤ D.word.length)
    (ha : a ≤ lineCount D.word i) (hb : b ≤ lineCount D.word (i + 1))
    (h : topNode (piece D.word i) (place D.word i) a =
      botNode (piece D.word i) (place D.word i) b) :
    upperRegionOf D j (i, a) = upperRegionOf D j (i + 1, b) := by
  rw [upperRegionOf_eq_mk ⟨by omega, ha⟩ hi.le, upperRegionOf_eq_mk ⟨by omega, hb⟩ hi]
  exact Quot.sound (isGlued_of_node_eq (show i < _ by omega) rfl h)

/-- A labelling of the intervals of two neighbouring lines that agrees at the slab regions between
them gives every slab region a label. -/
theorem exists_label {C : Type*} {i : ℕ} (hi : i < D.word.length) {R R' : ℕ → C}
    (hR : ∀ a ≤ lineCount D.word i, ∀ b ≤ lineCount D.word (i + 1),
      topNode (piece D.word i) (place D.word i) a =
        botNode (piece D.word i) (place D.word i) b → R a = R' b)
    {n : ℕ} (hn : n < slabCount D.word i) :
    ∃ r, (∀ a ≤ lineCount D.word i, topNode (piece D.word i) (place D.word i) a = n → R a = r) ∧
      ∀ b ≤ lineCount D.word (i + 1), botNode (piece D.word i) (place D.word i) b = n →
        R' b = r := by
  obtain ⟨q, h⟩ := D.isRowDiagram.shape hi
  rw [slabCount_eq h] at hn
  have ht : lineCount D.word i = place D.word i + (piece D.word i).ends true + q := h.top
  have hb : lineCount D.word (i + 1) = place D.word i + (piece D.word i).ends false + q := h.bottom
  have hne : piece D.word i ≠ Elementary.id := h.ne_id
  change n < nodeCount (piece D.word i) (place D.word i) q at hn
  revert hR ht hb hne hn
  generalize place D.word i = p, piece D.word i = e
  intro hR ht hb hne hn
  have htwo : (∀ a a', topNode e p a = topNode e p a' → a ≠ a' → botNode e p p = topNode e p a) ∧
      ∀ a a', botNode e p a = botNode e p a' → a ≠ a' → topNode e p p = botNode e p a := by
    constructor <;> intro a a' h₁ h₂ <;> cases e <;> simp only [ne_eq, not_true] at hne <;>
      simp only [topNode, botNode, turnNode, plainNode] at h₁ ⊢ <;> split_ifs at h₁ ⊢ <;> omega
  rcases exists_node_eq hne hn with ⟨a₀, ha₀, hn₀⟩ | ⟨b₀, hb₀, hn₀⟩
  · refine ⟨R a₀, fun a ha hm => ?_, fun b hb' hm =>
      (hR a₀ (by omega) b hb' (hn₀.trans hm.symm)).symm⟩
    rcases eq_or_ne a a₀ with rfl | hne'
    · rfl
    have h₁ := htwo.1 a a₀ (hm.trans hn₀.symm) hne'
    exact (hR a ha p (by omega) h₁.symm).trans
      (hR a₀ (by omega) p (by omega) (hn₀.trans (hm.symm.trans h₁.symm))).symm
  · refine ⟨R' b₀, fun a ha hm => hR a ha b₀ (by omega) (hm.trans hn₀.symm), fun b hb' hm => ?_⟩
    rcases eq_or_ne b b₀ with rfl | hne'
    · rfl
    have h₁ := htwo.2 b b₀ (hm.trans hn₀.symm) hne'
    exact (hR p (by omega) b hb' h₁).symm.trans
      (hR p (by omega) b₀ (by omega) (h₁.trans (hm.trans hn₀.symm)))

variable (hj : j ≤ D.word.length)

/-- The slab region above an interval between the lines. -/
def upTail (e : UpperEdge D j) : UpperNode D j :=
  ⟨⟨e.1, by omega⟩, ⟨botNode (piece D.word e.1) (place D.word e.1) e.2,
    (node_lt_slabCount D.isRowDiagram (by omega) _).2 (Nat.le_of_lt_succ e.2.isLt)⟩⟩

/-- The slab region below an interval between the lines. -/
def upHead (e : UpperEdge D j) : UpperNode D j :=
  ⟨⟨e.1 + 1, by omega⟩, ⟨topNode (piece D.word (e.1 + 1)) (place D.word (e.1 + 1)) e.2,
    (node_lt_slabCount D.isRowDiagram (by omega) _).1 (Nat.le_of_lt_succ e.2.isLt)⟩⟩

include hj in
/-- Every slab region above the line `j` lies in one region of the upper part. -/
theorem exists_nodeRegion (v : UpperNode D j) : ∃ r : UpperRegion D j,
    (∀ a ≤ lineCount D.word v.1.val,
      topNode (piece D.word v.1.val) (place D.word v.1.val) a = v.2.val →
        upperRegionOf D j (v.1.val, a) = r) ∧
    ∀ b ≤ lineCount D.word (v.1.val + 1),
      botNode (piece D.word v.1.val) (place D.word v.1.val) b = v.2.val →
        upperRegionOf D j (v.1.val + 1, b) = r :=
  exists_label (by omega) (fun _ ha _ hb => upperRegionOf_eq_of_node_eq v.1.isLt hj ha hb) v.2.isLt

/-- The region of a slab region above the line `j`. -/
noncomputable def nodeRegion (v : UpperNode D j) : UpperRegion D j :=
  (exists_nodeRegion hj v).choose

/-- The region of an interval is that of the slab region below it. -/
theorem upperRegionOf_top {i : ℕ} (hi : i < j) {a : ℕ} (ha : a ≤ lineCount D.word i)
    {n : Fin (slabCount D.word i)} (hn : topNode (piece D.word i) (place D.word i) a = n.val) :
    upperRegionOf D j (i, a) = nodeRegion hj ⟨⟨i, hi⟩, n⟩ :=
  (exists_nodeRegion hj ⟨⟨i, hi⟩, n⟩).choose_spec.1 a ha hn

/-- The region of an interval is that of the slab region above it. -/
theorem upperRegionOf_bot {i : ℕ} (hi : i < j) {b : ℕ} (hb : b ≤ lineCount D.word (i + 1))
    {n : Fin (slabCount D.word i)} (hn : botNode (piece D.word i) (place D.word i) b = n.val) :
    upperRegionOf D j (i + 1, b) = nodeRegion hj ⟨⟨i, hi⟩, n⟩ :=
  (exists_nodeRegion hj ⟨⟨i, hi⟩, n⟩).choose_spec.2 b hb hn

/-- The two ends of an interval between the lines lie in one region. -/
theorem nodeRegion_upTail (e : UpperEdge D j) :
    nodeRegion hj (upTail hj e) = nodeRegion hj (upHead hj e) := by
  have ha := Nat.le_of_lt_succ e.2.isLt
  exact (upperRegionOf_bot hj (show e.1.val < j by omega) ha rfl).symm.trans
    (upperRegionOf_top hj (show e.1.val + 1 < j by omega) ha rfl)

/-- A function on the slab regions that agrees along the lines is the same on the slab regions of
one region of the upper part. -/
theorem eq_of_nodeRegion_eq {g : UpperNode D j → ℚ}
    (hg : g ∈ LinearMap.ker (coboundary (upTail hj) (upHead hj))) {v v' : UpperNode D j}
    (h : nodeRegion hj v = nodeRegion hj v') : g v = g v' := by
  let gAt : ℕ → ℕ → ℚ := fun i n =>
    if h : i < j ∧ n < slabCount D.word i then g ⟨⟨i, h.1⟩, ⟨n, h.2⟩⟩ else 0
  have hgAt : ∀ v : UpperNode D j, gAt v.1 v.2 = g v := fun v => dif_pos ⟨v.1.isLt, v.2.isLt⟩
  let val : ℕ × ℕ → ℚ := fun p =>
    if p.1 < j then gAt p.1 (topNode (piece D.word p.1) (place D.word p.1) p.2)
    else gAt (p.1 - 1) (botNode (piece D.word (p.1 - 1)) (place D.word (p.1 - 1)) p.2)
  have hbot : ∀ i < j, ∀ a ≤ lineCount D.word (i + 1),
      val (i + 1, a) = gAt i (botNode (piece D.word i) (place D.word i) a) := by
    intro i hi a ha
    by_cases hi' : i + 1 < j
    · have h₁ := congrFun (LinearMap.mem_ker.1 hg) ⟨⟨i, by omega⟩, ⟨a, Nat.lt_succ_of_le ha⟩⟩
      rw [coboundary_apply, Pi.zero_apply, sub_eq_zero, ← hgAt, ← hgAt] at h₁
      exact (if_pos hi').trans h₁.symm
    · exact if_neg hi'
  have hval : ∀ p q : {p : D.LineInterval // p.1.1 ≤ j}, D.IsGlued p.1 q.1 →
      val p.1.1 = val q.1.1 := by
    rintro ⟨p, hp⟩ ⟨⟨⟨i', b⟩, hq₁, hq₂⟩, hq₃⟩ hpq
    obtain ⟨h₁, h₂, h₃⟩ := node_eq_of_isGlued hpq
    dsimp only at h₁ h₂ h₃ hq₁ hq₂ hq₃ ⊢
    subst h₂
    rw [hbot _ (by omega) _ hq₂, ← h₃]
    exact if_pos (by omega)
  have key : ∀ v, Quot.lift (fun p : {p : D.LineInterval // p.1.1 ≤ j} => val p.1.1) hval
      (nodeRegion hj v) = g v := by
    rintro ⟨⟨i, hi⟩, ⟨n, hn⟩⟩
    obtain ⟨q, hq⟩ := D.isRowDiagram.shape (show i < D.word.length by omega)
    have hn' := hn
    rw [slabCount_eq hq] at hn'
    rw [← hgAt]
    rcases exists_node_eq hq.ne_id hn' with ⟨a, ha, hna⟩ | ⟨a, ha, hna⟩
    · have ha' : a ≤ lineCount D.word i := ha.trans_eq hq.top.symm
      rw [← upperRegionOf_top hj hi ha' (n := ⟨n, hn⟩) hna,
        upperRegionOf_eq_mk ⟨by omega, ha'⟩ hi.le]
      exact (if_pos hi).trans (congrArg (gAt i) hna)
    · have ha' : a ≤ lineCount D.word (i + 1) := ha.trans_eq hq.bottom.symm
      rw [← upperRegionOf_bot hj hi ha' (n := ⟨n, hn⟩) hna,
        upperRegionOf_eq_mk ⟨by omega, ha'⟩ hi]
      exact (hbot i hi a ha').trans (congrArg (gAt i) hna)
  rw [← key v, h, key]

omit hj in
/-- The graph of the slab regions above a line that meets the knot has no cycles. -/
theorem eq_zero_of_divergence_eq_zero (hj : j < D.word.length) {y : UpperEdge D j → ℚ}
    (hy : divergence (upTail hj.le) (upHead hj.le) y = 0) : y = 0 := by
  have hd := D.isRowDiagram
  have hlen := hd.two_le
  let ι : UpperEdge D j → Edge D.word := fun e => ⟨⟨e.1, by omega⟩, e.2⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨i', hi'⟩, a'⟩ h
    obtain rfl : i = i' := congrArg (fun e : Edge D.word => e.1.val) h
    exact congrArg _ (eq_of_heq (Sigma.mk.inj h).2)
  let κ : UpperNode D j → Node D.word := fun v => ⟨⟨v.1, by omega⟩, v.2⟩
  have hκ : Function.Injective κ := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨i', hi'⟩, a'⟩ h
    obtain rfl : i = i' := congrArg (fun v : Node D.word => v.1.val) h
    exact congrArg _ (eq_of_heq (Sigma.mk.inj h).2)
  let y' : Edge D.word → ℚ := fun e => if h : e.1.val < j - 1 then y ⟨⟨e.1, h⟩, e.2⟩ else 0
  have hyι : ∀ e, y' (ι e) = y e := fun e => dif_pos e.1.isLt
  have hy' : divergence (upperEnd hd) (lowerEnd hd) y' = 0 := by
    funext v
    rw [divergence_apply, Pi.zero_apply]
    by_cases hv : v.1.val < j
    · have hsum : ∀ (f : Edge D.word → Node D.word) (f' : UpperEdge D j → UpperNode D j),
          (∀ e, f (ι e) = v ↔ f' e = ⟨⟨v.1, hv⟩, v.2⟩) →
          ∑ e, (if f e = v then y' e else 0) =
            ∑ e, if f' e = ⟨⟨v.1, hv⟩, v.2⟩ then y e else 0 := by
        intro f f' hf
        refine (Fintype.sum_of_injective ι hι _ _ (fun e he => ?_) fun e => ?_).symm
        · rw [show y' e = 0 from dif_neg fun h' => he ⟨⟨⟨e.1, h'⟩, e.2⟩, rfl⟩, ite_self]
        · rw [hyι]
          exact if_congr (hf e).symm rfl rfl
      have := congrFun hy ⟨⟨v.1, hv⟩, v.2⟩
      rw [divergence_apply, Pi.zero_apply] at this
      rw [hsum _ _ fun e => hκ.eq_iff (a := upTail hj.le e) (b := ⟨⟨v.1, hv⟩, v.2⟩),
        hsum _ _ fun e => hκ.eq_iff (a := upHead hj.le e) (b := ⟨⟨v.1, hv⟩, v.2⟩), this]
    · have hz : ∀ f : Edge D.word → Node D.word, (∀ e, (f e).1.val ≤ e.1.val + 1) →
          ∑ e, (if f e = v then y' e else 0) = 0 := fun f hf => sum_eq_zero fun e _ => by
        split_ifs with he
        · have := hf e
          rw [he] at this
          exact dif_neg (by omega)
        · rfl
      rw [hz _ fun e => Nat.le_succ _, hz _ fun e => le_rfl, sub_zero]
  -- the cycle around the diagram passes below the line `j`
  let e₀ : Edge D.word := ⟨⟨0, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩
  let e₁ : Edge D.word := ⟨⟨D.word.length - 2, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩
  have h₀ : outerCycle D.word e₀ = 1 := by
    simp [outerCycle, e₀, show simpleEnds (Sliced.layer D.word 1) true = 2 from (first_row hd).2.2]
  have h₁ : outerCycle D.word e₁ = 1 := by
    have h := (last_row hd).2.2
    rw [show D.word.length - 1 = D.word.length - 2 + 1 by omega] at h
    simp [outerCycle, e₁, show simpleEnds (Sliced.layer D.word (D.word.length - 2 + 1)) true = 2
      from h]
  have hc := Regions.eq_zero_of_divergence_eq_zero hd D.sameCycle_stepPerm
    (y := y' - y' e₀ • outerCycle D.word)
    (by rw [map_sub, map_smul, divergence_outerCycle hd, hy', smul_zero, sub_zero])
    (by
      change y' e₀ - y' e₀ * outerCycle D.word e₀ = 0
      rw [h₀, mul_one, sub_self])
  have h₂ : y' e₀ = 0 := by
    have h : y' e₁ - y' e₀ * outerCycle D.word e₁ = 0 := congrFun hc e₁
    rw [h₁, show y' e₁ = 0 from dif_neg (show ¬D.word.length - 2 < j - 1 by omega)] at h
    linarith
  funext e
  rw [← hyι, sub_eq_zero.1 hc, h₂, zero_smul]
  rfl

end Published2.Links.UpperKauffman
