/-
The nodes of the strand code of a word on the closed braid of the word.
-/
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.WordCode
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayArcs

/-!
# The nodes of a word on its closed braid

A point of a closed braid is told by the part of a turn at which it lies and the strand of the
word on which it runs.  The meetings lie at full turns, the passages half way through their
letters, and the segments of the code of the word are the stretches between consecutive nodes.

## Main results

* `FloerLinks.GrigsbyNi.Braided.exists_nodeParam`: parameters for the nodes.
* `FloerLinks.GrigsbyNi.Braided.isNextPassage_succ`: the code follows the closed braid.
-/

open Grid.BraidGrid Relation Set Function Reidemeister Diagram
open scoped Real Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

open Seam Braid Braid.ClosedBraid

variable {m n l : ℕ} {w : List (Fin (m - 1) × Bool)} {hn : n ≤ m} {f : Fin l → Fin m}
  {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}

variable (w f) in
/-- The speed of turning of a component. -/
def speed (i : Fin l) : ℝ := minimalPeriod (strandPerm w) (f i)

variable (w f) in
/-- The parameter point lies at the part `a` of a turn on the strand `κ` of the word. -/
def Lies (i : Fin l) (t a : ℝ) (κ : Fin m) : Prop :=
  ∃ z : ℤ, speed w f i * t = (z + a) * (2 * π) ∧ (strandPerm w ^ z) (f i) = κ

/-- The speeds of the strands are positive. -/
theorem speed_pos (i : Fin l) : 0 < speed w f i := by
  unfold speed
  exact_mod_cast minimalPeriod_pos (strandPerm w) (f i)

/-- A full period keeps the strand. -/
theorem Lies.add_period {i : Fin l} {t a : ℝ} {κ : Fin m} (h : Lies w f i t a κ) (j : ℤ) :
    Lies w f i (t + j * (2 * π)) a κ := by
  obtain ⟨z, hz, hκ⟩ := h
  refine ⟨z + minimalPeriod (strandPerm w) (f i) * j, ?_, ?_⟩
  · rw [mul_add, hz, speed]
    push_cast
    ring
  · rw [zpow_add, Equiv.Perm.mul_apply,
      zpow_mul, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (x := f i) ?_, hκ]
    rw [zpow_natCast]
    exact pow_minimalPeriod_apply _ _

/-- The lap strand of a point that lies on a strand. -/
theorem Lies.lap {i : Fin l} {t a : ℝ} {κ : Fin m} (h : Lies w f i t a κ) (ha : a ∈ Ico (0 : ℝ) 1) :
    lapStrand w (f i) (speed w f i * t) = κ ∧ lapDepth w (speed w f i * t) = w.length * a := by
  obtain ⟨z, hz, rfl⟩ := h
  have hd : speed w f i * t / (2 * π) = z + a := by rw [hz]; field_simp
  have hfl : ⌊speed w f i * t / (2 * π)⌋ = z := by
    rw [hd, Int.floor_eq_iff]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  refine ⟨by rw [lapStrand, hfl], ?_⟩
  rw [lapDepth, Int.fract, hfl, hd]
  ring

/-- Every strand has a point at every part of a turn. -/
theorem exists_lies (hC : IsClosedBraidFrom w f C) (κ : Fin m) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    ∃ i t, Lies w f i t a κ := by
  obtain ⟨c, t, ⟨j, hj⟩, hκ⟩ := hC.exists_param κ (a * (2 * π))
  refine ⟨c, t, ⌊speed w f c * t / (2 * π)⌋, ?_, hκ⟩
  have ht : speed w f c * t = ((-j : ℤ) + a) * (2 * π) := by
    unfold speed
    push_cast
    linarith
  have : ⌊speed w f c * t / (2 * π)⌋ = -j := by
    rw [ht, mul_div_cancel_right₀ _ (by positivity), Int.floor_eq_iff]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  rw [this, ht]

/-- The points on one strand at one part of a turn are one point. -/
theorem Lies.sameParam (hC : IsClosedBraidFrom w f C) {i i' : Fin l} {t t' a : ℝ} {κ : Fin m}
    (h : Lies w f i t a κ) (h' : Lies w f i' t' a κ) (ha : a ∈ Ico (0 : ℝ) 1) :
    SameParam i i' t t' := by
  rw [hC.sameParam_iff]
  refine ⟨?_, (h.lap ha).1.trans (h'.lap ha).1.symm⟩
  obtain ⟨z, hz, -⟩ := h
  obtain ⟨z', hz', -⟩ := h'
  refine ⟨z - z', ?_⟩
  simp only [speed] at hz hz'
  rw [hz, hz']
  push_cast
  ring

/-- The part of a turn of a node. -/
def nodeFraction : Node n w.length → ℝ
  | .inl _ => 0
  | .inr (c, _) => ((c : ℕ) + 1 / 2) / w.length

variable (w hn) in
/-- The strand of the word on which a node lies. -/
def nodeStrand : Node n w.length → Fin m
  | .inl j => meetPosition hn j
  | .inr (c, b) => (strandPerm (w.take c)).symm (entry w c b)

/-- The fraction of a turn at which a node lies is in `[0, 1)`. -/
theorem nodeFraction_mem (q : Node n w.length) : nodeFraction q ∈ Ico (0 : ℝ) 1 := by
  rcases q with j | ⟨c, b⟩
  · simp [nodeFraction]
  · have hc : ((c : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast c.isLt
    have h0 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith) (by linarith), by
      rw [nodeFraction, div_lt_one (by linarith)]; linarith⟩

variable (w hn f) in
/-- Parameters for the nodes. -/
def IsNodeParam (p : Node n w.length → Fin l × ℝ) : Prop :=
  ∀ q, Lies w f (p q).1 (p q).2 (nodeFraction q) (nodeStrand w hn q)

/-- **Every node has a parameter.** -/
theorem exists_nodeParam (hC : IsClosedBraidFrom w f C) : ∃ p, IsNodeParam w hn f p := by
  choose i t h using fun q : Node n w.length =>
    exists_lies hC (nodeStrand w hn q) (nodeFraction_mem q)
  exact ⟨fun q => (i q, t q), h⟩

/-- A copy of a node lies where the node lies. -/
theorem IsNodeParam.lies {p : Node n w.length → Fin l × ℝ} (hp : IsNodeParam w hn f p)
    {q : Node n w.length} {i : Fin l} {u : ℝ} (h : SamePoint (period l) (p q) (i, u)) :
    Lies w f i u (nodeFraction q) (nodeStrand w hn q) := by
  obtain ⟨rfl : (p q).1 = i, j, rfl : u = _⟩ := h
  simpa [period] using (hp q).add_period j

/-- A point that lies where a node lies is a copy of it. -/
theorem IsNodeParam.samePoint (hC : IsClosedBraidFrom w f C) {p : Node n w.length → Fin l × ℝ}
    (hp : IsNodeParam w hn f p) {q : Node n w.length} {i : Fin l} {u : ℝ}
    (h : Lies w f i u (nodeFraction q) (nodeStrand w hn q)) :
    SamePoint (period l) (p q) (i, u) :=
  samePoint_iff.2 (h.sameParam hC (hp q) (nodeFraction_mem q))

/-- The strand after a letter is exchanged between the two entries. -/
theorem strandPerm_take_succ_entry (c : Fin w.length) (b : Bool) {κ : Fin m}
    (h : strandPerm (w.take c) κ = entry w c b) :
    strandPerm (w.take (c + 1)) κ = entry w c (!b) := by
  rw [strandPerm_take_succ, h]
  have hl : lo w c = ⟨(w.get c).1, by omega⟩ := rfl
  cases hb : (b == sgn w c)
  · have hb' : ((!b) == sgn w c) = true := by revert hb; cases b <;> cases sgn w c <;> simp
    simp [entry, side, hb, hb', BraidGroup.adjSwap, lo, hi, Grid.BraidGrid.pos, Equiv.swap_apply_left]
  · have hb' : ((!b) == sgn w c) = false := by revert hb; cases b <;> cases sgn w c <;> simp
    simp [entry, side, hb, hb', BraidGroup.adjSwap, lo, hi, Grid.BraidGrid.pos, Equiv.swap_apply_right]

/-- A strand beside a letter keeps its position. -/
theorem strandPerm_take_succ_other (c : Fin w.length) {κ k : Fin m}
    (h : strandPerm (w.take c) κ = k) (hlo : k ≠ lo w c) (hhi : k ≠ hi w c) :
    strandPerm (w.take (c + 1)) κ = k := by
  rw [strandPerm_take_succ, h]
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · exact fun e => hlo (e.trans (Fin.ext rfl))
  · exact fun e => hhi (e.trans (Fin.ext rfl))

variable (w f) in
/-- Twice the depth in the braid, counted on over the turns. -/
def depth (i : Fin l) (t : ℝ) : ℝ := speed w f i * (w.length / π) * t

/-- Twice the depth of a node in one turn. -/
def nodeDepth : Node n w.length → ℤ
  | .inl _ => 0
  | .inr (c, _) => 2 * (c : ℕ) + 1

/-- The depth increases. -/
theorem depth_strictMono (hL : 0 < w.length) (i : Fin l) : StrictMono (depth w f i) := by
  refine StrictMono.const_mul strictMono_id ?_
  have h1 := speed_pos (w := w) (f := f) i
  have h2 : (0 : ℝ) < w.length := Nat.cast_pos.2 hL
  positivity

/-- Every depth is taken. -/
theorem exists_depth_eq (hL : 0 < w.length) (i : Fin l) (D : ℝ) : ∃ t, depth w f i t = D := by
  have h1 := (speed_pos (w := w) (f := f) i).ne'
  have h2 : (w.length : ℝ) ≠ 0 := by positivity
  have h3 : speed w f i * (w.length / π) ≠ 0 :=
    mul_ne_zero h1 (div_ne_zero h2 Real.pi_ne_zero)
  exact ⟨D / (speed w f i * (w.length / π)), by rw [depth, mul_div_cancel₀ _ h3]⟩

/-- Lying at a part of a turn, told by the depth. -/
theorem lies_iff_depth (hL : 0 < w.length) {i : Fin l} {t a : ℝ} {κ : Fin m} {A : ℤ}
    (ha : a * (2 * w.length) = A) :
    Lies w f i t a κ ↔ ∃ z : ℤ, depth w f i t = ((2 * (w.length : ℤ) * z + A : ℤ) : ℝ) ∧
      (strandPerm w ^ z) (f i) = κ := by
  refine exists_congr fun z => and_congr_left fun _ => ?_
  have h2 : (0 : ℝ) < w.length := Nat.cast_pos.2 hL
  have hpi := Real.pi_pos
  rw [depth]
  push_cast
  rw [← ha]
  constructor <;> intro h
  · rw [mul_right_comm, h]
    field_simp
  · rw [show speed w f i * t = speed w f i * (w.length / π) * t * (π / w.length) by field_simp, h]
    field_simp

/-- The depth of a node is a part of a turn. -/
theorem nodeFraction_mul (hL : 0 < w.length) (q : Node n w.length) :
    nodeFraction q * (2 * w.length) = (nodeDepth q : ℝ) := by
  have h2 : (w.length : ℝ) ≠ 0 := by positivity
  rcases q with j | ⟨c, b⟩ <;> simp only [nodeFraction, nodeDepth]
  · simp
  · push_cast
    field_simp

/-- The depths of the copies of a node. -/
theorem IsNodeParam.exists_depth (hL : 0 < w.length) {p : Node n w.length → Fin l × ℝ}
    (hp : IsNodeParam w hn f p) {q : Node n w.length} {i : Fin l} {u : ℝ}
    (h : SamePoint (period l) (p q) (i, u)) :
    ∃ z : ℤ, depth w f i u = ((2 * (w.length : ℤ) * z + nodeDepth q : ℤ) : ℝ) ∧
      (strandPerm w ^ z) (f i) = nodeStrand w hn q :=
  (lies_iff_depth hL (nodeFraction_mul hL q)).1 (hp.lies h)

/-- **The nodes after a level, within one letter.**  They are a passage of that letter on the
strand, half way, or a meeting at the end of the turn. -/
theorem node_after_level (hL : 0 < w.length) {p : Node n w.length → Fin l × ℝ}
    (hp : IsNodeParam w hn f p) {i : Fin l} {u : ℝ} {z : ℤ} (c : Fin w.length)
    {r : Node n w.length} (hr : SamePoint (period l) (p r) (i, u))
    (hlt : ((2 * (w.length : ℤ) * z + 2 * (c : ℕ) : ℤ) : ℝ) < depth w f i u)
    (hle : depth w f i u ≤ ((2 * (w.length : ℤ) * z + 2 * (c : ℕ) + 2 : ℤ) : ℝ)) :
    (∃ b, r = Sum.inr (c, b) ∧ entry w c b = strandPerm (w.take c) ((strandPerm w ^ z) (f i)) ∧
        depth w f i u = ((2 * (w.length : ℤ) * z + 2 * (c : ℕ) + 1 : ℤ) : ℝ)) ∨
      ∃ j, r = Sum.inl j ∧ c.val + 1 = w.length ∧
        meetPosition hn j = strandPerm w ((strandPerm w ^ z) (f i)) ∧
        depth w f i u = ((2 * (w.length : ℤ) * z + 2 * (c : ℕ) + 2 : ℤ) : ℝ) := by
  obtain ⟨z', hz', hκ'⟩ := hp.exists_depth hL hr
  rw [hz'] at hlt hle ⊢
  have h1 : 2 * (w.length : ℤ) * z + 2 * (c : ℕ) < 2 * (w.length : ℤ) * z' + nodeDepth r := by
    exact_mod_cast hlt
  have h2 : 2 * (w.length : ℤ) * z' + nodeDepth r ≤ 2 * (w.length : ℤ) * z + 2 * (c : ℕ) + 2 := by
    exact_mod_cast hle
  have hc := c.isLt
  rcases r with j | ⟨c', b⟩
  · simp only [nodeDepth, add_zero] at h1 h2 ⊢
    obtain rfl : z' = z + 1 := by
      have e1 : z < z' := by nlinarith
      have e2 : z' < z + 2 := by
        by_contra hge
        nlinarith [not_lt.1 hge]
      omega
    have hcL : c.val + 1 = w.length := by
      have h3 : 2 * (w.length : ℤ) ≤ 2 * (c : ℕ) + 2 := by linarith
      omega
    refine Or.inr ⟨j, rfl, hcL, ?_, ?_⟩
    · rw [nodeStrand] at hκ'
      rw [← hκ', add_comm z 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    · have hcL' : (w.length : ℤ) = (c : ℕ) + 1 := by exact_mod_cast hcL.symm
      have h4 : 2 * (w.length : ℤ) * (z + 1) = 2 * (w.length : ℤ) * z + 2 * (c : ℕ) + 2 := by
        linear_combination 2 * hcL'
      exact_mod_cast h4
  · simp only [nodeDepth] at h1 h2 ⊢
    have hc' := c'.isLt
    obtain rfl : z' = z := by
      have e1 : z' < z + 1 := by
        by_contra hge
        nlinarith [not_lt.1 hge]
      have e2 : z < z' + 1 := by
        by_contra hge
        nlinarith [not_lt.1 hge]
      omega
    obtain rfl : c' = c := Fin.ext (by omega)
    refine Or.inl ⟨b, rfl, ?_, by push_cast; ring⟩
    rw [nodeStrand] at hκ'
    rw [hκ', Equiv.apply_symm_apply]

/-- What is known of a point reached along the segment of a node. -/
structure IsReachedAt (p : Node n w.length → Fin l × ℝ) (q : Node n w.length) (x : Point w)
    (s : ℝ) : Prop where
  le : (p q).2 ≤ s
  lt : x.1 ≠ 0 → (p q).2 < s
  lies : ∃ z : ℤ, depth w f (p q).1 s = ((2 * (w.length : ℤ) * z + 2 * (x.1 : ℕ) : ℤ) : ℝ) ∧
    strandPerm (w.take x.1) ((strandPerm w ^ z) (f (p q).1)) = x.2
  free : ∀ r u, u ∈ Ioc (p q).2 s → SamePoint (period l) (p r) ((p q).1, u) →
    u = s ∧ x.1 = Fin.last w.length ∧ (x.2 : ℕ) < n

/-- The start of a segment is reached. -/
theorem exists_isReachedAt_outPoint (hL : 0 < w.length) {p : Node n w.length → Fin l × ℝ}
    (hp : IsNodeParam w hn f p) (q : Node n w.length) :
    ∃ s, IsReachedAt (f := f) p q (outPoint w hn q) s := by
  obtain ⟨z, hz, hκ⟩ := hp.exists_depth hL (SamePoint.refl _ (p q))
  rcases q with j | ⟨c, b⟩
  · refine ⟨_, le_rfl, fun h => absurd rfl h, ⟨z, ?_, ?_⟩, fun r u hu => absurd hu.2 hu.1.not_ge⟩
    · simpa [outPoint, nodeDepth] using hz
    · simpa [outPoint, nodeStrand, strandPerm_nil] using hκ
  · set q : Node n w.length := Sum.inr (c, b)
    set i := (p q).1
    set κ := (strandPerm w ^ z) (f i) with hκdef
    have hcs : strandPerm (w.take c) κ = entry w c b := by
      rw [hκ]
      simp [q, nodeStrand]
    obtain ⟨s, hs⟩ := exists_depth_eq (f := f) hL i
      ((2 * (w.length : ℤ) * z + 2 * (c : ℕ) + 2 : ℤ) : ℝ)
    have hlt : (p q).2 < s := (depth_strictMono hL i).lt_iff_lt.1 (by
      rw [hs, hz]
      simp only [q, nodeDepth]
      push_cast
      linarith)
    refine ⟨s, hlt.le, fun _ => hlt, ⟨z, ?_, strandPerm_take_succ_entry c b hcs⟩,
      fun r u hu hr => ?_⟩
    · rw [hs]
      simp only [q, outPoint, Fin.val_succ]
      push_cast
      ring
    · have h1 := depth_strictMono (f := f) hL i hu.1
      rw [hz] at h1
      rcases node_after_level hL hp c hr ((by simp [q, nodeDepth] :
          ((2 * (w.length : ℤ) * z + 2 * (c : ℕ) : ℤ) : ℝ) <
            ((2 * (w.length : ℤ) * z + nodeDepth q : ℤ) : ℝ)).trans h1)
        (hs ▸ (depth_strictMono hL i).monotone hu.2) with
        ⟨b', -, -, he⟩ | ⟨j, -, hc1, hj, he⟩
      · rw [he] at h1
        simp [q, nodeDepth, add_assoc] at h1
      · refine ⟨(depth_strictMono hL i).injective (he.trans hs.symm),
          Fin.ext (by simpa [q, outPoint] using hc1), ?_⟩
        show (entry w c (!b) : ℕ) < n
        rw [← strandPerm_take_succ_entry c b hcs, hc1, List.take_length, ← hj]
        exact meetPosition_lt j

/-- A step along a segment keeps it free of nodes. -/
theorem IsReachedAt.step (hL : 0 < w.length) {p : Node n w.length → Fin l × ℝ}
    (hp : IsNodeParam w hn f p) {q : Node n w.length} {x y : Point w} {s : ℝ}
    (h : IsReachedAt (f := f) p q x s) (hxy : Step w n x y) :
    ∃ s', IsReachedAt (f := f) p q y s' := by
  cases hxy with
  | closing k hk =>
    refine ⟨s, h.le, fun h0 => absurd rfl h0, ?_, fun r u hu hr => ?_⟩
    · obtain ⟨z, hz, hk'⟩ := h.lies
      refine ⟨z + 1, hz.trans ?_, ?_⟩
      · simp only [Fin.val_last, Fin.val_zero]
        push_cast
        ring
      · simp only [Fin.val_last, List.take_length] at hk'
        simpa [strandPerm_nil, add_comm z 1, zpow_add] using hk'
    · exact absurd (h.free r u hu hr).2.2 (not_lt.2 hk)
  | vertical t k hlo hhi =>
    obtain ⟨z, hz, hk'⟩ := h.lies
    simp only [Fin.val_castSucc] at hz hk'
    set i := (p q).1
    have hk'' := strandPerm_take_succ_other t hk' hlo hhi
    obtain ⟨s', hs'⟩ := exists_depth_eq (f := f) hL i
      ((2 * (w.length : ℤ) * z + 2 * (t : ℕ) + 2 : ℤ) : ℝ)
    have hlt : s < s' := (depth_strictMono hL i).lt_iff_lt.1 (by rw [hs', hz]; simp)
    refine ⟨s', h.le.trans hlt.le, fun _ => h.le.trans_lt hlt, ⟨z, ?_, hk''⟩, fun r u hu hr => ?_⟩
    · rw [hs']
      simp only [Fin.val_succ]
      push_cast
      ring
    · rcases le_or_gt u s with hus | hsu
      · exact absurd (h.free r u ⟨hu.1, hus⟩ hr).2.1 (Fin.castSucc_lt_last t).ne
      rcases node_after_level hL hp t hr (hz ▸ depth_strictMono hL i hsu)
        (hs' ▸ (depth_strictMono hL i).monotone hu.2) with ⟨b, -, hb, -⟩ | ⟨j, -, hc1, hj, he⟩
      · rw [hk'] at hb
        rcases entry_eq t b with e | e
        · exact absurd (hb.symm.trans e) hlo
        · exact absurd (hb.symm.trans e) hhi
      · refine ⟨(depth_strictMono hL i).injective (he.trans hs'.symm),
          Fin.ext (by simpa using hc1), ?_⟩
        rw [hc1, List.take_length, ← hj] at hk''
        exact hk'' ▸ meetPosition_lt (hn := hn) j

/-- **The code of a word follows its closed braid.** -/
theorem isNextPassage_succ (hC : IsClosedBraidFrom w f C) {p : Node n w.length → Fin l × ℝ}
    (hp : IsNodeParam w hn f p) {S : StrandCode n w.length} (hS : IsWordCode w hn S)
    (q : Node n w.length) : IsNextPassage (period l) p q (S.succ q) := by
  rcases Nat.eq_zero_or_pos w.length with hL | hL
  · -- without letters every meeting follows itself
    have hno : ∀ r : Node n w.length, ∃ j, r = Sum.inl j := fun r => by
      rcases r with j | ⟨c, b⟩
      · exact ⟨j, rfl⟩
      · exact absurd c.isLt (by omega)
    obtain ⟨j, rfl⟩ := hno q
    have hsucc : S.succ (Sum.inl j) = Sum.inl j := by
      refine eq_of_steps_inPoint (hS.steps _) ?_
      rw [show inPoint w hn (Sum.inl j : Node n w.length) = outPoint w hn (Sum.inl j) from
        Prod.ext (Fin.ext (by simp [inPoint, outPoint, hL])) rfl]
    rw [hsucc]
    have hd1 : ∀ i, speed w f i = 1 := fun i => by
      simp [speed, List.eq_nil_of_length_eq_zero hL, strandPerm_nil]
    obtain ⟨z, hz, -⟩ := hp (Sum.inl j)
    refine ⟨rfl, 1, by simp [period, Real.pi_pos], by simp [period], fun r k hr hk => ?_⟩
    obtain ⟨j', rfl⟩ := hno r
    obtain ⟨z', hz', -⟩ := hp (Sum.inl j')
    simp only [hd1, one_mul, nodeFraction, add_zero, period] at hz hz' hk
    rw [hz, hz'] at hk
    have hpi := Real.two_pi_pos
    have h1 : (z : ℝ) < z' + k := by nlinarith [hk.1]
    have h2 : (z' : ℝ) + k < z + 1 := by push_cast at hk; nlinarith [hk.2]
    have h1' : z < z' + k := by exact_mod_cast h1
    have h2' : z' + k < z + 1 := by exact_mod_cast h2
    omega
  have hreach : ∀ x, Steps w n (outPoint w hn q) x → ∃ s, IsReachedAt (f := f) p q x s := by
    intro x hx
    induction hx with
    | refl => exact exists_isReachedAt_outPoint hL hp q
    | tail _ hstep ih =>
      obtain ⟨s, hs⟩ := ih
      exact hs.step hL hp hstep
  obtain ⟨s, hs⟩ := hreach _ (hS.steps q)
  set i := (p q).1
  obtain ⟨u, hu, hsu, hfree⟩ : ∃ u, (p q).2 < u ∧ SamePoint (period l) (p (S.succ q)) (i, u) ∧
      ∀ r v, v ∈ Ioo (p q).2 u → ¬ SamePoint (period l) (p r) (i, v) := by
    obtain ⟨z, hz, hk⟩ := hs.lies
    rcases hq'' : S.succ q with j | ⟨c, b⟩ <;> rw [hq''] at hs hz hk
    · simp only [inPoint, Fin.val_last, List.take_length] at hk hz
      refine ⟨s, hs.lt ?_, hp.samePoint hC ?_, fun r v hv hr =>
        hv.2.ne (hs.free r v (Ioo_subset_Ioc_self hv) hr).1⟩
      · simp [inPoint, Fin.ext_iff, hL.ne']
      · refine (lies_iff_depth hL (nodeFraction_mul hL _)).2 ⟨z + 1, hz.trans ?_, ?_⟩
        · simp only [nodeDepth]
          push_cast
          ring
        · rw [add_comm z 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hk]
          rfl
    · simp only [inPoint, Fin.val_castSucc] at hk hz
      obtain ⟨u, hu⟩ := exists_depth_eq (f := f) hL i
        ((2 * (w.length : ℤ) * z + 2 * (c : ℕ) + 1 : ℤ) : ℝ)
      have hlt : s < u := (depth_strictMono hL i).lt_iff_lt.1 (by rw [hu, hz]; simp)
      refine ⟨u, hs.le.trans_lt hlt, hp.samePoint hC ?_, fun r v hv hr => ?_⟩
      · refine (lies_iff_depth hL (nodeFraction_mul hL _)).2 ⟨z, hu.trans ?_, ?_⟩
        · simp only [nodeDepth]
          push_cast
          ring
        · simp [nodeStrand, ← hk, i]
      · rcases le_or_gt v s with hvs | hsv
        · exact absurd (hs.free r v ⟨hv.1, hvs⟩ hr).2.1 (Fin.castSucc_lt_last c).ne
        have hv2 := hu ▸ depth_strictMono hL i hv.2
        rcases node_after_level hL hp c hr (hz ▸ depth_strictMono hL i hsv)
          (hv2.le.trans (by push_cast; linarith)) with ⟨_, -, -, he⟩ | ⟨_, -, -, -, he⟩
        · exact hv2.ne he
        · rw [he] at hv2
          push_cast at hv2
          linarith
  obtain ⟨hi : (p (S.succ q)).1 = i, k, hk : u = _⟩ := hsu
  rw [hi] at hk
  refine ⟨hi, k, hk ▸ hu, ?_, fun r j hr hj => ?_⟩
  · rw [← hk]
    by_contra hgt
    exact hfree q ((p q).2 + period l i) ⟨by linarith [show (0 : ℝ) < period l i from
      Real.two_pi_pos], not_le.1 hgt⟩ ⟨rfl, 1, by simp [period]⟩
  · exact hfree r ((p r).2 + j * period l i) (by rwa [hk]) ⟨hr, j, by rw [hr]⟩

end FloerLinks.GrigsbyNi.Braided
