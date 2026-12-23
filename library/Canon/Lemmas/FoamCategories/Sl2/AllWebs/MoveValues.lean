/-
Elementary foams in closed webs and their values between all webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.PlanePairs
import Canon.Lemmas.FoamCategories.Sl2.Webs.MoveOperators

/-!
# Elementary foams in closed webs as foams between all webs

The pair of heights of a closed web that is seen near a square colours the web in the square.
Elementary foams in the square act on it as on the colouring.

* `FoamCat.Sl2.AllWebs.IsSeen`: a pair of heights that is seen in a closed web.
* `FoamCat.Sl2.AllWebs.IsSeen.isTame_iff`, `FoamCat.Sl2.AllWebs.IsSeen.specialValue_stepWeight`: the
  membranes there, and their weights.
* `FoamCat.Sl2.AllWebs.Represents`: combinations of foams that act like those in closed webs.
* `FoamCat.Sl2.AllWebs.IsWord.exists_membrane`, `FoamCat.Sl2.AllWebs.IsWord.exists_dot`: elementary
  foams in closed webs are foams between words of rows.
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {N : ℕ} {W W' W'' : ℤ × ℤ → ℤ}
  {b : Fin 2 → ℤ × ℤ → ℤ} {b₀ : Fin 2 → ℤ × ℤ →₀ ℤ} {q : ℤ × ℤ} {ε : ℤ} {S : Finset (Fin 2)}

/-! ### Pairs that are seen in a closed web -/

/-- The pair `b` is the pair `b₀` of heights of a closed web where it is seen in a square, up to a
constant, which is even for the second pigment. -/
def IsSeen (N : ℕ) (b : Fin 2 → ℤ × ℤ → ℤ) (b₀ : Fin 2 → ℤ × ℤ →₀ ℤ) : Prop :=
  ∃ d : Fin 2 → ℤ, Even (d 1) ∧ ∀ x, ∀ q ∈ box (N + 1), b x q = d x + b₀ x q

/-- Both pairs change in the same way. -/
theorem IsSeen.add (h : IsSeen N b b₀) (δ : Fin 2 → ℤ × ℤ →₀ ℤ) :
    IsSeen N (fun x q => b x q + δ x q) (b₀ + δ) := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, fun x q hq => ?_⟩
  rw [Pi.add_apply, Finsupp.add_apply, ← add_assoc, ← h x q hq]

/-- The change of a colouring at a membrane is that of a pair in a closed web. -/
theorem raiseAt_eq_add : raiseAt b q ε S =
    fun x z => b x z + single q (if x ∈ S then ε else 0) z := by
  funext x z
  rw [raiseAt, Finsupp.single_apply]
  by_cases hz : q = z
  · simp [hz]
  · simp [hz, Ne.symm hz]

/-- A membrane in the closed web. -/
theorem IsSeen.raise (h : IsSeen N b b₀) : IsSeen N (raiseAt b q ε S) (raisePair q ε S b₀) :=
  raiseAt_eq_add (b := b) ▸ h.add _

/-- Which pairs colour a web round a brick is seen in the closed web. -/
theorem IsSeen.isTame_iff (h : IsSeen N b b₀) (hq : q ∈ box N) : IsTame q b₀ ↔ IsTameAt q b := by
  obtain ⟨d, -, h⟩ := h
  have hs : ∀ s x, leftBrick s = q ∨ rightBrick s = q →
      (jump (b₀ x) s = 0 ∨ jump (b₀ x) s = (jump (∑ y, b₀ y) s).sign ↔
        Follows (b x (leftBrick s) - b x (rightBrick s))
          (∑ y, b y (leftBrick s) - ∑ y, b y (rightBrick s))) := fun s x hs => by
    obtain ⟨hl, hr⟩ := bricks_mem_box hq hs
    simp only [jump_sum, ← Finset.sum_sub_distrib, h _ _ hl, h _ _ hr, add_sub_add_left_eq_sub]
    rfl
  constructor
  · intro hb x p hp
    by_cases hpq : p = q
    · exact .inl (by rw [hpq, sub_self])
    obtain ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hp.exists_segment hpq
    · exact (hs s x (.inr rfl)).1 (hb s (.inr rfl) x)
    · simpa using ((hs s x (.inl rfl)).1 (hb s (.inl rfl) x)).neg
  · intro hb s hsq x
    rw [hs s x hsq]
    have hn := isNearBrick_of_segment s
    rcases hsq with rfl | rfl
    · simpa using (hb x (rightBrick s) (by simp only [IsNearBrick] at hn ⊢; omega)).neg
    · exact hb x _ hn

/-- The weight of a membrane is seen in the closed web. -/
theorem IsSeen.specialValue_stepWeight (hφ : φ (X 0) ≠ φ (X 1)) (h : IsSeen N b b₀)
    (hq : q ∈ box N) : specialValue φ (stepWeight q b₀ (raisePair q ε S b₀)) =
      weightAt (fun x => φ (X x)) b q ε S := by
  obtain ⟨d, ⟨e, he⟩, h⟩ := h
  have hn := hexNeighbour_mem_box hq
  have hq' := box_subset_box_succ N hq
  have hne : ∀ k, hexNeighbour q k ≠ q := fun k => by
    fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
  have hring : ∀ x k, ring (fun i => b x (i, q.2 - 1)) (fun i => b x (i, q.2))
      (fun i => b x (i, q.2 + 1)) q.1 k = b x (hexNeighbour q k) := fun x k => by
    fin_cases k <;> rfl
  have hb : ∀ x, ∀ q ∈ box (N + 1), b₀ x q = b x q + -d x := fun x q hq => by rw [h x q hq]; ring
  have he' : -d 1 = 2 * -e := by rw [he]; ring
  have hr : ∀ x, raisePair q ε S b₀ x q =
      AllWebs.raise (fun p i => b p (i, q.2)) q.1 ε S x q.1 + -d x := fun x => by
    rw [raisePair, Finsupp.add_apply, Finsupp.single_eq_same, hb x q hq', AllWebs.raise]
    simp only [and_true]
    ring
  exact Brick.specialValue_stepWeight hφ
    (fun x k => by rw [raisePair, Finsupp.add_apply, Finsupp.single_eq_of_ne (hne k), add_zero])
    (fun k => (hb 0 _ (hn k)).trans (by rw [← hring]))
    (fun k => (hb 1 _ (hn k)).trans (by rw [← hring, he']))
    (hb 0 q hq') ((hb 1 q hq').trans (by rw [he'])) (hr 0) ((hr 1).trans (by rw [he']))

/-! ### Combinations of foams -/

/-- The levels near a square. -/
abbrev levels (N : ℕ) (b : Fin 2 → ℤ × ℤ → ℤ) : List Pair := pairs b (-(N + 1)) (2 * N + 3)

/-- The combination `σ` of foams from the web `W` to the web `W'` acts on colourings as the
combination `F` acts on the pairs of heights of closed webs in which they are seen: for functions `v`
and `w` on pairs and on colourings that agree, the values agree. -/
def Represents (φ : MvPolynomial (Fin 2) ℤ →+* K) (N : ℕ) (W W' : ℤ × ℤ → ℤ)
    (F : FreeAlgebra (SymPoly 2 ℤ) Move) (σ : Cell) : Prop :=
  ∀ (b : Fin 2 → ℤ × ℤ → ℤ) (b₀ : Fin 2 → ℤ × ℤ →₀ ℤ), Colours W b → IsSeen N b b₀ →
    ∀ (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (w : List Pair → K),
      (∀ δ : Fin 2 → ℤ × ℤ →₀ ℤ, Colours W' (fun x q => b x q + δ x q) →
        v (b₀ + δ) = w (levels N fun x q => b x q + δ x q)) →
      moveHom φ F v b₀ = Finsupp.linearCombination K w
        (evaluation (fun x => φ (X x)) σ (single (levels N b) 1))

variable {F G : FreeAlgebra (SymPoly 2 ℤ) Move} {σ τ : Cell}

/-- The evaluation of a sum. -/
theorem evaluation_add (x : Fin 2 → K) (σ τ : Cell) :
    evaluation x (σ + τ) = evaluation x σ + evaluation x τ :=
  map_add (pathOp ℤ fun g : Gen => value x g.1.2.2.2) σ τ

/-- The evaluation of a multiple. -/
theorem evaluation_zsmul (x : Fin 2 → K) (n : ℤ) (σ : Cell) :
    evaluation x (n • σ) = n • evaluation x σ :=
  map_smul (pathOp ℤ fun g : Gen => value x g.1.2.2.2) n σ

/-- Composites. -/
theorem Represents.mul (h : Represents φ N W W' F σ) (h' : Represents φ N W' W'' G τ) :
    Represents φ N W W'' (F * G) (σ * τ) := by
  intro b b₀ hb hs v w hvw
  rw [map_mul, Module.End.mul_apply, evaluation_mul, LinearMap.comp_apply,
    h b b₀ hb hs (moveHom φ G v) (fun s => Finsupp.linearCombination K w
      (evaluation (fun x => φ (X x)) τ (single s 1))) fun δ hδ => ?_]
  · generalize evaluation (fun x => φ (X x)) σ (single (levels N b) 1) = c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' h h' => simp only [map_add, h, h']
    | single s k =>
      have e : single s k = k • single s (1 : K) := by simp
      rw [Finsupp.linearCombination_single, e, map_smul, map_smul]
  · refine h' _ _ hδ (hs.add δ) v w fun δ' hδ' => ?_
    have := hvw (δ + δ') (by simpa [add_assoc] using hδ')
    simpa [add_assoc] using this

/-- Nothing happens. -/
theorem represents_one : Represents φ N W W 1 1 := by
  intro b b₀ hb hs v w hvw
  have := hvw 0 (by simpa using hb)
  simpa [evaluation] using this

/-- Sums. -/
theorem Represents.add (h : Represents φ N W W' F σ) (h' : Represents φ N W W' G τ) :
    Represents φ N W W' (F + G) (σ + τ) := by
  intro b b₀ hb hs v w hvw
  rw [map_add, LinearMap.add_apply, Pi.add_apply, h b b₀ hb hs v w hvw, h' b b₀ hb hs v w hvw,
    evaluation_add, LinearMap.add_apply, map_add]

/-- Zero. -/
theorem represents_zero : Represents φ N W W' 0 0 := by
  intro b b₀ hb hs v w hvw
  simp [evaluation]

/-- Multiples. -/
theorem Represents.zsmul (h : Represents φ N W W' F σ) (n : ℤ) :
    Represents φ N W W' (n • F) (n • σ) := by
  intro b b₀ hb hs v w hvw
  rw [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, h b b₀ hb hs v w hvw,
    evaluation_zsmul, LinearMap.smul_apply, map_zsmul]

/-! ### Single foams -/

/-- The word `w` over the level `z` is the web `W` near a square. -/
structure IsWord (N : ℕ) (W : ℤ × ℤ → ℤ) (z : Option Level) (w : List Row) : Prop where
  /-- The rows of the web. -/
  hasRows : HasRows W (-(N + 1)) w
  /-- The number of rows. -/
  length_eq : w.length = 2 * N + 2
  /-- The lowest level. -/
  level_eq : z = some fun i => W (i, N + 1)

variable {z : Option Level} {w : List Row}

/-- The levels of a word of rows. -/
theorem HasRows.eq_of_wordAct {a : ℤ} {u : List Row} (h : HasRows W a u) {l : Level}
    (hl : wordAct Row.act u (some fun i => W (i, a + u.length)) = some l) :
    l = fun i => W (i, a) := by
  induction u generalizing a l with
  | nil => simpa using hl.symm
  | cons r u ih =>
    obtain ⟨h₁, h₂⟩ := h
    have e : (fun i => W (i, a + (r :: u).length)) = fun i => W (i, a + 1 + u.length) := by
      funext i
      rw [List.length_cons]
      push_cast
      rw [add_assoc, add_comm 1]
    rw [wordAct_cons, e] at hl
    rcases h : wordAct Row.act u (some fun i => W (i, a + 1 + u.length)) with _ | l'
    · simp [h, Row.act] at hl
    · rw [h, Row.act] at hl
      split_ifs at hl
      obtain rfl := Option.some.inj hl
      funext i
      rw [ih h₂ h, h₁]

/-- A word is cut at a level. -/
theorem IsWord.exists_append (h : IsWord N W z w) {n : ℕ} (hn : n ≤ 2 * N + 2) :
    ∃ u v, w = u ++ v ∧ u.length = n ∧ u.length + v.length = 2 * N + 2 :=
  ⟨w.take n, w.drop n, (List.take_append_drop n w).symm, by simp [h.length_eq, hn],
    by simp [h.length_eq]; omega⟩

/-- The level below a part of a word. -/
theorem IsWord.hasRows_right {u v : List Row} (h : IsWord N W z (u ++ v)) :
    HasRows W (u.length - (N + 1)) v ∧
      z = some fun i => W (i, (u.length - (N + 1) : ℤ) + v.length) := by
  have hlen := h.length_eq
  rw [List.length_append] at hlen
  refine ⟨by simpa [sub_eq_neg_add] using (hasRows_append.1 h.hasRows).2, ?_⟩
  rw [h.level_eq]
  refine congrArg some (funext fun i => congrArg W (Prod.ext rfl ?_))
  dsimp only
  omega

/-- The sides of a brick seen in the closed web. -/
theorem IsSeen.jump_eq_zero_iff (h : IsSeen N b b₀) {s : Segment} (hl : leftBrick s ∈ box (N + 1))
    (hr : rightBrick s ∈ box (N + 1)) (x : Fin 2) :
    jump (b₀ x) s = 0 ↔ b x (leftBrick s) = b x (rightBrick s) := by
  obtain ⟨d, -, h⟩ := h
  rw [jump, h x _ hl, h x _ hr, sub_eq_zero, add_right_inj]

/-- **A membrane** acts as in closed webs. -/
theorem represents_membrane (hφ : φ (X 0) ≠ φ (X 1)) {u v : List Row} {r' r : Row} {i c : ℤ}
    (hw : IsWord N W z (u ++ [r', r] ++ v)) (hq : q = (i, (u.length : ℤ) - N)) (hqN : q ∈ box N)
    (hc : c.natAbs = 1 ∨ c.natAbs = 2) :
    Represents φ N W (fun p => W p + if p = q then c else 0)
      (FreeAlgebra.ι (SymPoly 2 ℤ) (.membrane q c)) (foamCell z u (.membrane r' r i c) v) := by
  classical
  intro b b₀ hb hs v' w hvw
  have hlen := hw.length_eq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  obtain ⟨hv, hz⟩ := hw.hasRows_right
  have hv' := hv.wordAct_eq hb.isPlaneWeb
  rw [← hz] at hv'
  have hq' : q = (i, -(N + 1 : ℤ) + u.length + 1) := by
    rw [hq]
    congr 1
    ring
  rw [moveHom_ι, evaluation_membrane _ hb hw.hasRows (by
    rw [hv']
    refine congrArg some (funext fun i => congrArg W (Prod.ext rfl ?_))
    simp only [List.length_append, List.length_cons, List.length_nil]
    push_cast
    ring) hc hq' (by omega), map_sum]
  simp only [moveOp, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hiff := (hs.raise (q := q) (ε := c.sign) (S := S)).isTame_iff hqN
  by_cases h : S.card = c.natAbs ∧ IsTameAt q (raiseAt b q c.sign S)
  · rw [if_pos ⟨h.1, hiff.2 h.2⟩, if_pos h, Finsupp.linearCombination_single,
      hs.specialValue_stepWeight hφ hqN, smul_eq_mul]
    have := hvw (fun x => single q (if x ∈ S then c.sign else 0)) (by
      rw [← raiseAt_eq_add]
      exact hb.raiseAt (by rw [h.1, mul_comm, Int.sign_mul_natAbs]) h.2)
    rw [← raiseAt_eq_add] at this
    exact congrArg _ this
  · rw [if_neg fun h' => h ⟨h'.1, hiff.1 h'.2⟩, if_neg h, map_zero]

/-- A combination that multiplies every colouring by a number acts as a dot with this value. -/
theorem represents_dot {s : Segment} (hl : leftBrick s ∈ box N) (hr : rightBrick s ∈ box N)
    (h : ∀ b, Colours W b → evaluation (fun x => φ (X x)) σ (single (levels N b) 1) =
      (∑ x, if b x (leftBrick s) = b x (rightBrick s) then 0 else φ (X x)) •
        single (levels N b) 1) :
    Represents φ N W W (FreeAlgebra.ι (SymPoly 2 ℤ) (.dot s)) σ := by
  intro b b₀ hb hs v w hvw
  have := hvw 0 (by simpa using hb)
  rw [moveHom_ι, moveOp_dot_apply, h b hb, map_smul, Finsupp.linearCombination_single, one_smul,
    smul_eq_mul]
  simp only [hs.jump_eq_zero_iff (box_subset_box_succ N hl) (box_subset_box_succ N hr)]
  simpa using Or.inl this

/-- **Dots** act as in closed webs. -/
theorem IsWord.exists_dot (hx : φ (X 0) + φ (X 1) = 0) (hw : IsWord N W z w) {s : Segment}
    (hl : leftBrick s ∈ box N) (hr : rightBrick s ∈ box N) :
    ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w w,
      σ ∈ PreCell.homogeneousPart ℤ Gen.degree 2 ∧
        Represents φ N W W (FreeAlgebra.ι (SymPoly 2 ℤ) (.dot s)) σ := by
  have key : ∀ {u v : List Row} {j : ℤ} {b : Fin 2 → ℤ × ℤ → ℤ}, IsWord N W z (u ++ v) →
      Colours W b → j = -(N + 1 : ℤ) + u.length → wordAct Row.act v z = some fun i => W (i, j) := by
    intro u v j b hw hb hj
    obtain ⟨hv, hz⟩ := hw.hasRows_right
    rw [hz, hv.wordAct_eq hb.isPlaneWeb]
    refine congrArg some (funext fun i => congrArg W (Prod.ext rfl ?_))
    dsimp only
    omega
  have hN := abs_le.1 hr.2
  obtain ⟨⟨i, j⟩, k⟩ := s
  by_cases hk : k = 1
  · -- a dot on a level
    subst hk
    simp only [rightBrick] at hN
    obtain ⟨u, v, rfl, hu, huv⟩ := hw.exists_append (n := (j + (N + 1)).toNat) (by omega)
    have hmem := foamCell_mem_cells (z := z) (k := ℤ) u (.dot i) v
    rw [List.append_nil] at hmem
    refine ⟨(-1 : ℤ) • foamCell z u (.dot i) v, Submodule.smul_mem _ _ hmem,
      Submodule.smul_mem _ _ (foamCell_mem_homogeneousPart fun _ _ => rfl),
      represents_dot hl hr fun b hb => ?_⟩
    have hj : j = -(N + 1 : ℤ) + u.length := by omega
    rw [evaluation_zsmul, LinearMap.smul_apply, evaluation_dot hx hb hj (key hw hb hj) (by omega),
      neg_smul, one_smul, neg_smul, neg_neg]
    simp only [leftBrick, rightBrick, eq_comm]
  · -- a dot between two levels
    obtain ⟨i', j', t, hij, hj'⟩ : ∃ (i' j' : ℤ) (t : Bool),
        (∀ b : ℤ × ℤ → ℤ, b (leftBrick ((i, j), k)) = b (rightBrick ((i, j), k)) ↔
          b (if t then i' + 1 else i', j') = b (i', j' + 1)) ∧ -N ≤ j' ∧ j' + 1 ≤ N := by
      have hN' := abs_le.1 hl.2
      fin_cases k
      · exact ⟨i, j - 1, false, fun b => by simp [leftBrick, rightBrick, eq_comm], by
          simp [leftBrick, rightBrick] at hN hN'; omega⟩
      · exact absurd rfl hk
      · exact ⟨i - 1, j, true, fun b => by simp [leftBrick, rightBrick, eq_comm], by
          simp [leftBrick, rightBrick] at hN hN'; omega⟩
    obtain ⟨u, v, rfl, hu, huv⟩ := hw.exists_append (n := (j' + (N + 1)).toNat) (by omega)
    obtain ⟨r, v, rfl⟩ : ∃ r v', v = r :: v' := List.exists_cons_of_length_pos (by omega)
    have e : u ++ r :: v = u ++ [r] ++ v := by simp
    rw [e] at hw ⊢
    rw [List.length_cons] at huv
    refine ⟨(-1 : ℤ) • foamCell z u (.rowDot r i' t) v,
      Submodule.smul_mem _ _ (foamCell_mem_cells u _ v),
      Submodule.smul_mem _ _ (foamCell_mem_homogeneousPart fun _ _ => rfl),
      represents_dot hl hr fun b hb => ?_⟩
    have hj : j' = -(N + 1 : ℤ) + u.length := by omega
    rw [evaluation_zsmul, LinearMap.smul_apply, evaluation_rowDot hx hb hw.hasRows hj
      (key hw hb (by rw [List.length_append, List.length_singleton]; push_cast; omega)) t (by omega),
      neg_smul, one_smul, neg_smul, neg_neg]
    simp only [hij]

/-- **Membranes** act as in closed webs. -/
theorem IsWord.exists_membrane (hφ : φ (X 0) ≠ φ (X 1)) (hw : IsWord N W z w) (hq : q ∈ box N) {c : ℤ}
    (hc : c.natAbs = 1 ∨ c.natAbs = 2) {H : ℤ × ℤ →₀ ℤ} {k : ℤ}
    (hH : ∀ p ∈ box (N + 1), H p = k + W p) :
    ∃ w' σ, IsWord N (fun p => W p + if p = q then c else 0) z w' ∧
      σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w w' ∧
      σ ∈ PreCell.homogeneousPart ℤ Gen.degree (if |c| = 1 then thinDegree H q else 0) ∧
      Represents φ N W (fun p => W p + if p = q then c else 0)
        (FreeAlgebra.ι (SymPoly 2 ℤ) (.membrane q c)) σ := by
  have hN := abs_le.1 hq.2
  obtain ⟨i, j⟩ := q
  dsimp only at hN
  obtain ⟨u, v, rfl, hu, huv⟩ := hw.exists_append (n := (j + N).toNat) (by omega)
  obtain ⟨r', v, rfl⟩ : ∃ r v', v = r :: v' := List.exists_cons_of_length_pos (by omega)
  rw [List.length_cons] at huv
  obtain ⟨r, v, rfl⟩ : ∃ r v', v = r :: v' := List.exists_cons_of_length_pos (by omega)
  rw [List.length_cons] at huv
  have e : u ++ r' :: r :: v = u ++ [r', r] ++ v := by simp
  rw [e] at hw ⊢
  have hj : -(N + 1 : ℤ) + u.length = j - 1 := by omega
  obtain ⟨h, hv⟩ := hasRows_append.1 hw.hasRows
  obtain ⟨hu', h₁, h₂, -⟩ := hasRows_append.1 h
  rw [hj] at h₁ h₂
  rw [sub_add_cancel] at h₁ h₂
  have hne : ∀ i' j', j' ≠ j → (W (i', j') + if (i', j') = (i, j) then c else 0) = W (i', j') :=
    fun i' j' h => by simp [h]
  refine ⟨u ++ [r' - single i c, r + single i c] ++ v, foamCell z u (.membrane r' r i c) v,
    ⟨?_, ?_, ?_⟩, foamCell_mem_cells u _ v, foamCell_mem_homogeneousPart fun l hl => ?_,
    represents_membrane hφ hw (by rw [hu]; simp; omega) hq hc⟩
  · refine hasRows_append.2 ⟨hasRows_append.2 ⟨hu'.congr fun i' j' _ h => hne i' j' (by omega),
      fun i' => ?_, fun i' => ?_, trivial⟩, ?_⟩
    · rw [hj, sub_add_cancel]
      beta_reduce
      rw [hne _ _ (by omega), h₁]
      rcases eq_or_ne i' i with rfl | hi
      · simp
      · simp [hi]
    · rw [hj, sub_add_cancel]
      beta_reduce
      rw [hne i' (j + 1) (by omega), h₂]
      rcases eq_or_ne i' i with rfl | hi
      · simp [add_assoc]
      · simp [hi]
    · simp only [List.length_append, List.length_cons, List.length_nil] at hv ⊢
      exact hv.congr fun i' j' h _ => hne i' j' (by push_cast at h; omega)
  · have := hw.length_eq
    simpa using this
  · rw [hw.level_eq]
    exact congrArg some (funext fun i' => (hne i' _ (by omega)).symm)
  · obtain ⟨hv', hz⟩ := hw.hasRows_right
    rw [hz] at hl
    obtain rfl : l = fun i => W (i, j + 1) := (hv'.eq_of_wordAct hl).trans
      (funext fun i => congrArg W (Prod.ext rfl (by simp; omega)))
    have hR : ∀ k, ring (fun j' => W (j', j + 1) + r j' + r' j') (fun j' => W (j', j + 1) + r j')
        (fun i => W (i, j + 1)) i k = W (hexNeighbour (i, j) k) := fun k => by
      fin_cases k <;> simp [ring, hexNeighbour, h₁, h₂]
    have hHR : ∀ k', H (hexNeighbour (i, j) k') = k + W (hexNeighbour (i, j) k') := fun k' =>
      hH _ (hexNeighbour_mem_box hq k')
    have habs : |c| = 1 ↔ c.natAbs = 1 := by rw [Int.abs_eq_natAbs]; norm_cast
    simp only [Piece.degree, hR, thinDegree, hHR, add_sub_add_left_eq_sub, habs]

end FoamCat.Sl2.AllWebs
