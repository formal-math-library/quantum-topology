/-
A web of a crossing cut at the two middle segments.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingRegular
import Canon.Lemmas.FoamCategories.Comparison.SplitTrace
import Canon.Lemmas.FoamCategories.Comparison.UnionAlphabet
import Canon.Lemmas.FoamCategories.CrossingLine.DualBases

/-!
# A web of a crossing cut at the middles

Cutting `Γ_t` at the middles of its sides leaves the polynomial ring in the bottom left corner,
the lower rung, the bottom half `m` of the right middle, the top left corner, the upper rung and
the top half `m'` of the right middle.  It is free with dual bases over the ring of the corners,
its rows are `e(TL + u) - e(BL + r)` and `e(m') - e(m)`, they form a regular sequence, and modulo
them it is the ring of the web modulo its rows.

## Main definitions

* `FoamCat.cutWeb`: the web of the two middles.
* `FoamCat.cutInclusion`: the corners in the cut web.
* `FoamCat.cutSegments`, `FoamCat.cutMerge`: between the rings of the two webs.

## Main results

* `FoamCat.isExact_cutWeb`, `FoamCat.sum_rowLeft_mul_rowRight_cutWeb`: exactness, potential.
* `FoamCat.hasDualBases_cutInclusion`: the trace.
* `FoamCat.exists_cutQuotientEquiv`: the two rings modulo the rows agree.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

/-- The colours of the segments of a cut web: bottom left, lower rung, bottom right middle, top
left, upper rung, top right middle. -/
def cutColour (a b : ℕ) (t : CrossingState a b) : Fin 6 → ℕ :=
  ![a, t.1, b - t.1, b, a + t.1 - b, b - t.1]

/-- The web `Γ_t` cut at the middles of its two sides. -/
def cutWeb (a b : ℕ) (t : CrossingState a b) : MarkedWeb (Fin 6) (cutColour a b t) where
  Inner := Fin 0
  colInner := Fin.elim0
  numVertices := 2
  outs := ![[Sum.inl 3, Sum.inl 4], [Sum.inl 5]]
  ins := ![[Sum.inl 0, Sum.inl 1], [Sum.inl 2]]
  outs_ne_nil v := by fin_cases v <;> simp
  ins_ne_nil v := by fin_cases v <;> simp
  balanced v := by
    have h₂ := t.2
    fin_cases v <;> simp [cutColour]
    omega
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim0
  boundary_mem b := by fin_cases b <;> simp

variable {a b : ℕ} (t : CrossingState a b)

/-- The segments of a cut web can be compared. -/
instance decidableEqCutSegment : DecidableEq (Fin 6 ⊕ (cutWeb a b t).Inner) :=
  inferInstanceAs (DecidableEq (Fin 6 ⊕ Fin 0))

variable (k : Type) [CommRing k]

/-- The variable of a segment of a cut web. -/
def cutPart (s : Fin 6) (i : Fin (cutColour a b t s)) : MvPolynomial (cutWeb a b t).Var k :=
  X ⟨Sum.inl s, i⟩

/-- The corners in a cut web: bottom left, `r + m`, top left, `u + m'`. -/
def cutCorner : ∀ c : Fin 4, Fin (cornerColour a b c) → MvPolynomial (cutWeb a b t).Var k :=
  Fin.cons (cutPart t k 0) <| Fin.cons (unionAlphabet _ (cutPart t k 1) (cutPart t k 2)) <|
    Fin.cons (cutPart t k 3) <| Fin.cons (unionAlphabet _ (cutPart t k 4) (cutPart t k 5))
      finZeroElim

/-- The ring of the corners in that of a cut web. -/
def cutInclusion :
    MvPolynomial (Σ c, Fin (cornerColour a b c)) k →ₐ[k] MvPolynomial (cutWeb a b t).Var k :=
  aeval fun x => cutCorner t k x.1 x.2

/-- The segments of `Γ_t` in the cut web: the middles are the bottom halves. -/
def cutSegment : ∀ s : Fin 4 ⊕ Fin 4,
    Fin ((crossingWeb a b t).colour s) → MvPolynomial (cutWeb a b t).Var k :=
  fun s => match s with
  | .inl c => cutCorner t k c
  | .inr j => Fin.cons (α := fun j : Fin 4 => Fin ((crossingWeb a b t).colour (Sum.inr j)) → _)
      (cutPart t k 1) (Fin.cons (unionAlphabet _ (cutPart t k 0) (cutPart t k 1))
        (Fin.cons (cutPart t k 2) (Fin.cons (cutPart t k 4) finZeroElim))) j

/-- The ring of `Γ_t` in that of the cut web. -/
def cutSegments :
    MvPolynomial (crossingWeb a b t).Var k →ₐ[k] MvPolynomial (cutWeb a b t).Var k :=
  aeval fun x => cutSegment t k x.1 x.2

/-- Where the segments of the cut web go. -/
def mergeVar : ∀ s : Fin 6, Fin (cutColour a b t s) → MvPolynomial (crossingWeb a b t).Var k :=
  Fin.cons (fun i => X ⟨Sum.inl (0 : Fin 4), i⟩) <|
    Fin.cons (fun i => X ⟨Sum.inr (0 : Fin 4), i⟩) <|
    Fin.cons (fun i => X ⟨Sum.inr (2 : Fin 4), i⟩) <|
    Fin.cons (fun i => X ⟨Sum.inl (2 : Fin 4), i⟩) <|
    Fin.cons (fun i => X ⟨Sum.inr (3 : Fin 4), i⟩) <|
    Fin.cons (fun i => X ⟨Sum.inr (2 : Fin 4), i⟩) finZeroElim

/-- The two halves of the right middle merged. -/
def cutMerge :
    MvPolynomial (cutWeb a b t).Var k →ₐ[k] MvPolynomial (crossingWeb a b t).Var k :=
  aeval fun x => Sum.rec (motive := fun s => Fin ((cutWeb a b t).colour s) → _) (mergeVar t k)
    (fun j => j.elim0) x.1 x.2

variable {k}

/-- A ring map kills the rows of a cut web exactly if it takes `BL + r` to `TL + u` and `m` to
`m'`. -/
theorem cut_map_rowRight_eq_zero_iff {A : Type*} [CommRing A]
    (φ : MvPolynomial (cutWeb a b t).Var k →+* A) :
    (∀ r, φ ((cutWeb a b t).rowRight k r) = 0) ↔
      alphabetPoly (φ ∘ cutPart t k 3) * alphabetPoly (φ ∘ cutPart t k 4) =
          alphabetPoly (φ ∘ cutPart t k 0) * alphabetPoly (φ ∘ cutPart t k 1) ∧
        alphabetPoly (φ ∘ cutPart t k 5) = alphabetPoly (φ ∘ cutPart t k 2) := by
  rw [MarkedWeb.map_rowRight_eq_zero_iff]
  have one : ∀ x : Fin 6, ((cutWeb a b t).unionPoly k [Sum.inl x]).map φ =
      alphabetPoly (φ ∘ cutPart t k x) := fun x =>
    (congrArg (Polynomial.map φ) ((cutWeb a b t).unionPoly_singleton k _)).trans
      (segmentPoly_map_eq φ _)
  have two : ∀ x y : Fin 6, ((cutWeb a b t).unionPoly k [Sum.inl x, Sum.inl y]).map φ =
      alphabetPoly (φ ∘ cutPart t k x) * alphabetPoly (φ ∘ cutPart t k y) := fun x y => by
    rw [(cutWeb a b t).unionPoly_pair, Polynomial.map_mul]
    exact congrArg₂ _ (segmentPoly_map_eq φ _) (segmentPoly_map_eq φ _)
  constructor
  · intro h
    exact ⟨(two _ _).symm.trans ((h (0 : Fin 2)).trans (two _ _)),
      (one _).symm.trans ((h (1 : Fin 2)).trans (one _))⟩
  · rintro ⟨h₀, h₁⟩
    show ∀ v : Fin 2, _
    intro v
    fin_cases v
    · exact (two _ _).trans (h₀.trans (two _ _).symm)
    · exact (one _).trans (h₁.trans (one _).symm)

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- Different segments have different variables. -/
theorem cutSegment_ne {s s' : Fin 6} (h : decide (s = s') = false) (v : (cutWeb a b t).Var)
    (e : v.1 = Sum.inl s) : v.1 ≠ Sum.inl s' :=
  fun e' => of_decide_eq_false h (Sum.inl_injective (e.symm.trans e'))

omit [CharZero K] in
/-- A segment outside two others has variables outside theirs. -/
theorem cutSegment_notMem {s s' s'' : Fin 6} (h : decide (s = s') = false)
    (h' : decide (s = s'') = false) (v : (cutWeb a b t).Var) (e : v.1 = Sum.inl s) :
    v.1 ∉ [Sum.inl s', Sum.inl s''] := fun hv =>
  (List.mem_cons.1 hv).elim (cutSegment_ne t h v e)
    fun e' => cutSegment_ne t h' v e (List.mem_singleton.1 e')

omit [CharZero K] in
/-- The differences at the two vertices of a cut web. -/
theorem vertexDifference_cutWeb :
    (cutWeb a b t).vertexDifference (RingHom.id (MvPolynomial (cutWeb a b t).Var K)) (0 : Fin 2) =
        (cutWeb a b t).unionPoly K [Sum.inl 3, Sum.inl 4] -
          (cutWeb a b t).unionPoly K [Sum.inl 0, Sum.inl 1] ∧
      (cutWeb a b t).vertexDifference (RingHom.id (MvPolynomial (cutWeb a b t).Var K))
          (1 : Fin 2) =
        segmentPoly (cutWeb a b t).colour K (Sum.inl 5) -
          segmentPoly (cutWeb a b t).colour K (Sum.inl 2) :=
  ⟨congrArg₂ (· - ·) Polynomial.map_id Polynomial.map_id,
    congrArg₂ (· - ·) (Polynomial.map_id.trans ((cutWeb a b t).unionPoly_singleton K _))
      (Polynomial.map_id.trans ((cutWeb a b t).unionPoly_singleton K _))⟩

omit [CharZero K] in
/-- The places of the two vertices of a cut web. -/
theorem cutPlace_lt : ∀ v : Fin 2,
    ((![1, 0] : Fin 2 → ℕ) v < (![1, 0] : Fin 2 → ℕ) 0 → v = 1) ∧
      ¬ (![1, 0] : Fin 2 → ℕ) v < (![1, 0] : Fin 2 → ℕ) 1 := by
  decide

/-- At the left middle the top left corner and the upper rung form a union. -/
theorem regularAt_cutLeft :
    (cutWeb a b t).RegularAt (RingHom.id (MvPolynomial (cutWeb a b t).Var K))
      (![1, 0] : Fin 2 → ℕ) (0 : Fin 2) := by
  have hG : (cutWeb a b t).rowsBefore (RingHom.id (MvPolynomial (cutWeb a b t).Var K))
      (![1, 0] : Fin 2 → ℕ) (0 : Fin 2) ⊆
      supported K {v : (cutWeb a b t).Var | v.1 ∉ [Sum.inl 3, Sum.inl 4]} := by
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain rfl := (cutPlace_lt v).1 hv
    rintro _ ⟨i, rfl⟩
    exact ElementarySyzygy.coeff_mem_of_mem_coeffSub ((vertexDifference_cutWeb (K := K) t).2 ▸
      sub_mem
      ((cutWeb a b t).segmentPoly_mem_coeffSub _ fun v => cutSegment_notMem t rfl rfl v)
      ((cutWeb a b t).segmentPoly_mem_coeffSub _ fun v => cutSegment_notMem t rfl rfl v)) _
  have hrow : (cutWeb a b t).vertexRow (RingHom.id (MvPolynomial (cutWeb a b t).Var K))
      (0 : Fin 2) = fun i : Fin ((cutWeb a b t).size (0 : Fin 2)) =>
        ((cutWeb a b t).unionPoly K [Sum.inl 3, Sum.inl 4] -
          (cutWeb a b t).unionPoly K [Sum.inl 0, Sum.inl 1]).coeff ((i : ℕ) + 1) := by
    funext i
    show Polynomial.coeff _ ((i : ℕ) + 1) = Polynomial.coeff _ ((i : ℕ) + 1)
    rw [(vertexDifference_cutWeb t).1]
  intro j q
  rw [hrow]
  refine (cutWeb a b t).mem_span_of_union (l := [Sum.inl 3, Sum.inl 4])
    (List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩)
    (m := (cutWeb a b t).size (0 : Fin 2)) rfl ((cutWeb a b t).coeff_zero_unionPoly K _) ?_ hG j q
  · exact absurd (Sum.inl_injective (List.mem_singleton.1 h)) (by decide)
  · rw [(cutWeb a b t).unionPoly_pair]
    exact mul_mem
      ((cutWeb a b t).segmentPoly_mem_coeffSub _ fun v => cutSegment_notMem t rfl rfl v)
      ((cutWeb a b t).segmentPoly_mem_coeffSub _ fun v => cutSegment_notMem t rfl rfl v)

omit [CharZero K] in
/-- At the right middle the upper half is linear. -/
theorem regularAt_cutRight :
    (cutWeb a b t).RegularAt (RingHom.id (MvPolynomial (cutWeb a b t).Var K))
      (![1, 0] : Fin 2 → ℕ) (1 : Fin 2) := by
  have hG : (cutWeb a b t).rowsBefore (RingHom.id (MvPolynomial (cutWeb a b t).Var K))
      (![1, 0] : Fin 2 → ℕ) (1 : Fin 2) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨v, hv, -⟩ := Set.mem_iUnion₂.1 hx
    exact (cutPlace_lt v).2 hv
  have hrow : (cutWeb a b t).vertexRow (RingHom.id (MvPolynomial (cutWeb a b t).Var K))
      (1 : Fin 2) = fun i : Fin ((cutWeb a b t).size (1 : Fin 2)) =>
        (segmentPoly (cutWeb a b t).colour K (Sum.inl 5) -
          segmentPoly (cutWeb a b t).colour K (Sum.inl 2)).coeff ((i : ℕ) + 1) := by
    funext i
    show Polynomial.coeff _ ((i : ℕ) + 1) = Polynomial.coeff _ ((i : ℕ) + 1)
    rw [(vertexDifference_cutWeb t).2]
  intro j q
  rw [hrow, hG]
  exact (cutWeb a b t).mem_span_of_segment (Sum.inl 5) (m := (cutWeb a b t).size (1 : Fin 2))
    (add_zero _) ((cutWeb a b t).segmentPoly_mem_coeffSub _ fun v => cutSegment_ne t rfl v)
    (Set.empty_subset _) j q

/-- **The rows of a cut web are regular.** -/
theorem isExact_cutWeb : Koszul.IsExact ((cutWeb a b t).rowRight K) := by
  refine (cutWeb a b t).isExact_of_vertices (RingHom.id _) (![1, 0] : Fin 2 → ℕ)
    (show Function.Injective (![1, 0] : Fin 2 → ℕ) by decide) ?_
  show ∀ v : Fin 2, _
  intro v
  fin_cases v
  · exact regularAt_cutLeft t
  · exact regularAt_cutRight t

omit [CharZero K] in
/-- A corner in a cut web. -/
theorem cutInclusion_X (c : Fin 4) (j : Fin (cornerColour a b c)) :
    cutInclusion t K (X ⟨c, j⟩) = cutCorner t K c j :=
  aeval_X _ _

omit [CharZero K] in
/-- The generating polynomial of a segment of `Γ_t` at values of its variables. -/
theorem crossingPoly_map {A : Type*} [CommRing A]
    (φ : MvPolynomial (crossingWeb a b t).Var K →+* A) (s : Fin 4 ⊕ Fin 4) :
    (crossingPoly K t s).map φ = alphabetPoly fun i => φ (X ⟨s, i⟩) :=
  segmentPoly_map_eq φ s

omit [CharZero K] in
/-- A union that is large enough has the product of the generating polynomials. -/
theorem alphabetPoly_unionAlphabet {A : Type*} [CommRing A] {p q m : ℕ} (u : Fin p → A)
    (w : Fin q → A) (h : p + q ≤ m) :
    alphabetPoly (unionAlphabet m u w) = alphabetPoly u * alphabetPoly w := by
  refine Polynomial.ext fun j => ?_
  rcases j with _ | j
  · rw [coeff_zero_alphabetPoly, Polynomial.mul_coeff_zero, coeff_zero_alphabetPoly,
      coeff_zero_alphabetPoly, one_mul]
  rw [coeff_succ_alphabetPoly]
  split_ifs with hj
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_alphabetPoly_le u)
        (natDegree_alphabetPoly_le w))) (by omega))).symm

omit [CharZero K] in
/-- The generating polynomial of a segment of a cut web. -/
theorem segmentPoly_cutPart (x : Fin 6) :
    segmentPoly (cutWeb a b t).colour K (Sum.inl x) = alphabetPoly (cutPart t K x) := by
  have h := segmentPoly_map_eq (col := (cutWeb a b t).colour) (RingHom.id _)
    (Sum.inl x : Fin 6 ⊕ (cutWeb a b t).Inner) (k := K)
  rwa [Polynomial.map_id] at h

omit [CharZero K] in
/-- The union of two segments of a cut web. -/
theorem coeff_unionPoly_cut {n : ℕ} (x y : Fin 6) (j : Fin n) :
    unionAlphabet n (cutPart t K x) (cutPart t K y) j =
      (cutWeb a b t).esymmUnion K [Sum.inl x, Sum.inl y] ((j : ℕ) + 1) := by
  rw [MarkedWeb.esymmUnion_eq, (cutWeb a b t).unionPoly_pair, unionAlphabet, segmentPoly_cutPart,
    segmentPoly_cutPart]

omit [CharZero K] in
/-- The rows of a cut web. -/
theorem rowRight_cutWeb :
    (∀ j : Fin ((cutWeb a b t).size (0 : Fin 2)),
      (cutWeb a b t).rowRight K ((cutWeb a b t).rowAt (0 : Fin 2) j) =
        unionAlphabet ((cutWeb a b t).size (0 : Fin 2)) (cutPart t K 3) (cutPart t K 4) j -
          unionAlphabet ((cutWeb a b t).size (0 : Fin 2)) (cutPart t K 0) (cutPart t K 1) j) ∧
      ∀ j : Fin ((cutWeb a b t).size (1 : Fin 2)),
        (cutWeb a b t).rowRight K ((cutWeb a b t).rowAt (1 : Fin 2) j) =
          cutPart t K 5 j - cutPart t K 2 j := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine ((cutWeb a b t).rowRight_rowAt (k := K) _ j).trans ?_
    rw [coeff_unionPoly_cut, coeff_unionPoly_cut, Polynomial.coeff_sub]
    rfl
  · have h : ∀ x, (cutWeb a b t).esymmUnion K [Sum.inl x] ((j : ℕ) + 1) =
        (alphabetPoly (cutPart t K x)).coeff ((j : ℕ) + 1) := fun x => by
      rw [MarkedWeb.esymmUnion_eq, (cutWeb a b t).unionPoly_singleton, segmentPoly_cutPart]
    refine ((cutWeb a b t).rowRight_rowAt (k := K) _ j).trans
      ((Polynomial.coeff_sub _ _ _).trans ((congrArg₂ (· - ·) (h 5) (h 2)).trans ?_))
    rw [coeff_succ_alphabetPoly, coeff_succ_alphabetPoly]
    exact congrArg₂ (· - ·) (dif_pos j.isLt) (dif_pos j.isLt)

/-- The power sums of the corners in a cut web. -/
theorem cutInclusion_cornerPower (N : ℕ) :
    cutInclusion t K (cornerPower a b K N 0) = (cutWeb a b t).segmentPower K N (Sum.inl 0) ∧
    cutInclusion t K (cornerPower a b K N 1) = (cutWeb a b t).segmentPower K N (Sum.inl 1) +
        (cutWeb a b t).segmentPower K N (Sum.inl 2) ∧
    cutInclusion t K (cornerPower a b K N 2) = (cutWeb a b t).segmentPower K N (Sum.inl 3) ∧
    cutInclusion t K (cornerPower a b K N 3) = (cutWeb a b t).segmentPower K N (Sum.inl 4) +
        (cutWeb a b t).segmentPower K N (Sum.inl 5) := by
  have h₁ : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  have h₂ := t.2
  have key : ∀ c, cutInclusion t K (cornerPower a b K N c) =
      aeval (cutCorner t K c) (powerSumInElementary K (cornerColour a b c) N) := fun c => by
    rw [cornerPower, ← AlgHom.comp_apply, comp_aeval]
    simp only [cutInclusion_X]
  have pair : ∀ (x y : Fin 6) (m : ℕ), x ≠ y → cutColour a b t x + cutColour a b t y = m →
      aeval (unionAlphabet m (cutPart t K x) (cutPart t K y)) (powerSumInElementary K m N) =
        (cutWeb a b t).segmentPower K N (Sum.inl x) +
          (cutWeb a b t).segmentPower K N (Sum.inl y) :=
    fun x y m hxy hm => by
      refine (congrArg (fun f => aeval f _) (funext fun j => coeff_unionPoly_cut t x y j)).trans ?_
      simpa using (cutWeb a b t).aeval_powerSum_unionPoly (K := K) N (l := [Sum.inl x, Sum.inl y])
        (by simp [hxy]) (m := m) (by simpa [MarkedWeb.colour] using hm)
  refine ⟨key 0, (key 1).trans ?_, key 2, (key 3).trans ?_⟩
  · exact pair 1 2 b (by decide) (by simp [cutColour]; omega)
  · exact pair 4 5 a (by decide) (by simp [cutColour]; omega)

/-- **The potential of a cut web is that of the crossing.** -/
theorem sum_rowLeft_mul_rowRight_cutWeb (N : ℕ) :
    ∑ r, (cutWeb a b t).rowLeft K N r * (cutWeb a b t).rowRight K r =
      cutInclusion t K (cornerPotential a b K N) := by
  obtain ⟨h0, h1, h2, h3⟩ := cutInclusion_cornerPower (K := K) t N
  rw [MarkedWeb.sum_rowLeft_mul_rowRight_eq, cornerPotential, map_sub, map_add, map_add, h0, h1,
    h2, h3]
  set W := cutWeb a b t
  have hnd : ∀ l : List (List (Fin 6 ⊕ W.Inner)), l.flatten.Nodup → ∀ x ∈ l, x.Nodup :=
    fun l hl => (List.nodup_flatten.1 hl).1
  have hv : ∀ v, aeval (fun i : Fin (W.size v) => W.esymmUnion K (W.outs v) ((i : ℕ) + 1))
        (powerSumInElementary K (W.size v) N) -
      aeval (fun i : Fin (W.size v) => W.esymmUnion K (W.ins v) ((i : ℕ) + 1))
        (powerSumInElementary K (W.size v) N) =
      ((W.outs v).map (W.segmentPower K N)).sum - ((W.ins v).map (W.segmentPower K N)).sum :=
    fun v => congrArg₂ (· - ·)
      (W.aeval_powerSum_unionPoly N (hnd _ W.outs_nodup _ (List.mem_ofFn.2 ⟨v, rfl⟩))
        (m := W.size v) rfl)
      (W.aeval_powerSum_unionPoly N (hnd _ W.ins_nodup _ (List.mem_ofFn.2 ⟨v, rfl⟩))
        (W.sum_ins_eq_size v))
  have two : ∀ g : Fin W.numVertices → MvPolynomial W.Var K,
      ∑ v, g v = g (0 : Fin 2) + g (1 : Fin 2) := fun g => Fin.sum_univ_two g
  have pair : ∀ x y, ([x, y].map (W.segmentPower K N)).sum =
      W.segmentPower K N x + W.segmentPower K N y := fun x y => by simp
  have one : ∀ x, ([x].map (W.segmentPower K N)).sum = W.segmentPower K N x := fun x => by simp
  rw [two, (hv (0 : Fin 2)).trans (congrArg₂ (· - ·) (pair (Sum.inl 3) (Sum.inl 4))
      (pair (Sum.inl 0) (Sum.inl 1))),
    (hv (1 : Fin 2)).trans (congrArg₂ (· - ·) (one (Sum.inl 5)) (one (Sum.inl 2)))]
  ring

omit [CharZero K] in
/-- `cutSegments` is linear over the corners. -/
theorem cutSegments_boundaryInclusion (q : MvPolynomial (Σ c, Fin (cornerColour a b c)) K) :
    cutSegments t K ((crossingWeb a b t).boundaryInclusion K q) = cutInclusion t K q :=
  AlgHom.congr_fun (algHom_ext
    (f := (cutSegments t K).comp ((crossingWeb a b t).boundaryInclusion K))
    fun x => by simp [MarkedWeb.boundaryInclusion, cutSegments, cutInclusion]; rfl) q

omit [CharZero K] in
/-- `cutSegments` takes rows into the rows. -/
theorem cutSegments_mem_rows {p : MvPolynomial (crossingWeb a b t).Var K}
    (hp : p ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight K))) :
    cutSegments t K p ∈ Ideal.span (Set.range ((cutWeb a b t).rowRight K)) := by
  have h₁ : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  have h₂ := t.2
  set I := Ideal.span (Set.range ((cutWeb a b t).rowRight K))
  set φ := (Ideal.Quotient.mk I).comp (cutSegments t K).toRingHom
  refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : φ p = 0)
  refine Submodule.span_induction (p := fun p _ => φ p = 0) ?_ (map_zero φ)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
  rintro _ ⟨r, rfl⟩
  obtain ⟨hQ₀, hQ₁⟩ := (cut_map_rowRight_eq_zero_iff t (Ideal.Quotient.mk I)).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have hseg : ∀ s, (crossingPoly K t s).map φ =
      alphabetPoly (Ideal.Quotient.mk I ∘ cutSegment t K s) := fun s => by
    refine (crossingPoly_map t φ s).trans (congrArg alphabetPoly (funext fun i => ?_))
    simp [φ, cutSegments]
  have hun : ∀ (x y : Fin 6) (m : ℕ), cutColour a b t x + cutColour a b t y = m →
      alphabetPoly (Ideal.Quotient.mk I ∘ unionAlphabet m (cutPart t K x) (cutPart t K y)) =
        alphabetPoly (Ideal.Quotient.mk I ∘ cutPart t K x) *
          alphabetPoly (Ideal.Quotient.mk I ∘ cutPart t K y) := fun x y m hm => by
    rw [map_unionAlphabet, alphabetPoly_unionAlphabet _ _ hm.le]
  refine (crossing_map_rowRight_eq_zero_iff t φ).2 ⟨?_, ?_, ?_, ?_⟩ r
  · simp only [hseg]
    exact hun 0 1 _ rfl
  · simp only [hseg]
    exact (hun 1 2 b (by simp [cutColour]; omega)).symm
  · simp only [hseg]
    exact hQ₀.trans (hun 0 1 _ rfl).symm
  · simp only [hseg]
    refine (hun 4 5 a (by simp [cutColour]; omega)).trans ?_
    exact congrArg (_ * ·) hQ₁

omit [CharZero K] in
/-- `cutMerge` takes rows into the rows. -/
theorem cutMerge_mem_rows {p : MvPolynomial (cutWeb a b t).Var K}
    (hp : p ∈ Ideal.span (Set.range ((cutWeb a b t).rowRight K))) :
    cutMerge t K p ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight K)) := by
  set I := Ideal.span (Set.range ((crossingWeb a b t).rowRight K))
  set φ := (Ideal.Quotient.mk I).comp (cutMerge t K).toRingHom
  refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : φ p = 0)
  refine Submodule.span_induction (p := fun p _ => φ p = 0) ?_ (map_zero φ)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
  rintro _ ⟨r, rfl⟩
  obtain ⟨h₀, -, h₂, -⟩ := (crossing_map_rowRight_eq_zero_iff t (Ideal.Quotient.mk I)).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have hseg : ∀ x, alphabetPoly (φ ∘ cutPart t K x) =
      alphabetPoly (Ideal.Quotient.mk I ∘ mergeVar t K x) := fun x => by
    congr 1
    funext i
    simp [φ, cutPart, cutMerge]
  simp only [crossingPoly_map] at h₀ h₂
  refine (cut_map_rowRight_eq_zero_iff t φ).2 ⟨?_, ?_⟩ r
  · simp only [hseg]
    exact h₂.trans h₀
  · simp only [hseg]
    rfl

omit [CharZero K] in
/-- Merging gives back a polynomial of `Γ_t` modulo the rows. -/
theorem cutMerge_cutSegments_sub_mem (p : MvPolynomial (crossingWeb a b t).Var K) :
    cutMerge t K (cutSegments t K p) - p ∈
      Ideal.span (Set.range ((crossingWeb a b t).rowRight K)) := by
  set I := Ideal.span (Set.range ((crossingWeb a b t).rowRight K))
  rw [← Ideal.Quotient.eq]
  refine RingHom.congr_fun (ringHom_ext (f := (Ideal.Quotient.mk I).comp
    ((cutMerge t K).comp (cutSegments t K)).toRingHom) (g := Ideal.Quotient.mk I)
    (fun c => by simp) ?_) p
  obtain ⟨h₀, h₁, -, h₃⟩ := (crossing_map_rowRight_eq_zero_iff t (Ideal.Quotient.mk I)).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  simp only [crossingPoly_map] at h₀ h₁ h₃
  set μ := (Ideal.Quotient.mk I).comp (cutMerge t K).toRingHom
  have hvar : ∀ x, μ ∘ cutPart t K x = Ideal.Quotient.mk I ∘ mergeVar t K x := fun x => by
    funext i
    simp [μ, cutPart, cutMerge]
  have key : ∀ s, μ ∘ cutSegment t K s = fun i => Ideal.Quotient.mk I (X ⟨s, i⟩) := by
    have union : ∀ (x y : Fin 6) {m : ℕ} (w : Fin m → MvPolynomial (crossingWeb a b t).Var K ⧸ I),
        alphabetPoly w = alphabetPoly (Ideal.Quotient.mk I ∘ mergeVar t K x) *
          alphabetPoly (Ideal.Quotient.mk I ∘ mergeVar t K y) →
        μ ∘ unionAlphabet m (cutPart t K x) (cutPart t K y) = w := fun x y m w hw => by
      rw [map_unionAlphabet, hvar, hvar]
      funext j
      rw [unionAlphabet, ← hw, coeff_succ_alphabetPoly, dif_pos j.isLt]
    show ∀ s : Fin 4 ⊕ Fin 4, _
    intro s
    rcases s with c | j
    · fin_cases c
      · exact hvar 0
      · exact union 1 2 _ h₁.symm
      · exact hvar 3
      · exact union 4 5 _ h₃
    · fin_cases j
      · exact hvar 1
      · exact union 0 1 _ h₀
      · exact hvar 2
      · exact hvar 4
  rintro ⟨s, i⟩
  refine Eq.trans ?_ (congrFun (key s) i)
  simp [μ, cutSegments]

omit [CharZero K] in
/-- Cutting gives back a polynomial of the cut web modulo its rows. -/
theorem cutSegments_cutMerge_sub_mem (p : MvPolynomial (cutWeb a b t).Var K) :
    cutSegments t K (cutMerge t K p) - p ∈
      Ideal.span (Set.range ((cutWeb a b t).rowRight K)) := by
  set I := Ideal.span (Set.range ((cutWeb a b t).rowRight K))
  rw [← Ideal.Quotient.eq]
  refine RingHom.congr_fun (ringHom_ext (f := (Ideal.Quotient.mk I).comp
    ((cutSegments t K).comp (cutMerge t K)).toRingHom) (g := Ideal.Quotient.mk I)
    (fun c => by simp) ?_) p
  obtain ⟨-, hQ₁⟩ := (cut_map_rowRight_eq_zero_iff t (Ideal.Quotient.mk I)).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have hm : ∀ i, Ideal.Quotient.mk I (cutPart t K 2 i) = Ideal.Quotient.mk I (cutPart t K 5 i) :=
    fun i => by
      have h := congrArg (Polynomial.coeff · ((i : ℕ) + 1)) hQ₁
      have hi : (i : ℕ) < cutColour a b t 5 := i.isLt
      simp only [coeff_succ_alphabetPoly, dif_pos hi, dif_pos i.isLt] at h
      exact h.symm
  rintro ⟨s | s, i⟩
  · have hx : ∀ x j, cutMerge t K (X ⟨Sum.inl x, j⟩) = mergeVar t K x j := fun x j => aeval_X _ _
    have hs : ∀ s j, cutSegments t K (X ⟨s, j⟩) = cutSegment t K s j := fun s j => aeval_X _ _
    show Ideal.Quotient.mk I (cutSegments t K (cutMerge t K (X ⟨Sum.inl s, i⟩))) =
      Ideal.Quotient.mk I (cutPart t K s i)
    rw [hx]
    fin_cases s
    · exact congrArg _ (hs (Sum.inl (0 : Fin 4)) i)
    · exact congrArg _ (hs (Sum.inr (0 : Fin 4)) i)
    · exact congrArg _ (hs (Sum.inr (2 : Fin 4)) i)
    · exact congrArg _ (hs (Sum.inl (2 : Fin 4)) i)
    · exact congrArg _ (hs (Sum.inr (3 : Fin 4)) i)
    · exact (congrArg _ (hs (Sum.inr (2 : Fin 4)) i)).trans (hm i)
  · exact s.elim0

omit [CharZero K] in
/-- **The ring of `Γ_t` modulo its rows is that of the cut web modulo its rows.** -/
theorem exists_cutQuotientEquiv :
    ∃ e : (MvPolynomial (crossingWeb a b t).Var K ⧸
        Ideal.span (Set.range ((crossingWeb a b t).rowRight K))) ≃ₐ[K]
      (MvPolynomial (cutWeb a b t).Var K ⧸ Ideal.span (Set.range ((cutWeb a b t).rowRight K))),
      ∀ p, e (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (cutSegments t K p) := by
  refine ⟨AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (cutSegments t K)) fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.2 (cutSegments_mem_rows t hp))
    (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (cutMerge t K)) fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.2 (cutMerge_mem_rows t hp)) ?_ ?_, fun p => rfl⟩
  · exact Ideal.Quotient.algHom_ext K (AlgHom.ext fun p =>
      Ideal.Quotient.eq.2 (cutSegments_cutMerge_sub_mem t p))
  · exact Ideal.Quotient.algHom_ext K (AlgHom.ext fun p =>
      Ideal.Quotient.eq.2 (cutMerge_cutSegments_sub_mem t p))

/-- The union of two alphabets in the ring of their variables. -/
def unionHom (K : Type) [CommRing K] (p q : ℕ) :
    MvPolynomial (Fin (p + q)) K →ₐ[K] MvPolynomial (Fin p ⊕ Fin q) K :=
  aeval (unionAlphabet (p + q) (fun i => X (Sum.inl i)) fun i => X (Sum.inr i))

/-- The union of two alphabets has dual bases. -/
theorem hasDualBases_unionHom (p q : ℕ) : HasDualBases (unionHom K p q).toRingHom := by
  obtain ⟨ε, u, v, h₁, h₂, h₃⟩ := exists_splitTrace (k := K) (φ := unionHom K p q) fun j => by
    simp [unionHom, unionAlphabet, alphabetPoly]
  exact ⟨_, inferInstance, inferInstance, ε, u, v, h₁, h₂, h₃⟩

/-- The two sums of colours at the cuts. -/
theorem cutColour_add : (t.1 : ℕ) + (b - t.1) = b ∧ a + t.1 - b + (b - t.1) = a := by
  have h₁ : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  have h₂ := t.2
  omega

/-- The variables of the corners, those of the bottom right one last. -/
def cornerSlot : (Fin a ⊕ Fin b ⊕ Fin a) ⊕ Fin (t.1 + (b - t.1)) →
    Σ x, Fin (cornerColour a b x) :=
  Sum.elim (Sum.elim (fun i => ⟨0, i⟩) (Sum.elim (fun i => ⟨2, i⟩) fun i => ⟨3, i⟩))
    fun i => ⟨1, finCongr (cutColour_add t).1 i⟩

/-- The variables after the first union, those of the top right corner last. -/
def middleSlot : (Fin a ⊕ Fin b ⊕ Fin a) ⊕ (Fin t.1 ⊕ Fin (b - t.1)) →
    (Fin a ⊕ Fin b ⊕ (Fin t.1 ⊕ Fin (b - t.1))) ⊕ Fin (a + t.1 - b + (b - t.1)) :=
  Sum.elim (Sum.elim (fun i => .inl (.inl i))
    (Sum.elim (fun i => .inl (.inr (.inl i))) fun i => .inr (finCongr (cutColour_add t).2.symm i)))
    fun i => .inl (.inr (.inr i))

/-- The variables of the cut web, those of the upper rung and its neighbour last. -/
def cutSlot : (Fin a ⊕ Fin b ⊕ (Fin t.1 ⊕ Fin (b - t.1))) ⊕
    (Fin (a + t.1 - b) ⊕ Fin (b - t.1)) → (cutWeb a b t).Var :=
  Sum.elim (Sum.elim (fun i => ⟨.inl 0, i⟩) (Sum.elim (fun i => ⟨.inl 3, i⟩)
    (Sum.elim (fun i => ⟨.inl 1, i⟩) fun i => ⟨.inl 2, i⟩)))
    (Sum.elim (fun i => ⟨.inl 4, i⟩) fun i => ⟨.inl 5, i⟩)

/-- These are all variables of the corners. -/
theorem cornerSlot_bijective : Function.Bijective (cornerSlot t) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨x, i⟩ => ?_, ?_⟩
  · fin_cases x
    · exact ⟨.inl (.inl i), rfl⟩
    · exact ⟨.inr ((finCongr (cutColour_add t).1).symm i), rfl⟩
    · exact ⟨.inl (.inr (.inl i)), rfl⟩
    · exact ⟨.inl (.inr (.inr i)), rfl⟩
  · have := (cutColour_add t).1
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
    simp [Fin.sum_univ_four, cornerColour]
    omega

/-- These are all variables after the first union. -/
theorem middleSlot_bijective : Function.Bijective (middleSlot t) := by
  refine ⟨fun x y e => ?_, fun x => ?_⟩
  · rcases x with (i | i | i) | i <;> rcases y with (j | j | j) | j <;>
      simp_all [middleSlot, Fin.ext_iff]
  · rcases x with (i | i | i) | i
    exacts [⟨.inl (.inl i), rfl⟩, ⟨.inl (.inr (.inl i)), rfl⟩, ⟨.inr i, rfl⟩,
      ⟨.inl (.inr (.inr (finCongr (cutColour_add t).2 i))), rfl⟩]

/-- These are all variables of the cut web. -/
theorem cutSlot_bijective : Function.Bijective (cutSlot t) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨x, i⟩ => ?_, ?_⟩
  · rcases x with x | x
    · fin_cases x
      exacts [⟨.inl (.inl i), rfl⟩, ⟨.inl (.inr (.inr (.inl i))), rfl⟩,
        ⟨.inl (.inr (.inr (.inr i))), rfl⟩, ⟨.inl (.inr (.inl i)), rfl⟩, ⟨.inr (.inl i), rfl⟩,
        ⟨.inr (.inr i), rfl⟩]
    · exact x.elim0
  · have := cutColour_add t
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type]
    show _ = ∑ x : Fin 6, _ + ∑ x : Fin 0, _
    simp [Fin.sum_univ_six, MarkedWeb.colour, cutColour]
    omega

variable (K) in
/-- A union applied to the last variables. -/
def unionLast (ρ : Type) (p q : ℕ) :
    MvPolynomial (ρ ⊕ Fin (p + q)) K →ₐ[K] MvPolynomial (ρ ⊕ (Fin p ⊕ Fin q)) K :=
  aeval (Sum.elim (fun y => X (.inl y)) fun x => rename Sum.inr (unionHom K p q (X x)))

omit [CharZero K] in
/-- A union applied to the last variables fixes the others. -/
theorem unionLast_X_inl {ρ : Type} {p q : ℕ} (y : ρ) :
    unionLast K ρ p q (X (.inl y)) = X (.inl y) :=
  aeval_X _ _

omit [CharZero K] in
/-- A union applied to the last variables, after a renaming. -/
theorem rename_unionLast_X_inr {ρ σ : Type} {p q : ℕ} (h : ρ ⊕ (Fin p ⊕ Fin q) → σ)
    (x : Fin (p + q)) :
    rename h (unionLast K ρ p q (X (.inr x))) =
      unionAlphabet (p + q) (fun i => (X (h (.inr (.inl i))) : MvPolynomial σ K))
        (fun i => X (h (.inr (.inr i)))) x := by
  rw [unionLast, aeval_X, Sum.elim_inr, unionHom, aeval_X, rename_rename]
  refine (congrFun (map_unionAlphabet (rename (h ∘ Sum.inr) (R := K)).toRingHom _ _) x).trans ?_
  simp [Function.comp_def]

omit [CharZero K] in
/-- The corners in a cut web are two unions. -/
theorem cutInclusion_comp_rename :
    (cutInclusion t K).comp (rename (cornerSlot t)) =
      ((rename (cutSlot t)).comp (unionLast K _ _ _)).comp
        ((rename (middleSlot t)).comp (unionLast K _ _ _)) := by
  refine algHom_ext fun x => ?_
  simp only [AlgHom.comp_apply, rename_X]
  rcases x with (i | i | i) | i
  · rw [unionLast_X_inl, rename_X]
    show cutInclusion t K (X ⟨0, i⟩) = rename (cutSlot t) (unionLast K _ _ _ (X (.inl (.inl i))))
    rw [unionLast_X_inl, rename_X]
    exact cutInclusion_X t 0 i
  · rw [unionLast_X_inl, rename_X]
    show cutInclusion t K (X ⟨2, i⟩) =
      rename (cutSlot t) (unionLast K _ _ _ (X (.inl (.inr (.inl i)))))
    rw [unionLast_X_inl, rename_X]
    exact cutInclusion_X t 2 i
  · rw [unionLast_X_inl, rename_X]
    show cutInclusion t K (X ⟨3, i⟩) = rename (cutSlot t)
      (unionLast K _ _ _ (X (.inr (finCongr (cutColour_add t).2.symm i))))
    rw [rename_unionLast_X_inr]
    exact cutInclusion_X t 3 i
  · rw [rename_unionLast_X_inr]
    refine (cutInclusion_X t 1 (finCongr (cutColour_add t).1 i)).trans (Eq.trans ?_
      (congrFun (map_unionAlphabet
        ((rename (cutSlot t)).comp (unionLast K _ _ _)).toRingHom _ _) i).symm)
    simp [Function.comp_def, middleSlot, cutSlot, unionLast_X_inl]
    rfl

/-- **The trace of a cut web over the corners.** -/
theorem hasDualBases_cutInclusion : HasDualBases (cutInclusion t K).toRingHom := by
  have hren : ∀ {σ τ : Type} (f : σ → τ), Function.Bijective f →
      HasDualBases (rename f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K).toRingHom := fun f hf =>
    HasDualBases.of_bijective ⟨rename_injective f hf.1, fun q =>
      ⟨rename (Equiv.ofBijective f hf).symm q, by
        show rename f (rename (Equiv.ofBijective f hf).symm q) = q
        rw [rename_rename, show f ∘ (Equiv.ofBijective f hf).symm = id from
          funext (Equiv.ofBijective_apply_symm_apply f hf), rename_id]
        rfl⟩⟩
  have hu : ∀ (ρ : Type) (p q : ℕ), HasDualBases (unionLast K ρ p q).toRingHom := fun ρ p q =>
    (hasDualBases_unionHom p q).adjoin (fun y => unionLast_X_inl y) fun x => by simp [unionLast]
  set s := (Equiv.ofBijective _ (cornerSlot_bijective t)).symm
  have e : cutInclusion t K = (((rename (cutSlot t)).comp (unionLast K _ _ _)).comp
      ((rename (middleSlot t)).comp (unionLast K _ _ _))).comp (rename s) := by
    rw [← cutInclusion_comp_rename, AlgHom.comp_assoc, rename_comp_rename,
      show cornerSlot t ∘ s = id from
        funext (Equiv.ofBijective_apply_symm_apply _ (cornerSlot_bijective t)), rename_id,
      AlgHom.comp_id]
  rw [e]
  exact (((hren _ (cutSlot_bijective t)).comp (hu _ _ _)).comp
    ((hren _ (middleSlot_bijective t)).comp (hu _ _ _))).comp (hren _ s.bijective)

end FoamCat

end
