/-
The values of a function on the inner vertices of an m-triangulation, face by face and side by side.
-/
import Canon.Cluster.MTriangulationQuiver
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MTriangulation
import Canon.Lemmas.QuantumTrace.SLn.Tighten.FacePaths

/-!
# The inner vertices of an `m`-triangulation

An inner vertex is inside one face, or it is one of the `m - 1` points of an internal edge, and
then it is seen from both sides of the edge with its two weights exchanged.  So a function on the
inner vertices is a family of values at the positive triples of each face and a family of values on
each glued side, the latter symmetric under gluing.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.faceValues`, `GarsideBaxter.DonaldsonThomas.sideValues`: the
  values inside a face and on a side.
* `GarsideBaxter.DonaldsonThomas.sideValues_of_isMate`: the symmetry.
* `GarsideBaxter.DonaldsonThomas.ext_values`, `GarsideBaxter.DonaldsonThomas.exists_values`: a
  function is the same as such families.
-/

open Cluster Surface FockGoncharov

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {S F E : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E} {m : ℕ} {K : Type*}

/-- At most one weight is zero. -/
theorem eq_of_faceWeight_eq_zero {p : TriangleVertex m} {i j : Fin 3} (hi : faceWeight p i = 0)
    (hj : faceWeight p j = 0) : i = j := by
  have := p.valid
  fin_cases i <;> fin_cases j <;> simp [faceWeight] at hi hj ⊢ <;> omega

/-- The vertex of the `m`-triangulation with the weights `w`. -/
def weightVertex (w : Fin 3 → ℕ) (hsum : w 0 + w 1 + w 2 = m) (hlt : ∀ i, w i < m) :
    TriangleVertex m :=
  .of (w 0) (w 2) (w 1) ⟨by omega, hlt 0, hlt 2, hlt 1⟩

/-- The weights of `weightVertex w` are `w`. -/
@[simp] theorem faceWeight_weightVertex (w : Fin 3 → ℕ) (hsum : w 0 + w 1 + w 2 = m)
    (hlt : ∀ i, w i < m) : faceWeight (weightVertex w hsum hlt) = w := by
  funext i
  fin_cases i <;> rfl

/-- The weights `a` and `m - a` at the ends of the side `k`. -/
def sideWeight (m : ℕ) (k : Fin 3) (a : ℕ) : Fin 3 → ℕ :=
  fun i => if i = k then a else if i = k + 1 then m - a else 0

/-- The weight of a point of a side at its first end. -/
theorem sideWeight_self (k : Fin 3) (a : ℕ) : sideWeight m k a k = a := if_pos rfl

/-- A point of a side has no weight at the opposite corner. -/
theorem sideWeight_add_two (k : Fin 3) (a : ℕ) : sideWeight m k a (k + 2) = 0 := by
  rw [sideWeight, if_neg (by fin_cases k <;> decide), if_neg (by fin_cases k <;> decide)]

variable (T) in
/-- The inner vertex inside the face `f` with the weights `w`. -/
def innerFaceVertex (f : F) (w : TripleIndex m) : InnerVertex T.side m :=
  have h := Finset.mem_filter.1 w.2
  have hsum : w.1 0 + w.1 1 + w.1 2 = m := by
    rw [← Fin.sum_univ_three]
    exact Finset.Nat.mem_antidiagonalTuple.1 h.1
  have hlt : ∀ i, w.1 i < m := fun i => by
    have := h.2 0; have := h.2 1; have := h.2 2
    fin_cases i <;> simp <;> omega
  ⟨Quot.mk _ (f, weightVertex w.1 hsum hlt), fun a ha k hk => by
    rcases (mk_eq_mk_iff T).1 ha with rfl | hg
    · exact absurd (by simpa using hk) (h.2 (k + 2))
    · obtain ⟨_, l, -, -, -, hl, -⟩ := hg
      exact absurd (by simpa using hl) (h.2 (l + 2))⟩

variable (T) in
/-- The inner vertex on the glued side `q` with the weight `a` at its first corner. -/
def innerSideVertex (q : F × Fin 3) (hq : ∃ q', T.IsMate q q') {a : ℕ} (ha : 0 < a) (ham : a < m) :
    InnerVertex T.side m :=
  have hsum : sideWeight m q.2 a 0 + sideWeight m q.2 a 1 + sideWeight m q.2 a 2 = m := by
    obtain ⟨f, k⟩ := q
    fin_cases k <;> simp [sideWeight] <;> omega
  have hlt : ∀ i, sideWeight m q.2 a i < m := fun i => by
    unfold sideWeight
    split_ifs <;> omega
  ⟨Quot.mk _ (q.1, weightVertex (sideWeight m q.2 a) hsum hlt), fun b hb k hk => by
    rcases (mk_eq_mk_iff T).1 hb with rfl | ⟨k', l, hne, hs, hk', -, -, -⟩
    · obtain rfl : k = q.2 := add_right_cancel
        (eq_of_faceWeight_eq_zero hk (by simp [sideWeight_add_two]))
      obtain ⟨q', h1, h2⟩ := hq
      exact ⟨q', h1.symm, h2.symm⟩
    · obtain rfl : k = k' := add_right_cancel (eq_of_faceWeight_eq_zero hk hk')
      exact ⟨(q.1, l), hne.symm, hs.symm⟩⟩

variable (T) in
/-- The values of `x` inside the face `f`. -/
def faceValues (x : InnerVertex T.side m → K) (f : F) (w : TripleIndex m) : K :=
  x (innerFaceVertex T f w)

open Classical in
variable (T) in
/-- The values of `x` on the side `q`, by the weight at its first corner; `1` where there is no
inner vertex. -/
def sideValues [One K] (x : InnerVertex T.side m → K) (q : F × Fin 3) (a : ℕ) : K :=
  if h : 0 < a ∧ a < m ∧ ∃ q', T.IsMate q q' then x (innerSideVertex T q h.2.2 h.1 h.2.1) else 1

variable {x : InnerVertex T.side m → K} {v : InnerVertex T.side m} {f : F} {p : TriangleVertex m}

/-- The values in a face do not vanish. -/
theorem faceValues_ne_zero [Zero K] (hx : ∀ i, x i ≠ 0) (f : F) (w : TripleIndex m) :
    faceValues T x f w ≠ 0 :=
  hx _

/-- The values along a side do not vanish. -/
theorem sideValues_ne_zero [Zero K] [One K] [NeZero (1 : K)] (hx : ∀ i, x i ≠ 0)
    (q : F × Fin 3) (a : ℕ) : sideValues T x q a ≠ 0 := by
  rw [sideValues]
  split_ifs
  exacts [hx _, one_ne_zero]

/-- The value at a vertex inside a face. -/
theorem faceValues_eq (hv : v.1 = Quot.mk _ (f, p)) {w : TripleIndex m}
    (hw : faceWeight p = w.1) : faceValues T x f w = x v := by
  refine congrArg x (Subtype.ext ?_)
  rw [hv]
  exact congrArg (fun q => Quot.mk _ (f, q)) (ext_faceWeight (congrFun (by simp [hw])))

/-- An inner vertex on a side lies on a glued side. -/
theorem exists_isMate_of_innerVertex (hv : v.1 = Quot.mk _ (f, p)) {k : Fin 3}
    (hk : faceWeight p (k + 2) = 0) : ∃ q', T.IsMate (f, k) q' :=
  let ⟨q', hne, hs⟩ := v.2 (f, p) hv.symm k hk
  ⟨q', hne.symm, hs.symm⟩

/-- The value at a vertex on a side. -/
theorem sideValues_eq [One K] (hv : v.1 = Quot.mk _ (f, p)) {k : Fin 3}
    (hk : faceWeight p (k + 2) = 0) : sideValues T x (f, k) (faceWeight p k) = x v := by
  have hne : faceWeight p k ≠ 0 := fun h => by
    have := eq_of_faceWeight_eq_zero h hk
    fin_cases k <;> simp at this
  rw [sideValues, dif_pos ⟨Nat.pos_of_ne_zero hne, faceWeight_lt p k,
    exists_isMate_of_innerVertex hv hk⟩]
  refine congrArg x (Subtype.ext ?_)
  rw [hv]
  exact congrArg (fun q => Quot.mk _ (f, q))
    (eq_of_mem_side (k := k) (by simp [sideWeight_add_two]) hk (by simp [sideWeight_self]))

/-- **The values on glued sides are the same, with the weights exchanged.** -/
theorem sideValues_of_isMate [One K] (x : InnerVertex T.side m → K) {q q' : F × Fin 3}
    (h : T.IsMate q q') (a : ℕ) : sideValues T x q' a = sideValues T x q (m - a) := by
  by_cases ha : 0 < a ∧ a < m
  · rw [sideValues, sideValues, dif_pos ⟨ha.1, ha.2, q, h.symm⟩,
      dif_pos ⟨by omega, by omega, q', h⟩]
    refine congrArg x (Subtype.ext (Quot.sound ⟨q'.2, q.2, ?_, h.2.symm, ?_, ?_, ?_, ?_⟩))
    · exact h.1.symm
    all_goals
      simp only [faceWeight_weightVertex, sideWeight_add_two, sideWeight_self]
    all_goals
      simp [sideWeight, Nat.sub_sub_self ha.2.le]
  · rw [sideValues, sideValues, dif_neg fun h => ha ⟨h.1, h.2.1⟩,
      dif_neg fun h => ha ⟨by omega, by omega⟩]

/-- **A function on the inner vertices is determined by its values on faces and glued sides.** -/
theorem ext_values [One K] {x y : InnerVertex T.side m → K}
    (hf : ∀ f w, faceValues T x f w = faceValues T y f w)
    (hs : ∀ q, (∃ q', T.IsMate q q') → ∀ a, 0 < a → a < m →
      sideValues T x q a = sideValues T y q a) : x = y := by
  funext v
  obtain ⟨⟨f, p⟩, hv⟩ := Quot.exists_rep v.1
  by_cases hp : ∀ i, faceWeight p i ≠ 0
  · have hmem : faceWeight p ∈
        (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
      refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, hp⟩
      rw [Fin.sum_univ_three]
      exact sum_faceWeight p 0
    rw [← faceValues_eq (x := x) (w := ⟨_, hmem⟩) hv.symm rfl,
      ← faceValues_eq (x := y) (w := ⟨_, hmem⟩) hv.symm rfl, hf]
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k + 2 = i := ⟨i - 2, sub_add_cancel i 2⟩
    have hne : faceWeight p k ≠ 0 := fun h => by
      have := eq_of_faceWeight_eq_zero h hi
      fin_cases k <;> simp at this
    rw [← sideValues_eq (x := x) hv.symm hi, ← sideValues_eq (x := y) hv.symm hi,
      hs _ (exists_isMate_of_innerVertex hv.symm hi) _ (Nat.pos_of_ne_zero hne) (faceWeight_lt p k)]

/-- **Every family of values symmetric under gluing is that of a function.** -/
theorem exists_values [One K] (r : F → TripleIndex m → K) (s : F × Fin 3 → ℕ → K)
    (hs : ∀ q q', T.IsMate q q' → ∀ a, 0 < a → a < m → s q' a = s q (m - a)) :
    ∃ x : InnerVertex T.side m → K, (∀ f w, faceValues T x f w = r f w) ∧
      ∀ q, (∃ q', T.IsMate q q') → ∀ a, 0 < a → a < m → sideValues T x q a = s q a := by
  classical
  let val : F × TriangleVertex m → K := fun c =>
    if h : ∃ k : Fin 3, faceWeight c.2 (k + 2) = 0 then
      s (c.1, h.choose) (faceWeight c.2 h.choose)
    else r c.1 ⟨faceWeight c.2, Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 (by
      rw [Fin.sum_univ_three]; exact sum_faceWeight c.2 0), fun i hi =>
        h ⟨i - 2, by rw [sub_add_cancel]; exact hi⟩⟩⟩
  have hval : ∀ (c : F × TriangleVertex m) (k : Fin 3), faceWeight c.2 (k + 2) = 0 →
      val c = s (c.1, k) (faceWeight c.2 k) := fun c k hk => by
    have h : ∃ k : Fin 3, faceWeight c.2 (k + 2) = 0 := ⟨k, hk⟩
    simp only [val, dif_pos h]
    rw [add_right_cancel (eq_of_faceWeight_eq_zero h.choose_spec hk)]
  have hinv : ∀ a b, VertexGlued T.side m a b → val a = val b := by
    rintro a b ⟨k, l, hne, hab, hk, hl, h1, -⟩
    have := sum_faceWeight a.2 k
    have hk' : faceWeight a.2 (k + 1) ≠ 0 := fun h => by
      have := eq_of_faceWeight_eq_zero h hk
      fin_cases k <;> simp at this
    rw [hval a k hk, hval b l hl, h1, hs _ _ ⟨hne, hab⟩ _ (Nat.pos_of_ne_zero hk')
      (faceWeight_lt _ _)]
    congr 1
    omega
  refine ⟨fun v => Quot.lift val hinv v.1, fun f w => ?_, fun q hq a ha ham => ?_⟩
  · rw [faceValues, innerFaceVertex]
    simp only [val, faceWeight_weightVertex]
    rw [dif_neg fun ⟨k, hk⟩ => (Finset.mem_filter.1 w.2).2 _ hk]
  · rw [sideValues, dif_pos ⟨ha, ham, hq⟩]
    show val _ = _
    rw [hval _ q.2 (by simp [sideWeight_add_two]), faceWeight_weightVertex, sideWeight_self]

end GarsideBaxter.DonaldsonThomas
