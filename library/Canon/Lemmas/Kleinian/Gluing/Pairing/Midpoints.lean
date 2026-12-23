/-
The subdivision of the flags of a bent surface by midpoints is again a complex on it.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Corners

/-!
# The subdivided flags of a bent surface

In a flag with centre `n` and corners `s`, `t` the three points between two vertices and the one
between the centre and the point between the corners cut the triangle in six.  The weights on a
flag determine those on the six triangles, so the subdivision is a complex when the flags are.
A triangle has at most one ideal vertex, and its product with both others is minus one.

## Main definitions and results

* `Kleinian.Gluing.Pairing.midWeight`: the weights of a vertex of the subdivision on the flags.
* `Kleinian.Gluing.Pairing.IsFrame.isComplex_midCells`: the subdivision is a complex.
* `Kleinian.Gluing.Pairing.IsFrame.midPos_zero_pos`,
  `Kleinian.Gluing.Pairing.IsFrame.lorentz_midPos_self_nonpos`: its vertices are future vectors.
* `Kleinian.Gluing.Pairing.IsFrame.eq_of_lorentz_midPos_self`,
  `Kleinian.Gluing.Pairing.IsFrame.lorentz_midPos_eq_neg_one`: the ideal vertices.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

section MidVector

variable {x y : Fin 4 → ℝ} (hx : lorentz x x ≤ 0) (hy : lorentz y y ≤ 0) (hxy : lorentz x y < 0)

/-- The point between is symmetric. -/
theorem midVector_comm (x y : Fin 4 → ℝ) : midVector x y = midVector y x := by
  rw [midVector, midVector, lorentz_comm, add_comm]

include hxy in
/-- The point between two future vectors is in the future. -/
theorem midVector_zero_pos (hx0 : 0 < x 0) (hy0 : 0 < y 0) : 0 < midVector x y 0 := by
  simpa [midVector] using mul_pos (inv_pos.2 (neg_pos.2 hxy)) (add_pos hx0 hy0)

include hx hy hxy in
/-- The point between two future vectors is timelike. -/
theorem lorentz_midVector_self_neg : lorentz (midVector x y) (midVector x y) < 0 := by
  simp only [midVector, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    lorentz_comm y x]
  have hc := inv_pos.2 (neg_pos.2 hxy)
  have key : lorentz x x + lorentz y y + 2 * lorentz x y < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg (mul_pos hc hc) key]

include hxy in
/-- A null vector has product minus one with the point between it and another. -/
theorem lorentz_midVector_of_null (hx : lorentz x x = 0) : lorentz x (midVector x y) = -1 := by
  simp only [midVector, map_smul, map_add, smul_eq_mul, hx, zero_add]
  rw [inv_neg, neg_mul, inv_mul_cancel₀ hxy.ne]

end MidVector

/-- The weights of the point between two weighted points. -/
def avgWeight {V : Type*} (pos : V → Fin 4 → ℝ) (u w : V →₀ ℝ) : V →₀ ℝ :=
  (-lorentz (point pos u) (point pos w))⁻¹ • (u + w)

/-- They give the point between. -/
theorem point_avgWeight {V : Type*} (pos : V → Fin 4 → ℝ) (u w : V →₀ ℝ) :
    point pos (avgWeight pos u w) = midVector (point pos u) (point pos w) := by
  rw [avgWeight, map_smul, map_add, midVector]

/-- A single weight gives a multiple of its vertex. -/
theorem point_single {V : Type*} (pos : V → Fin 4 → ℝ) (x : V) (r : ℝ) :
    point pos (Finsupp.single x r) = r • pos x :=
  Finsupp.linearCombination_single ℝ r x

/-- The averaging of weights is symmetric. -/
theorem avgWeight_comm {V : Type*} (pos : V → Fin 4 → ℝ) (u w : V →₀ ℝ) :
    avgWeight pos u w = avgWeight pos w u := by
  rw [avgWeight, avgWeight, lorentz_comm, add_comm]

variable {ι : Type*} {P : RightAngledWalls ι} {A : Set ι} {C : ι → Fin 4 → ℝ}

open Classical in
/-- The weights of a vertex of the subdivision on the centres and corners it averages. -/
def midWeight (P : RightAngledWalls ι) (C : ι → Fin 4 → ℝ) (v : Finset (ι ⊕ Finset ι)) :
    (ι ⊕ Finset ι) →₀ ℝ :=
  if h : ∃ x, v = {x} then Finsupp.single h.choose 1
  else if h₂ : ∃ p : (ι ⊕ Finset ι) × (ι ⊕ Finset ι), p.1 ≠ p.2 ∧ v = {p.1, p.2} then
    avgWeight (flagPos P C) (Finsupp.single h₂.choose.1 1) (Finsupp.single h₂.choose.2 1)
  else if h₃ : ∃ p : ι × Finset ι × Finset ι,
      p.2.1 ≠ p.2.2 ∧ v = {Sum.inl p.1, Sum.inr p.2.1, Sum.inr p.2.2} then
    avgWeight (flagPos P C) (Finsupp.single (Sum.inl h₃.choose.1) 1)
      (avgWeight (flagPos P C) (Finsupp.single (Sum.inr h₃.choose.2.1) 1)
        (Finsupp.single (Sum.inr h₃.choose.2.2) 1))
  else 0

/-- The weights give the vertices of the subdivision. -/
theorem point_midWeight (v : Finset (ι ⊕ Finset ι)) :
    point (flagPos P C) (midWeight P C v) = midPos P C v := by
  classical
  simp only [midWeight, midPos]
  split_ifs <;> simp only [point_avgWeight, point_single, one_smul, map_zero]
  rfl

/-- The weights of a single vertex. -/
theorem midWeight_singleton (x : ι ⊕ Finset ι) : midWeight P C {x} = Finsupp.single x 1 := by
  classical
  have h : ∃ y, ({x} : Finset (ι ⊕ Finset ι)) = {y} := ⟨x, rfl⟩
  rw [midWeight, dif_pos h, ← Finset.singleton_injective h.choose_spec]

open Classical in
/-- The weights of the point between two vertices. -/
theorem midWeight_pair {x y : ι ⊕ Finset ι} (hxy : x ≠ y) :
    midWeight P C {x, y} =
      avgWeight (flagPos P C) (Finsupp.single x 1) (Finsupp.single y 1) := by
  classical
  have h1 : ¬∃ z, ({x, y} : Finset (ι ⊕ Finset ι)) = {z} := fun ⟨z, hz⟩ => by
    simpa [hxy] using congrArg Finset.card hz
  have h2 : ∃ p : (ι ⊕ Finset ι) × (ι ⊕ Finset ι),
      p.1 ≠ p.2 ∧ ({x, y} : Finset (ι ⊕ Finset ι)) = {p.1, p.2} := ⟨(x, y), hxy, by simp⟩
  rw [midWeight, dif_neg h1, dif_pos h2]
  obtain ⟨hne, he⟩ := h2.choose_spec
  generalize h2.choose = p at hne he ⊢
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at he
  have ex := (he x).1 (.inl rfl)
  have ey := (he y).1 (.inr rfl)
  rcases ex with ex | ex <;> rcases ey with ey | ey
  · exact absurd (ex.trans ey.symm) hxy
  · rw [← ex, ← ey]
  · rw [← ex, ← ey, avgWeight_comm]
  · exact absurd (ex.trans ey.symm) hxy

open Classical in
/-- The weights of the middle vertex of a flag. -/
theorem midWeight_triple {n : ι} {s t : Finset ι} (hst : s ≠ t) :
    midWeight P C {Sum.inl n, Sum.inr s, Sum.inr t} =
      avgWeight (flagPos P C) (Finsupp.single (Sum.inl n) 1)
        (avgWeight (flagPos P C) (Finsupp.single (Sum.inr s) 1)
          (Finsupp.single (Sum.inr t) 1)) := by
  classical
  have hcard : ({Sum.inl n, Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)).card = 3 := by
    simp [hst]
  have h1 : ¬∃ z, ({Sum.inl n, Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) = {z} :=
    fun ⟨z, hz⟩ => by simp [hz] at hcard
  have h2 : ¬∃ p : (ι ⊕ Finset ι) × (ι ⊕ Finset ι), p.1 ≠ p.2 ∧
      ({Sum.inl n, Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) = {p.1, p.2} :=
    fun ⟨p, hp, he⟩ => by simp [he, hp] at hcard
  have h3 : ∃ p : ι × Finset ι × Finset ι, p.2.1 ≠ p.2.2 ∧
      ({Sum.inl n, Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) =
        {Sum.inl p.1, Sum.inr p.2.1, Sum.inr p.2.2} := ⟨(n, s, t), hst, by simp⟩
  rw [midWeight, dif_neg h1, dif_neg h2, dif_pos h3]
  obtain ⟨hne, he⟩ := h3.choose_spec
  generalize h3.choose = p at hne he ⊢
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at he
  have en : n = p.1 := by simpa using (he (.inl n)).1 (.inl rfl)
  have es : s = p.2.1 ∨ s = p.2.2 := by
    simpa using (he (.inr s)).1 (.inr (.inl rfl))
  have et : t = p.2.1 ∨ t = p.2.2 := by
    simpa using (he (.inr t)).1 (.inr (.inr rfl))
  rw [← en]
  rcases es with es | es <;> rcases et with et | et
  · exact absurd (es.trans et.symm) hst
  · rw [← es, ← et]
  · rw [← es, ← et, avgWeight_comm (flagPos P C) (Finsupp.single (Sum.inr t) 1)]
  · exact absurd (es.trans et.symm) hst

open Classical in
/-- The vertices of the subdivision in a flag. -/
theorem exists_flag_of_vertex {c : Finset (Finset (ι ⊕ Finset ι))}
    (hc : c ∈ midCells P A) {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) :
    ∃ n s t, IsFlag P A n s t ∧ (v = {Sum.inl n} ∨ v = {Sum.inl n, Sum.inr s, Sum.inr t} ∨
      v = {Sum.inl n, Sum.inr s} ∨ v = {Sum.inr s, Sum.inr t} ∨ v = {Sum.inr s}) := by
  obtain ⟨n, s, t, hf, he⟩ := hc
  refine ⟨n, s, t, hf, ?_⟩
  rcases he with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl <;> tauto

/-- A flag read backwards. -/
theorem IsFlag.symm {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) : IsFlag P A n t s := by
  obtain ⟨hn, hs, ht, hne, hns, hnt, m, hms, hmt, ho⟩ := hf
  exact ⟨hn, ht, hs, hne.symm, hnt, hns, m, hmt, hms, ho⟩

open Classical in
/-- The positions of the five kinds of vertices. -/
theorem midPos_flag (n : ι) {s t : Finset ι} (hst : s ≠ t) :
    midPos P C {Sum.inl n} = C n ∧
      midPos P C {Sum.inl n, Sum.inr s, Sum.inr t} =
        midVector (C n) (midVector (cornerVector P s) (cornerVector P t)) ∧
      midPos P C {Sum.inl n, Sum.inr s} = midVector (C n) (cornerVector P s) ∧
      midPos P C {Sum.inr s, Sum.inr t} = midVector (cornerVector P s) (cornerVector P t) ∧
      midPos P C {Sum.inr s} = cornerVector P s := by
  simp only [← point_midWeight, midWeight_singleton, midWeight_triple hst,
    midWeight_pair (x := Sum.inl n) (y := Sum.inr s) (by simp),
    midWeight_pair (x := Sum.inr s) (y := Sum.inr t) (by simpa using hst), point_avgWeight,
    point_single, one_smul, flagPos, Sum.elim_inl, Sum.elim_inr, and_self]

open Classical in
/-- The weights of the five kinds of vertices. -/
theorem midWeight_flag (n : ι) {s t : Finset ι} (hst : s ≠ t) :
    midWeight P C {Sum.inl n} = Finsupp.single (Sum.inl n) 1 ∧
      midWeight P C {Sum.inl n, Sum.inr s, Sum.inr t} =
        ((-lorentz (C n) (cornerVector P s) - lorentz (C n) (cornerVector P t)) *
            (-lorentz (cornerVector P s) (cornerVector P t))⁻¹)⁻¹ •
          (Finsupp.single (Sum.inl n) 1 + (-lorentz (cornerVector P s) (cornerVector P t))⁻¹ •
            (Finsupp.single (Sum.inr s) 1 + Finsupp.single (Sum.inr t) 1)) ∧
      midWeight P C {Sum.inl n, Sum.inr s} = (-lorentz (C n) (cornerVector P s))⁻¹ •
        (Finsupp.single (Sum.inl n) 1 + Finsupp.single (Sum.inr s) 1) ∧
      midWeight P C {Sum.inr s, Sum.inr t} =
        (-lorentz (cornerVector P s) (cornerVector P t))⁻¹ •
          (Finsupp.single (Sum.inr s) 1 + Finsupp.single (Sum.inr t) 1) ∧
      midWeight P C {Sum.inr s} = Finsupp.single (Sum.inr s) 1 := by
  refine ⟨midWeight_singleton _, ?_, ?_, ?_, midWeight_singleton _⟩
  · rw [midWeight_triple hst]
    simp only [avgWeight, point, map_smul, map_add, Finsupp.linearCombination_single, one_smul,
      flagPos, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
    congr 2
    ring
  · rw [midWeight_pair (by simp)]
    simp [avgWeight, point, flagPos]
  · rw [midWeight_pair (by simpa using hst)]
    simp [avgWeight, point, flagPos]

/-- Different corners are not proportional. -/
theorem IsCorner.lorentz_cornerVector_neg {s t : Finset ι} (hs : IsCorner P A s) (ht : IsCorner P A t)
    (hst : s ≠ t) : lorentz (cornerVector P s) (cornerVector P t) < 0 := by
  have hs0 := hs.cornerVector_zero_pos
  have ht0 := ht.cornerVector_zero_pos
  refine lt_of_le_of_ne (lorentz_nonpos_of_future (hs.lorentz_cornerVector_self_nonpos) hs0.le
    (ht.lorentz_cornerVector_self_nonpos) ht0.le) fun he => hst ?_
  exact hs.eq_of_smul ht (div_pos ht0 hs0).ne'
    (eq_smul_of_lorentz_eq_zero hs.lorentz_cornerVector_self_nonpos hs0
      ht.lorentz_cornerVector_self_nonpos he)

namespace IsFrame

variable (h : IsFrame P A C)
include h

/-- A centre is not proportional to a corner of its face. -/
theorem lorentz_centre_cornerVector_neg {n m : ι} (hn : n ∈ A) {s : Finset ι}
    (hs : IsCorner P A s) (hm : m ∈ s) (ho : IsOrth P n m) :
    lorentz (C n) (cornerVector P s) < 0 := by
  obtain ⟨hn0, hnn⟩ := h.centre_future n hn
  have hs0 := hs.cornerVector_zero_pos
  refine lt_of_le_of_ne (lorentz_nonpos_of_future hnn hn0.le
    (hs.lorentz_cornerVector_self_nonpos) hs0.le) fun he => ?_
  have e := eq_smul_of_lorentz_eq_zero hnn hn0 hs.lorentz_cornerVector_self_nonpos he
  have hz := (hs.lorentz_cornerVector_eq_zero_iff (i := m)).2 hm
  rw [e, map_smul, smul_eq_mul] at hz
  exact (mul_pos (div_pos hs0 hn0) (h.centre_pos n hn m ho)).ne' hz

/-- The three products of the vertices of a flag are negative. -/
theorem lorentz_flag_neg {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) :
    lorentz (C n) (cornerVector P s) < 0 ∧ lorentz (C n) (cornerVector P t) < 0 ∧
      lorentz (cornerVector P s) (cornerVector P t) < 0 := by
  obtain ⟨hn, hs, ht, hne, -, -, m, hms, hmt, ho⟩ := hf
  exact ⟨h.lorentz_centre_cornerVector_neg hn hs hms ho,
    h.lorentz_centre_cornerVector_neg hn ht hmt ho, hs.lorentz_cornerVector_neg ht hne⟩

/-- The middle vertex of a flag averages two vectors of negative product. -/
theorem lorentz_centre_midVector_neg {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) :
    lorentz (C n) (midVector (cornerVector P s) (cornerVector P t)) < 0 := by
  obtain ⟨h1, h2, h3⟩ := h.lorentz_flag_neg hf
  rw [midVector, map_smul, map_add, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (neg_pos.2 h3)) (by linarith)

open Classical in
/-- Vertices of the subdivision are in the future and of nonpositive square, negative unless they
are centres or corners. -/
theorem midPos_spec {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) :
    0 < midPos P C v 0 ∧ lorentz (midPos P C v) (midPos P C v) ≤ 0 ∧
      (lorentz (midPos P C v) (midPos P C v) = 0 → ∃ x, v = {x}) := by
  obtain ⟨n, s, t, hf, hv⟩ := exists_flag_of_vertex hc hv
  obtain ⟨h1, -, h3⟩ := h.lorentz_flag_neg hf
  have h4 := h.lorentz_centre_midVector_neg hf
  obtain ⟨hn, hs, ht, hne, -⟩ := hf
  obtain ⟨hn0, hnn⟩ := h.centre_future n hn
  have hs0 := hs.cornerVector_zero_pos
  have ht0 := ht.cornerVector_zero_pos
  have hss := hs.lorentz_cornerVector_self_nonpos
  have htt := ht.lorentz_cornerVector_self_nonpos
  obtain ⟨e1, e2, e3, e4, e5⟩ := midPos_flag (P := P) (C := C) n hne
  have hmm := lorentz_midVector_self_neg hss htt h3
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨e1 ▸ hn0, e1 ▸ hnn, fun _ => ⟨_, rfl⟩⟩
  · rw [e2]
    exact ⟨midVector_zero_pos h4 hn0 (midVector_zero_pos h3 hs0 ht0),
      (lorentz_midVector_self_neg hnn hmm.le h4).le,
      fun he => absurd he (lorentz_midVector_self_neg hnn hmm.le h4).ne⟩
  · rw [e3]
    exact ⟨midVector_zero_pos h1 hn0 hs0, (lorentz_midVector_self_neg hnn hss h1).le,
      fun he => absurd he (lorentz_midVector_self_neg hnn hss h1).ne⟩
  · rw [e4]
    exact ⟨midVector_zero_pos h3 hs0 ht0, hmm.le, fun he => absurd he hmm.ne⟩
  · exact ⟨e5 ▸ hs0, e5 ▸ hss, fun _ => ⟨_, rfl⟩⟩

/-- The vertices of the subdivision are in the future. -/
theorem midPos_zero_pos {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) : 0 < midPos P C v 0 := by
  classical
  exact (h.midPos_spec hc hv).1

/-- The vertices of the subdivision have nonpositive square. -/
theorem lorentz_midPos_self_nonpos {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) :
    lorentz (midPos P C v) (midPos P C v) ≤ 0 := by
  classical
  exact (h.midPos_spec hc hv).2.1

/-- A triangle of the subdivision has at most one ideal vertex. -/
theorem eq_of_lorentz_midPos_self {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v w : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) (hw : w ∈ c)
    (hv0 : lorentz (midPos P C v) (midPos P C v) = 0)
    (hw0 : lorentz (midPos P C w) (midPos P C w) = 0) : v = w := by
  classical
  obtain ⟨x, rfl⟩ := (h.midPos_spec hc hv).2.2 hv0
  obtain ⟨y, rfl⟩ := (h.midPos_spec hc hw).2.2 hw0
  obtain ⟨n, s, t, hf, he⟩ := hc
  have hst : s ≠ t := hf.2.2.2.1
  have hcard : ∀ {z : ι ⊕ Finset ι} {u : Finset (ι ⊕ Finset ι)}, ({z} : Finset _) = u →
      u.card = 1 := fun e => e ▸ Finset.card_singleton _
  rcases he with rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw <;>
    rcases hv with hv | hv | hv <;> rcases hw with hw | hw | hw <;>
    first
      | exact hv.trans hw.symm
      | simpa [hst] using hcard hv
      | simpa [hst] using hcard hw

/-- An ideal vertex of a triangle has product minus one with the two others. -/
theorem lorentz_midPos_eq_neg_one {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v w : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) (hw : w ∈ c) (hvw : v ≠ w)
    (hv0 : lorentz (midPos P C v) (midPos P C v) = 0) :
    lorentz (midPos P C v) (midPos P C w) = -1 := by
  classical
  obtain ⟨x, rfl⟩ := (h.midPos_spec hc hv).2.2 hv0
  obtain ⟨n, s, t, hf, he⟩ := hc
  obtain ⟨h1, -, h3⟩ := h.lorentz_flag_neg hf
  have h4 := h.lorentz_centre_midVector_neg hf
  have hst : s ≠ t := hf.2.2.2.1
  obtain ⟨e1, e2, e3, e4, e5⟩ := midPos_flag (P := P) (C := C) n hst
  have hcard : ∀ {u : Finset (ι ⊕ Finset ι)}, ({x} : Finset _) = u → u.card = 1 :=
    fun e => e ▸ Finset.card_singleton _
  rcases he with rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw <;>
    rcases hv with hv | hv | hv <;>
    first
      | simpa [hst] using hcard hv
      | skip
  · rw [hv, e1] at hv0 ⊢
    rcases hw with rfl | rfl | rfl
    · exact absurd hv hvw
    · rw [e2, lorentz_midVector_of_null h4 hv0]
    · rw [e3, lorentz_midVector_of_null h1 hv0]
  · rw [hv, e5] at hv0 ⊢
    rcases hw with rfl | rfl | rfl
    · rw [e3, midVector_comm, lorentz_midVector_of_null (lorentz_comm (C n) _ ▸ h1) hv0]
    · rw [e4, lorentz_midVector_of_null h3 hv0]
    · exact absurd hv hvw

/-- The weights of a vertex are positive exactly on the vertices averaged. -/
theorem midWeight_spec {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) (x : ι ⊕ Finset ι) :
    0 ≤ midWeight P C v x ∧ (0 < midWeight P C v x ↔ x ∈ v) := by
  classical
  obtain ⟨n, s, t, hf, hv⟩ := exists_flag_of_vertex hc hv
  obtain ⟨h1, h2, h3⟩ := h.lorentz_flag_neg hf
  have hst : s ≠ t := hf.2.2.2.1
  obtain ⟨e1, e2, e3, e4, e5⟩ := midWeight_flag (P := P) (C := C) n hst
  have ha : 0 < (-lorentz (C n) (cornerVector P s))⁻¹ := inv_pos.2 (neg_pos.2 h1)
  have hb : 0 < (-lorentz (cornerVector P s) (cornerVector P t))⁻¹ := inv_pos.2 (neg_pos.2 h3)
  have hg : 0 < ((-lorentz (C n) (cornerVector P s) - lorentz (C n) (cornerVector P t)) *
      (-lorentz (cornerVector P s) (cornerVector P t))⁻¹)⁻¹ :=
    inv_pos.2 (mul_pos (by linarith) hb)
  generalize ((-lorentz (C n) (cornerVector P s) - lorentz (C n) (cornerVector P t)) *
      (-lorentz (cornerVector P s) (cornerVector P t))⁻¹)⁻¹ = g at e2 hg
  generalize (-lorentz (C n) (cornerVector P s))⁻¹ = a at e3 ha
  generalize (-lorentz (cornerVector P s) (cornerVector P t))⁻¹ = b at e2 e4 hb
  rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [e1, e2, e3, e4, e5, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  all_goals
    by_cases hxn : Sum.inl n = x
    · subst hxn
      simp [ha, ha.le, hg, hg.le]
    by_cases hxs : Sum.inr s = x
    · subst hxs
      simp [hst, hst.symm, ha, ha.le, hb, hb.le, mul_pos hg hb, (mul_pos hg hb).le]
    by_cases hxt : Sum.inr t = x
    · subst hxt
      simp [hst, hst.symm, hb, hb.le, mul_pos hg hb, (mul_pos hg hb).le]
    simp [hxn, hxs, hxt, Ne.symm hxn, Ne.symm hxs, Ne.symm hxt]

/-- The weights of a vertex are nonnegative. -/
theorem midWeight_nonneg {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) (x : ι ⊕ Finset ι) : 0 ≤ midWeight P C v x :=
  (h.midWeight_spec hc hv x).1

/-- The weights of a vertex are supported on the vertices it averages. -/
theorem support_midWeight {c : Finset (Finset (ι ⊕ Finset ι))} (hc : c ∈ midCells P A)
    {v : Finset (ι ⊕ Finset ι)} (hv : v ∈ c) : (midWeight P C v).support = v := by
  ext x
  rw [Finsupp.mem_support_iff, ← (h.midWeight_spec hc hv x).2]
  exact ⟨fun hne => (h.midWeight_spec hc hv x).1.lt_of_ne' hne, ne_of_gt⟩

end IsFrame

/-- The weights on the flags of weights on the subdivision. -/
def flagWeight (P : RightAngledWalls ι) (C : ι → Fin 4 → ℝ) :
    (Finset (ι ⊕ Finset ι) →₀ ℝ) →ₗ[ℝ] (ι ⊕ Finset ι) →₀ ℝ :=
  Finsupp.linearCombination ℝ (midWeight P C)

/-- They give the same vector. -/
theorem point_flagWeight (c : Finset (ι ⊕ Finset ι) →₀ ℝ) :
    point (flagPos P C) (flagWeight P C c) = point (midPos P C) c := by
  rw [flagWeight, point, point, Finsupp.apply_linearCombination]
  congr 1
  exact congrArg _ (funext point_midWeight)

open Classical in
/-- The weights on the six triangles of a flag determined by weights on the flag. -/
def midCoords (P : RightAngledWalls ι) (C : ι → Fin 4 → ℝ) (n : ι) (s t : Finset ι)
    (d : (ι ⊕ Finset ι) →₀ ℝ) : Finset (ι ⊕ Finset ι) →₀ ℝ :=
  let a := d (Sum.inl n)
  let x := d (Sum.inr s)
  let y := d (Sum.inr t)
  let b := -lorentz (cornerVector P s) (cornerVector P t)
  let r := max 0 (min (a - |x - y|) (b * min x y)) / b
  Finsupp.single {Sum.inl n} (max (a - |x - y| - b * min x y) 0) +
    Finsupp.single {Sum.inl n, Sum.inr s, Sum.inr t}
      (r * (-lorentz (C n) (cornerVector P s) - lorentz (C n) (cornerVector P t))) +
    Finsupp.single {Sum.inr s, Sum.inr t} ((min x y - r) * b) +
    (Finsupp.single {Sum.inl n, Sum.inr s}
        (min a (max (x - y) 0) * -lorentz (C n) (cornerVector P s)) +
      Finsupp.single {Sum.inl n, Sum.inr t}
        (min a (max (y - x) 0) * -lorentz (C n) (cornerVector P t))) +
    (Finsupp.single {Sum.inr s} (max (x - y - a) 0) +
      Finsupp.single {Sum.inr t} (max (y - x - a) 0))

/-- They do not depend on the order of the corners. -/
theorem midCoords_comm (n : ι) (s t : Finset ι) (d : (ι ⊕ Finset ι) →₀ ℝ) :
    midCoords P C n t s d = midCoords P C n s t d := by
  classical
  simp only [midCoords, abs_sub_comm (d (Sum.inr t)), min_comm (d (Sum.inr t)),
    lorentz_comm (cornerVector P t), Finset.pair_comm (Sum.inr t : ι ⊕ Finset ι) (Sum.inr s)]
  rw [add_comm (Finsupp.single {Sum.inl n, Sum.inr t} _),
    add_comm (Finsupp.single {Sum.inr t} _),
    show -lorentz (C n) (cornerVector P t) - lorentz (C n) (cornerVector P s) =
      -lorentz (C n) (cornerVector P s) - lorentz (C n) (cornerVector P t) by ring]

/-- Weights on three keys. -/
theorem eq_single_add_single_add_single {V : Type*} [DecidableEq V] {c : V →₀ ℝ} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hc : c.support ⊆ {u, v, w}) :
    c = Finsupp.single u (c u) + Finsupp.single v (c v) + Finsupp.single w (c w) := by
  ext x
  by_cases hu : x = u
  · simp [hu, huv, huw]
  by_cases hv : x = v
  · simp [hv, huv.symm, hvw]
  by_cases hw : x = w
  · simp [hw, huw.symm, hvw.symm]
  · have : x ∉ c.support := fun hx => by simpa [hu, hv, hw] using hc hx
    simp [Finsupp.notMem_support_iff.1 this, hu, hv, hw]

open Classical in
/-- The vertices of a triangle which lie in another flag lie in one of its six triangles. -/
theorem exists_subset_cell {cell : Finset (Finset (ι ⊕ Finset ι))} (hcell : cell ∈ midCells P A)
    {n : ι} {s t : Finset ι} {u : Finset (Finset (ι ⊕ Finset ι))} (hu : u ⊆ cell)
    (husub : ∀ v ∈ u, v ⊆ {Sum.inl n, Sum.inr s, Sum.inr t}) :
    ∃ s' t', ((s' = s ∧ t' = t) ∨ (s' = t ∧ t' = s)) ∧
      (u ⊆ {{Sum.inl n}, {Sum.inl n, Sum.inr s', Sum.inr t'}, {Sum.inl n, Sum.inr s'}} ∨
      u ⊆ {{Sum.inl n, Sum.inr s'}, {Sum.inl n, Sum.inr s', Sum.inr t'},
        {Sum.inr s', Sum.inr t'}} ∨
      u ⊆ {{Sum.inl n, Sum.inr s'}, {Sum.inr s', Sum.inr t'}, {Sum.inr s'}}) := by
  obtain ⟨n', s', t', hf', he⟩ := hcell
  have hst' : s' ≠ t' := hf'.2.2.2.1
  obtain ⟨a, b, hab, ha⟩ : ∃ a b, ((a = s ∧ b = t) ∨ (a = t ∧ b = s)) ∧
      (s' = s ∨ s' = t → a = s') := by
    by_cases hs' : s' = t
    · exact ⟨t, s, .inr ⟨rfl, rfl⟩, fun _ => hs'.symm⟩
    · exact ⟨s, t, .inl ⟨rfl, rfl⟩, fun hh => (hh.resolve_right hs').symm⟩
  refine ⟨a, b, hab, ?_⟩
  have hn' : ∀ v ∈ u, Sum.inl n' ∈ v → n' = n := fun v hv hx => by simpa using husub v hv hx
  have hs' : ∀ v ∈ u, Sum.inr s' ∈ v → a = s' := fun v hv hx =>
    ha (by simpa using husub v hv hx)
  have ht' : ∀ v ∈ u, Sum.inr s' ∈ v → Sum.inr t' ∈ v → b = t' := fun v hv hx hy => by
    have hy' : t' = s ∨ t' = t := by simpa using husub v hv hy
    have := hs' v hv hx
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hy'.resolve_left fun e => hst' (this ▸ e.symm)).symm
    · exact (hy'.resolve_right fun e => hst' (this ▸ e.symm)).symm
  rcases he with rfl | rfl | rfl
  · refine .inl fun v hv => ?_
    have hvc := hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvc ⊢
    rcases hvc with rfl | rfl | rfl
    · rw [hn' _ hv (by simp)]; simp
    · rw [hn' _ hv (by simp), hs' _ hv (by simp), ht' _ hv (by simp) (by simp)]; simp
    · rw [hn' _ hv (by simp), hs' _ hv (by simp)]; simp
  · refine .inr (.inl fun v hv => ?_)
    have hvc := hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvc ⊢
    rcases hvc with rfl | rfl | rfl
    · rw [hn' _ hv (by simp), hs' _ hv (by simp)]; simp
    · rw [hn' _ hv (by simp), hs' _ hv (by simp), ht' _ hv (by simp) (by simp)]; simp
    · rw [hs' _ hv (by simp), ht' _ hv (by simp) (by simp)]; simp
  · refine .inr (.inr fun v hv => ?_)
    have hvc := hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvc ⊢
    rcases hvc with rfl | rfl | rfl
    · rw [hn' _ hv (by simp), hs' _ hv (by simp)]; simp
    · rw [hs' _ hv (by simp), ht' _ hv (by simp) (by simp)]; simp
    · rw [hs' _ hv (by simp)]; simp

open Classical in
/-- The triangles of the subdivision lie in flags. -/
theorem exists_flag_forall_subset {cell : Finset (Finset (ι ⊕ Finset ι))}
    (hcell : cell ∈ midCells P A) :
    ∃ n s t, IsFlag P A n s t ∧ ∀ v ∈ cell, v ⊆ {Sum.inl n, Sum.inr s, Sum.inr t} := by
  obtain ⟨n, s, t, hf, he⟩ := hcell
  refine ⟨n, s, t, hf, fun v hv => ?_⟩
  rcases he with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl <;> simp [Finset.insert_subset_iff]

namespace IsFrame

variable (h : IsFrame P A C)
include h

open Classical in
/-- Weights on one of the first three triangles of a flag are recovered from their flag weights. -/
theorem midCoords_flagWeight {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t)
    {c : Finset (ι ⊕ Finset ι) →₀ ℝ} (hc : ∀ v, 0 ≤ c v)
    (hs : c.support ⊆ {{Sum.inl n}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inl n, Sum.inr s}} ∨
      c.support ⊆
        {{Sum.inl n, Sum.inr s}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inr s, Sum.inr t}} ∨
      c.support ⊆ {{Sum.inl n, Sum.inr s}, {Sum.inr s, Sum.inr t}, {Sum.inr s}}) :
    midCoords P C n s t (flagWeight P C c) = c := by
  obtain ⟨h1, h2, h3⟩ := h.lorentz_flag_neg hf
  have hst : s ≠ t := hf.2.2.2.1
  obtain ⟨e1, e2, e3, e4, e5⟩ := midWeight_flag (P := P) (C := C) n hst
  set bs := -lorentz (C n) (cornerVector P s) with hbs
  set b := -lorentz (cornerVector P s) (cornerVector P t) with hb
  have hbs0 : 0 < bs := neg_pos.2 h1
  have hb0 : 0 < b := neg_pos.2 h3
  set g := bs - lorentz (C n) (cornerVector P t) with hg
  have hg0 : 0 < g := by linarith
  have hns : (Sum.inl n : ι ⊕ Finset ι) ≠ Sum.inr s := Sum.inl_ne_inr
  have hnt : (Sum.inl n : ι ⊕ Finset ι) ≠ Sum.inr t := Sum.inl_ne_inr
  have hst' : (Sum.inr s : ι ⊕ Finset ι) ≠ Sum.inr t := by simpa using hst
  have ne1 : ({Sum.inl n} : Finset (ι ⊕ Finset ι)) ≠ {Sum.inl n, Sum.inr s, Sum.inr t} :=
    fun e => by simpa [hst] using congrArg Finset.card e
  have ne2 : ({Sum.inl n} : Finset (ι ⊕ Finset ι)) ≠ {Sum.inl n, Sum.inr s} :=
    fun e => by simpa using congrArg Finset.card e
  have ne3 : ({Sum.inl n, Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) ≠
      {Sum.inl n, Sum.inr s} :=
    fun e => by simpa [hst] using congrArg Finset.card e
  have ne4 : ({Sum.inl n, Sum.inr s} : Finset (ι ⊕ Finset ι)) ≠ {Sum.inr s, Sum.inr t} :=
    fun e => by simpa using (Finset.ext_iff.1 e (Sum.inl n)).1 (by simp)
  have ne5 : ({Sum.inl n, Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) ≠
      {Sum.inr s, Sum.inr t} :=
    fun e => by simpa [hst] using congrArg Finset.card e
  have ne6 : ({Sum.inl n, Sum.inr s} : Finset (ι ⊕ Finset ι)) ≠ {Sum.inr s} :=
    fun e => by simpa using congrArg Finset.card e
  have ne7 : ({Sum.inr s, Sum.inr t} : Finset (ι ⊕ Finset ι)) ≠ {Sum.inr s} :=
    fun e => by simpa [hst] using congrArg Finset.card e
  rcases hs with hs | hs | hs
  · have e := eq_single_add_single_add_single ne1 ne2 ne3 hs
    set p := c {Sum.inl n}
    set cq := c {Sum.inl n, Sum.inr s, Sum.inr t}
    set ce := c {Sum.inl n, Sum.inr s}
    obtain ⟨r, hr, hcq⟩ : ∃ r, 0 ≤ r ∧ cq = r * g :=
      ⟨cq / g, div_nonneg (hc _) hg0.le, (div_mul_cancel₀ _ hg0.ne').symm⟩
    obtain ⟨k, hk, hce⟩ : ∃ k, 0 ≤ k ∧ ce = k * bs :=
      ⟨ce / bs, div_nonneg (hc _) hbs0.le, (div_mul_cancel₀ _ hbs0.ne').symm⟩
    have hd : flagWeight P C c = Finsupp.single (Sum.inl n) (p + k + b * r) +
        Finsupp.single (Sum.inr s) (k + r) + Finsupp.single (Sum.inr t) r := by
      conv_lhs => rw [e]
      ext x
      simp [flagWeight, e1, e2, e3, hcq, hce, Finsupp.single_apply]
      field_simp
      split_ifs <;> ring
    simp only [midCoords, hd, Finsupp.add_apply, Finsupp.single_apply, hns, hnt, hns.symm,
      hnt.symm, hst', hst'.symm, if_true, if_false, add_zero, zero_add, ← hbs, ← hb, ← hg]
    have hp : 0 ≤ p := hc _
    have hbr := mul_nonneg hb0.le hr
    rw [show k + r - r = k by ring, abs_of_nonneg hk, min_eq_right (show r ≤ k + r by linarith),
      show r - (k + r) = -k by ring, max_eq_right (show (-k : ℝ) ≤ 0 by linarith),
      max_eq_left hk, min_eq_right (show k ≤ p + k + b * r by linarith),
      show p + k + b * r - k = p + b * r by ring, show p + b * r - b * r = p by ring,
      max_eq_left hp, min_eq_right (show b * r ≤ p + b * r by linarith), max_eq_right hbr,
      mul_div_cancel_left₀ r hb0.ne', sub_self, zero_mul,
      max_eq_right (show k - (p + k + b * r) ≤ 0 by linarith),
      max_eq_right (show -k - (p + k + b * r) ≤ 0 by linarith),
      min_eq_right (show (0 : ℝ) ≤ p + k + b * r by linarith), ← hcq, ← hce]
    simp only [zero_mul, Finsupp.single_zero, add_zero]
    exact e.symm
  · have e := eq_single_add_single_add_single ne3.symm ne4 ne5 hs
    set ce := c {Sum.inl n, Sum.inr s}
    set cq := c {Sum.inl n, Sum.inr s, Sum.inr t}
    set cm := c {Sum.inr s, Sum.inr t}
    obtain ⟨r, hr, hcq⟩ : ∃ r, 0 ≤ r ∧ cq = r * g :=
      ⟨cq / g, div_nonneg (hc _) hg0.le, (div_mul_cancel₀ _ hg0.ne').symm⟩
    obtain ⟨k, hk, hce⟩ : ∃ k, 0 ≤ k ∧ ce = k * bs :=
      ⟨ce / bs, div_nonneg (hc _) hbs0.le, (div_mul_cancel₀ _ hbs0.ne').symm⟩
    obtain ⟨m, hm, hcm⟩ : ∃ m, 0 ≤ m ∧ cm = m * b :=
      ⟨cm / b, div_nonneg (hc _) hb0.le, (div_mul_cancel₀ _ hb0.ne').symm⟩
    have hd : flagWeight P C c = Finsupp.single (Sum.inl n) (k + b * r) +
        Finsupp.single (Sum.inr s) (k + r + m) + Finsupp.single (Sum.inr t) (r + m) := by
      conv_lhs => rw [e]
      ext x
      simp [flagWeight, e2, e3, e4, hcq, hce, hcm, Finsupp.single_apply]
      field_simp
      split_ifs <;> ring
    simp only [midCoords, hd, Finsupp.add_apply, Finsupp.single_apply, hns, hnt, hns.symm,
      hnt.symm, hst', hst'.symm, if_true, if_false, add_zero, zero_add, ← hbs, ← hb, ← hg]
    have hbr := mul_nonneg hb0.le hr
    have hbm := mul_nonneg hb0.le hm
    rw [show k + r + m - (r + m) = k by ring, abs_of_nonneg hk,
      min_eq_right (show r + m ≤ k + r + m by linarith),
      show r + m - (k + r + m) = -k by ring, max_eq_right (show (-k : ℝ) ≤ 0 by linarith),
      max_eq_left hk, min_eq_right (show k ≤ k + b * r by linarith),
      show k + b * r - k = b * r by ring,
      max_eq_right (show b * r - b * (r + m) ≤ 0 by linarith),
      min_eq_left (show b * r ≤ b * (r + m) by linarith), max_eq_right hbr,
      mul_div_cancel_left₀ r hb0.ne', add_sub_cancel_left,
      max_eq_right (show k - (k + b * r) ≤ 0 by linarith),
      max_eq_right (show -k - (k + b * r) ≤ 0 by linarith),
      min_eq_right (show (0 : ℝ) ≤ k + b * r by linarith), ← hcq, ← hce, ← hcm]
    simp only [zero_mul, Finsupp.single_zero, add_zero, zero_add]
    conv_rhs => rw [e]
    abel
  · have e := eq_single_add_single_add_single ne4 ne6 ne7 hs
    set ce := c {Sum.inl n, Sum.inr s}
    set cm := c {Sum.inr s, Sum.inr t}
    set p := c {Sum.inr s}
    obtain ⟨k, hk, hce⟩ : ∃ k, 0 ≤ k ∧ ce = k * bs :=
      ⟨ce / bs, div_nonneg (hc _) hbs0.le, (div_mul_cancel₀ _ hbs0.ne').symm⟩
    obtain ⟨m, hm, hcm⟩ : ∃ m, 0 ≤ m ∧ cm = m * b :=
      ⟨cm / b, div_nonneg (hc _) hb0.le, (div_mul_cancel₀ _ hb0.ne').symm⟩
    have hd : flagWeight P C c = Finsupp.single (Sum.inl n) k +
        Finsupp.single (Sum.inr s) (k + m + p) + Finsupp.single (Sum.inr t) m := by
      conv_lhs => rw [e]
      ext x
      simp [flagWeight, e3, e4, e5, hce, hcm, Finsupp.single_apply]
      field_simp
      split_ifs <;> ring
    simp only [midCoords, hd, Finsupp.add_apply, Finsupp.single_apply, hns, hnt, hns.symm,
      hnt.symm, hst', hst'.symm, if_true, if_false, add_zero, zero_add, ← hbs, ← hb, ← hg]
    have hp : 0 ≤ p := hc _
    have hbm := mul_nonneg hb0.le hm
    rw [show k + m + p - m = k + p by ring, abs_of_nonneg (show 0 ≤ k + p by linarith),
      min_eq_right (show m ≤ k + m + p by linarith),
      show m - (k + m + p) = -(k + p) by ring,
      max_eq_right (show -(k + p) ≤ 0 by linarith),
      max_eq_left (show 0 ≤ k + p by linarith), min_eq_left (show k ≤ k + p by linarith),
      show k - (k + p) = -p by ring, max_eq_right (show -p - b * m ≤ 0 by linarith),
      min_eq_left (show -p ≤ b * m by linarith), max_eq_left (show -p ≤ 0 by linarith),
      show k + p - k = p by ring, max_eq_left hp,
      max_eq_right (show -(k + p) - k ≤ 0 by linarith),
      min_eq_right hk, zero_div, sub_zero, ← hce, ← hcm]
    simp only [zero_mul, Finsupp.single_zero, add_zero, zero_add]
    conv_rhs => rw [e]
    abel

open Classical in
/-- Flag weights are positive exactly on the vertices averaged by vertices with weight. -/
theorem flagWeight_spec {cell : Finset (Finset (ι ⊕ Finset ι))} (hcell : cell ∈ midCells P A)
    {c : Finset (ι ⊕ Finset ι) →₀ ℝ} (hc : ∀ v, 0 ≤ c v) (hs : c.support ⊆ cell)
    (x : ι ⊕ Finset ι) :
    0 ≤ flagWeight P C c x ∧ (x ∈ (flagWeight P C c).support ↔ ∃ v ∈ c.support, x ∈ v) := by
  have e : flagWeight P C c x = ∑ v ∈ c.support, c v * midWeight P C v x := by
    simp [flagWeight, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  have hn : ∀ v ∈ c.support, 0 ≤ c v * midWeight P C v x := fun v hv =>
    mul_nonneg (hc v) (h.midWeight_nonneg hcell (hs hv) x)
  refine ⟨e ▸ Finset.sum_nonneg hn, ?_⟩
  rw [Finsupp.mem_support_iff, e, Ne, Finset.sum_eq_zero_iff_of_nonneg hn]
  simp only [not_forall, exists_prop, mul_eq_zero, not_or]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  change c v ≠ 0 ∧ midWeight P C v x ≠ 0 ↔ _
  rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff, h.support_midWeight hcell (hs hv)]
  exact and_iff_right hv

open Classical in
/-- Every weight on a flag, heavier on the first corner, comes from one of its first three
triangles. -/
theorem exists_flagWeight_eq {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t)
    {d : (ι ⊕ Finset ι) →₀ ℝ} (hd : ∀ x, 0 ≤ d x)
    (hds : d.support ⊆ {Sum.inl n, Sum.inr s, Sum.inr t})
    (hle : d (Sum.inr t) ≤ d (Sum.inr s)) :
    ∃ c ∈ coords (midCells P A), flagWeight P C c = d := by
  obtain ⟨h1, h2, h3⟩ := h.lorentz_flag_neg hf
  have hst : s ≠ t := hf.2.2.2.1
  obtain ⟨e1, e2, e3, e4, e5⟩ := midWeight_flag (P := P) (C := C) n hst
  set bs := -lorentz (C n) (cornerVector P s) with hbs
  set b := -lorentz (cornerVector P s) (cornerVector P t) with hb
  have hbs0 : 0 < bs := neg_pos.2 h1
  have hb0 : 0 < b := neg_pos.2 h3
  set g := bs - lorentz (C n) (cornerVector P t) with hg
  have hg0 : 0 < g := by linarith
  have de : d = Finsupp.single (Sum.inl n) (d (Sum.inl n)) +
      Finsupp.single (Sum.inr s) (d (Sum.inr s)) + Finsupp.single (Sum.inr t) (d (Sum.inr t)) :=
    eq_single_add_single_add_single Sum.inl_ne_inr Sum.inl_ne_inr (by simpa using hst) hds
  set a := d (Sum.inl n)
  set x := d (Sum.inr s)
  set y := d (Sum.inr t)
  have mk : ∀ {u v w : Finset (ι ⊕ Finset ι)} {p q r : ℝ},
      ({u, v, w} : Finset _) ∈ midCells P A → 0 ≤ p → 0 ≤ q → 0 ≤ r →
      Finsupp.single u p + Finsupp.single v q + Finsupp.single w r ∈ coords (midCells P A) := by
    intro u v w p q r hm hp hq hr
    refine ⟨fun z => ?_, _, hm, Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans (by simp))
        (Finsupp.support_single_subset.trans (by simp))))
      (Finsupp.support_single_subset.trans (by simp)))⟩
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> linarith
  have hy : 0 ≤ y := hd _
  rcases le_or_gt (b * y) (a - (x - y)) with hD | hD
  · refine ⟨_, mk (u := {Sum.inl n}) (v := {Sum.inl n, Sum.inr s, Sum.inr t})
      (w := {Sum.inl n, Sum.inr s}) (p := a - (x - y) - b * y) (q := y * g) (r := (x - y) * bs)
      ⟨n, s, t, hf, .inl (by simp)⟩ (by linarith) (mul_nonneg hy hg0.le)
      (mul_nonneg (by linarith) hbs0.le), ?_⟩
    conv_rhs => rw [de]
    ext z
    simp [flagWeight, e1, e2, e3, Finsupp.single_apply]
    field_simp
    split_ifs <;> ring
  rcases le_or_gt 0 (a - (x - y)) with hD' | hD'
  · refine ⟨_, mk (u := {Sum.inl n, Sum.inr s}) (v := {Sum.inl n, Sum.inr s, Sum.inr t})
      (w := {Sum.inr s, Sum.inr t}) (p := (x - y) * bs) (q := (a - (x - y)) / b * g)
      (r := b * y - (a - (x - y)))
      ⟨n, s, t, hf, .inr (.inl (by simp))⟩ (mul_nonneg (by linarith) hbs0.le)
      (mul_nonneg (div_nonneg hD' hb0.le) hg0.le) (by linarith), ?_⟩
    conv_rhs => rw [de]
    ext z
    simp [flagWeight, e2, e3, e4, Finsupp.single_apply]
    field_simp
    split_ifs <;> ring
  · refine ⟨_, mk (u := {Sum.inl n, Sum.inr s}) (v := {Sum.inr s, Sum.inr t})
      (w := {Sum.inr s}) (p := a * bs) (q := y * b) (r := x - y - a)
      ⟨n, s, t, hf, .inr (.inr (by simp))⟩ (mul_nonneg (hd _) hbs0.le)
      (mul_nonneg hy hb0.le) (by linarith), ?_⟩
    conv_rhs => rw [de]
    ext z
    simp [flagWeight, e3, e4, e5, Finsupp.single_apply]
    field_simp
    split_ifs <;> ring

open Classical in
/-- Weights on the subdivision give weights on the flags. -/
theorem flagWeight_mem {c : Finset (ι ⊕ Finset ι) →₀ ℝ} {n : ι} {s t : Finset ι}
    {cell : Finset (Finset (ι ⊕ Finset ι))} (hf : IsFlag P A n s t) (hcell : cell ∈ midCells P A)
    (hsub : ∀ v ∈ cell, v ⊆ {Sum.inl n, Sum.inr s, Sum.inr t}) (hc : ∀ v, 0 ≤ c v)
    (hs : c.support ⊆ cell) :
    (flagWeight P C c).support ⊆ {Sum.inl n, Sum.inr s, Sum.inr t} ∧
      flagWeight P C c ∈ coords (flagCells P A) := by
  have hsupp : (flagWeight P C c).support ⊆ {Sum.inl n, Sum.inr s, Sum.inr t} := fun x hx => by
    obtain ⟨v, hv, hxv⟩ := (h.flagWeight_spec hcell hc hs x).2.1 hx
    exact hsub v (hs hv) hxv
  exact ⟨hsupp, fun x => (h.flagWeight_spec hcell hc hs x).1, _, ⟨n, s, t, hf, rfl⟩,
    hsupp.trans (by simp)⟩

/-- **The subdivision of the flags is a complex on the bent surface.** -/
theorem isComplex_midCells (hF : IsComplex P A (flagCells P A) (flagPos P C)) :
    IsComplex P A (midCells P A) (midPos P C) where
  injOn := by
    classical
    intro c hc c' hc' he
    obtain ⟨h0, cell, hcell, hs⟩ := hc
    obtain ⟨h0', cell', hcell', hs'⟩ := hc'
    obtain ⟨n, s, t, hf, hsub⟩ := exists_flag_forall_subset hcell
    obtain ⟨n', s', t', hf', hsub'⟩ := exists_flag_forall_subset hcell'
    obtain ⟨hd, hdc⟩ := h.flagWeight_mem hf hcell hsub h0 hs
    have hde : flagWeight P C c = flagWeight P C c' :=
      hF.injOn hdc (h.flagWeight_mem hf' hcell' hsub' h0' hs').2 (by
        simpa only [point_flagWeight] using he)
    have key : ∀ {c : Finset (ι ⊕ Finset ι) →₀ ℝ} {cell : Finset (Finset (ι ⊕ Finset ι))},
        cell ∈ midCells P A → (∀ v, 0 ≤ c v) → c.support ⊆ cell →
        (flagWeight P C c).support ⊆ {Sum.inl n, Sum.inr s, Sum.inr t} →
        midCoords P C n s t (flagWeight P C c) = c := by
      intro c cell hcell h0 hs hd
      obtain ⟨a, b, hab, hu⟩ := exists_subset_cell hcell hs fun v hv x hx =>
        hd ((h.flagWeight_spec hcell h0 hs x).2.2 ⟨v, hv, hx⟩)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.midCoords_flagWeight hf h0 hu
      · rw [← midCoords_comm]
        exact h.midCoords_flagWeight hf.symm h0 hu
    rw [← key hcell h0 hs hd, hde, key hcell' h0' hs' (hde ▸ hd)]
  cover := by
    classical
    intro v hv
    obtain ⟨d, ⟨hd, cell, ⟨n, s, t, hf, rfl⟩, hds⟩, rfl⟩ := hF.cover hv
    have hds' : d.support ⊆ {Sum.inl n, Sum.inr s, Sum.inr t} := hds.trans (by simp)
    obtain ⟨c, hc, he⟩ : ∃ c ∈ coords (midCells P A), flagWeight P C c = d := by
      rcases le_total (d (Sum.inr t)) (d (Sum.inr s)) with hle | hle
      · exact h.exists_flagWeight_eq hf hd hds' hle
      · exact h.exists_flagWeight_eq hf.symm hd
          (by rwa [Finset.pair_comm (Sum.inr t : ι ⊕ Finset ι)]) hle
    exact ⟨c, hc, by rw [← point_flagWeight, he]⟩
  locallyFinite := by
    classical
    intro v hv
    obtain ⟨U, hU, hfin⟩ := hF.locallyFinite v hv
    refine ⟨U, hU, (hfin.biUnion fun f _ => (f.powerset.powerset).finite_toSet).subset ?_⟩
    rintro cell ⟨hcell, w, hwU, c, ⟨h0, _, rfl, hs⟩, rfl⟩
    obtain ⟨n, s, t, hf, hsub⟩ := exists_flag_forall_subset hcell
    obtain ⟨hsupp, -⟩ := h.flagWeight_mem hf hcell hsub h0 hs
    refine mem_iUnion₂.2 ⟨_, ⟨⟨n, s, t, hf, rfl⟩, _, hwU, flagWeight P C c,
      ⟨fun x => (h.flagWeight_spec hcell h0 hs x).1, _, rfl, hsupp.trans (by simp)⟩,
      point_flagWeight c⟩, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro v hv
    exact Finset.mem_powerset.2 ((hsub v hv).trans (by simp))
  finite_near_corner := hF.finite_near_corner

end IsFrame

end Kleinian.Gluing.Pairing
