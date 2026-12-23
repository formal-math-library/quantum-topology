/-
The sphere with four punctures cut into an ordinary triangle and three self-folded ones.
-/
import Canon.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FareySet.SurfaceFeed

/-!
# The sphere with four punctures glued from three self-folded triangles

The matrices of determinant one whose lower left entry is divisible by `9` and whose upper left
entry is `1` modulo `3` form a free group on three generators, the fundamental group of the sphere
with four punctures.  Under it the Farey triangulation has six classes of edges and four classes
of faces: a triangle with the three loops `0`, `1`, `2` as sides, and inside the loop `i` a
triangle folded along the edge `i + 3`.

## Main definitions

* `FurtherTheory.FoldedSphere.group`: the group of these matrices.
* `FurtherTheory.FoldedSphere.triangulation`: the ideal triangulation.

## Main statements

* `FurtherTheory.FoldedSphere.isFoldedEdge_iff`: the folded edges are `3`, `4` and `5`.
* `FurtherTheory.FoldedSphere.enclosingEdge_eq`: the edge `i + 3` stands for the loop `i`.
* `FurtherTheory.FoldedSphere.signedAdjacency_eq`: the signed adjacency matrix.
* `FurtherTheory.FoldedSphere.card_orbits`: the surface has four punctures.
-/

open FareySet FareySet.Modular FareySet.IdealTriangulation
open scoped MatrixGroups

namespace FurtherTheory

namespace FoldedSphere

/-! ### The group -/

/-- The matrices of determinant one with lower left entry divisible by `9` and upper left entry
`1` modulo `3`. -/
def group : Subgroup SL(2, ℤ) where
  carrier := {g | (9 : ℤ) ∣ g 1 0 ∧ (3 : ℤ) ∣ g 0 0 - 1}
  mul_mem' := by
    rintro g h ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ ⟨⟨l, hl⟩, ⟨n, hn⟩⟩
    have hg : g 0 0 = 1 + 3 * m := by linear_combination hm
    have hh : h 0 0 = 1 + 3 * n := by linear_combination hn
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    refine ⟨⟨k * h 0 0 + g 1 1 * l, by rw [hk, hl]; ring⟩,
      ⟨m + n + 3 * m * n + 3 * g 0 1 * l, by rw [hg, hh, hl]; ring⟩⟩
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, ne_eq,
      one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]
    decide
  inv_mem' := by
    rintro g ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
    have hg : g 0 0 = 1 + 3 * m := by linear_combination hm
    have h := g.det_coe
    rw [Matrix.det_fin_two, hk, hg] at h
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨⟨-k, by rw [hk]; ring⟩, ⟨3 * g 0 1 * k - m * g 1 1, by linear_combination h⟩⟩

/-- Membership in the group. -/
theorem mem_group {g : SL(2, ℤ)} : g ∈ group ↔ (9 : ℤ) ∣ g 1 0 ∧ (3 : ℤ) ∣ g 0 0 - 1 :=
  Iff.rfl

/-- The cusps of the upper half plane with the action of the group form a Farey set: the group
has no element of finite order other than the identity. -/
instance isFareyAction_group : IsFareyAction group Cusp := by
  rw [isFareyAction_iff]
  intro g n hn hg
  have h' : (g : SL(2, ℤ)) ^ n = 1 := by
    rw [← Subgroup.coe_pow, hg, Subgroup.coe_one]
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := mem_group.mp g.2
  have hdet := (g : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  by_cases ht : 2 ≤ |(g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1|
  · obtain ⟨e01, e10⟩ := offDiag_eq_zero_of_pow_eq_one (g : SL(2, ℤ)) ht hn h'
    have hdet' := hdet
    rw [e01, zero_mul, sub_zero] at hdet'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet' with ⟨e00, e11⟩ | ⟨e00, e11⟩
    · exact Subtype.ext (eq_one_of_apply e00 e01 e10 e11)
    · omega
  · exfalso
    rw [not_le, abs_lt] at ht
    have hd : (g : SL(2, ℤ)) 1 1 - 1 =
        3 * (3 * (g : SL(2, ℤ)) 0 1 * k - m * (g : SL(2, ℤ)) 1 1) := by
      rw [hk] at hdet
      linear_combination hdet - (g : SL(2, ℤ)) 1 1 * hm
    have ht' : (g : SL(2, ℤ)) 1 1 = -1 - (g : SL(2, ℤ)) 0 0 := by
      generalize 3 * (g : SL(2, ℤ)) 0 1 * k - m * (g : SL(2, ℤ)) 1 1 = A at hd
      omega
    have hm' : (g : SL(2, ℤ)) 0 0 = 1 + 3 * m := by linear_combination hm
    rw [ht', hk, hm'] at hdet
    have : 9 * (m + m * m + (g : SL(2, ℤ)) 0 1 * k) = -3 := by linear_combination -hdet
    generalize m + m * m + (g : SL(2, ℤ)) 0 1 * k = A at this
    omega

/-! ### The six edges -/

/-- The index of a pair of vectors with determinant `e` and second coordinates `q` and `s` modulo
`9`. -/
def index (e q s : ZMod 9) : Fin 6 :=
  Fin.ofNat 6 ((e * q * s * (s ^ 2 - q ^ 2)).val / 3 + if 3 * (q * s) = 0 then 3 else 0)

/-- The index does not depend on the order of the two vectors. -/
theorem index_symm (e q s : ZMod 9) : index (-e) s q = index e q s := by
  have h : -e * s * q * (q ^ 2 - s ^ 2) = e * q * s * (s ^ 2 - q ^ 2) := by ring
  rw [index, index, h, mul_comm s q]

/-- The index does not change when the first vector is replaced by its opposite. -/
theorem index_neg_left (e q s : ZMod 9) : index (-e) (-q) s = index e q s := by
  have h : -e * -q * s * (s ^ 2 - (-q) ^ 2) = e * q * s * (s ^ 2 - q ^ 2) := by ring
  have h' : 3 * (-q * s) = 0 ↔ 3 * (q * s) = 0 := by
    rw [neg_mul, mul_neg, neg_eq_zero]
  rw [index, index, h]
  simp only [h']

/-- The index does not change when the second vector is replaced by its opposite. -/
theorem index_neg_right (e q s : ZMod 9) : index (-e) q (-s) = index e q s := by
  have h := index_neg_left (-e) s q
  rw [neg_neg] at h
  rw [← index_symm (-e) q (-s), neg_neg, h, index_symm]

set_option maxRecDepth 100000 in
/-- The index does not change when the two coordinates are multiplied by a unit. -/
theorem index_mul : ∀ d q s : ZMod 9, 3 * d ≠ 0 → 3 * q ≠ 0 ∨ 3 * s ≠ 0 →
    index 1 (d * q) (d * s) = index 1 q s := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Two pairs of coordinates with the same index are proportional, up to a quarter turn. -/
theorem proportional_of_index_eq : ∀ q s q' s' : ZMod 9, 3 * q ≠ 0 ∨ 3 * s ≠ 0 →
    3 * q' ≠ 0 ∨ 3 * s' ≠ 0 → index 1 q s = index 1 q' s' →
    q' * s - s' * q = 0 ∨ s' * s + q' * q = 0 := by
  decide +kernel

/-- The index of two integer vectors. -/
def vecIndex (u v : ℤ × ℤ) : Fin 6 :=
  index (det u v : ℤ) (u.2 : ℤ) (v.2 : ℤ)

/-- The index of two vectors is symmetric. -/
theorem vecIndex_symm (u v : ℤ × ℤ) : vecIndex v u = vecIndex u v := by
  rw [vecIndex, vecIndex, det_swap u v, Int.cast_neg, index_symm]

/-- The index of two vectors does not change when the first is replaced by its opposite. -/
theorem vecIndex_neg_left (u v : ℤ × ℤ) : vecIndex (-u) v = vecIndex u v := by
  rw [vecIndex, vecIndex, det_neg_left, Prod.snd_neg, Int.cast_neg, Int.cast_neg, index_neg_left]

/-- The index of two vectors does not change when the second is replaced by its opposite. -/
theorem vecIndex_neg_right (u v : ℤ × ℤ) : vecIndex u (-v) = vecIndex u v := by
  rw [← vecIndex_symm, vecIndex_neg_left, vecIndex_symm]

/-- One of the second coordinates of two vectors of determinant `1` is prime to `3`. -/
theorem three_mul_ne_zero_or {u v : ℤ × ℤ} (h : det u v = 1) :
    3 * ((u.2 : ℤ) : ZMod 9) ≠ 0 ∨ 3 * ((v.2 : ℤ) : ZMod 9) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h9 : ∀ a : ℤ, 3 * ((a : ℤ) : ZMod 9) = 0 → (3 : ℤ) ∣ a := by
    intro a ha
    have : ((3 * a : ℤ) : ZMod 9) = 0 := by push_cast; exact ha
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * a) 9).mp this
    exact ⟨b, by push_cast at hb; omega⟩
  obtain ⟨a, ha⟩ := h9 _ hc.1
  obtain ⟨b, hb⟩ := h9 _ hc.2
  rw [det, ha, hb] at h
  have : 3 * (u.1 * b - a * v.1) = 1 := by linear_combination h
  omega

/-- The diagonal entries of a matrix of the group are prime to `3`. -/
theorem three_mul_apply_ne_zero {g : SL(2, ℤ)} (hg : g ∈ group) :
    3 * ((g 1 1 : ℤ) : ZMod 9) ≠ 0 := by
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := hg
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hk] at hdet
  intro h
  have : ((3 * g 1 1 : ℤ) : ZMod 9) = 0 := by push_cast; exact h
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * g 1 1) 9).mp this
  have hb' : g 1 1 = 3 * b := by push_cast at hb; omega
  rw [hb'] at hdet
  have : 3 * (g 0 0 * b - 3 * g 0 1 * k) = 1 := by linear_combination hdet
  omega

/-- The group preserves the index of two vectors of determinant `1`. -/
theorem vecIndex_act {g : SL(2, ℤ)} (hg : g ∈ group) {u v : ℤ × ℤ} (h : det u v = 1) :
    vecIndex (act g u) (act g v) = vecIndex u v := by
  have hc : ((g 1 0 : ℤ) : ZMod 9) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hg.1
  have key := index_mul _ _ _ (three_mul_apply_ne_zero hg) (three_mul_ne_zero_or h)
  rw [vecIndex, vecIndex, det_act, h]
  simp only [act]
  push_cast
  rw [hc, zero_mul, zero_add, zero_mul, zero_add]
  exact key

/-- The labelling of the pairs of cusps by the six edges of the sphere with four punctures. -/
def label (x y : Cusp) : Option (Fin 6) :=
  if |det (vec x) (vec y)| = 1 then some (vecIndex (vec x) (vec y)) else none

/-- The pairs that are edges of the Farey triangulation. -/
theorem label_isSome {x y : Cusp} : (label x y).isSome ↔ |det (vec x) (vec y)| = 1 := by
  simp only [label]
  split_ifs with h <;> simp [h]

/-- The pairs of a given index. -/
theorem label_eq_some {x y : Cusp} {i : Fin 6} :
    label x y = some i ↔ |det (vec x) (vec y)| = 1 ∧ vecIndex (vec x) (vec y) = i := by
  simp only [label]
  split_ifs with h <;> simp [h]

/-- The labelling is symmetric. -/
theorem label_symm (x y : Cusp) : label x y = label y x := by
  simp only [label, det_swap (vec x) (vec y), abs_neg, vecIndex_symm (vec x) (vec y)]

/-- For an edge of the Farey triangulation, homogeneous coordinates of the second end that form
a basis of determinant `1` with the primitive coordinates of the first end, with the index of
the edge. -/
theorem exists_det_eq_one_vecIndex {a b : Cusp} (h : |det (vec a) (vec b)| = 1) :
    ∃ v : ℤ × ℤ, det (vec a) v = 1 ∧ ofVec v = b ∧ (vec b = v ∨ vec b = -v) ∧
      vecIndex (vec a) v = vecIndex (vec a) (vec b) := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
  · exact ⟨vec b, h1, ofVec_vec b, Or.inl rfl, rfl⟩
  · refine ⟨-vec b, ?_, ?_, Or.inr (neg_neg _).symm, vecIndex_neg_right _ _⟩
    · rw [det_neg_right, h1, neg_neg]
    · rw [ofVec_neg, ofVec_vec]

/-- The labelling is invariant under the group. -/
theorem label_smul (g : group) (x y : Cusp) : label (g • x) (g • y) = label x y := by
  have h1 := abs_det_vec_smul (g : SL(2, ℤ)) x y
  simp only [label, Subgroup.smul_def, h1]
  split_ifs with h
  · congr 1
    obtain ⟨v, hv, -, hy, hi⟩ := exists_det_eq_one_vecIndex h
    have key := vecIndex_act g.2 hv
    have hneg : ∀ w : ℤ × ℤ, act (g : SL(2, ℤ)) (-w) = -act (g : SL(2, ℤ)) w := fun w => by
      simp only [act, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]
      ext <;> simp only <;> ring
    have hact : vecIndex (act (g : SL(2, ℤ)) (vec x)) (act (g : SL(2, ℤ)) (vec y)) =
        vecIndex (vec x) (vec y) := by
      rcases hy with hy | hy
      · rw [hy]; exact key
      · rw [hy, hneg, vecIndex_neg_right, vecIndex_neg_right]; exact key
    rcases vec_smul (g : SL(2, ℤ)) x with hx | hx <;>
      rcases vec_smul (g : SL(2, ℤ)) y with hy | hy <;>
      simp only [hx, hy, vecIndex_neg_left, vecIndex_neg_right, hact]
  · rfl

/-- A basis of determinant `1` is carried to another one, up to a common sign, by an element of the
group if their second coordinates are proportional modulo `9`. -/
theorem exists_smul_eq {u v p q : ℤ × ℤ} (h : det u v = 1) (h' : det p q = 1)
    (h9 : ((p.2 : ℤ) : ZMod 9) * (v.2 : ℤ) - (q.2 : ℤ) * (u.2 : ℤ) = 0) :
    ∃ g : group, g • ofVec u = ofVec p ∧ g • ofVec v = ofVec q := by
  have hu0 : u ≠ 0 := ne_zero_of_isCoprime (isCoprime_of_det_eq_one h).1
  have hv0 : v ≠ 0 := ne_zero_of_isCoprime (isCoprime_of_det_eq_one h).2
  have hd : (9 : ℤ) ∣ p.2 * v.2 - q.2 * u.2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact h9)
  obtain ⟨g, e1, e2, e00, -, e10, -⟩ := exists_act_eq h h'
  have hn' : det (-p) (-q) = 1 := by rw [det_neg_left, det_neg_right, neg_neg, h']
  obtain ⟨k, f1, f2, f00, -, f10, -⟩ := exists_act_eq h hn'
  by_cases hg : (3 : ℤ) ∣ g 0 0 - 1
  · have hmem : g ∈ group := mem_group.mpr ⟨by rw [e10]; exact hd, hg⟩
    refine ⟨⟨g, hmem⟩, ?_, ?_⟩
    · rw [Subgroup.mk_smul, smul_ofVec g hu0, e1]
    · rw [Subgroup.mk_smul, smul_ofVec g hv0, e2]
  · have hk : (3 : ℤ) ∣ k 0 0 - 1 := by
      have hneg : k 0 0 = -g 0 0 := by rw [f00, e00, Prod.fst_neg, Prod.fst_neg]; ring
      have hdet := g.det_coe
      obtain ⟨m, hm⟩ := hd
      rw [Matrix.det_fin_two, e10, hm] at hdet
      have h3 : ¬ (3 : ℤ) ∣ g 0 0 := by
        rintro ⟨n, hn⟩
        rw [hn] at hdet
        have : 3 * (n * g 1 1 - 3 * g 0 1 * m) = 1 := by linear_combination hdet
        omega
      omega
    have hmem : k ∈ group := by
      refine mem_group.mpr ⟨?_, hk⟩
      have : -p.2 * v.2 - -q.2 * u.2 = -(p.2 * v.2 - q.2 * u.2) := by ring
      rw [f10, Prod.snd_neg, Prod.snd_neg, this, dvd_neg]
      exact hd
    refine ⟨⟨k, hmem⟩, ?_, ?_⟩
    · rw [Subgroup.mk_smul, smul_ofVec k hu0, f1, ofVec_neg]
    · rw [Subgroup.mk_smul, smul_ofVec k hv0, f2, ofVec_neg]

/-- Two edges of the Farey triangulation with the same index are translates of each other under
the group. -/
theorem label_orbit (a b c d : Cusp) (i : Fin 6) (h1 : label a b = some i)
    (h2 : label c d = some i) : ∃ g : group, s(g • a, g • b) = s(c, d) := by
  rw [label_eq_some] at h1 h2
  obtain ⟨v, hv, hvb, -, hiv⟩ := exists_det_eq_one_vecIndex h1.1
  obtain ⟨w, hw, hwd, -, hiw⟩ := exists_det_eq_one_vecIndex h2.1
  have hi : vecIndex (vec a) v = vecIndex (vec c) w := by rw [hiv, hiw, h1.2, h2.2]
  rw [vecIndex, vecIndex, hv, hw, Int.cast_one] at hi
  rcases proportional_of_index_eq _ _ _ _ (three_mul_ne_zero_or hv) (three_mul_ne_zero_or hw) hi
    with h | h
  · obtain ⟨g, e1, e2⟩ := exists_smul_eq hv hw h
    rw [ofVec_vec, ofVec_vec] at e1
    rw [hvb, hwd] at e2
    exact ⟨g, by rw [e1, e2]⟩
  · have hw' : det w (-vec c) = 1 := by rw [det_neg_right, det_swap (vec c) w, neg_neg, hw]
    obtain ⟨g, e1, e2⟩ := exists_smul_eq hv hw' (by
      rw [Prod.snd_neg, Int.cast_neg]
      linear_combination h)
    rw [ofVec_vec, hwd] at e1
    rw [hvb, ofVec_neg, ofVec_vec] at e2
    exact ⟨g, by rw [e1, e2]; exact Sym2.eq_swap⟩

/-! ### The triangulation -/

/-- The edge from the cusp `∞` to the cusp `0` has the index `3`. -/
theorem label_infty_zero : label infty (ofRat 0) = some 3 := by
  rw [label_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge from the cusp `∞` to the cusp `1` has the index `3`. -/
theorem label_infty_one : label infty (ofRat 1) = some 3 := by
  rw [label_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge from the cusp `0` to the cusp `1` has the index `0`. -/
theorem label_zero_one : label (ofRat 0) (ofRat 1) = some 0 := by
  rw [label_eq_some, vec_ofRat, vec_ofRat]
  decide

/-- The edge from the cusp `0` to the cusp `1/2` has the index `1`. -/
theorem label_zero_half : label (ofRat 0) (ofRat (1 / 2)) = some 1 := by
  rw [label_eq_some, vec_half, vec_ofRat]
  decide

/-- The edge from the cusp `1/2` to the cusp `1` has the index `2`. -/
theorem label_half_one : label (ofRat (1 / 2)) (ofRat 1) = some 2 := by
  rw [label_eq_some, vec_half, vec_ofRat]
  decide

/-- The homogeneous coordinates of the cusp `1/3`. -/
theorem vec_third : vec (ofRat (1 / 3)) = (1, 3) := by
  rw [vec_ofRat]
  norm_num

/-- The homogeneous coordinates of the cusp `2/3`. -/
theorem vec_two_thirds : vec (ofRat (2 / 3)) = (2, 3) := by
  rw [vec_ofRat]
  norm_num

/-- The edge from the cusp `0` to the cusp `1/3` has the index `4`. -/
theorem label_zero_third : label (ofRat 0) (ofRat (1 / 3)) = some 4 := by
  rw [label_eq_some, vec_third, vec_ofRat]
  decide

/-- The edge from the cusp `1/3` to the cusp `1/2` has the index `4`. -/
theorem label_third_half : label (ofRat (1 / 3)) (ofRat (1 / 2)) = some 4 := by
  rw [label_eq_some, vec_third, vec_half]
  decide

/-- The edge from the cusp `1/2` to the cusp `2/3` has the index `5`. -/
theorem label_half_two_thirds : label (ofRat (1 / 2)) (ofRat (2 / 3)) = some 5 := by
  rw [label_eq_some, vec_two_thirds, vec_half]
  decide

/-- The edge from the cusp `2/3` to the cusp `1` has the index `5`. -/
theorem label_two_thirds_one : label (ofRat (2 / 3)) (ofRat 1) = some 5 := by
  rw [label_eq_some, vec_two_thirds, vec_ofRat]
  decide

/-- Every index is the index of an edge. -/
theorem label_surj (i : Fin 6) : ∃ a b : Cusp, label a b = some i := by
  fin_cases i
  exacts [⟨_, _, label_zero_one⟩, ⟨_, _, label_zero_half⟩, ⟨_, _, label_half_one⟩,
    ⟨_, _, label_infty_zero⟩, ⟨_, _, label_zero_third⟩, ⟨_, _, label_half_two_thirds⟩]

/-- The Farey triangulation as an ideal triangulation of the sphere with four punctures: an ordinary
triangle with the sides `0`, `1`, `2`, and a self-folded triangle glued to each side. -/
noncomputable def triangulation : ModelTriangulation group Cusp (Fin 6) :=
  ofFareyLabel label (fun _ _ => label_isSome) label_symm label_smul label_orbit label_surj

/-- The index of a pair of cusps. -/
theorem triangulation_label (x y : Cusp) : triangulation.label s(x, y) = label x y :=
  rfl

/-- A pair of cusps with an index is an edge. -/
theorem isEdge_of_label {x y : Cusp} {i : Fin 6} (h : label x y = some i) :
    triangulation.IsEdge s(x, y) :=
  triangulation.isEdge_of_label_eq_some h

/-- The two faces along the loop `0` from `0` to `1`. -/
theorem isLiftedSquare_zero :
    triangulation.IsLiftedSquare infty (ofRat 0) (ofRat (1 / 2)) (ofRat 1) :=
  ⟨sbtw_infty_ofRat (by norm_num), (sbtw_infty_ofRat (by norm_num)).cyclic_left,
    isEdge_of_label label_infty_zero, isEdge_of_label label_zero_half,
    isEdge_of_label label_half_one, isEdge_of_label ((label_symm _ _).trans label_infty_one),
    isEdge_of_label label_zero_one⟩

/-- The two faces along the loop `1` from `0` to `1/2`. -/
theorem isLiftedSquare_one :
    triangulation.IsLiftedSquare (ofRat 1) (ofRat 0) (ofRat (1 / 3)) (ofRat (1 / 2)) :=
  ⟨(sbtw_ofRat (by norm_num) (by norm_num)).cyclic_right, sbtw_ofRat (by norm_num) (by norm_num),
    isEdge_of_label ((label_symm _ _).trans label_zero_one), isEdge_of_label label_zero_third,
    isEdge_of_label label_third_half, isEdge_of_label label_half_one,
    isEdge_of_label label_zero_half⟩

/-- The two faces along the loop `2` from `1/2` to `1`. -/
theorem isLiftedSquare_two :
    triangulation.IsLiftedSquare (ofRat 0) (ofRat (1 / 2)) (ofRat (2 / 3)) (ofRat 1) :=
  ⟨sbtw_ofRat (by norm_num) (by norm_num),
    (sbtw_ofRat (by norm_num) (by norm_num)).cyclic_left,
    isEdge_of_label label_zero_half, isEdge_of_label label_half_two_thirds,
    isEdge_of_label label_two_thirds_one, isEdge_of_label ((label_symm _ _).trans label_zero_one),
    isEdge_of_label label_half_one⟩

/-- The corners that start with a loop: the next side of the ordinary triangle, and the folded edge
inside the loop. -/
theorem cornerCount_loop (j : Fin 6) :
    triangulation.cornerCount 0 j = (if j = 3 then 1 else 0) + (if j = 2 then 1 else 0) ∧
    triangulation.cornerCount 1 j = (if j = 0 then 1 else 0) + (if j = 4 then 1 else 0) ∧
    triangulation.cornerCount 2 j = (if j = 1 then 1 else 0) + (if j = 5 then 1 else 0) :=
  ⟨isLiftedSquare_zero.cornerCount_left label_zero_one label_infty_zero label_half_one j,
    isLiftedSquare_one.cornerCount_left label_zero_half ((label_symm _ _).trans label_zero_one)
      label_third_half j,
    isLiftedSquare_two.cornerCount_left label_half_one label_zero_half label_two_thirds_one j⟩

/-- The corner of the self-folded triangle inside the loop `0` between its two equal sides. -/
theorem mem_cornerSet_three : (infty, ofRat 0, ofRat 1) ∈ triangulation.cornerSet 3 3 :=
  ⟨sbtw_infty_ofRat (by norm_num), label_infty_zero, label_infty_one,
    isEdge_of_label label_zero_one⟩

/-- The corner of the self-folded triangle inside the loop `1` between its two equal sides. -/
theorem mem_cornerSet_four :
    (ofRat (1 / 3), ofRat (1 / 2), ofRat 0) ∈ triangulation.cornerSet 4 4 :=
  ⟨(sbtw_ofRat (by norm_num) (by norm_num)).cyclic_left, label_third_half,
    (label_symm _ _).trans label_zero_third,
    isEdge_of_label ((label_symm _ _).trans label_zero_half)⟩

/-- The corner of the self-folded triangle inside the loop `2` between its two equal sides. -/
theorem mem_cornerSet_five :
    (ofRat (2 / 3), ofRat 1, ofRat (1 / 2)) ∈ triangulation.cornerSet 5 5 :=
  ⟨(sbtw_ofRat (by norm_num) (by norm_num)).cyclic_left, label_two_thirds_one,
    (label_symm _ _).trans label_half_two_thirds,
    isEdge_of_label ((label_symm _ _).trans label_half_one)⟩

/-- The folded edges are the three edges inside the loops. -/
theorem isFoldedEdge_iff (i : Fin 6) : triangulation.IsFoldedEdge i ↔ 3 ≤ i := by
  have h0 : ∀ i : Fin 6, triangulation.cornerCount i i = 0 → ¬ triangulation.IsFoldedEdge i :=
    fun i h h' => IdealTriangulation.isFoldedEdge_iff.mp h' h
  fin_cases i
  · exact iff_of_false (h0 0 (by rw [(cornerCount_loop 0).1]; decide)) (by decide)
  · exact iff_of_false (h0 1 (by rw [(cornerCount_loop 1).2.1]; decide)) (by decide)
  · exact iff_of_false (h0 2 (by rw [(cornerCount_loop 2).2.2]; decide)) (by decide)
  · exact iff_of_true ⟨_, mem_cornerSet_three⟩ (by decide)
  · exact iff_of_true ⟨_, mem_cornerSet_four⟩ (by decide)
  · exact iff_of_true ⟨_, mem_cornerSet_five⟩ (by decide)

/-- The folded edge `i + 3` stands for the loop `i` around it, and each loop for itself. -/
theorem enclosingEdge_eq (i : Fin 6) :
    triangulation.enclosingEdge i = if 3 ≤ i then i - 3 else i := by
  by_cases hi : 3 ≤ i
  · rw [if_pos hi]
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact triangulation.enclosingEdge_eq mem_cornerSet_three label_zero_one
    · exact triangulation.enclosingEdge_eq mem_cornerSet_four
        ((label_symm _ _).trans label_zero_half)
    · exact triangulation.enclosingEdge_eq mem_cornerSet_five
        ((label_symm _ _).trans label_half_one)
  · rw [if_neg hi]
    exact triangulation.enclosingEdge_of_not_isFoldedEdge fun h => hi ((isFoldedEdge_iff i).mp h)

/-- The signed adjacency matrix consists of four copies of the matrix of the ordinary triangle. -/
theorem signedAdjacency_eq : triangulation.signedAdjacency =
    !![0, -1, 1, 0, -1, 1; 1, 0, -1, 1, 0, -1; -1, 1, 0, -1, 1, 0;
      0, -1, 1, 0, -1, 1; 1, 0, -1, 1, 0, -1; -1, 1, 0, -1, 1, 0] := by
  have h : ∀ i j : Fin 6, i < 3 → j < 3 → triangulation.adjacency i j =
      if i = j then 0 else if j = i + 1 ∨ (i = 2 ∧ j = 0) then -1 else 1 := by
    intro i j hi hj
    unfold IdealTriangulation.adjacency
    have key : ∀ i : Fin 6, i < 3 → i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases key i hi with rfl | rfl | rfl <;> rcases key j hj with rfl | rfl | rfl <;>
      simp only [(cornerCount_loop _).1, (cornerCount_loop _).2.1, (cornerCount_loop _).2.2] <;>
      decide
  ext i j
  rw [signedAdjacency, Matrix.of_apply, enclosingEdge_eq, enclosingEdge_eq, h _ _
    (by revert i; decide) (by revert j; decide)]
  fin_cases i <;> fin_cases j <;> rfl

/-! ### The four punctures -/

/-- The puncture under a cusp with homogeneous coordinates `u`: the last one if the second
coordinate is prime to `3`, and otherwise a third of the product of the coordinates modulo `9`. -/
def puncture (u : ℤ × ℤ) : Fin 4 :=
  if (3 : ℤ) ∣ u.2 then Fin.ofNat 4 (((u.1 * u.2 : ℤ) : ZMod 9).val / 3) else 3

/-- The puncture does not change when the vector is replaced by its opposite. -/
theorem puncture_neg (u : ℤ × ℤ) : puncture (-u) = puncture u := by
  rw [puncture, puncture, Prod.snd_neg, Prod.fst_neg, neg_mul_neg]
  simp only [dvd_neg]

/-- The group preserves the punctures. -/
theorem puncture_act {g : SL(2, ℤ)} (hg : g ∈ group) (u : ℤ × ℤ) :
    puncture (act g u) = puncture u := by
  have hu := three_mul_apply_ne_zero hg
  obtain ⟨⟨k, hk⟩, -⟩ := hg
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hk] at hdet
  have h3 : (3 : ℤ) ∣ (act g u).2 ↔ (3 : ℤ) ∣ u.2 := by
    simp only [act, hk]
    rw [dvd_add_right ⟨3 * k * u.1, by ring⟩]
    refine ⟨fun h => (Int.prime_three.dvd_or_dvd h).resolve_left fun h' => hu ?_,
      fun h => h.mul_left _⟩
    obtain ⟨b, hb⟩ := h'
    have : ((3 * g 1 1 : ℤ) : ZMod 9) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr ⟨b, by rw [hb]; push_cast; ring⟩
    push_cast at this
    exact this
  rw [puncture, puncture]
  by_cases h : (3 : ℤ) ∣ u.2
  · rw [if_pos h, if_pos (h3.mpr h)]
    obtain ⟨m, hm⟩ := h
    have : (((act g u).1 * (act g u).2 : ℤ) : ZMod 9) = ((u.1 * u.2 : ℤ) : ZMod 9) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨(g 0 0 * u.1 + g 0 1 * u.2) * k * u.1 + g 0 1 * k * u.1 * u.2 +
        g 0 1 * g 1 1 * m ^ 2, ?_⟩
      simp only [act, hk]
      push_cast
      linear_combination (u.1 * u.2) * hdet + g 0 1 * g 1 1 * (u.2 + 3 * m) * hm
    rw [this]
  · rw [if_neg h, if_neg fun h' => h (h3.mp h')]

/-- Products of two numbers prime to `3` are invertible modulo `9`. -/
theorem exists_mul_eq : ∀ q q' t : ZMod 9, 3 * q ≠ 0 → 3 * q' ≠ 0 → ∃ k, q * q' * k = t := by
  decide +kernel

/-- The comparison of two vectors with second coordinates `3m` and `3m'` modulo `3`. -/
theorem mul_eq_mul_of_puncture_eq : ∀ x m v x' m' v' : ZMod 3, x * v = 1 → x' * v' = 1 →
    x * m = x' * m' → m' * v = v' * m := by
  decide

/-- A number that is not divisible by `3` is a unit modulo `9`. -/
theorem three_mul_ne_zero {a : ℤ} (h : ¬ (3 : ℤ) ∣ a) : 3 * ((a : ℤ) : ZMod 9) ≠ 0 := by
  intro h'
  have : ((3 * a : ℤ) : ZMod 9) = 0 := by push_cast; exact h'
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * a) 9).mp this
  exact h ⟨b, by push_cast at hb; omega⟩

/-- Two cusps over the same puncture are translates of each other. -/
theorem exists_smul_eq_of_puncture_eq {a b : Cusp} (h : puncture (vec a) = puncture (vec b)) :
    ∃ g : group, g • a = b := by
  have hex : ∀ c : Cusp, ∃ v : ℤ × ℤ, det (vec c) v = 1 := fun c => by
    obtain ⟨r, s, hrs⟩ := isCoprime_vec c
    exact ⟨(-s, r), by simp only [det]; linear_combination hrs⟩
  obtain ⟨v, hv⟩ := hex a
  obtain ⟨w, hw⟩ := hex b
  suffices hk : ∃ k : ℤ, (((vec b).2 : ℤ) : ZMod 9) * (v.2 : ℤ) -
      ((w.2 + k * (vec b).2 : ℤ) : ZMod 9) * ((vec a).2 : ℤ) = 0 by
    obtain ⟨k, hk⟩ := hk
    have hw' : det (vec b) (w.1 + k * (vec b).1, w.2 + k * (vec b).2) = 1 := by
      simp only [det] at hw ⊢
      linear_combination hw
    obtain ⟨g, hg, -⟩ := exists_smul_eq hv hw' hk
    exact ⟨g, by rw [ofVec_vec, ofVec_vec] at hg; exact hg⟩
  generalize vec a = u at *
  generalize vec b = u' at *
  by_cases h1 : (3 : ℤ) ∣ u.2
  · by_cases h2 : (3 : ℤ) ∣ u'.2
    · refine ⟨0, ?_⟩
      rw [puncture, puncture, if_pos h1, if_pos h2] at h
      obtain ⟨m, hm⟩ := h1
      obtain ⟨m', hm'⟩ := h2
      have key : ∀ s t : ZMod 3, (Fin.ofNat 4 ((3 * (s.val : ZMod 9)).val / 3) : Fin 4) =
          Fin.ofNat 4 ((3 * (t.val : ZMod 9)).val / 3) → s = t := by decide
      have hval : ∀ n : ℤ, ((3 * n : ℤ) : ZMod 9) = 3 * (((n : ZMod 3)).val : ZMod 9) := fun n => by
        have : ((((n : ZMod 3)).val : ℤ) : ZMod 3) = (n : ZMod 3) := by
          rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
        obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ n 3).mp this
        rw [← sub_eq_zero]
        have e : ((3 * n : ℤ) : ZMod 9) - 3 * (((n : ZMod 3)).val : ZMod 9) =
            ((3 * (n - ((n : ZMod 3)).val) : ℤ) : ZMod 9) := by push_cast; ring
        rw [e, hc, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨c, by push_cast; ring⟩
      have e1 : u.1 * u.2 = 3 * (u.1 * m) := by rw [hm]; ring
      have e2 : u'.1 * u'.2 = 3 * (u'.1 * m') := by rw [hm']; ring
      rw [e1, e2, hval, hval] at h
      have h' := key _ _ h
      have hv3 : ((u.1 : ℤ) : ZMod 3) * (v.2 : ℤ) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod 3) hv
        rw [det, hm] at this
        push_cast at this
        have h30 : (3 : ZMod 3) = 0 := by decide
        rw [h30] at this
        linear_combination this
      have hw3 : ((u'.1 : ℤ) : ZMod 3) * (w.2 : ℤ) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod 3) hw
        rw [det, hm'] at this
        push_cast at this
        have h30 : (3 : ZMod 3) = 0 := by decide
        rw [h30] at this
        linear_combination this
      have h3 := mul_eq_mul_of_puncture_eq _ (m : ℤ) _ _ (m' : ℤ) _ hv3 hw3 (by
        push_cast at h'
        exact h')
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (w.2 * m) (m' * v.2) 3).mp (by
        push_cast
        exact h3.symm)
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨c, by rw [hm, hm']; push_cast at hc ⊢; linear_combination 3 * hc⟩
    · exfalso
      rw [puncture, puncture, if_pos h1, if_neg h2] at h
      revert h
      generalize ((u.1 * u.2 : ℤ) : ZMod 9) = t
      revert t
      decide
  · by_cases h2 : (3 : ℤ) ∣ u'.2
    · exfalso
      rw [puncture, puncture, if_neg h1, if_pos h2] at h
      revert h
      generalize ((u'.1 * u'.2 : ℤ) : ZMod 9) = t
      revert t
      decide
    · obtain ⟨k, hk⟩ := exists_mul_eq _ _ (((u'.2 : ℤ) : ZMod 9) * (v.2 : ℤ) -
        (w.2 : ℤ) * (u.2 : ℤ)) (three_mul_ne_zero h1) (three_mul_ne_zero h2)
      refine ⟨(k.val : ℤ), ?_⟩
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id]
      linear_combination -hk

/-- The surface has four punctures: the cusps form four orbits under the group. -/
theorem card_orbits : Nat.card (MulAction.orbitRel.Quotient group Cusp) = 4 := by
  have hwd : ∀ a b : Cusp, (MulAction.orbitRel group Cusp).r a b →
      puncture (vec a) = puncture (vec b) := by
    rintro a b ⟨g, rfl⟩
    rcases vec_smul (g : SL(2, ℤ)) b with h | h
    · exact (congrArg puncture h).trans (puncture_act g.2 _)
    · exact (congrArg puncture h).trans ((puncture_neg _).trans (puncture_act g.2 _))
  have hf : Function.Bijective
      (Quotient.lift (s := MulAction.orbitRel group Cusp) (fun a => puncture (vec a)) hwd) := by
    constructor
    · intro x y
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b =>
          intro h
          obtain ⟨g, hg⟩ := exists_smul_eq_of_puncture_eq (a := b) (b := a) h.symm
          exact Quotient.sound (s := MulAction.orbitRel group Cusp) ⟨g, hg⟩
    · intro k
      fin_cases k
      · exact ⟨Quotient.mk _ infty, by
          show puncture (vec infty) = _
          rw [vec_infty]; decide⟩
      · exact ⟨Quotient.mk _ (ofRat (1 / 3)), by
          show puncture (vec (ofRat (1 / 3))) = _
          rw [vec_third]; decide⟩
      · exact ⟨Quotient.mk _ (ofRat (2 / 3)), by
          show puncture (vec (ofRat (2 / 3))) = _
          rw [vec_two_thirds]; decide⟩
      · exact ⟨Quotient.mk _ (ofRat 0), by
          show puncture (vec (ofRat 0)) = _
          rw [vec_ofRat]; decide⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_fin]

end FoldedSphere

end FurtherTheory
