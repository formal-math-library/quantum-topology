/-
The triangulation of the sphere with four punctures by three self-folded triangles and one other.
-/
import Canon.Lemmas.FareySet.PuncturedTorus

/-!
# The sphere with four punctures

Three self-folded triangles glued to the sides of an ordinary triangle give an ideal triangulation
of the sphere with four punctures.  It is the Farey triangulation modulo the group of the matrices
of determinant one whose lower left entry is divisible by `9` and whose first entry is `1` modulo
`3`.  The self-folded triangles surround the punctures `∞`, `1 / 3` and `2 / 3`.

## Main definitions

* `FurtherTheory.fourPuncturedGroup`: the group.
* `FurtherTheory.fourPuncturedSphere`: the triangulation.

## Main results

* `FurtherTheory.cornerCount_fourPuncturedSphere`: the corners between a loop and the other edges.
* `FurtherTheory.exists_mem_cornerSet_fourPuncturedSphere`: the three self-folded triangles.
-/

namespace FurtherTheory

open FareySet FareySet.Modular
open scoped MatrixGroups

/-- The matrices of determinant one whose lower left entry is divisible by `9` and whose first
entry is `1` modulo `3`. -/
def fourPuncturedGroup : Subgroup SL(2, ℤ) where
  carrier := {g | (9 : ℤ) ∣ g 1 0 ∧ (3 : ℤ) ∣ g 0 0 - 1}
  mul_mem' := by
    rintro g h ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    exact ⟨⟨a * h 0 0 + g 1 1 * c, by linear_combination h 0 0 * ha + g 1 1 * hc⟩,
      ⟨b * h 0 0 + d + 3 * g 0 1 * c, by linear_combination h 0 0 * hb + hd + g 0 1 * hc⟩⟩
  one_mem' := by simp
  inv_mem' := by
    rintro g ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨⟨-a, by linear_combination -ha⟩, ⟨-b * g 1 1 + 3 * g 0 1 * a, by
      linear_combination hdet - g 1 1 * hb + g 0 1 * ha⟩⟩

/-- Membership in the group. -/
theorem mem_fourPuncturedGroup {g : SL(2, ℤ)} :
    g ∈ fourPuncturedGroup ↔ (9 : ℤ) ∣ g 1 0 ∧ (3 : ℤ) ∣ g 0 0 - 1 :=
  Iff.rfl

/-- The group has no element of finite order except the identity. -/
instance isFareyAction_fourPuncturedGroup : IsFareyAction fourPuncturedGroup Cusp := by
  rw [isFareyAction_iff]
  intro g n hn hg
  have h' : (g : SL(2, ℤ)) ^ n = 1 := by
    rw [← Subgroup.coe_pow, hg, Subgroup.coe_one]
  obtain ⟨⟨c, hc⟩, ⟨a, ha⟩⟩ := mem_fourPuncturedGroup.mp g.2
  have hdet := (g : SL(2, ℤ)).det_coe
  rw [Matrix.det_fin_two] at hdet
  by_cases ht : 2 ≤ |(g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1|
  · obtain ⟨e01, e10⟩ := offDiag_eq_zero_of_pow_eq_one (g : SL(2, ℤ)) ht hn h'
    rw [e01, zero_mul, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨e00, e11⟩ | ⟨e00, e11⟩
    · exact Subtype.ext (eq_one_of_apply e00 e01 e10 e11)
    · omega
  · exfalso
    rw [not_le, abs_lt] at ht
    obtain ⟨t, htr⟩ : ∃ t, (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 = t := ⟨_, rfl⟩
    have h00 : (g : SL(2, ℤ)) 0 0 = 3 * a + 1 := by omega
    have h11 : (g : SL(2, ℤ)) 1 1 = t - (3 * a + 1) := by omega
    rw [hc, h00, h11] at hdet
    rw [htr] at ht
    have ht' : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl | rfl
    all_goals
      ring_nf at hdet
      generalize a ^ 2 = A at hdet
      generalize (g : SL(2, ℤ)) 0 1 * c = B at hdet
      omega

/-! ### The six edges -/

/-- The index of an edge, read on the second coordinates `u` and `v` of its ends modulo `9` and on
their determinant `δ`: it is a loop if neither is divisible by `3`. -/
def fourPuncturedIndex (δ u v : ZMod 9) : Bool × Fin 3 :=
  (decide (3 * (u * v) ≠ 0),
    if δ * (v ^ 2 - u ^ 2) * (u * v) = 0 then 0
    else if δ * (v ^ 2 - u ^ 2) * (u * v) = 3 then 1 else 2)

/-- The index does not depend on the order of the ends. -/
theorem fourPuncturedIndex_symm (δ u v : ZMod 9) :
    fourPuncturedIndex (-δ) v u = fourPuncturedIndex δ u v := by
  unfold fourPuncturedIndex
  rw [mul_comm v u, show -δ * (u ^ 2 - v ^ 2) = δ * (v ^ 2 - u ^ 2) by ring]

/-- The index does not depend on the sign of the first vector. -/
theorem fourPuncturedIndex_neg_left (δ u v : ZMod 9) :
    fourPuncturedIndex (-δ) (-u) v = fourPuncturedIndex δ u v := by
  unfold fourPuncturedIndex
  rw [show -δ * (v ^ 2 - (-u) ^ 2) * (-u * v) = δ * (v ^ 2 - u ^ 2) * (u * v) by ring,
    show 3 * (-u * v) = -(3 * (u * v)) by ring]
  simp

/-- The index does not depend on the sign of the second vector. -/
theorem fourPuncturedIndex_neg_right (δ u v : ZMod 9) :
    fourPuncturedIndex (-δ) u (-v) = fourPuncturedIndex δ u v := by
  rw [← fourPuncturedIndex_symm, neg_neg, ← fourPuncturedIndex_neg_left, fourPuncturedIndex_symm,
    neg_neg]

/-- The index is invariant under the group. -/
theorem fourPuncturedIndex_mul : ∀ d u v : ZMod 9, 3 * d = 3 →
    ∀ δ : ZMod 9, δ = 1 ∨ δ = -1 →
      fourPuncturedIndex δ (d * u) (d * v) = fourPuncturedIndex δ u v := by
  decide +kernel

/-- Two bases with the same index have the same second coordinates up to a common factor and up to
the quarter turn of the second basis. -/
theorem eq_zero_or_of_fourPuncturedIndex_eq : ∀ u v p q : ZMod 9, ¬ (3 * u = 0 ∧ 3 * v = 0) →
    ¬ (3 * p = 0 ∧ 3 * q = 0) → fourPuncturedIndex 1 u v = fourPuncturedIndex 1 p q →
      p * v - q * u = 0 ∨ q * v + p * u = 0 := by
  decide +kernel

/-- The labelling of the edges of the Farey triangulation by the six edges of the sphere with four
punctures. -/
def fourPuncturedLabel (x y : Cusp) : Option (Bool × Fin 3) :=
  if |det (vec x) (vec y)| = 1 then
    some (fourPuncturedIndex (det (vec x) (vec y) : ℤ) ((vec x).2 : ℤ) ((vec y).2 : ℤ)) else none

/-- The pairs that are edges of the Farey triangulation. -/
theorem fourPuncturedLabel_isSome (x y : Cusp) :
    (fourPuncturedLabel x y).isSome ↔ |det (vec x) (vec y)| = 1 := by
  simp only [fourPuncturedLabel]
  split_ifs with h <;> simp [h]

/-- The labelling is symmetric. -/
theorem fourPuncturedLabel_symm (x y : Cusp) : fourPuncturedLabel x y = fourPuncturedLabel y x := by
  simp only [fourPuncturedLabel, det_swap (vec y) (vec x), abs_neg]
  split_ifs with h
  · rw [Int.cast_neg, fourPuncturedIndex_symm]
  · rfl

/-- The index of an edge from any homogeneous coordinates of its ends. -/
theorem fourPuncturedLabel_ofVec {u v : ℤ × ℤ} (h : |det u v| = 1) :
    fourPuncturedLabel (ofVec u) (ofVec v) =
      some (fourPuncturedIndex (det u v : ℤ) (u.2 : ℤ) (v.2 : ℤ)) := by
  have hc : IsCoprime u.1 u.2 ∧ IsCoprime v.1 v.2 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
    · exact isCoprime_of_det_eq_one h1
    · exact isCoprime_of_det_eq_neg_one h1
  rw [fourPuncturedLabel, abs_det_vec_ofVec hc.1 hc.2, if_pos h, Option.some_inj]
  rcases vec_ofVec hc.1 with h1 | h1 <;> rcases vec_ofVec hc.2 with h2 | h2 <;>
    simp only [h1, h2, det_neg_left, det_neg_right, Prod.snd_neg, Int.cast_neg, neg_neg,
      fourPuncturedIndex_neg_left, fourPuncturedIndex_neg_right]
  rw [← fourPuncturedIndex_neg_left, fourPuncturedIndex_neg_right, neg_neg]

/-- The labelling is invariant under the group. -/
theorem fourPuncturedLabel_smul (g : fourPuncturedGroup) (x y : Cusp) :
    fourPuncturedLabel (g • x) (g • y) = fourPuncturedLabel x y := by
  by_cases h : |det (vec x) (vec y)| = 1
  · obtain ⟨⟨c, hc⟩, ⟨a, ha⟩⟩ := mem_fourPuncturedGroup.mp g.2
    have hdet := (g : SL(2, ℤ)).det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [Subgroup.smul_def, Subgroup.smul_def, smul_def, smul_def,
      fourPuncturedLabel_ofVec (by rwa [det_act]), det_act, fourPuncturedLabel, if_pos h,
      Option.some_inj]
    have e : ∀ u : ℤ × ℤ, ((act (g : SL(2, ℤ)) u).2 : ZMod 9) =
        ((g : SL(2, ℤ)) 1 1 : ℤ) * (u.2 : ℤ) := fun u => by
      simp only [act, hc]
      push_cast
      rw [show (9 : ZMod 9) = 0 from rfl]
      ring
    rw [e, e]
    refine fourPuncturedIndex_mul _ _ _ ?_ _ ?_
    · have h3 : 3 * (g : SL(2, ℤ)) 1 1 =
          3 + 9 * ((g : SL(2, ℤ)) 0 1 * 3 * c - a * (g : SL(2, ℤ)) 1 1) := by
        linear_combination 3 * hdet - 3 * (g : SL(2, ℤ)) 1 1 * ha + 3 * (g : SL(2, ℤ)) 0 1 * hc
      have := congrArg (Int.cast : ℤ → ZMod 9) h3
      push_cast at this
      rw [show (9 : ZMod 9) = 0 from rfl] at this
      simpa using this
    · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1 <;> simp [h1]
  · have h' : ¬ |det (vec (g • x)) (vec (g • y))| = 1 := by
      rw [Subgroup.smul_def, Subgroup.smul_def, abs_det_vec_smul]
      exact h
    simp only [fourPuncturedLabel, if_neg h, if_neg h']

/-- For an edge of the Farey triangulation, homogeneous coordinates of the second end that form a
basis of determinant `1` with those of the first end. -/
theorem exists_det_eq_one_fourPuncturedLabel {a b : Cusp} {i : Bool × Fin 3}
    (h : fourPuncturedLabel a b = some i) : ∃ v : ℤ × ℤ, det (vec a) v = 1 ∧ ofVec v = b ∧
      fourPuncturedIndex 1 ((vec a).2 : ℤ) (v.2 : ℤ) = i := by
  have hab : |det (vec a) (vec b)| = 1 := (fourPuncturedLabel_isSome a b).mp (by rw [h]; rfl)
  obtain ⟨v, hv, hvb⟩ : ∃ v : ℤ × ℤ, det (vec a) v = 1 ∧ ofVec v = b := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hab with h1 | h1
    · exact ⟨vec b, h1, ofVec_vec b⟩
    · exact ⟨-vec b, by rw [det_neg_right, h1, neg_neg], by rw [ofVec_neg, ofVec_vec]⟩
  refine ⟨v, hv, hvb, ?_⟩
  have h' := fourPuncturedLabel_ofVec (u := vec a) (v := v) (by rw [hv]; rfl)
  rw [ofVec_vec, hvb, h, hv, Int.cast_one] at h'
  exact (Option.some_injective _ h').symm

/-- The second coordinates of a basis are not both divisible by `3`. -/
theorem not_three_mul_eq_zero {u v : ℤ × ℤ} (h : det u v = 1) :
    ¬ (3 * ((u.2 : ℤ) : ZMod 9) = 0 ∧ 3 * ((v.2 : ℤ) : ZMod 9) = 0) := by
  rintro ⟨h1, h2⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 9) h
  simp only [det] at h'
  push_cast at h'
  have : (3 : ZMod 9) = 0 := by
    linear_combination (-3 : ZMod 9) * h' + (u.1 : ZMod 9) * h2 - (v.1 : ZMod 9) * h1
  revert this
  decide

/-- Two edges with the same index are translates of each other under the group. -/
theorem fourPuncturedLabel_orbit (a b c d : Cusp) (i : Bool × Fin 3)
    (h1 : fourPuncturedLabel a b = some i) (h2 : fourPuncturedLabel c d = some i) :
    ∃ g : fourPuncturedGroup, s(g • a, g • b) = s(c, d) := by
  obtain ⟨v, hv, hvb, hi⟩ := exists_det_eq_one_fourPuncturedLabel h1
  obtain ⟨w, hw, hwd, hi'⟩ := exists_det_eq_one_fourPuncturedLabel h2
  have hv0 : v ≠ 0 := ne_zero_of_isCoprime (isCoprime_of_det_eq_one hv).2
  have key : ∀ p q : ℤ × ℤ, det p q = 1 →
      ((p.2 : ℤ) : ZMod 9) * (v.2 : ℤ) - (q.2 : ℤ) * ((vec a).2 : ℤ) = 0 →
        ∃ g : fourPuncturedGroup, g • a = ofVec p ∧ g • b = ofVec q := by
    intro p q hpq h0
    obtain ⟨g, e1, e2, -, -, e10, -⟩ := exists_act_eq hv hpq
    have h9 : (9 : ℤ) ∣ g 1 0 := by
      rw [e10]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).1 (by push_cast; exact h0)
    have h3 : (3 : ℤ) ∣ g 0 0 - 1 ∨ (3 : ℤ) ∣ g 0 0 + 1 := by
      obtain ⟨k, hk⟩ := id h9
      have hdet := g.det_coe
      rw [Matrix.det_fin_two, hk] at hdet
      have h3 : ¬ (3 : ℤ) ∣ g 0 0 := by
        rintro ⟨l, hl⟩
        rw [hl] at hdet
        have : 3 * (l * g 1 1 - g 0 1 * (3 * k)) = 1 := by linear_combination hdet
        omega
      omega
    rcases h3 with h3 | h3
    · have hg : g ∈ fourPuncturedGroup := ⟨h9, h3⟩
      exact ⟨⟨g, hg⟩, by rw [Subgroup.mk_smul, smul_def, e1],
        by rw [Subgroup.mk_smul, ← hvb, smul_ofVec g hv0, e2]⟩
    · have hg : -g ∈ fourPuncturedGroup := by
        rw [mem_fourPuncturedGroup]
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        omega
      have hact : ∀ u, act (-g) u = -act g u := fun u => by
        simp only [act, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        ext <;> simp <;> ring
      exact ⟨⟨-g, hg⟩, by rw [Subgroup.mk_smul, smul_def, hact, ofVec_neg, e1],
        by rw [Subgroup.mk_smul, ← hvb, smul_ofVec _ hv0, hact, ofVec_neg, e2]⟩
  rcases eq_zero_or_of_fourPuncturedIndex_eq _ _ _ _ (not_three_mul_eq_zero hv)
    (not_three_mul_eq_zero hw) (hi.trans hi'.symm) with h | h
  · obtain ⟨g, e1, e2⟩ := key _ _ hw h
    exact ⟨g, by rw [e1, e2, ofVec_vec, hwd]⟩
  · obtain ⟨g, e1, e2⟩ := key w (-vec c) (by rw [det_neg_right, det_swap (vec c) w, neg_neg, hw])
      (by rw [Prod.snd_neg]; push_cast; linear_combination h)
    exact ⟨g, by rw [e1, e2, ofVec_neg, ofVec_vec, hwd]; exact Sym2.eq_swap⟩

/-! ### The triangulation -/

/-- The triangulation of the sphere with four punctures by three self-folded triangles and one
other: the edge with the index `(false, k)` leads to a puncture, and the loop around it has the
index `(true, k)`. -/
noncomputable def fourPuncturedSphere :
    ModelTriangulation fourPuncturedGroup Cusp (Bool × Fin 3) :=
  ofFareyLabel fourPuncturedLabel fourPuncturedLabel_isSome fourPuncturedLabel_symm
    fourPuncturedLabel_smul fourPuncturedLabel_orbit (by
      have key : ∀ i : Bool × Fin 3, i = (false, 0) ∨ i = (false, 1) ∨ i = (false, 2) ∨
          i = (true, 0) ∨ i = (true, 1) ∨ i = (true, 2) := by decide
      intro i
      rcases key i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ofVec (1, 0), ofVec (0, 1), by rw [fourPuncturedLabel_ofVec (by decide)]; decide⟩
      · exact ⟨ofVec (1, 3), ofVec (0, 1), by rw [fourPuncturedLabel_ofVec (by decide)]; decide⟩
      · exact ⟨ofVec (2, 3), ofVec (1, 1), by rw [fourPuncturedLabel_ofVec (by decide)]; decide⟩
      · exact ⟨ofVec (0, 1), ofVec (1, 1), by rw [fourPuncturedLabel_ofVec (by decide)]; decide⟩
      · exact ⟨ofVec (0, 1), ofVec (1, 2), by rw [fourPuncturedLabel_ofVec (by decide)]; decide⟩
      · exact ⟨ofVec (1, 2), ofVec (1, 1), by rw [fourPuncturedLabel_ofVec (by decide)]; decide⟩)

/-- The index of an edge, from any homogeneous coordinates of its ends. -/
theorem fourPuncturedSphere_label {u v : ℤ × ℤ} (h : |det u v| = 1) :
    fourPuncturedSphere.label s(ofVec u, ofVec v) =
      some (fourPuncturedIndex (det u v : ℤ) (u.2 : ℤ) (v.2 : ℤ)) :=
  fourPuncturedLabel_ofVec h

/-- Four cusps that span two triangles of the Farey triangulation with a side in common. -/
theorem isLiftedSquare_fourPuncturedSphere {a b c d : ℤ × ℤ} (hab : |det a b| = 1)
    (hbc : |det b c| = 1) (hcd : |det c d| = 1) (hda : |det d a| = 1) (hbd : |det b d| = 1)
    (h : 0 < det a b * det b c * det c a) (h' : 0 < det c d * det d a * det a c) :
    fourPuncturedSphere.IsLiftedSquare (ofVec a) (ofVec b) (ofVec c) (ofVec d) := by
  have h0 : ∀ u v : ℤ × ℤ, |det u v| = 1 → u ≠ 0 := by
    rintro u v huv rfl
    simp [det] at huv
  have he : ∀ u v : ℤ × ℤ, |det u v| = 1 → fourPuncturedSphere.IsEdge s(ofVec u, ofVec v) :=
    fun u v huv => by
      show (fourPuncturedSphere.label s(ofVec u, ofVec v)).isSome
      rw [fourPuncturedSphere_label huv]
      rfl
  exact ⟨(sbtw_ofVec_iff (h0 _ _ hab) (h0 _ _ hbc) (h0 _ _ hcd)).2 h,
    (sbtw_ofVec_iff (h0 _ _ hcd) (h0 _ _ hda) (h0 _ _ hab)).2 h', he _ _ hab, he _ _ hbc, he _ _ hcd,
    he _ _ hda, he _ _ hbd⟩

/-- The corners that begin with a loop: the next side is the edge inside the loop, in the
self-folded triangle, or another loop, in the triangle of the three loops. -/
theorem cornerCount_fourPuncturedSphere (k : Fin 3) (i : Bool × Fin 3) :
    fourPuncturedSphere.cornerCount (true, k) i =
      (if i = (false, k) then 1 else 0) + if i = (true, k + 2) then 1 else 0 := by
  have key : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases key k with rfl | rfl | rfl
  · exact (isLiftedSquare_fourPuncturedSphere (a := (1, 0)) (b := (0, 1)) (c := (1, 2))
      (d := (1, 1)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).cornerCount_left (by rw [fourPuncturedSphere_label (by decide)]; decide)
      (by rw [fourPuncturedSphere_label (by decide)]; decide)
      (by rw [fourPuncturedSphere_label (by decide)]; decide) i
  · rw [add_comm]
    exact (isLiftedSquare_fourPuncturedSphere (a := (1, 1)) (b := (0, 1)) (c := (1, 3))
      (d := (1, 2)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).cornerCount_left (by rw [fourPuncturedSphere_label (by decide)]; decide)
      (by rw [fourPuncturedSphere_label (by decide)]; decide)
      (by rw [fourPuncturedSphere_label (by decide)]; decide) i
  · rw [add_comm]
    exact (isLiftedSquare_fourPuncturedSphere (a := (0, 1)) (b := (1, 2)) (c := (2, 3))
      (d := (1, 1)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).cornerCount_left (by rw [fourPuncturedSphere_label (by decide)]; decide)
      (by rw [fourPuncturedSphere_label (by decide)]; decide)
      (by rw [fourPuncturedSphere_label (by decide)]; decide) i

/-- The self-folded triangle inside a loop: two of its sides are the edge to the puncture. -/
theorem exists_mem_cornerSet_fourPuncturedSphere (k : Fin 3) :
    ∃ v x y : Cusp, (v, x, y) ∈ fourPuncturedSphere.cornerSet (false, k) (false, k) ∧
      fourPuncturedSphere.label s(x, y) = some (true, k) := by
  have key : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have h : ∀ (i : Fin 3) (u v w : ℤ × ℤ), |det u v| = 1 → |det u w| = 1 → |det v w| = 1 →
      0 < det u v * det v w * det w u →
      fourPuncturedIndex (det u v : ℤ) (u.2 : ℤ) (v.2 : ℤ) = (false, i) →
      fourPuncturedIndex (det u w : ℤ) (u.2 : ℤ) (w.2 : ℤ) = (false, i) →
      fourPuncturedIndex (det v w : ℤ) (v.2 : ℤ) (w.2 : ℤ) = (true, i) →
      ∃ v x y : Cusp, (v, x, y) ∈ fourPuncturedSphere.cornerSet (false, i) (false, i) ∧
        fourPuncturedSphere.label s(x, y) = some (true, i) := by
    intro i u v w huv huw hvw hs h1 h2 h3
    have h0 : ∀ u v : ℤ × ℤ, |det u v| = 1 → u ≠ 0 ∧ v ≠ 0 := by
      refine fun u v huv => ⟨?_, ?_⟩ <;> rintro rfl <;> simp [det] at huv
    have h4 := fourPuncturedSphere_label hvw
    refine ⟨ofVec u, ofVec v, ofVec w,
      ⟨(sbtw_ofVec_iff (h0 _ _ huv).1 (h0 _ _ huv).2 (h0 _ _ huw).2).2 hs,
        (fourPuncturedSphere_label huv).trans (by rw [h1]),
        (fourPuncturedSphere_label huw).trans (by rw [h2]), ?_⟩, h4.trans (by rw [h3])⟩
    exact fourPuncturedSphere.isEdge_of_label_eq_some h4
  rcases key k with rfl | rfl | rfl
  · exact h 0 (1, 0) (0, 1) (1, 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact h 1 (1, 3) (1, 2) (0, 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact h 2 (2, 3) (1, 1) (1, 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

end FurtherTheory
