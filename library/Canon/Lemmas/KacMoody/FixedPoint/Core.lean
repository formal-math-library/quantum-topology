/-
The fixed-point model of Rouquier's 2-category of `sl₂` satisfies the nilHecke and duality
relations.
-/
import Canon.Lemmas.KacMoody.FixedPoint.Model
import Canon.Lemmas.KLR.Basic
import Mathlib.Tactic.Module

/-!
# The common relations in the fixed-point model of `sl₂`

The operators of the fixed-point model (`Canon.Lemmas.KacMoody.FixedPoint.Model`) satisfy the
relations `KacMoody.coreRel` of Rouquier's 2-category of `sl₂` with `Q = 0`: the crossing of
two strands `E E` squares to zero, a dot slides through a crossing up to the identity, the
crossings satisfy the braid relation, and the unit and the counit satisfy the two zigzag
relations (`KacMoody.FixedPoint.pathOp_coreRel`). The points `t_i` have to be distinct.
-/

namespace KacMoody.FixedPoint

open PresentedBicategory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {t : ι → K}

section Layers

variable {S : Finset ι} {a b c : ι}

/-- A dot on the first strand of `E E`. -/
theorem labelOp_dot_EE_left (i : Fin 1) (μ : ℤ) (ha : a ∉ S) (hab : a ≠ b) :
    labelOp (loc t) 0 1 (Gen.dot i μ)
        (Finsupp.single [insert a (insert b S), insert b S, S] 1) =
      t a • Finsupp.single [insert a (insert b S), insert b S, S] 1 := by
  refine (labelOp_single_of_eq (loc t) (Gen.dot i μ) (pre := [])
    (m := [insert a (insert b S), insert b S]) (post := [S]) rfl rfl rfl
    (locDot_apply (by simp [ha, hab]))).trans ?_
  rw [map_smul, embed_single]
  rfl

/-- A dot on the second strand of `E E`. -/
theorem labelOp_dot_EE_right (i : Fin 1) (μ : ℤ) (hb : b ∉ S) :
    labelOp (loc t) 1 0 (Gen.dot i μ)
        (Finsupp.single [insert a (insert b S), insert b S, S] 1) =
      t b • Finsupp.single [insert a (insert b S), insert b S, S] 1 := by
  refine (labelOp_single_of_eq (loc t) (Gen.dot i μ) (pre := [insert a (insert b S)])
    (m := [insert b S, S]) (post := []) rfl rfl rfl (locDot_apply hb)).trans ?_
  rw [map_smul, embed_single]
  rfl

/-- The crossing of `E E`. -/
theorem labelOp_cross_EE (i j : Fin 1) (μ : ℤ) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    labelOp (loc t) 0 0 (Gen.cross i j μ)
        (Finsupp.single [insert a (insert b S), insert b S, S] 1) =
      (t a - t b)⁻¹ • (Finsupp.single [insert a (insert b S), insert b S, S] 1 +
        Finsupp.single [insert b (insert a S), insert a S, S] 1) := by
  rw [labelOp_zero_zero]
  exact locCross_apply ha hb hab

/-- The crossing of the first two strands of `E E E`. -/
theorem labelOp_cross_EEE_left (i j : Fin 1) (μ : ℤ) (ha : a ∉ S) (hb : b ∉ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    labelOp (loc t) 0 1 (Gen.cross i j μ)
        (Finsupp.single
          [insert a (insert b (insert c S)), insert b (insert c S), insert c S, S] 1) =
      (t a - t b)⁻¹ • (Finsupp.single
          [insert a (insert b (insert c S)), insert b (insert c S), insert c S, S] 1 +
        Finsupp.single
          [insert b (insert a (insert c S)), insert a (insert c S), insert c S, S] 1) := by
  refine (labelOp_single_of_eq (loc t) (Gen.cross i j μ) (pre := [])
    (m := [insert a (insert b (insert c S)), insert b (insert c S), insert c S])
    (post := [S]) rfl rfl rfl
    (locCross_apply (by simp [ha, hac]) (by simp [hb, hbc]) hab)).trans ?_
  rw [map_smul, map_add, embed_single, embed_single]
  rfl

/-- The crossing of the last two strands of `E E E`. -/
theorem labelOp_cross_EEE_right (i j : Fin 1) (μ : ℤ) (hb : b ∉ S) (hc : c ∉ S) (hbc : b ≠ c) :
    labelOp (loc t) 1 0 (Gen.cross i j μ)
        (Finsupp.single
          [insert a (insert b (insert c S)), insert b (insert c S), insert c S, S] 1) =
      (t b - t c)⁻¹ • (Finsupp.single
          [insert a (insert b (insert c S)), insert b (insert c S), insert c S, S] 1 +
        Finsupp.single
          [insert a (insert c (insert b S)), insert c (insert b S), insert b S, S] 1) := by
  refine (labelOp_single_of_eq (loc t) (Gen.cross i j μ)
    (pre := [insert a (insert b (insert c S))])
    (m := [insert b (insert c S), insert c S, S])
    (post := []) rfl rfl rfl (locCross_apply hb hc hbc)).trans ?_
  rw [map_smul, map_add, embed_single, embed_single]
  have e : insert a (insert b (insert c S)) = insert a (insert c (insert b S)) := by
    rw [Finset.insert_comm b c S]
  exact congrArg (fun x => (t b - t c)⁻¹ • (Finsupp.single
    [insert a (insert b (insert c S)), insert b (insert c S), insert c S, S] 1 +
      Finsupp.single [x, insert c (insert b S), insert b S, S] 1)) e

/-- A unit on the right of one strand. -/
theorem labelOp_unit_one_zero (i : Fin 1) (μ : ℤ) (D A : Finset ι) :
    labelOp (loc t) 1 0 (Gen.unit i μ) (Finsupp.single [D, A] 1) =
      ∑ b ∈ Aᶜ, Finsupp.single [D, A, insert b A, A] 1 := by
  refine (labelOp_single_of_eq (loc t) (Gen.unit i μ) (pre := [D]) (m := [A]) (post := [])
    rfl rfl rfl (locUnit_apply A)).trans ?_
  rw [map_sum]
  simp only [embed_single]
  rfl

/-- A unit on the left of one strand. -/
theorem labelOp_unit_zero_one (i : Fin 1) (μ : ℤ) (A D : Finset ι) :
    labelOp (loc t) 0 1 (Gen.unit i μ) (Finsupp.single [A, D] 1) =
      ∑ b ∈ Aᶜ, Finsupp.single [A, insert b A, A, D] 1 := by
  refine (labelOp_single_of_eq (loc t) (Gen.unit i μ) (pre := []) (m := [A]) (post := [D])
    rfl rfl rfl (locUnit_apply A)).trans ?_
  rw [map_sum]
  simp only [embed_single]
  rfl

/-- A unit on the left of two strands. -/
theorem labelOp_unit_zero_two (i : Fin 1) (μ : ℤ) (A D D' : Finset ι) :
    labelOp (loc t) 0 2 (Gen.unit i μ) (Finsupp.single [A, D, D'] 1) =
      ∑ b ∈ Aᶜ, Finsupp.single [A, insert b A, A, D, D'] 1 := by
  refine (labelOp_single_of_eq (loc t) (Gen.unit i μ) (pre := []) (m := [A]) (post := [D, D'])
    rfl rfl rfl (locUnit_apply A)).trans ?_
  rw [map_sum]
  simp only [embed_single]
  rfl

/-- A unit on the empty word. -/
theorem labelOp_unit_zero_zero (i : Fin 1) (μ : ℤ) (A : Finset ι) :
    labelOp (loc t) 0 0 (Gen.unit i μ) (Finsupp.single [A] 1) =
      ∑ b ∈ Aᶜ, Finsupp.single [A, insert b A, A] 1 := by
  rw [labelOp_zero_zero]
  rfl

/-- A counit on the left of one strand. -/
theorem labelOp_counit_zero_one (i : Fin 1) (μ : ℤ) (C B A D : Finset ι) :
    labelOp (loc t) 0 1 (Gen.counit i μ) (Finsupp.single [C, B, A, D] 1) =
      if C = A then Finsupp.single [A, D] 1 else 0 := by
  refine (labelOp_single_of_eq (loc t) (Gen.counit i μ) (pre := []) (m := [C, B, A])
    (post := [D]) rfl rfl rfl (locCounit_apply C B A)).trans ?_
  split_ifs
  · rw [embed_single]
    rfl
  · rw [map_zero]

/-- A counit on the right of one strand. -/
theorem labelOp_counit_one_zero (i : Fin 1) (μ : ℤ) (D C B A : Finset ι) :
    labelOp (loc t) 1 0 (Gen.counit i μ) (Finsupp.single [D, C, B, A] 1) =
      if C = A then Finsupp.single [D, A] 1 else 0 := by
  refine (labelOp_single_of_eq (loc t) (Gen.counit i μ) (pre := [D]) (m := [C, B, A])
    (post := []) rfl rfl rfl (locCounit_apply C B A)).trans ?_
  split_ifs
  · rw [embed_single]
    rfl
  · rw [map_zero]

/-- A counit on the right of two strands. -/
theorem labelOp_counit_two_zero (i : Fin 1) (μ : ℤ) (D D' C B A : Finset ι) :
    labelOp (loc t) 2 0 (Gen.counit i μ) (Finsupp.single [D, D', C, B, A] 1) =
      if C = A then Finsupp.single [D, D', A] 1 else 0 := by
  refine (labelOp_single_of_eq (loc t) (Gen.counit i μ) (pre := [D, D']) (m := [C, B, A])
    (post := []) rfl rfl rfl (locCounit_apply C B A)).trans ?_
  split_ifs
  · rw [embed_single]
    rfl
  · rw [map_zero]

/-- A counit on the word `E F`. -/
theorem labelOp_counit_zero_zero (i : Fin 1) (μ : ℤ) (C B A : Finset ι) :
    labelOp (loc t) 0 0 (Gen.counit i μ) (Finsupp.single [C, B, A] 1) =
      if C = A then Finsupp.single [A] 1 else 0 := by
  rw [labelOp_zero_zero]
  rfl

end Layers

section Core

variable (k : Type*) [CommRing k] [Algebra k K]

variable (t) in
/-- The operator of a one-layer diagram: the operator of its generator between the labels of
its two words. -/
theorem pathOp_gen (lam : ℤ) (u : List (Letter (Fin 1)))
    (g : ℤ → Gen (Fin 1) ℤ (InvGen coroot)) (v : List (Letter (Fin 1))) :
    pathOp k (loc t) (gen k root lam u g v) =
      labelOp (loc t) u.length v.length (g (wordAct (act root) v lam)) := by
  rw [gen, pathOp_ι]

/-- The divided difference of the zero polynomial vanishes. -/
theorem divDiff_zero_poly {A : Type*} [Semiring A] [Algebra k A] (e x y z : A) :
    KLRAlgebra.divDiff (0 : MvPolynomial (Fin 2) k) e x y z = 0 := by
  simp [KLRAlgebra.divDiff]

/-- The operators of the fixed-point model satisfy the relations common to both 2-categories,
for `Q = 0`, when the points `t_i` are distinct. -/
theorem pathOp_coreRel (ht : Function.Injective t) (lam : ℤ) (x y : List (Letter (Fin 1)))
    {ρ : PreCell k (Letter (Fin 1)) (Gen (Fin 1) ℤ (InvGen coroot))}
    (hρ : ρ ∈ coreRel k root (fun _ _ => 0) lam x y) (s : List (Finset ι))
    (hs : IsPath okLabel stepLabel lam x s) :
    pathOp k (loc t) ρ (Finsupp.single s 1) = 0 := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · obtain ⟨S, a, b, ha, hb, hab, -, rfl⟩ := exists_of_isPath_EE hs
    simp only [pathOp_mul, pathOp_gen, LinearMap.comp_apply, List.length_nil,
      KLRAlgebra.evalTwo_zero, sub_zero]
    rw [labelOp_cross_EE i j _ ha hb hab, map_smul, map_add, labelOp_cross_EE j i _ ha hb hab,
      labelOp_cross_EE j i _ hb ha hab.symm]
    have e : (t b - t a)⁻¹ = -(t a - t b)⁻¹ := by rw [← neg_sub, inv_neg]
    rw [e]
    module
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij
  · obtain ⟨S, a, b, ha, hb, hab, -, rfl⟩ := exists_of_isPath_EE hs
    have hne : t a - t b ≠ 0 := sub_ne_zero.2 (ht.ne hab)
    simp only [map_sub, pathOp_mul, pathOp_gen, pathOp_one, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, List.length_nil, List.length_cons, zero_add]
    rw [labelOp_dot_EE_left i _ ha hab, map_smul, labelOp_cross_EE i i _ ha hb hab, map_smul,
      map_add, labelOp_dot_EE_right i _ hb, labelOp_dot_EE_right i _ ha]
    match_scalars <;> field_simp <;> ring
  · obtain ⟨S, a, b, ha, hb, hab, -, rfl⟩ := exists_of_isPath_EE hs
    have hne : t a - t b ≠ 0 := sub_ne_zero.2 (ht.ne hab)
    simp only [map_sub, map_add, pathOp_mul, pathOp_gen, pathOp_one, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, List.length_nil,
      List.length_cons, zero_add]
    rw [labelOp_dot_EE_right i _ hb, map_smul, labelOp_cross_EE i i _ ha hb hab, map_smul,
      map_add, labelOp_dot_EE_left i _ ha hab, labelOp_dot_EE_left i _ hb hab.symm]
    match_scalars <;> field_simp <;> ring
  · exact absurd (Subsingleton.elim i l) hil
  · obtain rfl : j = i := Subsingleton.elim _ _
    obtain ⟨S, a, b, c, ha, hb, hc, hab, hac, hbc, -, rfl⟩ := exists_of_isPath_EEE hs
    have hab' : t a - t b ≠ 0 := sub_ne_zero.2 (ht.ne hab)
    have hac' : t a - t c ≠ 0 := sub_ne_zero.2 (ht.ne hac)
    have hbc' : t b - t c ≠ 0 := sub_ne_zero.2 (ht.ne hbc)
    have hba' : t b - t a ≠ 0 := sub_ne_zero.2 (ht.ne hab.symm)
    have hca' : t c - t a ≠ 0 := sub_ne_zero.2 (ht.ne hac.symm)
    have hcb' : t c - t b ≠ 0 := sub_ne_zero.2 (ht.ne hbc.symm)
    simp only [map_sub, pathOp_mul, pathOp_gen, LinearMap.sub_apply, LinearMap.comp_apply,
      List.length_nil, List.length_cons, zero_add, divDiff_zero_poly, sub_zero]
    simp only [map_add, map_smul,
      fun μ => labelOp_cross_EEE_left (t := t) j j μ ha hb hab hac hbc,
      fun μ => labelOp_cross_EEE_left (t := t) j j μ hb ha hab.symm hbc hac,
      fun μ => labelOp_cross_EEE_left (t := t) j j μ ha hc hac hab hbc.symm,
      fun μ => labelOp_cross_EEE_left (t := t) j j μ hb hc hbc hab.symm hac.symm,
      fun μ => labelOp_cross_EEE_right (t := t) (a := a) j j μ hb hc hbc,
      fun μ => labelOp_cross_EEE_right (t := t) (a := b) j j μ ha hc hac,
      fun μ => labelOp_cross_EEE_right (t := t) (a := a) j j μ hc hb hbc.symm,
      fun μ => labelOp_cross_EEE_right (t := t) (a := c) j j μ ha hb hab]
    match_scalars <;> field_simp <;> ring
  · obtain ⟨S, a, ha, -, rfl⟩ := exists_of_isPath_E hs
    simp only [map_sub, pathOp_mul, pathOp_gen, pathOp_one, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, List.length_nil, List.length_cons, zero_add]
    rw [labelOp_unit_one_zero, map_sum]
    simp only [labelOp_counit_zero_one]
    rw [Finset.sum_eq_single a, if_pos rfl, sub_self]
    · intro b _ hba
      rw [if_neg (insert_ne_insert (Ne.symm hba) ha)]
    · intro h
      exact absurd (Finset.mem_compl.2 ha) h
  · obtain ⟨B, x, hx, -, rfl⟩ := exists_of_isPath_F hs
    simp only [map_sub, pathOp_mul, pathOp_gen, pathOp_one, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, List.length_nil, List.length_cons, zero_add]
    rw [labelOp_unit_zero_one, map_sum]
    simp only [labelOp_counit_one_zero]
    rw [Finset.sum_eq_single x, if_pos rfl, sub_self]
    · intro b hb hbx
      rw [if_neg (insert_ne_insert hbx (Finset.mem_compl.1 hb))]
    · intro h
      exact absurd (Finset.mem_compl.2 hx) h

end Core

end KacMoody.FixedPoint
