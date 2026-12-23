/-
The pairing of the module of a box with its reflection.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxSeries

/-!
# The pairing of a box with its reflection

Let `e` be the box idempotent and `e'` its reflection. The diagrams `e' z e` form a line, in the
degree `2 D ∑ d_i m (m - 1) / 2`, and an element killed in the module of the box gives zero there
(Webster, Lemma 7.3 and Proposition 7.5). So the module of the box pairs with its reflection in
one degree.

## Main results

* `FloerLinks.Webster.exists_boxPairing`: the line and its degree.
* `FloerLinks.Webster.flip_boxElt_mul_eq_zero`: what is killed pairs to zero.
-/

noncomputable section

universe u v

open scoped LaurentPolynomial
open QuantumGroup KLR KLR.CupCap FoamCat.Webster LaurentPolynomial

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  (lam : I → ℕ)

/-- The reflection of the box idempotent. -/
abbrev flipBoxElt : Block C Q w lam (dualWeight C w lam) :=
  TensorProductAlgebra.flip Q _ (boxElt C Q w lam)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A finite set of integers with two symmetries has one centre of symmetry. -/
theorem eq_of_finite_symmetries {ι : Type*} [Finite ι] [Nonempty ι] (δ : ι → ℤ) (a b : ℤ)
    (ha : ∀ j, ∃ l, δ l = a - δ j) (hb : ∀ j, ∃ l, δ l = b - δ j) : a = b := by
  by_contra hab
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have key : ∀ n : ℕ, ∃ l, δ l = δ j₀ + n * (a - b) := by
    intro n
    induction n with
    | zero => exact ⟨j₀, by simp⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨l', hl'⟩ := hb l
      obtain ⟨l'', hl''⟩ := ha l'
      exact ⟨l'', by rw [hl'', hl', hl]; push_cast; ring⟩
  choose f hf using key
  refine not_injective_infinite_finite f fun n m h => ?_
  have := (hf n).symm.trans ((congrArg δ h).trans (hf m))
  have h' : ((n : ℤ) - m) * (a - b) = 0 := by linarith
  rcases mul_eq_zero.1 h' with h' | h'
  · omega
  · exact absurd (by linarith) hab

omit [DecidableEq I] [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- An additive map that is not zero is not zero at a diagram of some degree. -/
theorem exists_mem_grading_ne_zero {M : Type*} [AddCommMonoid M]
    (f : Block C Q w lam (dualWeight C w lam) →+ M) {x : Block C Q w lam (dualWeight C w lam)}
    (hx : f x ≠ 0) :
    ∃ m, ∃ y ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![lam, dualWeight C w lam] (content C w lam) m, f y ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hmem : x ∈ ⨆ m, TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![lam, dualWeight C w lam] (content C w lam) m := by
    rw [TensorProductAlgebra.iSup_grading]
    exact Submodule.mem_top
  refine hx (Submodule.iSup_induction _ (motive := fun y => f y = 0) hmem hne (map_zero f)
    fun y z hy hz => ?_)
  rw [map_add, hy, hz, add_zero]

omit [DecidableEq I] [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Reflecting a product of three factors. -/
theorem flip_mul_mul (x y z : Block C Q w lam (dualWeight C w lam)) :
    TensorProductAlgebra.flip Q _ (x * y * z) = TensorProductAlgebra.flip Q _ z *
      TensorProductAlgebra.flip Q _ y * TensorProductAlgebra.flip Q _ x := by
  rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_mul, mul_assoc]

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
include hC hw

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] hC hw in
/-- The box and its reflection generate the same two-sided ideal. -/
theorem boxElt_mem_sandwiches :
    (∀ z, (∀ q, flipBoxElt C Q w lam * q * z = 0) → ∀ p, boxElt C Q w lam * p * z = 0) ∧
      ∀ z, (∀ q, boxElt C Q w lam * q * z = 0) → ∀ p, flipBoxElt C Q w lam * p * z = 0 := by
  obtain ⟨t, -, -, -, hsplit⟩ := exists_boxTriple C Q w lam
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩ := hsplit
  obtain ⟨i, -⟩ := ((hasEnds_dividedFactor C (boxList C w lam)).mem hP).2.1
  set T := TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] t with hT
  have hbT : b i * T = b i := by
    rw [← hE]
    erw [Finset.mul_sum]
    simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (hab i).2.2.2
  have he : boxElt C Q w lam = b i * T * a i := by rw [hbT, hba, if_pos rfl]
  have he' : flipBoxElt C Q w lam = TensorProductAlgebra.flip Q _ (a i) * T *
      TensorProductAlgebra.flip Q _ (b i) := by
    show TensorProductAlgebra.flip Q _ (boxElt C Q w lam) = _
    rw [he, flip_mul_mul, hT, TensorProductAlgebra.flip_idem]
  have hT' : T = ∑ j, TensorProductAlgebra.flip Q _ (b j) * flipBoxElt C Q w lam *
      TensorProductAlgebra.flip Q _ (a j) := by
    refine (TensorProductAlgebra.flip_idem Q _ t).symm.trans ((congrArg _ hE.symm).trans ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← (hab j).2.2.1, flip_mul_mul]
  constructor
  · intro z hz p
    rw [he, hT']
    erw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hz (TensorProductAlgebra.flip Q _ (a j) * a i * p)
    simp only [mul_assoc] at this ⊢
    rw [this, mul_zero, mul_zero]
  · intro z hz p
    rw [he', ← hE]
    erw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (hab j).2.2.1]
    have := hz (b j * TensorProductAlgebra.flip Q _ (b i) * p)
    simp only [mul_assoc] at this ⊢
    rw [this, mul_zero, mul_zero]

/-- What is killed in the module of the box pairs to zero with its reflection. -/
theorem flip_boxElt_mul_eq_zero {z : Block C Q w lam (dualWeight C w lam)}
    (hz : z ∈ killedSpan C Q D w lam) (y : Block C Q w lam (dualWeight C w lam)) :
    flipBoxElt C Q w lam * y * z * boxElt C Q w lam = 0 := by
  rw [mul_assoc]
  refine (boxElt_mem_sandwiches C Q w lam).2 _ (fun q => ?_) y
  rw [← mul_assoc]
  exact (mem_killedSpan_iff C Q D w lam hC hw z).1 hz q

/-- **The pairing of the box with its reflection.** The diagrams between the two form a line, in
the degree `2 D σ` for the shift `σ` of the box. -/
theorem exists_boxPairing :
    ∃ p : Block C Q w lam (dualWeight C w lam),
      flipBoxElt C Q w lam * p * boxElt C Q w lam ≠ 0 ∧
      flipBoxElt C Q w lam * p * boxElt C Q w lam ∈
        TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, dualWeight C w lam]
          (content C w lam) (2 * ((D : ℤ) * boxShift C w lam)) ∧
      ∀ z, ∃ c : k, flipBoxElt C Q w lam * z * boxElt C Q w lam =
        c • (flipBoxElt C Q w lam * p * boxElt C Q w lam) := by
  classical
  set e := boxElt C Q w lam with he
  set e' := flipBoxElt C Q w lam with he'
  set G := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
    ![lam, dualWeight C w lam] (content C w lam) with hG
  have hee : e * e = e := boxElt_mul_self C Q w lam
  obtain ⟨u, u0, u1, ul, usplit⟩ := exists_boxTriple C Q w lam
  have hcorner := exists_boxIdem_mul_eq_smul C Q w lam hC hw u0 u1 ul usplit
  have hne : e ≠ 0 := (boxCorner_deg C Q w lam hC hw u0 u1 ul usplit).2.2
  have he0 : e ∈ G 0 := boxIdem_mem_grading C Q D w lam (dualWeight C w lam)
  have he'0 : e' ∈ G 0 :=
    TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D) (form_comm C D) he0
  obtain ⟨hgen, hgen'⟩ := boxElt_mem_sandwiches C Q w lam
  -- a diagram between the two idempotents that is not zero
  have hex : ∃ q, e' * q * e ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h' := hgen e h 1
    rw [mul_one] at h'
    exact hne (hee.symm.trans h')
  obtain ⟨q, hq⟩ := hex
  obtain ⟨d, p, hp, hp0⟩ := exists_mem_grading_ne_zero C Q D w lam
    ((AddMonoidHom.mulLeft e').comp (AddMonoidHom.mulRight e)) (x := q)
    (by simpa [mul_assoc] using hq)
  replace hp0 : e' * p * e ≠ 0 := by simpa [mul_assoc] using hp0
  set u₀ := e' * p * e with hu₀
  have hu₀G : u₀ ∈ G d := by
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded he'0 hp) he0
    rwa [zero_add, add_zero] at h
  -- the diagrams between the two idempotents form a line
  have he'e' : e' * e' = e' := by
    rw [he']
    exact (TensorProductAlgebra.flip_mul Q _ _ _).symm.trans (congrArg _ hee)
  have hline : ∀ z, ∃ c : k, e' * z * e = c • u₀ := by
    have hexr : ∃ r, e * r * u₀ ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      have h' := hgen' u₀ h 1
      rw [mul_one] at h'
      refine hp0 (Eq.trans ?_ h')
      show e' * p * e = e' * u₀
      rw [hu₀, ← mul_assoc e', ← mul_assoc e', he'e']
    obtain ⟨r, hr⟩ := hexr
    obtain ⟨c, hc⟩ := hcorner (r * e' * p)
    have hc' : e * r * u₀ = c • e := by
      refine Eq.trans ?_ hc
      show e * r * (e' * p * e) = e * (r * e' * p) * e
      simp only [mul_assoc]
    have hc0 : c ≠ 0 := fun h => hr (by rw [hc', h, zero_smul])
    intro z
    obtain ⟨c', hz⟩ := hcorner (TensorProductAlgebra.flip Q _ (z * e * r))
    have hz' : e' * (z * e * r) * e' = c' • e' := by
      rw [← TensorProductAlgebra.flip_flip Q _ (z * e * r), ← flip_mul_mul, hz,
        map_smul]
    refine ⟨c⁻¹ * c', ?_⟩
    calc e' * z * e = c⁻¹ • (e' * z * e * (e * r * u₀)) := by
          rw [hc', mul_smul_comm, mul_assoc (e' * z), hee, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • ((e' * (z * e * r) * e') * p * e) := by
          rw [hu₀]
          congr 1
          simp only [mul_assoc]
          rw [← mul_assoc e e, hee]
      _ = (c⁻¹ * c') • u₀ := by
          rw [hz', smul_mul_assoc, smul_mul_assoc, smul_smul, hu₀]
  refine ⟨p, hp0, ?_, hline⟩
  -- its degree is the centre of symmetry of the splitting of the box
  obtain ⟨t, -, -, -, hsplit⟩ := exists_boxTriple_of C Q w lam (form C D)
    (form_comm C D) (symmetrizer C D) (fact_form_self C D).out
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩ := hsplit
  set T₀ := TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] t with hT₀
  have hTa : ∀ j, T₀ * a j = a j := fun j => by
    rw [← hE]
    erw [Finset.sum_mul]
    simp only [mul_assoc, hba, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (hab j).2.2.1
  have hpair : ∀ j, ∃ l, δ l = d - δ j := by
    intro j
    have hne' : ∃ q, e' * q * a j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      refine hne ?_
      calc e = e * (b j * a j) := by rw [hba, if_pos rfl, hee]
        _ = e * b j * a j := (mul_assoc _ _ _).symm
        _ = 0 := hgen (a j) h (b j)
    obtain ⟨q, hq⟩ := hne'
    obtain ⟨m, y, hy, hy0⟩ := exists_mem_grading_ne_zero C Q D w lam
      ((AddMonoidHom.mulLeft e').comp (AddMonoidHom.mulRight (a j))) (x := q)
      (by simpa [mul_assoc] using hq)
    replace hy0 : e' * y * a j ≠ 0 := by simpa [mul_assoc] using hy0
    have hmd : m + δ j = d := by
      have h1 : e' * y * a j ∈ G (0 + m + δ j) :=
        SetLike.mul_mem_graded (SetLike.mul_mem_graded he'0 hy) (hab j).1
      rw [zero_add] at h1
      obtain ⟨c, hc⟩ := hline (y * a j)
      have h2 : e' * y * a j = c • u₀ := by
        rw [← hc, ← mul_assoc, mul_assoc (e' * y) (a j), (hab j).2.2.1]
      exact DirectSum.degree_eq_of_mem_mem G h1 (h2 ▸ Submodule.smul_mem _ c hu₀G) hy0
    have hflip : T₀ * TensorProductAlgebra.flip Q _ y * e ≠ 0 := fun h => hy0 <| by
      have h' := congrArg (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam]) h
      rw [flip_mul_mul, TensorProductAlgebra.flip_flip, hT₀, TensorProductAlgebra.flip_idem,
        map_zero] at h'
      rw [← hTa j, hT₀, ← mul_assoc, h', zero_mul]
    obtain ⟨l, hl⟩ : ∃ l, b l * TensorProductAlgebra.flip Q _ y * e ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      refine hflip ?_
      rw [← hE]
      erw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      have := h l
      simp only [mul_assoc] at this ⊢
      rw [this, mul_zero]
    refine ⟨l, ?_⟩
    have h1 : b l * TensorProductAlgebra.flip Q _ y * e ∈ G (-δ l + m + 0) :=
      SetLike.mul_mem_graded (SetLike.mul_mem_graded (hab l).2.1
        (TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D) (form_comm C D)
          hy)) he0
    obtain ⟨c, hc⟩ := hcorner (b l * TensorProductAlgebra.flip Q _ y)
    rw [← mul_assoc, (hab l).2.2.2] at hc
    have := DirectSum.degree_eq_of_mem_mem G h1 (hc ▸ Submodule.smul_mem _ c he0) hl
    omega
  have hsymm : ∀ j, ∃ l, δ l = 2 * ((D : ℤ) * boxShift C w lam) - δ j := by
    intro j
    have h := invert_dividedFactor_form C D (boxList C w lam)
    rw [← hP, map_sum, Finset.mul_sum] at h
    simp only [invert_T, ← T_add] at h
    have h2 := congrArg (fun P : ℤ[T;T⁻¹] => P.coeff (-δ j)) h
    simp only [coeff_sum_T, Nat.cast_inj] at h2
    have hpos : 0 < (Finset.univ.filter fun l => -δ l = -δ j).card :=
      Finset.card_pos.2 ⟨j, by simp⟩
    rw [h2] at hpos
    obtain ⟨l, hl⟩ := Finset.card_pos.1 hpos
    refine ⟨l, ?_⟩
    have hl' := (Finset.mem_filter.1 hl).2
    show δ l = 2 * ((D : ℤ) * dividedShift C (boxList C w lam)) - δ j
    omega
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hP
    rw [Fintype.sum_empty, map_zero, dividedFactor, map_list_prod] at h1
    refine List.prod_ne_zero (fun h0 => ?_) h1.symm
    obtain ⟨P, hP', h0⟩ := List.mem_map.1 h0
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hP'
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, h0⟩ := h0
    simp only [map_sum, map_pow, eval₂_T, one_zpow, Units.val_one, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at h0
    omega
  exact eq_of_finite_symmetries δ d _ hpair hsymm ▸ hu₀G

end FloerLinks.Webster
