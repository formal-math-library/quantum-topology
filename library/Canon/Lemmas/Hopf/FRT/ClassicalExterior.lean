/-
The quantum exterior algebra and the quantum determinant of types B, C and D.
-/
import Canon.Hopf.FRT.Classical.Quotient
import Canon.Lemmas.Hopf.FRT.ClassicalBridge
import Canon.Lemmas.Hopf.FRT.ClassicalDeterminantA
import Canon.Lemmas.Hopf.FRT.VectorHalfTurn

/-!
# The quantum exterior algebra in types B, C, D

At a parameter that is no root of unity the braiding of a vector datum has the three distinct
eigenvalues `q`, `-q⁻¹`, `a⁻¹`, so the relations of the quantum exterior algebra are the images of
`X + q⁻¹`. Its linear forms are thus the functions on words, divided by the gauge, that kill the
relations of the datum. In types B and D the top degree is a line, and as the standard matrix
followed by the flip is symmetric the transposed generators give the quantum determinant.

## Main results

* `ClassicalSeries.exteriorRelations_le_ker_iff`, `ClassicalSeries.finrank_exteriorPower_eq_one`.
* `ClassicalSeries.isQuantumDeterminant_iff_scalar`,
  `ClassicalSeries.existsUnique_quantumDeterminant`.
-/

open scoped TensorProduct

open Finset Matrix Bialgebra.FRT YangBaxter

universe u v

noncomputable section

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} (hS : S ≠ A)
include hS

/-- The standard matrix followed by the flip is symmetric. -/
theorem rMatrix_symm (n : ℕ) (t : kˣ) (i j a b : Fin (S.dim n)) :
    S.rMatrix n t (i, j) (a, b) = S.rMatrix n t (b, a) (j, i) := by
  simp only [rMatrix, Matrix.of_apply, ne_eq, hS, not_false_eq_true, true_and]
  congr 1
  · congr 1
    · by_cases h : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, if_true]
        grind [Fin.rev_rev]
      · rw [if_neg h, if_neg fun h' => h ⟨h'.2.symm, h'.1.symm⟩]
    · by_cases h : a < i ∧ j = a ∧ b = i
      · obtain ⟨hlt, hja, hbi⟩ := h
        rw [if_pos ⟨hlt, hja, hbi⟩, if_pos ⟨by rwa [hja, hbi], hja.symm, hbi.symm⟩]
      · rw [if_neg h, if_neg fun (h' : j < b ∧ a = j ∧ i = b) =>
          h ⟨by rw [h'.2.1, h'.2.2]; exact h'.1, h'.2.1.symm, h'.2.2.symm⟩]
  · by_cases h : a < i ∧ j = i.rev ∧ b = a.rev
    · obtain ⟨hlt, rfl, rfl⟩ := h
      rw [if_pos ⟨hlt, rfl, rfl⟩, if_pos ⟨Fin.rev_lt_rev.2 hlt, (Fin.rev_rev a).symm,
        (Fin.rev_rev i).symm⟩, rhoExponent_rev hS, rhoExponent_rev hS, neg_sub_neg]
      have hs : S.formSign (k := k) n a.rev * S.formSign n i.rev =
          S.formSign n i * S.formSign n a := by
        have := hlt
        have := i.isLt
        have hra := Fin.val_rev a
        have hri := Fin.val_rev i
        have hN := dim_eq hS n
        rcases S with _ | (_ | _) | _
        · exact absurd rfl hS
        · simp [formSign]
        · simp [formSign]
        · simp only [reduceCtorEq, if_false] at hN
          simp only [formSign, true_and]
          split_ifs <;> first | omega | simp
      rw [hs]
    · rw [if_neg h, if_neg fun (h' : j < b ∧ a = b.rev ∧ i = j.rev) => h ⟨by
          rw [h'.2.1, h'.2.2]; exact Fin.rev_lt_rev.2 h'.1, by rw [h'.2.2, Fin.rev_rev],
          by rw [h'.2.1, Fin.rev_rev]⟩]

/-- With a matrix also its transpose satisfies the relations of `A(R)`. -/
theorem isRTT_transpose {n : ℕ} {t : kˣ} {B : Type v} [Semiring B] [Algebra k B]
    {X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) B} (h : IsRTT (S.rMatrix n t) X) :
    IsRTT (S.rMatrix n t) Xᵀ := by
  intro i j m l
  refine Eq.trans ?_ ((h l m j i).symm.trans ?_)
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [rMatrix_symm hS n t i j]
      rfl
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [rMatrix_symm hS n t l m]
      rfl

variable {n : ℕ} (hn : S.minParam ≤ n) {t : kˣ}
  (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
include hn

/-- There are at least two letters, and at least three in types B and D. -/
theorem two_le_dim : 2 ≤ S.dim n ∧ (S.formParity = 1 → 3 ≤ S.dim n) := by
  have hN := dim_eq hS n
  rcases S with _ | (_ | _) | _
  · exact absurd rfl hS
  all_goals
    simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_false, if_true] at hN
    simp only [minParam] at hn
    simp only [formParity, reduceCtorEq, if_false, if_true]
    refine ⟨by omega, fun h => ?_⟩
    first | omega | simp [Units.ext_iff] at h

include ht

omit hS hn in
/-- No nonzero power of `q` is `1` or `-1`. -/
theorem q_zpow_ne {z : ℤ} (hz : z ≠ 0) :
    ((t ^ S.scale : kˣ) : k) ^ z ≠ 1 ∧ ((t ^ S.scale : kˣ) : k) ^ z ≠ -1 := by
  have key : ∀ z : ℤ, z ≠ 0 → ((t ^ S.scale : kˣ) : k) ^ z ≠ 1 := by
    intro z hz h
    have h' : (t ^ S.scale) ^ z = 1 := Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, h, Units.val_one])
    refine ht z.natAbs (Int.natAbs_pos.2 hz) ?_
    rcases Int.natAbs_eq z with e | e <;> rw [e] at h'
    · simpa using h'
    · simpa using h'
  refine ⟨key z hz, fun h => key (z + z) (by omega) ?_⟩
  rw [zpow_add₀ (Units.ne_zero _), h]
  ring

omit hS hn in
/-- The square of `q` is neither `1` nor `-1`. -/
theorem q_sq : ((t ^ S.scale : kˣ) : k) ^ 2 - 1 ≠ 0 ∧
    ((t ^ S.scale : kˣ) : k) + ((t ^ S.scale : kˣ) : k)⁻¹ ≠ 0 := by
  obtain ⟨h1, h2⟩ := q_zpow_ne (S := S) ht (z := 2) (by norm_num)
  simp only [zpow_ofNat] at h1 h2
  refine ⟨sub_ne_zero.2 h1, fun h => h2 ?_⟩
  have := Units.ne_zero (t ^ S.scale)
  field_simp at h
  linear_combination h

/-- The inverse twist is neither `q` nor `-q⁻¹`. -/
theorem twist_inv_ne :
    (vectorTwist S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k))⁻¹ ≠ ((t ^ S.scale : kˣ) : k) ∧
      (vectorTwist S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k))⁻¹ ≠
        -(((t ^ S.scale : kˣ) : k))⁻¹ := by
  obtain ⟨h2, h3⟩ := two_le_dim hS hn
  have hq := Units.ne_zero (t ^ S.scale)
  rw [vectorTwist, mul_inv, BMW.intCast_units_inv, ← zpow_neg]
  constructor <;> intro h
  · have h' : ((t ^ S.scale : kˣ) : k) ^ (-((S.dim n : ℤ) - S.formParity) - 1) =
        ((S.formParity : ℤ) : k) := by
      rw [zpow_sub_one₀ hq]
      have := congrArg (((S.formParity : ℤ) : k) * (((t ^ S.scale : kˣ) : k))⁻¹ * ·) h
      simp only [mul_assoc, inv_mul_cancel₀ hq, mul_one] at this
      rw [← mul_assoc, ← mul_assoc, mul_comm ((S.formParity : ℤ) : k) (_)⁻¹,
        mul_assoc _ _ ((S.formParity : ℤ) : k), BMW.intCast_units_mul_self, mul_one] at this
      rw [mul_comm]
      exact this
    rcases Int.units_eq_one_or S.formParity with e | e <;>
      simp only [e, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h'
    · exact (q_zpow_ne (S := S) ht (by omega)).1 h'
    · exact (q_zpow_ne (S := S) ht (by omega)).2 h'
  · have h' : ((t ^ S.scale : kˣ) : k) ^ (-((S.dim n : ℤ) - S.formParity) + 1) =
        -((S.formParity : ℤ) : k) := by
      rw [zpow_add_one₀ hq]
      have := congrArg (((S.formParity : ℤ) : k) * ((t ^ S.scale : kˣ) : k) * ·) h
      simp only [mul_neg, mul_assoc, mul_inv_cancel₀ hq, mul_one] at this
      rw [← mul_assoc, ← mul_assoc, mul_comm ((S.formParity : ℤ) : k) (((t ^ S.scale : kˣ) : k)),
        mul_assoc _ _ ((S.formParity : ℤ) : k), BMW.intCast_units_mul_self, mul_one] at this
      rw [mul_comm]
      exact this
    rcases Int.units_eq_one_or S.formParity with e | e <;>
      simp only [e, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_neg] at h'
    · have := h3 e
      exact (q_zpow_ne (S := S) ht (by omega)).2 h'
    · exact (q_zpow_ne (S := S) ht (by omega)).1 h'

variable {d : BMW.Datum k k (Fin (S.dim n))}
  (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d)

section Pairs

variable {m : ℕ} (p : Fin m) (hp : (p : ℕ) + 1 < m)

omit hS hn ht in
/-- The gauged values of a function of words on the letters at the places `p`, `p + 1`. -/
def pairValues (I : Fin m → Fin (S.dim n)) :
    ((Fin m → Fin (S.dim n)) → k) →ₗ[k] (Fin (S.dim n) × Fin (S.dim n) → k) :=
  LinearMap.pi fun c => (S.gauge n t c.1 * S.gauge n t c.2)⁻¹ •
    LinearMap.proj (Function.update (Function.update I p c.1) ⟨p + 1, hp⟩ c.2)

omit hn ht in
/-- On the gauged values the braiding is the vector braiding. -/
theorem pairValues_toLin'_braidingAt (x : (Fin m → Fin (S.dim n)) → k)
    (I : Fin m → Fin (S.dim n)) :
    pairValues (t := t) p hp I (Matrix.toLin' (S.braidingAt n t m p hp) x) =
      vectorBraiding S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) *ᵥ
        pairValues (t := t) p hp I x := by
  have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
  have hg := S.gauge_ne_zero n t
  funext c
  simp only [pairValues, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, toLin'_braidingAt, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Function.update_self, Function.update_of_ne hne, Function.update_comm hne,
    Function.update_idem, rMatrix_eq_gauge hS, Prod.mk.eta]
  field_simp [hg]

omit hS hn ht in
/-- A function of words is read off from its gauged values. -/
theorem eq_of_pairValues {x y : (Fin m → Fin (S.dim n)) → k}
    (h : ∀ I, pairValues (t := t) p hp I x = pairValues (t := t) p hp I y) : x = y := by
  funext I
  have := congrFun (h I) (I p, I ⟨p + 1, hp⟩)
  simpa [pairValues, Function.update_eq_self, S.gauge_ne_zero n t] using this

end Pairs

/-- In types B and D the image of `X + q⁻¹` at each place lies in the relations. -/
theorem mem_exteriorRelations (hC : S.formParity = 1) {m : ℕ} (p : Fin m) (hp : (p : ℕ) + 1 < m)
    (x : (Fin m → Fin (S.dim n)) → k) :
    Matrix.toLin' (S.braidingAt n t m p hp) x + (((t ^ S.scale : kˣ) : k))⁻¹ • x ∈
      S.exteriorRelations n t m := by
  set q := ((t ^ S.scale : kˣ) : k) with hqdef
  set b := (vectorTwist S.formParity (S.dim n) q)⁻¹ with hbdef
  set T := Matrix.toLin' (S.braidingAt n t m p hp)
  set w := T x + q⁻¹ • x with hw
  obtain ⟨hb1, hb2⟩ := twist_inv_ne hS hn ht
  have hcub : T (T w) = (q + b) • T w - (q * b) • w := by
    refine eq_of_pairValues (t := t) p hp fun I => ?_
    have h := congrArg (· *ᵥ pairValues (t := t) p hp I x) (vectorBraiding_cubic S.formParity
      (S.dim n) q (Units.ne_zero _) (q_sq (S := S) ht).1 (formParity_eq_one_or_two_dvd hS n))
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul] at h
    simp only [hw, T, map_add, map_sub, map_smul, pairValues_toLin'_braidingAt hS]
    rw [← sub_eq_zero] at h ⊢
    linear_combination (norm := module) h
  have hSC : S ≠ C := fun h => by simp [formParity, h] at hC
  have mem : ∀ μ : k, μ ≠ -q⁻¹ → ∀ y, T y = μ • y → y ∈ S.exteriorRelations n t m :=
    fun μ hμ y hy => Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp
      (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem
        (Or.inl ⟨hSC, by rwa [Units.val_inv_eq_inv_val]⟩) (Module.End.mem_eigenspace_iff.2 hy))))
  have h1 : T w - b • w ∈ S.exteriorRelations n t m := mem q (fun h => (q_sq (S := S) ht).2 (by
      linear_combination h)) _ (by rw [map_sub, map_smul, hcub]; module)
  have h2 : T w - q • w ∈ S.exteriorRelations n t m := mem b hb2 _ (by
      rw [map_sub, map_smul, hcub]; module)
  have hqb : q - b ≠ 0 := sub_ne_zero.2 fun h => hb1 h.symm
  have e : w = (q - b)⁻¹ • ((T w - b • w) - (T w - q • w)) := by
    rw [show (T w - b • w) - (T w - q • w) = (q - b) • w by module, smul_smul,
      inv_mul_cancel₀ hqb, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (sub_mem h1 h2)

omit hS hn ht in
/-- The letters of a word with two neighbours replaced. -/
theorem ofFn_update_update {m : ℕ} {ι : Type*} (J : Fin m → ι) (p : Fin m)
    (hp : (p : ℕ) + 1 < m) (i j : ι) :
    List.ofFn (Function.update (Function.update J p i) ⟨p + 1, hp⟩ j) =
      (List.ofFn J).take p ++ i :: j :: (List.ofFn J).drop (p + 2) := by
  refine List.ext_getElem (by simp; omega) fun r h₁ h₂ => ?_
  simp only [List.getElem_ofFn, Function.update_apply, Fin.ext_iff, List.getElem_append,
    List.length_take, List.length_ofFn, List.getElem_take, List.getElem_cons, List.getElem_drop]
  split_ifs <;> first | omega | rfl | (congr 1; ext; simp only; omega)

include hd

omit hn ht in
/-- The form with the values `f I / g I` on the relation of one place and one word. -/
theorem sum_braidingAt_form {m : ℕ} (p : Fin m) (hp : (p : ℕ) + 1 < m)
    (f : List (Fin (S.dim n)) → k) (J : Fin m → Fin (S.dim n)) :
    ∑ I, f (List.ofFn I) / (∏ r, S.gauge n t (I r)) *
        (Matrix.toLin' (S.braidingAt n t m p hp) (Pi.single J 1) +
          (((t ^ S.scale : kˣ) : k))⁻¹ • Pi.single J 1 : (Fin m → Fin (S.dim n)) → k) I =
      (∏ r, S.gauge n t (J r))⁻¹ * ∑ i, ∑ j, d.relCoeff (J p) (J ⟨p + 1, hp⟩) i j *
        f ((List.ofFn J).take p ++ i :: j :: (List.ofFn J).drop (p + 2)) := by
  have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
  have hg := S.gauge_ne_zero n t
  rw [← Fintype.sum_prod_type', Finset.mul_sum]
  refine (Fintype.sum_of_injective
    (fun c : Fin (S.dim n) × Fin (S.dim n) =>
      Function.update (Function.update J p c.1) ⟨p + 1, hp⟩ c.2) ?_ _ _ ?_ fun c => ?_).symm
  · intro c e h
    refine Prod.ext ?_ ?_
    · simpa [hne] using congrFun h p
    · simpa using congrFun h ⟨p + 1, hp⟩
  · intro I hI
    have hJ : I ≠ J := fun e => hI ⟨(J p, J ⟨p + 1, hp⟩), by simp [e, Function.update_eq_self]⟩
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hJ, Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, braidingAt, Matrix.of_apply, if_neg, smul_zero,
      add_zero, mul_zero]
    refine fun h => hI ⟨(I p, I ⟨p + 1, hp⟩), funext fun r => ?_⟩
    rcases eq_or_ne r ⟨p + 1, hp⟩ with rfl | hrq
    · simp
    rcases eq_or_ne r p with rfl | hrp
    · simp [hne]
    · simp only [Function.update_of_ne hrq, Function.update_of_ne hrp]
      exact (((h r).resolve_left hrp).resolve_left fun e => hrq (Fin.ext e)).symm
  · set I := Function.update (Function.update J p c.1) ⟨p + 1, hp⟩ c.2 with hI
    have hIp : I p = c.1 := by simp [hI, hne]
    have hIq : I ⟨p + 1, hp⟩ = c.2 := by simp [hI]
    have hprod : (∏ r, S.gauge n t (I r)) *
        (S.gauge n t (J p) * S.gauge n t (J ⟨p + 1, hp⟩)) =
        (∏ r, S.gauge n t (J r)) * (S.gauge n t c.1 * S.gauge n t c.2) := by
      have hsplit : ∀ F : Fin m → k, ∏ r, F r = F p * F ⟨p + 1, hp⟩ *
          ∏ r ∈ (univ.erase p).erase ⟨p + 1, hp⟩, F r := fun F => by
        rw [mul_assoc, mul_prod_erase (univ.erase p) F (by simp [hne.symm]),
          mul_prod_erase univ F (mem_univ _)]
      rw [hsplit, hsplit fun r => S.gauge n t (J r), hIp, hIq,
        prod_congr rfl fun r hr => by
          rw [hI, Function.update_of_ne (mem_erase.1 hr).1,
            Function.update_of_ne (mem_erase.1 (mem_erase.1 hr).2).1]]
      ring
    have hw : List.ofFn I = (List.ofFn J).take p ++ c.1 :: c.2 :: (List.ofFn J).drop (p + 2) :=
      ofFn_update_update J p hp c.1 c.2
    rw [Pi.add_apply, Pi.smul_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, braidingAt, Matrix.of_apply, if_pos (fun r => by
        rcases eq_or_ne r ⟨p + 1, hp⟩ with rfl | hrq
        · exact Or.inr (Or.inl rfl)
        rcases eq_or_ne r p with rfl | hrp
        · exact Or.inl rfl
        · simp [hI, hrq, hrp]), hIp, hIq, rMatrix_eq_gauge hS, ← hd.X_eq, ← hw, BMW.Datum.relCoeff,
      hd.q_eq, smul_eq_mul]
    have hs : (Pi.single J 1 : (Fin m → Fin (S.dim n)) → k) I =
        if c.1 = J p ∧ c.2 = J ⟨p + 1, hp⟩ then 1 else 0 := by
      rw [Pi.single_apply]
      refine if_congr ⟨fun e => ⟨by rw [← hIp, e], by rw [← hIq, e]⟩, fun e => ?_⟩ rfl rfl
      simp [hI, e.1, e.2, Function.update_eq_self]
    have hGI : ∏ r, S.gauge n t (I r) ≠ 0 := prod_ne_zero_iff.2 fun r _ => hg _
    have hGJ : ∏ r, S.gauge n t (J r) ≠ 0 := prod_ne_zero_iff.2 fun r _ => hg _
    have := hg (J p)
    have := hg (J ⟨p + 1, hp⟩)
    have := Units.ne_zero (t ^ S.scale)
    rw [hs]
    split_ifs with hc
    · rw [hc.1, hc.2] at hprod ⊢
      have hIJ := mul_right_cancel₀ (mul_ne_zero (hg _) (hg _)) hprod
      rw [hIJ]
      field_simp
    · simp only [mul_zero, add_zero]
      field_simp
      linear_combination (d.X c.1 c.2 (J p) (J ⟨p + 1, hp⟩) * f (List.ofFn I)) * hprod

/-- In types B and D the linear forms on the quantum exterior algebra are the gauged functions
that kill the relations. -/
theorem exteriorRelations_le_ker_iff (hC : S.formParity = 1) {m : ℕ} (f : List (Fin (S.dim n)) → k) :
    S.exteriorRelations n t m ≤ LinearMap.ker (Fintype.linearCombination k
        fun I : Fin m → Fin (S.dim n) => f (List.ofFn I) / ∏ r, S.gauge n t (I r)) ↔
      d.KillsRelations m f := by
  have hg := S.gauge_ne_zero n t
  have key : ∀ x : (Fin m → Fin (S.dim n)) → k,
      Fintype.linearCombination k (fun I : Fin m → Fin (S.dim n) =>
        f (List.ofFn I) / ∏ r, S.gauge n t (I r)) x =
      ∑ I, f (List.ofFn I) / (∏ r, S.gauge n t (I r)) * x I := fun x => by
    simp [Fintype.linearCombination_apply, mul_comm]
  constructor
  · intro h x y hxy u v
    let J : Fin m → Fin (S.dim n) := fun r => (x ++ u :: v :: y)[(r : ℕ)]'(by simp; omega)
    have hJ : List.ofFn J = x ++ u :: v :: y :=
      List.ext_getElem (by simp; omega) fun r _ _ => by simp [J]
    have hp : x.length + 1 < m := by omega
    have hJp : J ⟨x.length, by omega⟩ = u := by simp [J]
    have hJq : J ⟨x.length + 1, hp⟩ = v := by simp [J, List.getElem_append_right]
    have e := sum_braidingAt_form hS hd ⟨x.length, by omega⟩ hp f J
    rw [← key, LinearMap.mem_ker.1 (h (mem_exteriorRelations hS hn ht hC
      ⟨x.length, by omega⟩ hp _))] at e
    have e' := (mul_eq_zero.1 e.symm).resolve_left
      (inv_ne_zero (prod_ne_zero_iff.2 fun r _ => hg _))
    rw [hJp, hJq, hJ] at e'
    rw [List.take_left, show (x ++ u :: v :: y).drop (x.length + 2) = y by
      simp [List.drop_append, List.drop_eq_nil_of_le]] at e'
    exact e'
  · intro hf
    refine iSup_le fun p => iSup_le fun hp => iSup_le fun μ => iSup_le fun hμ => fun x hx => ?_
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [Units.val_inv_eq_inv_val] at hμ
    replace hμ : μ ≠ -(((t ^ S.scale : kˣ) : k))⁻¹ := hμ.elim And.right fun e h =>
      (q_sq (S := S) ht).2 (by linear_combination e.symm.trans h)
    set L := Fintype.linearCombination k fun I : Fin m → Fin (S.dim n) =>
      f (List.ofFn I) / ∏ r, S.gauge n t (I r)
    have hzero : L ∘ₗ (Matrix.toLin' (S.braidingAt n t m p hp) +
        (((t ^ S.scale : kˣ) : k))⁻¹ • LinearMap.id) = 0 := by
      refine LinearMap.pi_ext' fun J => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_comp, LinearMap.zero_apply]
      rw [key, sum_braidingAt_form hS hd p hp f J, hf _ _ (by simp; omega), mul_zero]
    have := LinearMap.congr_fun hzero x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hx, LinearMap.zero_apply, ← add_smul, map_smul, smul_eq_zero] at this
    exact LinearMap.mem_ker.2 (this.resolve_left fun e => hμ (eq_neg_of_add_eq_zero_left e))

/-- In types B and D the classes of the words are proportional in the top degree, by the values of
a nonzero form. -/
theorem exists_topValues (hC : S.formParity = 1) :
    ∃ (f : List (Fin (S.dim n)) → k) (φ : S.ExteriorPower n t (S.dim n) →ₗ[k] k)
      (J₀ : Fin (S.dim n) → Fin (S.dim n)),
      d.KillsRelations (S.dim n) f ∧ f (List.ofFn J₀) ≠ 0 ∧
      (∀ I, φ (S.exteriorWord n t I) = f (List.ofFn I) / ∏ r, S.gauge n t (I r)) ∧
      ∀ I, S.exteriorWord n t I = (φ (S.exteriorWord n t I) / φ (S.exteriorWord n t J₀)) •
        S.exteriorWord n t J₀ := by
  have hg : ∀ I : Fin (S.dim n) → Fin (S.dim n), ∏ r, S.gauge n t (I r) ≠ 0 := fun I =>
    prod_ne_zero_iff.2 fun r _ => S.gauge_ne_zero n t _
  obtain ⟨f, hf, w, hw, hne⟩ := hd.exists_topForm hC
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : Fin (S.dim n) → Fin (S.dim n), List.ofFn J₀ = w :=
    ⟨fun r => w[(r : ℕ)]'(by omega), List.ext_getElem (by simp [hw]) fun _ _ _ => by simp⟩
  subst hJ₀
  let φ : S.ExteriorPower n t (S.dim n) →ₗ[k] k :=
    Submodule.liftQ _ _ ((exteriorRelations_le_ker_iff hS hn ht hd hC f).2 hf)
  have hφ : ∀ I, φ (S.exteriorWord n t I) = f (List.ofFn I) / ∏ r, S.gauge n t (I r) := fun I => by
    change Fintype.linearCombination k _ (Pi.single I 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
  refine ⟨f, φ, J₀, hf, hne, hφ, fun I => ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ξ
  let g : List (Fin (S.dim n)) → k := fun w => if h : w.length = S.dim n then
    (∏ r : Fin (S.dim n), S.gauge n t (w[(r : ℕ)]'(by omega))) *
      ξ (S.exteriorWord n t fun r => w[(r : ℕ)]'(by omega)) else 0
  have hgI : ∀ K, g (List.ofFn K) =
      (∏ r, S.gauge n t (K r)) * ξ (S.exteriorWord n t K) := fun K => by
    simp [g]
  have hgk : d.KillsRelations (S.dim n) g := by
    refine (exteriorRelations_le_ker_iff hS hn ht hd hC g).1 fun x hx => ?_
    have e : (Fintype.linearCombination k fun K : Fin (S.dim n) → Fin (S.dim n) =>
        g (List.ofFn K) / ∏ r, S.gauge n t (K r)) =
        ξ ∘ₗ (S.exteriorRelations n t (S.dim n)).mkQ := by
      refine LinearMap.pi_ext' fun K => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.coe_single, Fintype.linearCombination_apply_single,
        one_smul, hgI, mul_div_cancel_left₀ _ (hg K), Submodule.mkQ_apply, exteriorWord]
    rw [LinearMap.mem_ker, e, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
  have hp := (hd.isExteriorBounded (formParity_eq_one_or_two_dvd hS n)
    (q_sq (S := S) ht).2).proportional g f hgk hf (List.ofFn I) (List.ofFn J₀)
      List.length_ofFn List.length_ofFn
  rw [hgI, hgI] at hp
  rw [map_sub, map_smul, smul_eq_mul, hφ, hφ]
  have := hg I
  have := hg J₀
  field_simp
  linear_combination hp

/-- In types B and D the top quantum exterior power is a line. -/
theorem finrank_exteriorPower_eq_one (hC : S.formParity = 1) :
    Module.finrank k (S.ExteriorPower n t (S.dim n)) = 1 := by
  obtain ⟨f, φ, J₀, -, hne, hφ, hspan⟩ := exists_topValues hS hn ht hd hC
  refine finrank_eq_one (S.exteriorWord n t J₀) (fun h => hne ?_) fun v => ?_
  · have e := hφ J₀
    rw [h, map_zero, eq_comm, div_eq_zero_iff] at e
    exact e.resolve_right (prod_ne_zero_iff.2 fun r _ => S.gauge_ne_zero n t _)
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨∑ I, x I * (φ (S.exteriorWord n t I) / φ (S.exteriorWord n t J₀)), ?_⟩
    conv_rhs => rw [pi_eq_sum_univ x]
    rw [Finset.sum_smul, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, mul_smul, ← hspan I]
    congr 1
    refine congrArg (Submodule.Quotient.mk ·) (funext fun J => ?_)
    simp [Pi.single_apply, eq_comm]

omit hS hn ht hd in
/-- The tensor powers of the gauged transpose, in the entries of the matrix itself. -/
theorem wordMatrix_gauge_transpose {B : Type v} [Semiring B] [Algebra k B]
    (X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) B) {m : ℕ} (I J : Fin m → Fin (S.dim n)) :
    wordMatrix (rescale (S.gauge n t) Xᵀ) m I J =
      ((∏ r, S.gauge n t (I r))⁻¹ * ∏ r, S.gauge n t (J r)) • wordMatrix X m J I := by
  rw [wordMatrix_rescale]
  rfl

/-- In types B and D the quantum determinants are the elements by which the gauged transpose of
the generators multiplies a nonzero form that kills the relations. -/
theorem isQuantumDeterminant_iff_scalar (hC : S.formParity = 1)
    {f : List (Fin (S.dim n)) → k} (hf : d.KillsRelations (S.dim n) f)
    (hne : ∃ J : Fin (S.dim n) → Fin (S.dim n), f (List.ofFn J) ≠ 0)
    (D : FRTBialgebra (S.rMatrix n t)) :
    S.IsQuantumDeterminant n t D ↔ ∀ J : Fin (S.dim n) → Fin (S.dim n),
      ∑ I, f (List.ofFn I) • wordMatrix
        (rescale (S.gauge n t) (FRTBialgebra.gen (S.rMatrix n t))ᵀ) (S.dim n) I J =
          f (List.ofFn J) • D := by
  obtain ⟨J₁, hJ₁⟩ := hne
  have hg : ∀ I : Fin (S.dim n) → Fin (S.dim n), ∏ r, S.gauge n t (I r) ≠ 0 := fun I =>
    prod_ne_zero_iff.2 fun r _ => S.gauge_ne_zero n t _
  obtain ⟨f₀, φ, J₀, hf₀, hne₀, hφ, hspan⟩ := exists_topValues hS hn ht hd hC
  -- the two forms are proportional
  obtain ⟨c, hc, hcf⟩ : ∃ c : k, c ≠ 0 ∧ ∀ I : Fin (S.dim n) → Fin (S.dim n),
      f₀ (List.ofFn I) = c * f (List.ofFn I) := by
    have hp := fun I : Fin (S.dim n) → Fin (S.dim n) =>
      (hd.isExteriorBounded (formParity_eq_one_or_two_dvd hS n) (q_sq (S := S) ht).2).proportional
        f₀ f hf₀ hf (List.ofFn I) (List.ofFn J₁) List.length_ofFn List.length_ofFn
    have hc : ∀ I : Fin (S.dim n) → Fin (S.dim n),
        f₀ (List.ofFn I) = f₀ (List.ofFn J₁) / f (List.ofFn J₁) * f (List.ofFn I) := fun I => by
      rw [div_mul_eq_mul_div, eq_div_iff hJ₁, hp I]
    exact ⟨_, fun h => hne₀ (by rw [hc J₀, h, zero_mul]), hc⟩
  have hstep : ∀ I : Fin (S.dim n) → Fin (S.dim n),
      ∑ J, φ (S.exteriorWord n t J) •
          wordMatrix (FRTBialgebra.gen (S.rMatrix n t)) (S.dim n) I J =
        (c * (∏ r, S.gauge n t (I r))⁻¹) • ∑ J, f (List.ofFn J) •
          wordMatrix (rescale (S.gauge n t) (FRTBialgebra.gen (S.rMatrix n t))ᵀ) (S.dim n) J I :=
    fun I => by
      rw [smul_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [hφ, hcf, wordMatrix_gauge_transpose, smul_smul, smul_smul]
      congr 1
      field_simp [hg]
  constructor
  · rintro ⟨-, hD⟩ J
    have h := congrArg (fun z => TensorProduct.rid k _ (φ.lTensor _ z)) (hD J)
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hstep] at h
    rw [hφ, hcf, show c * f (List.ofFn J) / ∏ r, S.gauge n t (J r) =
      c * (∏ r, S.gauge n t (J r))⁻¹ * f (List.ofFn J) by ring] at h
    refine smul_right_injective _ (mul_ne_zero hc (inv_ne_zero (hg J))) ?_
    simpa only [smul_smul] using h
  · intro hD
    refine ⟨finrank_exteriorPower_eq_one hS hn ht hd hC, fun I => ?_⟩
    rw [Finset.sum_congr rfl fun J _ => by
      rw [hspan J, div_eq_inv_mul, mul_smul, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul'], ← smul_sum, ← TensorProduct.sum_tmul,
      hstep, hD, hspan I, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul']
    congr 1
    rw [smul_smul, smul_smul, hφ I, hcf]
    congr 1
    ring

/-- In types B and D there is exactly one quantum determinant. -/
theorem existsUnique_quantumDeterminant (hC : S.formParity = 1) :
    ∃! D, S.IsQuantumDeterminant n t D := by
  obtain ⟨f, φ, J₀, hf, hne, -⟩ := exists_topValues hS hn ht hd hC
  have hU : Intertwines (rescale (S.gauge n t) (FRTBialgebra.gen (S.rMatrix n t))ᵀ) d.braidWord :=
    (isRTT_iff_gauge hS hd _).1 (isRTT_transpose hS (FRTBialgebra.isRTT_gen _))
  obtain ⟨D, hD⟩ := d.exists_formScalar
    (hd.isExteriorBounded (formParity_eq_one_or_two_dvd hS n) (q_sq (S := S) ht).2) hf hU
  refine ⟨D, (isQuantumDeterminant_iff_scalar hS hn ht hd hC hf ⟨J₀, hne⟩ D).2 hD,
    fun D' hD' => ?_⟩
  have h := (isQuantumDeterminant_iff_scalar hS hn ht hd hC hf ⟨J₀, hne⟩ D').1 hD' J₀
  rw [hD J₀] at h
  exact (smul_right_injective _ hne h).symm

end ClassicalSeries
