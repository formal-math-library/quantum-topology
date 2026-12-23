/-
The bar involution and Lusztig's braid automorphisms.
-/
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKStep
import Canon.Lemmas.QuantumGroup.KMatrix.RootVectorSymmetry
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidInverse
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealComm
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum
import Canon.Lemmas.QuantumGroup.SymmetricPair.PositiveRoots

/-!
# The bar involution and Lusztig's braid automorphisms

## Main definitions

* `FurtherTheorems.QuasiKMatrix.IsBar`: ring endomorphisms of `U_q(𝔤)` like the bar involution.

## Main results

* `FurtherTheorems.QuasiKMatrix.IsBar.map_braid`: on elements of one degree the bar involution carries
  `T_i` to a multiple of `T_i⁻¹`.
* `FurtherTheorems.QuasiKMatrix.IsBar.map_braidImageE`: its value at `T_{w_X} (E_j)`.
* `FurtherTheorems.QuasiKMatrix.IsBar.map_coidealGen`: it carries the generator `B_i` of a quantum
  symmetric pair coideal subalgebra to `B̄_i`.
-/

universe u v

namespace FurtherTheorems.QuasiKMatrix

open Finsupp QuantumGroup QuantumGroup.Uq

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k] {q : kˣ}

/-- A ring endomorphism of `U_q(𝔤)` over an endomorphism of the field with `q ↦ q⁻¹` that fixes the
`E_i` and `F_i` and maps `K_μ` to `K_(-μ)`, like the bar involution. -/
structure IsBar (b : k →+* k)
    (ψ : Uq k q (RootDatum.rootLattice C) →+* Uq k q (RootDatum.rootLattice C)) : Prop where
  /-- The endomorphism of the field maps `q` to `q⁻¹`. -/
  map_q : b q = (q⁻¹ : kˣ)
  /-- The endomorphism of the algebra is semilinear. -/
  map_smul : ∀ a x, ψ (a • x) = b a • ψ x
  /-- It fixes the `E_i`. -/
  map_E : ∀ i, ψ (E k q _ i) = E k q _ i
  /-- It fixes the `F_i`. -/
  map_F : ∀ i, ψ (F k q _ i) = F k q _ i
  /-- It inverts the `K_μ`. -/
  map_K : ∀ μ, ψ (K k q _ μ) = K k q _ (-μ)

namespace IsBar

variable {b : k →+* k} {ψ : Uq k q (RootDatum.rootLattice C) →+* Uq k q (RootDatum.rootLattice C)}
  (h : IsBar b ψ)
include h

/-- The field endomorphism maps `q ^ n` to `q ^ (-n)`. -/
theorem map_zpow (n : ℤ) : b ((q ^ n : kˣ) : k) = ((q ^ (-n) : kˣ) : k) := by
  have h1 : Units.map (b : k →* k) q = q⁻¹ := Units.ext h.map_q
  have h2 : Units.map (b : k →* k) (q ^ n) = q ^ (-n) := by
    rw [_root_.map_zpow, h1, inv_zpow', zpow_neg]
  exact congrArg Units.val h2

/-- The field endomorphism inverts the powers of `q ^ d`. -/
theorem map_pow_zpow (d : ℕ) (n : ℤ) :
    b (((q ^ d) ^ n : kˣ) : k) = (((q ^ d) ^ (-n) : kˣ) : k) := by
  rw [← zpow_natCast q d, ← zpow_mul, ← zpow_mul, h.map_zpow, mul_neg]

/-- The quantum factorials are fixed. -/
theorem map_qFactorial (d n : ℕ) :
    b (QuantumGroup.qFactorial (q ^ d) n) = QuantumGroup.qFactorial (q ^ d) n := by
  have h1 : Units.map (b : k →* k) (q ^ d) = (q ^ d)⁻¹ := by
    rw [map_pow, show Units.map (b : k →* k) q = q⁻¹ from Units.ext h.map_q, inv_pow]
  rw [QuantumGroup.qFactorial, map_prod]
  simp only [map_qInt, h1, qInt_inv]

/-- The strings under `E_i` are mapped to those with the inverse twists. -/
theorem map_qString {x z : Uq k q (RootDatum.rootLattice C)} (hx : ψ x = x) (hz : ψ z = z)
    (ρ p : k) (m : ℕ) : ψ (qString ρ p x z m) = qString (b ρ) (b p) x z m := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    rw [qString_succ, qString_succ, map_sub, map_mul, h.map_smul, map_mul, map_mul, map_pow, ih, hx]

end IsBar

/-- The product of the twists of a string with `r` steps. -/
theorem pow_mul_prod_neg_twists (v : kˣ) (r : ℕ) :
    (-(v : k)) ^ r * ∏ u ∈ Finset.range r,
      -(((v ^ (-(r : ℤ)) : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ u) = 1 := by
  have h (a : ℤ) (m : ℕ) : (∏ u ∈ Finset.range m, -(v ^ a * (v ^ (2 : ℤ)) ^ u) : kˣ) =
      (-1) ^ m * v ^ (a * m + m * (m - 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, ← zpow_natCast (v ^ (2 : ℤ)), ← zpow_mul, ← zpow_add, mul_neg,
        mul_assoc, ← zpow_add, pow_succ, mul_neg_one, neg_mul]
      congr 3
      push_cast
      ring
  have h1 := congrArg Units.val (h (-(r : ℤ)) r)
  rw [Units.coe_prod] at h1
  refine (congrArg ((-(v : k)) ^ r * ·) h1).trans ?_
  have h2 : (-v) ^ r * ((-1) ^ r * v ^ (-(r : ℤ) * r + r * (r - 1))) = 1 := by
    rw [← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, ← zpow_natCast v, ← zpow_add,
      show (r : ℤ) + (-(r : ℤ) * r + r * (r - 1)) = 0 by ring, zpow_zero]
  exact congrArg Units.val h2

variable [DecidableEq I]

namespace IsBar

variable {b : k →+* k} {ψ : Uq k q (RootDatum.rootLattice C) →+* Uq k q (RootDatum.rootLattice C)}
  (h : IsBar b ψ)
include h

/-- The bar involution and `σ` on the value of `T_i` at `E_j`. -/
theorem map_braidE (i j : I) : ψ (braidE k q C i j) =
    (((-(q ^ C.d i)) ^ (-C.cartan i j) : kˣ) : k) • sigma k q _ (braidE k q C i j) := by
  by_cases hij : j = i
  · subst hij
    have h1 : (-(q ^ C.d j)) ^ (-(2 : ℤ)) * q ^ (-(RootDatum.rootLattice C).pairing j
        (single j (-1))) = 1 := by
      rw [rootLattice_pairing_single, C.cartan_diag, Even.neg_zpow (by decide), ← zpow_natCast q,
        ← zpow_mul, ← zpow_add]
      simp
    rw [braidE, if_pos rfl, map_neg, map_neg, map_mul, sigma_mul, sigma_K, sigma_F, h.map_F,
      h.map_K, ← single_neg, K_mul_F, C.cartan_diag, ← smul_neg, smul_smul, ← Units.val_mul, h1,
      Units.val_one, one_smul]
  · have hn := C.cartan_nonpos i j (Ne.symm hij)
    have ha : -C.cartan i j = ((-C.cartan i j).toNat : ℤ) := by omega
    have h1 := pow_mul_prod_neg_twists (q ^ C.d i) (-C.cartan i j).toNat
    rw [← ha, neg_neg] at h1
    rw [braidE, if_neg hij, h.map_smul, map_inv₀, h.map_qFactorial, _root_.map_smul,
      sigma_stringE (Ne.symm hij), stringE, h.map_qString (h.map_E i) (h.map_E j), h.map_pow_zpow,
      h.map_pow_zpow, smul_comm, smul_smul (((-(q ^ C.d i)) ^ (-C.cartan i j) : kˣ) : k)]
    have h2 : (((-(q ^ C.d i)) ^ (-C.cartan i j) : kˣ) : k) =
        (-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat := by
      rw [ha, zpow_natCast, Int.toNat_natCast, Units.val_pow_eq_pow_val, Units.val_neg]
    rw [h2, h1, one_smul]

/-- The bar involution and `σ` on the value of `T_i` at `F_j`. -/
theorem map_braidF (i j : I) : ψ (braidF k q C i j) =
    (((-(q ^ C.d i)) ^ C.cartan i j : kˣ) : k) • sigma k q _ (braidF k q C i j) := by
  by_cases hij : j = i
  · subst hij
    have h1 : q ^ (RootDatum.rootLattice C).pairing j (single j 1) = (-(q ^ C.d j)) ^ (2 : ℤ) := by
      rw [rootLattice_pairing_single, C.cartan_diag, Even.neg_zpow (by decide), ← zpow_natCast q,
        ← zpow_mul, one_mul]
    rw [braidF, if_pos rfl, map_neg, map_neg, map_mul, sigma_mul, sigma_K, sigma_E, h.map_E,
      h.map_K, ← single_neg, neg_neg, K_mul_E, C.cartan_diag, ← smul_neg, h1]
  · have hn := C.cartan_nonpos i j (Ne.symm hij)
    have ha : -C.cartan i j = ((-C.cartan i j).toNat : ℤ) := by omega
    have h1 := pow_mul_prod_neg_twists (q ^ C.d i) (-C.cartan i j).toNat
    rw [← ha, neg_neg] at h1
    have h2 : b ((-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat) =
        (((-(q ^ C.d i)) ^ C.cartan i j : kˣ) : k) := by
      have h3 := h.map_pow_zpow (C.d i) 1
      rw [zpow_one, zpow_neg_one] at h3
      have h4 : (-(q ^ C.d i)) ^ C.cartan i j = (-(q ^ C.d i)⁻¹) ^ (-C.cartan i j).toNat := by
        rw [show C.cartan i j = -((-C.cartan i j).toNat : ℤ) by omega, zpow_neg, zpow_natCast,
          neg_neg, Int.toNat_natCast, ← inv_pow, inv_neg]
      rw [map_pow, map_neg, h3, h4, Units.val_pow_eq_pow_val, Units.val_neg]
    rw [braidF, if_neg hij, h.map_smul, map_mul, h2, map_inv₀, h.map_qFactorial, _root_.map_smul,
      sigma_stringF (Ne.symm hij), stringF, h.map_qString (h.map_F i) (h.map_F j), h.map_pow_zpow,
      h.map_pow_zpow, smul_smul, smul_smul]
    congr 1
    linear_combination (-((((-(q ^ C.d i)) ^ C.cartan i j : kˣ) : k) *
      (QuantumGroup.qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹)) * h1

variable [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- On a generator of degree `μ` the bar involution carries `T_i` to `(-q_i) ^ (-⟨μ, α_i^∨⟩)
T_i⁻¹`. -/
theorem map_braid_generator (i : I) (a : I ⊕ I ⊕ (I →₀ ℤ)) :
    ψ (braid k q hC hq i (generator k q _ a)) =
      (((-(q ^ C.d i)) ^ (-C.simpleCoroot i (symbolDegree (RootDatum.rootLattice C) a)) : kˣ) : k) •
        (braid k q hC hq i).symm (ψ (generator k q _ a)) := by
  rcases a with j | j | ν
  · have h1 : C.simpleCoroot i (symbolDegree (RootDatum.rootLattice C) (Sum.inl j)) =
        C.cartan i j := by
      change C.simpleCoroot i (single j 1) = _
      rw [C.simpleCoroot_single, one_mul]
    rw [h1]
    change ψ (braid k q hC hq i (E k q _ j)) = _ • (braid k q hC hq i).symm (ψ (E k q _ j))
    rw [h.map_E, braid_symm_apply, sigma_E, braid_E, h.map_braidE]
  · have h1 : C.simpleCoroot i (symbolDegree (RootDatum.rootLattice C) (Sum.inr (Sum.inl j))) =
        -C.cartan i j := by
      change C.simpleCoroot i (-single j 1) = _
      rw [map_neg, C.simpleCoroot_single, one_mul]
    rw [h1, neg_neg]
    change ψ (braid k q hC hq i (F k q _ j)) = _ • (braid k q hC hq i).symm (ψ (F k q _ j))
    rw [h.map_F, braid_symm_apply, sigma_F, braid_F, h.map_braidF]
  · have h1 : C.simpleCoroot i (symbolDegree (RootDatum.rootLattice C) (Sum.inr (Sum.inr ν))) = 0 :=
      map_zero _
    rw [h1, neg_zero, zpow_zero, Units.val_one, one_smul]
    change ψ (braid k q hC hq i (K k q _ ν)) = (braid k q hC hq i).symm (ψ (K k q _ ν))
    rw [h.map_K, braid_symm_K, braid_K, h.map_K, map_neg]

/-- On the elements of degree `μ` the bar involution carries `T_i` to
`(-q_i) ^ (-⟨μ, α_i^∨⟩) T_i⁻¹`. -/
theorem map_braid (i : I) {μ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    ψ (braid k q hC hq i x) = (((-(q ^ C.d i)) ^ (-C.simpleCoroot i μ) : kˣ) : k) •
      (braid k q hC hq i).symm (ψ x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, map_mul, map_mul,
        map_mul, ih, h.map_braid_generator, smul_mul_smul_comm, map_add, neg_add, zpow_add,
        Units.val_mul]
  | zero => rw [map_zero, map_zero, map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
  | smul a x _ hx =>
    rw [_root_.map_smul, h.map_smul, h.map_smul, _root_.map_smul, hx, smul_comm]

end IsBar

section Words

variable (C) [Fintype I]

/-- The sum of the roots of a word. -/
noncomputable def rootSum (w : List I) : I →₀ ℤ :=
  ∑ r, C.wordRoot w r

omit [DecidableEq I] [Fintype I] in
/-- The roots of `i :: u` are `α_i` and the `s_i β` for the roots `β` of `u`. -/
theorem rootSum_cons (i : I) (u : List I) :
    rootSum C (i :: u) = single i 1 + C.rootLatticeReflection i (rootSum C u) := by
  rw [rootSum, rootSum, map_sum]
  refine (Fin.sum_univ_succ _).trans (congrArg₂ _ (by simp [CartanDatum.wordRoot]) ?_)
  exact Finset.sum_congr rfl fun r _ => C.wordRoot_cons_succ i u r

/-- The number `⟨α_j, β^∨⟩` summed over the roots `β` of a word with one more letter. -/
theorem corootSum_append_singleton (u : List I) (i j : I) :
    C.corootSum (u ++ [i]) j =
      C.corootSum u j + C.simpleCoroot i (C.wordProd u.reverse (single j 1)) := by
  induction u generalizing j with
  | nil =>
    rw [List.nil_append, C.corootSum_cons, List.reverse_nil, C.wordProd_nil, AddMonoidHom.id_apply,
      C.simpleCoroot_single]
    simp [CartanDatum.corootSum]
  | cons a u ih =>
    rw [List.cons_append, C.corootSum_cons, C.corootSum_cons, ih, ih, List.reverse_cons,
      C.wordProd_append, AddMonoidHom.comp_apply, C.wordProd_cons, C.wordProd_nil,
      AddMonoidHom.comp_id, C.rootLatticeReflection_single, map_sub, map_sub, one_mul,
      ← smul_single_one a (C.cartan a j), map_zsmul, map_zsmul, smul_eq_mul]
    ring

omit [DecidableEq I] [Fintype I] in
/-- The number `(α_j, β)` summed over the roots `β` of a word with one more letter. -/
theorem pairing_rootSum_append_singleton (u : List I) (i j : I) :
    (RootDatum.rootLattice C).pairing j (rootSum C (u ++ [i])) =
      (RootDatum.rootLattice C).pairing j (rootSum C u) +
        C.d i * C.simpleCoroot i (C.wordProd u.reverse (single j 1)) := by
  have h (a j : I) (μ : I →₀ ℤ) :
      (RootDatum.rootLattice C).pairing j (C.rootLatticeReflection a μ) =
        (RootDatum.rootLattice C).pairing j μ -
          C.cartan a j * (RootDatum.rootLattice C).pairing a μ := by
    rw [rootLattice_pairing_reflection, rootLattice_pairing_eq a]
    ring
  induction u generalizing j with
  | nil =>
    rw [List.nil_append, rootSum_cons, List.reverse_nil, C.wordProd_nil, AddMonoidHom.id_apply,
      C.simpleCoroot_single, map_add, rootLattice_pairing_single]
    simp [rootSum]
  | cons a u ih =>
    rw [List.cons_append, rootSum_cons, rootSum_cons, map_add, map_add, h, h, ih, ih,
      List.reverse_cons, C.wordProd_append, AddMonoidHom.comp_apply, C.wordProd_cons,
      C.wordProd_nil, AddMonoidHom.comp_id, C.rootLatticeReflection_single, map_sub, map_sub,
      one_mul, ← smul_single_one a (C.cartan a j), map_zsmul, map_zsmul, smul_eq_mul]
    ring

end Words

section Longest

variable [Fintype I] {b : k →+* k}
  {ψ : Uq k q (RootDatum.rootLattice C) →+* Uq k q (RootDatum.rootLattice C)}
  (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The bar involution carries `T_w (E_j)` to a multiple of `T_(w⁻¹)⁻¹ (E_j)`. -/
theorem IsBar.map_braidWord_E (h : IsBar b ψ) (w : List I) (j : I) :
    ψ (braidWord k q hC hq w (E k q _ j)) = (((-1) ^ C.corootSum w.reverse j *
      q ^ (-(RootDatum.rootLattice C).pairing j (rootSum C w.reverse)) : kˣ) : k) •
        (braidWord k q hC hq w.reverse).symm (E k q _ j) := by
  induction w with
  | nil =>
    rw [braidWord_nil, h.map_E, List.reverse_nil]
    simp [CartanDatum.corootSum, rootSum]
    rfl
  | cons i w ih =>
    have h1 (x : Uq k q (RootDatum.rootLattice C)) :
        (braidWord k q hC hq (w.reverse ++ [i])).symm x =
          (braid k q hC hq i).symm ((braidWord k q hC hq w.reverse).symm x) := by
      rw [AlgEquiv.symm_apply_eq, braidWord_append, braidWord_cons, braidWord_nil,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have h2 (m : ℤ) : (-(q ^ C.d i)) ^ (-m) = (-1) ^ m * q ^ (-(C.d i * m)) := by
      rw [← neg_one_mul, mul_zpow, zpow_neg (-1 : kˣ), ← inv_zpow, inv_neg_one, ← zpow_natCast q,
        ← zpow_mul, mul_neg]
    have h3 : E k q _ j ∈ gradedPart k q (RootDatum.rootLattice C) (single j 1) :=
      E_mem_gradedPart k q (RootDatum.rootLattice C) j
    rw [braidWord_cons, h.map_braid hC hq i (braidWord_mem_gradedPart hC hq w h3), ih,
      _root_.map_smul, smul_smul, List.reverse_cons, h1, corootSum_append_singleton,
      pairing_rootSum_append_singleton, List.reverse_reverse, ← Units.val_mul, h2, mul_mul_mul_comm,
      ← zpow_add, ← zpow_add, ← neg_add, add_comm (C.simpleCoroot _ _), add_comm (_ * _)]

variable {X : Set I} {τ : Equiv.Perm I} {w : List I}

omit [DecidableEq I] [Fintype I] in
/-- The sum `2 ρ_X` of the roots of a longest word in `X` is the sum of the positive roots of
`X`. -/
theorem rootSum_eq_sum_positiveRoots (hw : C.IsLongestWordIn X w) (P : Finset (I →₀ ℤ))
    (hP : ∀ β, β ∈ P ↔ 0 ≤ β ∧ (∀ i ∉ X, β i = 0) ∧ ∃ u i, C.wordProd u (single i 1) = β) :
    rootSum C w = ∑ β ∈ P, β := by
  classical
  have hP' : P = Finset.univ.image (C.wordRoot w) := Finset.ext fun β => by
    rw [hP, Finset.mem_image]
    simpa using (Set.ext_iff.1 hw.range_wordRoot β).symm
  rw [hP', rootSum, Finset.sum_image fun _ _ _ _ h =>
    CartanDatum.IsReducedWord.wordRoot_injective C hw.2.1 h]

omit [DecidableEq I] [Fintype I] in
/-- It does not depend on the word. -/
theorem rootSum_eq (hw : C.IsLongestWordIn X w) {w' : List I} (hw' : C.IsLongestWordIn X w') :
    rootSum C w = rootSum C w' := by
  classical
  refine (rootSum_eq_sum_positiveRoots hw (Finset.univ.image (C.wordRoot w)) fun β => ?_).trans
    (rootSum_eq_sum_positiveRoots hw' _ fun β => ?_).symm
  all_goals
    rw [Finset.mem_image]
    simpa using Set.ext_iff.1 hw.range_wordRoot β

omit [DecidableEq I] in
/-- `(α_(τ i), 2 ρ_X) = (α_i, 2 ρ_X)`. -/
theorem pairing_rootSum_apply (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (i : I) : (RootDatum.rootLattice C).pairing (τ i) (rootSum C w) =
      (RootDatum.rootLattice C).pairing i (rootSum C w) := by
  have h1 : rootSum C (w.map τ) = mapDomain τ (rootSum C w) := by
    rw [rootSum, rootSum, ← Equiv.sum_comp (finCongr (List.length_map τ).symm)]
    refine (Finset.sum_congr rfl fun r _ => hadm.isDiagramAutomorphism.wordRoot_map w r).trans ?_
    exact (map_sum (mapDomain.addMonoidHom τ) _ _).symm
  have h2 := (rootSum_eq hw (hw.map hadm.isDiagramAutomorphism hadm.apply_mem_iff)).trans h1
  exact (congrArg _ h2).trans (C.rootLattice_pairing_mapDomain hadm.isFormAutomorphism i _)

/-- The bar involution carries `T_{w_X} (E_j)` to
`(-1) ^ (2 α_j (ρ_X^∨)) q ^ (-(2 ρ_X, α_j)) T_{w_X}⁻¹ (E_j)`. -/
theorem IsBar.map_braidImageE (h : IsBar b ψ) {σ' : RatFunc ℚ →+* k} (hσ' : σ' RatFunc.X = q)
    (hC : C.IsFiniteType) (hw : C.IsLongestWordIn X w) (j : I) :
    ψ (braidImageE k q C w j) = (((-1) ^ C.corootSum w j *
      q ^ (-(RootDatum.rootLattice C).pairing j (rootSum C w)) : kˣ) : k) •
        sigma k q _ (braidImageE k q C w j) := by
  have hq := pow_ne_one_of_map_X hσ'
  rw [braidImageE_eq_braidWord hC hq, h.map_braidWord_E hC hq, hw.reverse.corootSum_eq hw,
    rootSum_eq hw.reverse hw, braidWord_symm_apply, List.reverse_reverse, sigma_E]

/-- The bar involution carries `B_i` to `B̄_i`. -/
theorem IsBar.map_coidealGen (h : IsBar b ψ) {σ' : RatFunc ℚ →+* k} (hσ' : σ' RatFunc.X = q)
    (hC : C.IsFiniteType) (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    {c t : {i // i ∉ X} → k} {i : I} (hi : i ∉ X)
    (hc : coidealBarCoeff k q C X τ w c i = b (c ⟨i, hi⟩) * (((-1) ^ C.corootSum w i *
      q ^ (-(RootDatum.rootLattice C).pairing i (rootSum C w)) : kˣ) : k))
    (ht : b (t ⟨i, hi⟩) = t ⟨i, hi⟩) :
    ψ (coidealGen k q C X τ w c t i) = coidealGenBar k q C X τ w c t i := by
  rw [coidealGen_of_notMem hi, coidealGenBar_of_notMem hi, map_add, map_add, h.map_F, h.map_smul,
    h.map_smul, map_mul, h.map_K, ← single_neg, neg_neg, h.map_braidImageE hσ' hC hw, ht,
    hadm.corootSum_apply hw, pairing_rootSum_apply hadm hw, smul_mul_assoc, smul_smul, ← hc,
    coidealBarRoot_eq_sigma hσ' hC hw]

end Longest

end FurtherTheorems.QuasiKMatrix
