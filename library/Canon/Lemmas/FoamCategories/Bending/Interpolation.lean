import Canon.Lemmas.FoamCategories.ColouredKR.RootReduction
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The residue pairing of monic polynomials and its reproducing kernel

For a monic polynomial `F` of degree `a` over a commutative ring `A`, the residue functional
`res F h` is the coefficient of `T ^ (a - 1)` in `h %ₘ F`. Its reproducing kernel is
`(F(y) - F(t)) / (y - t) = ∑ l, y ^ l * kernel F l (t)` with `kernel F l = F /ₘ T ^ (l + 1)`.

For two monic polynomials `F`, `G` the map `transfer F G` takes `h` to
`∑ l < deg G, res F (h * kernel G l) * T ^ l`. These are the sideways crossings between the two
bent square webs in the polynomial representation. The results of this file say that, if
`deg G ≤ deg F`, the transfer from `F` to `G` and the functionals `h ↦ res F (h * (G * T ^ n))`,
`n < deg F - deg G`, together have an inverse, whose components are the transfer from `G` to `F`
and the multiples of the kernels of the quotient `F /ₘ G`; this is the algebraic content of the
relation between `E F` and `F E` in a categorified quantum group acting on webs.

## Main results

* `FoamCat.transfer_self`: the transfer from `F` to `F` is the remainder modulo `F`.
* `FoamCat.res_transfer_mul`: transfers are adjoint for the residue pairings.
* `FoamCat.transfer_transfer_of_le`, `FoamCat.transfer_transfer_add_sum`: the inverse.
-/

open Polynomial

namespace FoamCat

variable {A : Type*} [CommRing A]

/-- The residue functional of a monic polynomial `F` of degree `a`: the coefficient of
`T ^ (a - 1)` in the remainder modulo `F`. -/
noncomputable def res (F : A[X]) : A[X] →ₗ[A] A :=
  topCoeff F (F.natDegree - 1)

/-- The coefficient of `y ^ l` in the kernel `(F(y) - F(t)) / (y - t)`, as a polynomial in
`t`. -/
noncomputable def kernel (F : A[X]) (l : ℕ) : A[X] :=
  F /ₘ X ^ (l + 1)

/-- The coefficients of the kernel are those of `F` shifted down by `l + 1`. -/
theorem coeff_kernel (F : A[X]) (l j : ℕ) : (kernel F l).coeff j = F.coeff (j + l + 1) := by
  nontriviality A
  have hq : (X ^ (l + 1) : A[X]).Monic := monic_X_pow _
  have h := congrArg (fun p : A[X] => p.coeff (j + (l + 1))) (modByMonic_add_div F (X ^ (l + 1)))
  have hlt : (F %ₘ X ^ (l + 1)).degree < (j + (l + 1) : ℕ) :=
    (degree_modByMonic_lt F hq).trans_le
      ((degree_X_pow_le _).trans (by exact_mod_cast Nat.le_add_left _ _))
  simp only [coeff_add, coeff_eq_zero_of_degree_lt hlt, zero_add, coeff_X_pow_mul] at h
  rw [kernel, h, add_assoc]

/-- A kernel of index below the degree has degree lower than the degree of `F` by more than the
index. -/
theorem natDegree_kernel_le (F : A[X]) (l : ℕ) :
    (kernel F l).natDegree ≤ F.natDegree - (l + 1) := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_kernel]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- On a polynomial of degree below that of `F` the residue functional is the top coefficient. -/
theorem res_of_natDegree_lt {F h : A[X]} (hF : F.Monic) (hh : h.natDegree < F.natDegree) :
    res F h = h.coeff (F.natDegree - 1) := by
  nontriviality A
  simp only [res, topCoeff, LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply]
  rw [(modByMonic_eq_self_iff hF).2 (degree_lt_degree hh)]

/-- Multiples of `F` have residue zero. -/
theorem res_mul_self_left {F : A[X]} (hF : F.Monic) (h : A[X]) : res F (F * h) = 0 := by
  simp only [res, topCoeff, LinearMap.comp_apply, modByMonicHom_apply]
  rw [(modByMonic_eq_zero_iff_dvd hF).2 (dvd_mul_right F h), map_zero]

/-- The transfer from `F` to `G`: the polynomial `∑ l < deg G, res F (h * kernel G l) * T ^ l`. -/
noncomputable def transfer (F G : A[X]) : A[X] →ₗ[A] A[X] :=
  ∑ l ∈ Finset.range G.natDegree,
    ((monomial l).comp ((res F).comp (LinearMap.mulRight A (kernel G l))))

/-- The value of a transfer as a sum of monomials. -/
theorem transfer_apply (F G h : A[X]) :
    transfer F G h = ∑ l ∈ Finset.range G.natDegree, monomial l (res F (h * kernel G l)) := by
  simp [transfer, LinearMap.sum_apply]

/-- The coefficients of a transfer. -/
theorem coeff_transfer (F G h : A[X]) (j : ℕ) :
    (transfer F G h).coeff j = if j < G.natDegree then res F (h * kernel G j) else 0 := by
  rw [transfer_apply, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

/-- The residue of a power times a kernel of the same polynomial. -/
theorem res_X_pow_mul_kernel {F : A[X]} (hF : F.Monic) {j l : ℕ} (hj : j < F.natDegree)
    (hl : l < F.natDegree) : res F (X ^ j * kernel F l) = if j = l then 1 else 0 := by
  nontriviality A
  rcases le_or_gt j l with h | h
  · have hdeg : (X ^ j * kernel F l).natDegree < F.natDegree := by
      have := natDegree_kernel_le F l
      refine lt_of_le_of_lt natDegree_mul_le ?_
      simp only [natDegree_X_pow]
      omega
    rw [res_of_natDegree_lt hF hdeg, coeff_X_pow_mul', if_pos (by omega), coeff_kernel]
    split_ifs with hjl
    · subst hjl
      rw [show F.natDegree - 1 - j + j + 1 = F.natDegree by omega]
      exact hF.coeff_natDegree
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [if_neg (by omega)]
    have hq : (X ^ (l + 1) : A[X]).Monic := monic_X_pow _
    have hsplit : X ^ j * kernel F l =
        F * X ^ (j - (l + 1)) - (F %ₘ X ^ (l + 1)) * X ^ (j - (l + 1)) := by
      have h0 := modByMonic_add_div F (X ^ (l + 1))
      rw [kernel, show j = (l + 1) + (j - (l + 1)) by omega, pow_add,
        show l + 1 + (j - (l + 1)) - (l + 1) = j - (l + 1) by omega]
      linear_combination X ^ (j - (l + 1)) * h0
    have hdeg : ((F %ₘ X ^ (l + 1)) * X ^ (j - (l + 1))).natDegree < F.natDegree - 1 := by
      have h1 := natDegree_modByMonic_le F hq
      have h2 : (F %ₘ X ^ (l + 1)).natDegree ≤ l := by
        by_contra hc
        have h3 := natDegree_modByMonic_lt F hq (fun h4 => by
          have := congrArg natDegree h4
          simp at this)
        rw [natDegree_X_pow] at h3
        omega
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_X_pow]
      omega
    rw [hsplit, map_sub, res_mul_self_left hF,
      res_of_natDegree_lt hF (hdeg.trans_le (Nat.sub_le _ _)),
      coeff_eq_zero_of_natDegree_lt hdeg, sub_zero]

/-- The kernel reproduces: the transfer from `F` to itself is the remainder modulo `F`. -/
theorem transfer_self {F : A[X]} (hF : F.Monic) (h : A[X]) : transfer F F h = h %ₘ F := by
  nontriviality A
  ext j
  rw [coeff_transfer]
  split_ifs with hj
  · have hh : res F (h * kernel F j) = res F ((h %ₘ F) * kernel F j) := by
      have h0 : h = h %ₘ F + F * (h /ₘ F) := (modByMonic_add_div h F).symm
      conv_lhs => rw [h0]
      rw [add_mul, map_add, mul_assoc, res_mul_self_left hF, add_zero]
    have hr : (h %ₘ F).natDegree < F.natDegree :=
      natDegree_modByMonic_lt h hF (fun h1 => by simp [h1] at hj)
    rw [hh]
    conv_lhs => rw [as_sum_range' (h %ₘ F) F.natDegree hr]
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single j]
    · rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul,
        res_X_pow_mul_kernel hF hj hj, if_pos rfl, smul_eq_mul, mul_one]
    · intro b hb hbj
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul,
        res_X_pow_mul_kernel hF (Finset.mem_range.1 hb) hj, if_neg hbj, smul_zero]
    · intro hb
      exact absurd (Finset.mem_range.2 hj) hb
  · exact (coeff_eq_zero_of_degree_lt
      ((degree_modByMonic_lt h hF).trans_le
        (degree_le_natDegree.trans (by exact_mod_cast not_lt.1 hj)))).symm

/-- The matrix of a kernel is symmetric: a linear functional applied to the first variable of the
kernel gives the same polynomial as applied to the second. -/
theorem sum_C_mul_kernel (G : A[X]) (φ : A[X] →ₗ[A] A) :
    ∑ l ∈ Finset.range G.natDegree, C (φ (X ^ l)) * kernel G l =
      ∑ l ∈ Finset.range G.natDegree, monomial l (φ (kernel G l)) := by
  ext j
  simp only [finsetSum_coeff, coeff_C_mul, coeff_kernel, coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hj
  · have hk : kernel G j = ∑ l ∈ Finset.range G.natDegree, G.coeff (l + j + 1) • X ^ l := by
      have hd : (kernel G j).natDegree < G.natDegree :=
        lt_of_le_of_lt (natDegree_kernel_le G j) (by omega)
      conv_lhs => rw [as_sum_range' (kernel G j) G.natDegree hd]
      simp only [coeff_kernel, smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    rw [hk, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, show j + l + 1 = l + j + 1 by omega]
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- A transfer is also the combination of the kernels with the residues of the powers as
coefficients. -/
theorem transfer_eq_sum_kernel (F G h : A[X]) :
    transfer F G h = ∑ l ∈ Finset.range G.natDegree, C (res F (h * X ^ l)) * kernel G l := by
  rw [transfer_apply]
  exact (sum_C_mul_kernel G ((res F).comp (LinearMap.mulLeft A h))).symm

/-- The transfer in one direction is adjoint to the one in the other direction for the residue
pairings: `⟨transfer G F f, h⟩_F = ⟨f, h %ₘ F⟩_G`. -/
theorem res_transfer_mul {F : A[X]} (hF : F.Monic) (G f h : A[X]) :
    res F (transfer G F f * h) = res G (f * (h %ₘ F)) := by
  rw [← transfer_self hF h, transfer_eq_sum_kernel F F h, transfer_apply, Finset.sum_mul,
    map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul,
    show f * (C (res F (h * X ^ l)) * kernel F l) =
      res F (h * X ^ l) • (f * kernel F l) by rw [smul_eq_C_mul]; ring,
    map_smul, mul_comm (X ^ l) h, smul_eq_mul, smul_eq_mul, mul_comm]

/-- If `deg G ≤ deg F`, going from `G` to `F` and back is the identity on remainders modulo
`G`. -/
theorem transfer_transfer_of_le {F G : A[X]} (hF : F.Monic) (hG : G.Monic)
    (h : G.natDegree ≤ F.natDegree) (f : A[X]) :
    transfer F G (transfer G F f) = f %ₘ G := by
  nontriviality A
  rw [← transfer_self hG f, transfer_apply F G, transfer_apply G G]
  refine Finset.sum_congr rfl fun l hl => congrArg _ ?_
  rw [res_transfer_mul hF, (modByMonic_eq_self_iff hF).2]
  refine degree_lt_degree (lt_of_le_of_lt (natDegree_kernel_le G l) ?_)
  have := Finset.mem_range.1 hl
  omega

/-- If `deg G + n < deg F`, the transfer to `F` is killed by `res F (· * (G * T ^ n))`. -/
theorem res_transfer_mul_mul_X_pow {F G : A[X]} (hF : F.Monic) (hG : G.Monic) {n : ℕ}
    (h : G.natDegree + n < F.natDegree) (f : A[X]) :
    res F (transfer G F f * (G * X ^ n)) = 0 := by
  nontriviality A
  have hd : (G * X ^ n).natDegree < F.natDegree := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rwa [natDegree_X_pow]
  rw [res_transfer_mul hF, (modByMonic_eq_self_iff hF).2 (degree_lt_degree hd),
    show f * (G * X ^ n) = G * (f * X ^ n) by ring, res_mul_self_left hG]

/-- A polynomial of degree below `deg F - deg G` is killed by the transfer to `G`. -/
theorem transfer_eq_zero_of_natDegree_lt {F G g : A[X]} (hF : F.Monic)
    (hg : g.natDegree + G.natDegree < F.natDegree) : transfer F G g = 0 := by
  rw [transfer_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  have h1 := natDegree_kernel_le G l
  have hd : (g * kernel G l).natDegree < F.natDegree - 1 := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    omega
  rw [res_of_natDegree_lt hF (hd.trans_le (Nat.sub_le _ _)), coeff_eq_zero_of_natDegree_lt hd,
    map_zero]

/-- If `deg G < deg F`, multiplication by `G` turns the residue pairing of the quotient
`F /ₘ G` into that of `F` on low degrees. -/
theorem res_mul_eq_res_div {F G : A[X]} (hF : F.Monic) (hG : G.Monic) {u : A[X]}
    (hH : G.natDegree < F.natDegree) (hu : u.natDegree + 2 ≤ 2 * (F.natDegree - G.natDegree)) :
    res F (G * u) = res (F /ₘ G) u := by
  nontriviality A
  have hdeg : G.degree ≤ F.degree := by
    rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hG.ne_zero]
    exact_mod_cast hH.le
  have hHm : (F /ₘ G).Monic := by
    rw [Monic, leadingCoeff_divByMonic_of_monic hG hdeg]
    exact hF
  have hHd : (F /ₘ G).natDegree = F.natDegree - G.natDegree := natDegree_divByMonic F hG
  have hu0 := modByMonic_add_div u (F /ₘ G)
  have hF0 := modByMonic_add_div F G
  set H := F /ₘ G with hH'
  set r := u %ₘ H with hr
  set q := u /ₘ H with hq
  set R := F %ₘ G with hR
  have hrd : r.natDegree < H.natDegree :=
    natDegree_modByMonic_lt u hHm (fun h1 => by rw [h1, natDegree_one] at hHd; omega)
  have hqd : q.natDegree + H.natDegree ≤ max u.natDegree H.natDegree := by
    have := natDegree_divByMonic u hHm
    rw [← hq] at this
    omega
  have hRd : R.natDegree ≤ G.natDegree - 1 := by
    by_cases hG1 : G = 1
    · simp [hR, hG1, modByMonic_one]
    · have := natDegree_modByMonic_lt F hG hG1
      rw [← hR] at this
      omega
  have hsplit : G * u = F * q + G * r - R * q := by
    linear_combination -G * hu0 + q * hF0
  have hGr : (G * r).natDegree < F.natDegree := lt_of_le_of_lt natDegree_mul_le (by omega)
  rw [hsplit, map_sub, map_add, res_mul_self_left hF, zero_add, res_of_natDegree_lt hF hGr,
    show res H u = r.coeff (H.natDegree - 1) from rfl]
  have hRq : res F (R * q) = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    by_cases hR0 : R = 0
    · simp [hR0]
    have h1 : H.natDegree ≤ u.natDegree := by
      by_contra hc
      exact hq0 ((divByMonic_eq_zero_iff hHm).2 (degree_lt_degree (not_le.1 hc)))
    have hG1 : 0 < G.natDegree := by
      by_contra hc
      refine hR0 ?_
      rw [hR, hG.natDegree_eq_zero.1 (by omega), modByMonic_one]
    have hd : (R * q).natDegree < F.natDegree - 1 := lt_of_le_of_lt natDegree_mul_le (by omega)
    rw [res_of_natDegree_lt hF (hd.trans_le (Nat.sub_le _ _)), coeff_eq_zero_of_natDegree_lt hd]
  rw [hRq, sub_zero,
    show F.natDegree - 1 = G.natDegree + (H.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega), hG.coeff_natDegree, one_mul]

/-- The kernels of the quotient are dual to the functionals `res F (· * (G * T ^ m))`. -/
theorem res_kernel_div_mul {F G : A[X]} (hF : F.Monic) (hG : G.Monic) {m n : ℕ}
    (hm : G.natDegree + m < F.natDegree) (hn : G.natDegree + n < F.natDegree) :
    res F (kernel (F /ₘ G) n * (G * X ^ m)) = if m = n then 1 else 0 := by
  nontriviality A
  have hdeg : G.degree ≤ F.degree := by
    rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hG.ne_zero]
    exact_mod_cast (show G.natDegree ≤ F.natDegree by omega)
  have hHm : (F /ₘ G).Monic := by
    rw [Monic, leadingCoeff_divByMonic_of_monic hG hdeg]
    exact hF
  have hHd : (F /ₘ G).natDegree = F.natDegree - G.natDegree := natDegree_divByMonic F hG
  have hk := natDegree_kernel_le (F /ₘ G) n
  rw [show kernel (F /ₘ G) n * (G * X ^ m) = G * (X ^ m * kernel (F /ₘ G) n) by ring,
    res_mul_eq_res_div hF hG (by omega) ?_,
    res_X_pow_mul_kernel hHm (by omega) (by omega)]
  refine le_trans (Nat.add_le_add_right natDegree_mul_le 2) ?_
  rw [natDegree_X_pow]
  omega

/-- If `deg G ≤ deg F`, the transfers and the functionals `res F (· * (G * T ^ n))` with their
dual kernels resolve the identity of the remainders modulo `F`. -/
theorem transfer_transfer_add_sum {F G : A[X]} (hF : F.Monic) (hG : G.Monic)
    (h : G.natDegree ≤ F.natDegree) (f : A[X]) :
    transfer G F (transfer F G f) +
        ∑ n ∈ Finset.range (F.natDegree - G.natDegree),
          C (res F (f * (G * X ^ n))) * kernel (F /ₘ G) n = f %ₘ F := by
  nontriviality A
  set N := F.natDegree - G.natDegree with hN
  set Φ := transfer G F (transfer F G f) +
      ∑ n ∈ Finset.range N, C (res F (f * (G * X ^ n))) * kernel (F /ₘ G) n with hΦ
  -- pairing with the polynomials of degree below `deg G`
  have hlow : ∀ p : A[X], p.natDegree < G.natDegree → res F (Φ * p) = res F (f * p) := by
    intro p hp
    have hpF : p %ₘ F = p := (modByMonic_eq_self_iff hF).2 (degree_lt_degree (by omega))
    have hpG : p %ₘ G = p := (modByMonic_eq_self_iff hG).2 (degree_lt_degree hp)
    rw [hΦ, add_mul, map_add, res_transfer_mul hF, hpF, res_transfer_mul hG, hpG,
      Finset.sum_mul, map_sum, Finset.sum_eq_zero, add_zero]
    intro n hn
    have hn' := Finset.mem_range.1 hn
    have hk := natDegree_kernel_le (F /ₘ G) n
    have hHd := natDegree_divByMonic F hG
    have hd : (kernel (F /ₘ G) n * p).natDegree < F.natDegree - 1 :=
      lt_of_le_of_lt natDegree_mul_le (by omega)
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, res_of_natDegree_lt hF (hd.trans_le (Nat.sub_le _ _)),
      coeff_eq_zero_of_natDegree_lt hd, smul_zero]
  -- pairing with `G * T ^ n`
  have hhigh : ∀ n < N, res F (Φ * (G * X ^ n)) = res F (f * (G * X ^ n)) := by
    intro n hn
    rw [hΦ, add_mul, map_add, res_transfer_mul_mul_X_pow hF hG (by omega), zero_add,
      Finset.sum_mul, map_sum, Finset.sum_eq_single n]
    · rw [mul_assoc, ← smul_eq_C_mul, map_smul, res_kernel_div_mul hF hG (by omega) (by omega),
        if_pos rfl, smul_eq_mul, mul_one]
    · intro m hm hmn
      have hm' := Finset.mem_range.1 hm
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, res_kernel_div_mul hF hG (by omega) (by omega),
        if_neg (fun hnm => hmn hnm.symm), smul_zero]
    · intro hn'
      exact absurd (Finset.mem_range.2 hn) hn'
  -- all polynomials of degree below `deg F` are paired equally
  have hall : ∀ p : A[X], p.natDegree < F.natDegree → res F (Φ * p) = res F (f * p) := by
    intro p hp
    have hlowG : res F (Φ * (p %ₘ G)) = res F (f * (p %ₘ G)) := by
      by_cases hG1 : G = 1
      · simp [hG1, modByMonic_one]
      · exact hlow _ (natDegree_modByMonic_lt p hG hG1)
    have hquot : res F (Φ * (G * (p /ₘ G))) = res F (f * (G * (p /ₘ G))) := by
      conv_lhs => rw [(p /ₘ G).as_sum_support]
      conv_rhs => rw [(p /ₘ G).as_sum_support]
      simp only [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n < N := by
        have h1 : G.degree ≤ p.degree := by
          by_contra hc
          rw [(divByMonic_eq_zero_iff hG).2 (not_le.1 hc)] at hn
          simp at hn
        have hp0 : p ≠ 0 := by
          rintro rfl
          simp at hn
        rw [degree_eq_natDegree hp0, degree_eq_natDegree hG.ne_zero, Nat.cast_le] at h1
        have h2 := le_natDegree_of_mem_supp n hn
        rw [natDegree_divByMonic p hG] at h2
        omega
      have e : ∀ r : A[X], r * (G * monomial n ((p /ₘ G).coeff n)) =
          (p /ₘ G).coeff n • (r * (G * X ^ n)) := fun r => by
        rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
        ring
      rw [e, e, map_smul, map_smul, hhigh n hn']
    rw [← modByMonic_add_div p G, mul_add, mul_add, map_add, map_add, hlowG, hquot]
  have hΦ' : transfer F F Φ = transfer F F f := by
    rw [transfer_apply, transfer_apply]
    refine Finset.sum_congr rfl fun l hl => congrArg _ (hall _ ?_)
    exact lt_of_le_of_lt (natDegree_kernel_le F l) (by have := Finset.mem_range.1 hl; omega)
  rw [← transfer_self hF f, ← hΦ', transfer_self hF, (modByMonic_eq_self_iff hF).2]
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · have : G.natDegree = 0 := by omega
    simp [hΦ, transfer, h0, this, hN]
    rw [degree_eq_natDegree hF.ne_zero]
    exact WithBot.bot_lt_coe _
  refine degree_lt_degree (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_))
  · rw [transfer_apply]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := F.natDegree - 1) fun l hl => ?_)
      (by omega)
    exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.1 hl; omega)
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := F.natDegree - 1) fun n hn => ?_)
      (by omega)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_kernel_le _ _).trans ?_)
    rw [natDegree_divByMonic F hG]
    omega

/-- If `deg G ≤ deg F`, the transfers and the multiples `T ^ n`, with the functionals dual to
them, resolve the identity of the remainders modulo `F`. -/
theorem transfer_transfer_add_sum' {F G : A[X]} (hF : F.Monic) (hG : G.Monic)
    (h : G.natDegree ≤ F.natDegree) (f : A[X]) :
    transfer G F (transfer F G f) +
        ∑ n ∈ Finset.range (F.natDegree - G.natDegree),
          monomial n (res F (f * (G * kernel (F /ₘ G) n))) = f %ₘ F := by
  rw [← transfer_transfer_add_sum hF hG h f, ← natDegree_divByMonic F hG]
  have e := sum_C_mul_kernel (F /ₘ G) ((res F).comp (LinearMap.mulLeft A (f * G)))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc] at e
  rw [e]

/-- The kernels of the quotient with a factor `G` are dual to the powers of the variable. -/
theorem res_X_pow_mul_mul_kernel_div {F G : A[X]} (hF : F.Monic) (hG : G.Monic) {m n : ℕ}
    (hm : G.natDegree + m < F.natDegree) (hn : G.natDegree + n < F.natDegree) :
    res F (X ^ m * (G * kernel (F /ₘ G) n)) = if m = n then 1 else 0 := by
  rw [← res_kernel_div_mul hF hG hm hn]
  exact congrArg _ (by ring)

/-- The residue functional commutes with ring homomorphisms. -/
theorem map_res {B : Type*} [CommRing B] (φ : A →+* B) {F : A[X]} (hF : F.Monic) (h : A[X]) :
    φ (res F h) = res (F.map φ) (h.map φ) := by
  nontriviality B
  simp only [res, topCoeff, LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply]
  rw [← map_modByMonic φ hF, coeff_map, hF.natDegree_map]

/-- Adding a root: the residues of `F * (T - u)` and `F * (T - w)` differ by `u - w` times the
residue of `F * (T - u) * (T - w)`. -/
theorem res_sub_res {F : A[X]} (hF : F.Monic) (u w : A) (h : A[X]) :
    res (F * (X - C u)) h - res (F * (X - C w)) h =
      (u - w) * res (F * (X - C u) * (X - C w)) h := by
  nontriviality A
  set G := F * (X - C u) * (X - C w) with hG
  have hGm : G.Monic := (hF.mul (monic_X_sub_C u)).mul (monic_X_sub_C w)
  have hd : ∀ c : A, (F * (X - C c)).natDegree = F.natDegree + 1 := fun c => by
    rw [hF.natDegree_mul (monic_X_sub_C c), natDegree_X_sub_C]
  have hGd : G.natDegree = F.natDegree + 2 := by
    rw [hG, (hF.mul (monic_X_sub_C u)).natDegree_mul (monic_X_sub_C w), natDegree_X_sub_C, hd]
  have hr : (h %ₘ G).natDegree < F.natDegree + 2 := by
    rw [← hGd]
    exact natDegree_modByMonic_lt h hGm (fun h1 => by rw [h1, natDegree_one] at hGd; omega)
  set r := h %ₘ G with hr'
  set t := r.coeff (F.natDegree + 1) with ht
  have key : ∀ c : A, F * (X - C c) ∣ G → res (F * (X - C c)) h =
      r.coeff F.natDegree - t * (F * (X - C c)).coeff F.natDegree := by
    intro c hc
    have hm := hF.mul (monic_X_sub_C c)
    have hmod : h %ₘ (F * (X - C c)) = r - C t * (F * (X - C c)) := by
      obtain ⟨e, he⟩ := hc
      refine (div_modByMonic_unique (e * (h /ₘ G) + C t) _ hm ⟨?_, ?_⟩).2
      · have h0 := modByMonic_add_div h G
        rw [← hr'] at h0
        linear_combination h0 - (h /ₘ G) * he
      · have hle : (r - C t * (F * (X - C c))).natDegree ≤ F.natDegree + 1 :=
          (natDegree_sub_le _ _).trans (max_le (by omega)
            ((natDegree_C_mul_le _ _).trans (hd c).le))
        refine lt_of_le_of_ne ((degree_le_natDegree).trans ?_) fun he => ?_
        · rw [degree_eq_natDegree hm.ne_zero, hd]
          exact_mod_cast hle
        · have h2 : (r - C t * (F * (X - C c))).coeff (F.natDegree + 1) = 0 := by
            rw [coeff_sub, coeff_C_mul, show F.natDegree + 1 = (F * (X - C c)).natDegree from
              (hd c).symm, hm.coeff_natDegree, mul_one, hd, ← ht, sub_self]
          have h3 : r - C t * (F * (X - C c)) ≠ 0 := fun h4 => by
            rw [h4, degree_zero] at he
            exact hm.ne_zero (degree_eq_bot.1 he.symm)
          rw [degree_eq_natDegree h3, degree_eq_natDegree hm.ne_zero, hd, Nat.cast_inj] at he
          refine h3 (leadingCoeff_eq_zero.1 ?_)
          rw [leadingCoeff, he, h2]
    simp only [res, topCoeff, LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply]
    rw [hmod, hd, coeff_sub, coeff_C_mul]
    rfl
  have hcoef : ∀ c : A, (F * (X - C c)).coeff F.natDegree =
      F.coeff F.natDegree * (-c) + (F * X).coeff F.natDegree := fun c => by
    rw [mul_sub, coeff_sub, coeff_mul_C]
    ring
  rw [key u (Dvd.intro _ rfl), key w ⟨X - C u, by rw [hG]; ring⟩, hcoef, hcoef, hF.coeff_natDegree]
  simp only [res, topCoeff, LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply, hGd,
    show F.natDegree + 2 - 1 = F.natDegree + 1 by omega, ← hr', ← ht]
  ring

/-- The value at `c` of the kernel: `∑ l, kernel F l (c) * T ^ l = F /ₘ (T - c)`. -/
theorem sum_eval_kernel (F : A[X]) (c : A) :
    ∑ l ∈ Finset.range F.natDegree, monomial l ((kernel F l).eval c) = F /ₘ (X - C c) := by
  ext j
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
    coeff_divByMonic_X_sub_C]
  split_ifs with hj
  · rw [eval_eq_sum_range' (n := F.natDegree - j)
      (by have := natDegree_kernel_le F j; omega), ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range,
      show F.natDegree + 1 - (j + 1) = F.natDegree - j by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_kernel, show j + 1 + i - (j + 1) = i by omega,
      show i + j + 1 = j + 1 + i by omega, mul_comm]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

end FoamCat
