/-
The ends of the chains of simple roots of the orthosymplectic Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.OspChevalley

/-!
# The ends of the chains of the orthosymplectic Lie superalgebras

The three ends of the chain of a hyperbolic frame of rank `r` that occur in the systems of simple
roots of the orthosymplectic Lie superalgebras:

* `LieSuper.HypFrame.endB`: the root `x_(r-1)`, with operators `P (r - 1) ∧ O`, `Q (r - 1) ∧ O`
  for a unit vector `O` orthogonal to the frame (`osp(2m + 1 | 2n)`);
* `LieSuper.HypFrame.endC`: the root `2 x_(r-1)` for an odd last vector, with operators
  `P (r - 1) ∧ P (r - 1)`, `Q (r - 1) ∧ Q (r - 1)` (`osp(2 | 2n)`);
* `LieSuper.HypFrame.endD`: the root `x_(r-2) + x_(r-1)` for two even last vectors, with operators
  `P (r - 2) ∧ P (r - 1)`, `Q (r - 2) ∧ Q (r - 1)` (`osp(2m | 2n)`, `m ≥ 2`).

For each of them the file proves that the generators of the chain and of the end generate the
operators `x ∧ y` of all the vectors of the frame, the two conditions of
`LieSuper.HypFrame.End.exists_cartanDatum`, and identifies the matrix of the generators with the
Gram matrix of the simple roots.
-/

open Matrix

namespace LieSuperalgebraB

/-- Two tridiagonal matrices of size `r` with the same entries are equal. -/
theorem chainGram_congr {K : Type*} [Field K] {r : ℕ} {d d' o o' : ℕ → K}
    (hd : ∀ i, i < r → d i = d' i) (ho : ∀ i, i + 1 < r → o i = o' i) :
    chainGram r d o = chainGram r d' o' := by
  ext i j
  unfold chainGram
  split_ifs with h1 h2 h3
  · exact hd _ i.2
  · exact ho _ (by omega)
  · exact ho _ (by omega)
  · rfl

end LieSuperalgebraB

namespace LieSuper

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ZMod 2}
  {G : Matrix ι ι K} {r : ℕ}

/-- A sequence that is constant along a chain and vanishes at its last place vanishes. -/
theorem eq_zero_of_chain_eq {t : ℕ → K} (h : ∀ j, j + 1 < r → t j = t (j + 1))
    (hlast : t (r - 1) = 0) : ∀ l, l < r → t l = 0 := by
  have key : ∀ k l, l + k + 1 = r → t l = 0 := by
    intro k
    induction k with
    | zero =>
      intro l hl
      have : r - 1 = l := by omega
      rwa [this] at hlast
    | succ k ih =>
      intro l hl
      rw [h l (by omega)]
      exact ih (l + 1) (by omega)
  exact fun l hl => key (r - 1 - l) l (by omega)

namespace HypFrame

variable (Fr : HypFrame ε G r)

omit [DecidableEq ι] in
/-- The coordinates `tE l` of `[E l, F l]`: `1` at the place `l`, `-sg l * sg (l + 1)` at the place
`l + 1`, and `0` elsewhere. -/
theorem tE_apply (l k : ℕ) :
    Fr.tE l k = (if k = l then 1 else 0) - if k = l + 1 then Fr.sg l * Fr.sg (l + 1) else 0 := by
  simp [tE, Pi.single_apply]

omit [DecidableEq ι] in
/-- The values of the weight `x_j - x_(j+1)` on the coordinates of `[E i, F i]`: the Gram matrix
of the roots of the chain for the form with `(x_l, x_l) = sg l`, up to the sign `sg i`. -/
theorem tE_sub (i j : ℕ) :
    Fr.tE i j - Fr.tE i (j + 1) = Fr.sg i * (if i = j then Fr.sg i + Fr.sg (i + 1)
      else if i + 1 = j then -Fr.sg (i + 1) else if j + 1 = i then -Fr.sg (j + 1) else 0) := by
  rw [tE_apply, tE_apply]
  have hs := Fr.sg_mul_self i
  split_ifs <;> first
    | omega
    | (subst_vars; first | ring1 | linear_combination (-1 : K) * hs | linear_combination hs)

omit [DecidableEq ι] in
/-- The signs of a frame whose first `n` pairs are odd and whose other pairs are even: `sg l = -1`
for `l < n` and `sg l = 1` otherwise. -/
theorem sg_eq_of_par {n : ℕ} (hpar : ∀ l, Fr.par l = if l < n then 1 else 0) (l : ℕ) :
    Fr.sg l = if l < n then -1 else 1 := by
  rw [sg, hpar]
  split_ifs <;> simp

namespace End

variable {Fr} (En : Fr.End)

/-- At a place `l` of the chain, `l + 1 < r`, the raising generator is the raising operator `E l` of
the chain. -/
theorem genE_of_lt {l : ℕ} (hl : l + 1 < r) : En.genE l = Fr.E l := if_pos hl

/-- Past the chain, the raising generator is the raising operator `e` of the end. -/
theorem genE_of_not_lt {l : ℕ} (hl : ¬l + 1 < r) : En.genE l = En.e := if_neg hl

/-- At a place `l` of the chain, `l + 1 < r`, the lowering generator is the lowering operator `F l`
of the chain. -/
theorem genF_of_lt {l : ℕ} (hl : l + 1 < r) : En.genF l = Fr.F l := if_pos hl

/-- Past the chain, the lowering generator is the lowering operator `f` of the end. -/
theorem genF_of_not_lt {l : ℕ} (hl : ¬l + 1 < r) : En.genF l = En.f := if_neg hl

/-- At a place `l` of the chain, `l + 1 < r`, the supercommutator of the two generators has the
coordinates `tE l` of `[E l, F l]`. -/
theorem genT_of_lt {l : ℕ} (hl : l + 1 < r) : En.genT l = Fr.tE l := if_pos hl

/-- Past the chain, the supercommutator of the two generators has the coordinates `τ` of
`[e, f]`. -/
theorem genT_of_not_lt {l : ℕ} (hl : ¬l + 1 < r) : En.genT l = En.τ := if_neg hl

/-- At a place `l` of the chain, `l + 1 < r`, the weight of the raising generator is
`x_l - x_(l+1)`. -/
theorem genA_of_lt {l : ℕ} (hl : l + 1 < r) (t : ℕ → K) : En.genA l t = t l - t (l + 1) := by
  rw [genA, if_pos hl]
  rfl

/-- Past the chain, the weight of the raising generator is the weight `a` of the end. -/
theorem genA_of_not_lt {l : ℕ} (hl : ¬l + 1 < r) : En.genA l = En.a := if_neg hl

/-- At a place `l` of the chain, `l + 1 < r`, the degree of the generators is the sum of the degrees
of the pairs `l` and `l + 1` of the frame. -/
theorem genP_of_lt {l : ℕ} (hl : l + 1 < r) : En.genP l = Fr.par l + Fr.par (l + 1) :=
  if_pos hl

/-- Past the chain, the degree of the generators is the degree `p` of the end. -/
theorem genP_of_not_lt {l : ℕ} (hl : ¬l + 1 < r) : En.genP l = En.p := if_neg hl

/-- If the coordinates `genT i l` vanish for `l < i`, `l < m`, and do not vanish for `l = i < m`,
then a linear relation between them has its first `m` coefficients zero. -/
theorem eq_zero_of_genT_triangular {m : ℕ} (hm : m ≤ r)
    (h1 : ∀ i l, l < i → l < m → i < r → En.genT i l = 0)
    (h2 : ∀ i, i < m → En.genT i i ≠ 0) (v : Fin r → K)
    (hv : ∀ l, l < r → ∑ i, v i * En.genT i l = 0) :
    ∀ k (hk : k < m), v ⟨k, lt_of_lt_of_le hk hm⟩ = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hkr : k < r := lt_of_lt_of_le hk hm
    have h := hv k hkr
    rw [Fintype.sum_eq_single ⟨k, hkr⟩] at h
    · exact (mul_eq_zero.1 h).resolve_right (h2 k hk)
    · intro i hi
      have hik : i.val ≠ k := fun h' => hi (Fin.ext h')
      rcases lt_or_gt_of_ne hik with h' | h'
      · have h3 : v i = 0 := ih i.val h' (lt_trans h' hk)
        rw [h3, zero_mul]
      · rw [h1 i k h' hk i.2, mul_zero]

/-- A submodule contains the generators of a chain with an end and is stable under the
supercommutators with them. -/
structure IsStable (N : Submodule K (Matrix ι ι K)) : Prop where
  genE_mem : ∀ l, l < r → En.genE l ∈ N
  genF_mem : ∀ l, l < r → En.genF l ∈ N
  superCommutator_genE_mem : ∀ l, l < r → ∀ X ∈ N,
    superCommutator (parityPart (R := K) ε) (En.genE l) X ∈ N
  superCommutator_genF_mem : ∀ l, l < r → ∀ X ∈ N,
    superCommutator (parityPart (R := K) ε) (En.genF l) X ∈ N

namespace IsStable

variable {En} {N : Submodule K (Matrix ι ι K)} (hN : En.IsStable N)

include hN

/-- A stable submodule contains the raising operators of the chain. -/
theorem E_mem (l : ℕ) (hl : l + 1 < r) : Fr.E l ∈ N := by
  have h := hN.genE_mem l (by omega)
  rwa [En.genE_of_lt hl] at h

/-- A stable submodule contains the lowering operators of the chain. -/
theorem F_mem (l : ℕ) (hl : l + 1 < r) : Fr.F l ∈ N := by
  have h := hN.genF_mem l (by omega)
  rwa [En.genF_of_lt hl] at h

/-- A stable submodule is stable under the supercommutators with the raising operators of the
chain. -/
theorem superCommutator_E_mem (l : ℕ) (hl : l + 1 < r) (X : Matrix ι ι K) (hX : X ∈ N) :
    superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N := by
  have h := hN.superCommutator_genE_mem l (by omega) X hX
  rwa [En.genE_of_lt hl] at h

/-- A stable submodule is stable under the supercommutators with the lowering operators of the
chain. -/
theorem superCommutator_F_mem (l : ℕ) (hl : l + 1 < r) (X : Matrix ι ι K) (hX : X ∈ N) :
    superCommutator (parityPart (R := K) ε) (Fr.F l) X ∈ N := by
  have h := hN.superCommutator_genF_mem l (by omega) X hX
  rwa [En.genF_of_lt hl] at h

/-- A stable submodule contains the raising operator of the end, when the rank is positive. -/
theorem e_mem (hr : 0 < r) : En.e ∈ N := by
  have h := hN.genE_mem (r - 1) (by omega)
  rwa [En.genE_of_not_lt (by omega)] at h

/-- A stable submodule contains the lowering operator of the end, when the rank is positive. -/
theorem f_mem (hr : 0 < r) : En.f ∈ N := by
  have h := hN.genF_mem (r - 1) (by omega)
  rwa [En.genF_of_not_lt (by omega)] at h

/-- A stable submodule is stable under the supercommutator with the raising operator of the end,
when the rank is positive. -/
theorem superCommutator_e_mem (hr : 0 < r) (X : Matrix ι ι K) (hX : X ∈ N) :
    superCommutator (parityPart (R := K) ε) En.e X ∈ N := by
  have h := hN.superCommutator_genE_mem (r - 1) (by omega) X hX
  rwa [En.genE_of_not_lt (by omega)] at h

/-- A stable submodule is stable under the supercommutator with the lowering operator of the end,
when the rank is positive. -/
theorem superCommutator_f_mem (hr : 0 < r) (X : Matrix ι ι K) (hX : X ∈ N) :
    superCommutator (parityPart (R := K) ε) En.f X ∈ N := by
  have h := hN.superCommutator_genF_mem (r - 1) (by omega) X hX
  rwa [En.genF_of_not_lt (by omega)] at h

end IsStable

end End

/-! ### The end `x_(r-1)` -/

/-- A **unit vector** for a frame: an even vector `O` with `ω(O, O) = 1` that is orthogonal to the
vectors of the frame. -/
structure IsUnitVec (O : ι → K) : Prop where
  mem : O ∈ homVec ε 0
  formPair_self : formPair G O O = 1
  formPair_P : ∀ l, formPair G (Fr.P l) O = 0
  formPair_Q : ∀ l, formPair G (Fr.Q l) O = 0

namespace IsUnitVec

variable {Fr} {O : ι → K} (hO : Fr.IsUnitVec O) (hG : IsSuperForm ε G)

include hO hG

omit [DecidableEq ι] in
/-- A unit vector is orthogonal to the vectors `P l` of the frame, with the unit vector in the first
argument of the form. -/
theorem formPair_O_P (l : ℕ) : formPair G O (Fr.P l) = 0 := by
  rw [hG.formPair_comm (Fr.P_mem l) hO.mem, hO.formPair_P, mul_zero]

omit [DecidableEq ι] in
/-- A unit vector is orthogonal to the vectors `Q l` of the frame, with the unit vector in the first
argument of the form. -/
theorem formPair_O_Q (l : ℕ) : formPair G O (Fr.Q l) = 0 := by
  rw [hG.formPair_comm (Fr.Q_mem l) hO.mem, hO.formPair_Q, mul_zero]

omit [DecidableEq ι] in
/-- A unit vector for a frame is a unit vector for the swapped frame. -/
theorem swap : (Fr.swap hG).IsUnitVec O where
  mem := hO.mem
  formPair_self := hO.formPair_self
  formPair_P := hO.formPair_Q
  formPair_Q := fun l => by
    show formPair G (Fr.sg l • Fr.P l) O = 0
    rw [formPair_smul_left, hO.formPair_P, mul_zero]

variable {N : Submodule K (Matrix ι ι K)}

/-- The operators `P i ∧ O`, from the last one. -/
theorem wedge_P_mem (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    (he : wedge G (Fr.par (r - 1)) 0 (Fr.P (r - 1)) O ∈ N) {i : ℕ} (hi : i < r) :
    wedge G (Fr.par i) 0 (Fr.P i) O ∈ N := by
  obtain ⟨k, hk⟩ : ∃ k, r - 1 = i + k := ⟨r - 1 - i, by omega⟩
  rw [hk] at he
  exact Fr.wedge_P_mem_of_add hG hE hO.mem k i (by omega)
    (fun l _ _ => ⟨hO.formPair_Q _, hO.formPair_P _⟩) he

/-- The operators `P i ∧ P j`, from the operator `P (r - 1) ∧ O`. -/
theorem wedge_P_P_mem (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    (he : wedge G (Fr.par (r - 1)) 0 (Fr.P (r - 1)) O ∈ N)
    (hsc : ∀ X ∈ N, superCommutator (parityPart (R := K) ε)
      (wedge G (Fr.par (r - 1)) 0 (Fr.P (r - 1)) O) X ∈ N)
    {i j : ℕ} (hi : i < r) (hj : j < r) :
    wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.P j) ∈ N := by
  refine Fr.wedge_P_P_mem hG hE (fun j hj => ?_) hi hj
  have h1 : wedge G 0 (Fr.par j) O (Fr.P j) ∈ N :=
    wedge_mem_swap (hO.wedge_P_mem hG hE he hj)
  refine hG.wedge_mem_of_superCommutator_mem (Fr.P_mem (r - 1)) hO.mem hO.mem (Fr.P_mem j)
    (hsc _ h1) ?_ (hO.formPair_P _) (hO.formPair_O_P hG _) (Fr.formPair_P_P _ _)
  rw [hO.formPair_self]
  exact one_ne_zero

end IsUnitVec

section EndB

variable (hG : IsSuperForm ε G) (hr : 0 < r) {O : ι → K} (hO : Fr.IsUnitVec O)

/-- The end `x_(r-1)` of the chain of a frame with a unit vector `O`: the operators
`P (r - 1) ∧ O` and `Q (r - 1) ∧ O`. -/
def endB : Fr.End where
  e := wedge G (Fr.par (r - 1)) 0 (Fr.P (r - 1)) O
  f := wedge G (Fr.par (r - 1)) 0 (Fr.Q (r - 1)) O
  p := Fr.par (r - 1)
  τ := Pi.single (r - 1) (-1)
  a := (LinearMap.proj (r - 1) : (ℕ → K) →ₗ[K] K)
  e_mem := by
    have h := hG.wedge_mem_parityPart (Fr.P_mem (r - 1)) hO.mem
    rwa [add_zero] at h
  f_mem := by
    have h := hG.wedge_mem_parityPart (Fr.Q_mem (r - 1)) hO.mem
    rwa [add_zero] at h
  superCommutator_e_f := by
    rw [hG.superCommutator_wedge_wedge (Fr.P_mem (r - 1)) hO.mem (Fr.Q_mem (r - 1)) hO.mem,
      hO.formPair_self, hO.formPair_P, hO.formPair_O_Q hG, wedge_self_zero,
      wedge_swap (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.Q (r - 1)),
      Fr.T_single (by omega), D]
    simp [smul_smul]
  superCommutator_T_e := fun t => by
    rw [Fr.superCommutator_T_wedge hG t (Fr.P_mem (r - 1)) hO.mem (Fr.T_mulVec_P t (by omega))
      (Fr.T_mulVec_of_formPair_eq_zero t hO.formPair_P hO.formPair_Q), add_zero]
    rfl
  superCommutator_T_f := fun t => by
    rw [Fr.superCommutator_T_wedge hG t (Fr.Q_mem (r - 1)) hO.mem
      (Fr.T_mulVec_Q hG t (by omega))
      (Fr.T_mulVec_of_formPair_eq_zero t hO.formPair_P hO.formPair_Q), add_zero]
    rfl
  superCommutator_e_F := fun l hl => by
    refine hG.superCommutator_wedge_wedge_eq_zero (Fr.P_mem _) hO.mem (Fr.P_mem _) (Fr.Q_mem _)
      (hO.formPair_O_P hG _) (Fr.formPair_P_P _ _) (hO.formPair_O_Q hG _) ?_
    rw [Fr.formPair_P_Q hG, if_neg]
    omega
  superCommutator_E_f := fun l hl => by
    refine hG.superCommutator_wedge_wedge_eq_zero (Fr.P_mem _) (Fr.Q_mem _) (Fr.Q_mem _) hO.mem
      (Fr.formPair_Q_Q _ _) ?_ (hO.formPair_Q _) (hO.formPair_P _)
    rw [Fr.formPair_P_Q hG, if_neg]
    omega

/-- The generators of the chain and of the end `x_(r-1)` generate the operators of all the
vectors of the frame and of the unit vector. -/
theorem endB_wedge_mem {N : Submodule K (Matrix ι ι K)} (hN : (Fr.endB hG hr hO).IsStable N)
    {ix iy : ZMod 2} {x y : ι → K} (hx : x ∈ Fr.vecs ix ∪ {x | x = O ∧ ix = 0})
    (hy : y ∈ Fr.vecs iy ∪ {y | y = O ∧ iy = 0}) : wedge G ix iy x y ∈ N := by
  have he : wedge G (Fr.par (r - 1)) 0 (Fr.P (r - 1)) O ∈ N := hN.e_mem hr
  have hf : wedge G (Fr.par (r - 1)) 0 (Fr.Q (r - 1)) O ∈ N := hN.f_mem hr
  have hse : ∀ X ∈ N, superCommutator (parityPart (R := K) ε)
      (wedge G (Fr.par (r - 1)) 0 (Fr.P (r - 1)) O) X ∈ N := hN.superCommutator_e_mem hr
  have hsf : ∀ X ∈ N, superCommutator (parityPart (R := K) ε)
      (wedge G (Fr.par (r - 1)) 0 (Fr.Q (r - 1)) O) X ∈ N := hN.superCommutator_f_mem hr
  have hD : Fr.D (r - 1) ∈ N := by
    have h := hse _ hf
    have h' : superCommutator (parityPart (R := K) ε)
        (wedge G (Fr.par (r - 1)) 0 (Fr.P (r - 1)) O)
        (wedge G (Fr.par (r - 1)) 0 (Fr.Q (r - 1)) O) = Fr.T (Pi.single (r - 1) (-1)) :=
      (Fr.endB hG hr hO).superCommutator_e_f
    rw [h', Fr.T_single (by omega)] at h
    exact (N.smul_mem_iff (neg_ne_zero.2 one_ne_zero)).1 h
  have hE' := Fr.superCommutator_swap_E_mem hG hN.superCommutator_F_mem
  have hO' : ∀ {ix : ZMod 2} {x : ι → K}, x ∈ Fr.vecs ix → wedge G ix 0 x O ∈ N := by
    rintro ix x ⟨i, hi, rfl, rfl | rfl⟩
    · exact hO.wedge_P_mem hG hN.superCommutator_E_mem he hi
    · exact (hO.swap hG).wedge_P_mem hG hE' hf hi
  rcases hx with hx | ⟨rfl, rfl⟩ <;> rcases hy with hy | ⟨rfl, rfl⟩
  · exact Fr.wedge_mem_of_mem_vecs hG hN.E_mem hN.F_mem hN.superCommutator_E_mem
      hN.superCommutator_F_mem hD
      (fun i j hi hj => hO.wedge_P_P_mem hG hN.superCommutator_E_mem he hse hi hj)
      (fun i j hi hj => (hO.swap hG).wedge_P_P_mem hG hE' hf hsf hi hj) hx hy
  · exact hO' hx
  · exact wedge_mem_swap (hO' hy)
  · rw [wedge_self_zero]
    exact N.zero_mem

/-- For the chain with the end `x_(r-1)`, the coordinates `genT i` of the supercommutators of the
generators are linearly independent: they are triangular with diagonal `1, …, 1, -1`. -/
theorem endB_eq_zero_of_genT (v : Fin r → K)
    (hv : ∀ l, l < r → ∑ i, v i * (Fr.endB hG hr hO).genT i l = 0) : v = 0 := by
  funext i
  refine (Fr.endB hG hr hO).eq_zero_of_genT_triangular le_rfl (fun i l hli _ hi => ?_)
    (fun i hi => ?_) v hv i i.2
  · by_cases h : i + 1 < r
    · rw [End.genT_of_lt _ h, tE_apply, if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [End.genT_of_not_lt _ h]
      show (Pi.single (r - 1) (-1) : ℕ → K) l = 0
      rw [Pi.single_apply, if_neg (by omega)]
  · by_cases h : i + 1 < r
    · rw [End.genT_of_lt _ h, tE_apply, if_pos rfl, if_neg (by omega), sub_zero]
      exact one_ne_zero
    · rw [End.genT_of_not_lt _ h]
      show (Pi.single (r - 1) (-1) : ℕ → K) i ≠ 0
      rw [Pi.single_apply, if_pos (by omega)]
      exact neg_ne_zero.2 one_ne_zero

/-- For the chain with the end `x_(r-1)`, a sequence on which the weights `x_l - x_(l+1)` and
`x_(r-1)` of all the raising generators vanish has its first `r` terms zero. -/
theorem endB_eq_zero_of_genA (t : ℕ → K)
    (ht : ∀ j, j < r → (Fr.endB hG hr hO).genA j t = 0) : ∀ l, l < r → t l = 0 := by
  refine eq_zero_of_chain_eq (fun j hj => ?_) ?_
  · have h := ht j (by omega)
    rw [End.genA_of_lt _ hj] at h
    exact sub_eq_zero.1 h
  · have h := ht (r - 1) (by omega)
    rw [End.genA_of_not_lt _ (by omega)] at h
    exact h

/-- The matrix of the generators of the chain with the end `x_(r-1)` is, up to signs of the
rows, the Gram matrix of the roots `x_l - x_(l+1)` and `x_(r-1)` for the form with
`(x_l, x_l) = sg l`. -/
theorem endB_cartan (i j : Fin r) :
    (Fr.endB hG hr hO).cartan i j = (if i.val + 1 < r then Fr.sg i else -Fr.sg i) *
      LieSuperalgebraB.chainGram r
        (fun l => if l + 1 < r then Fr.sg l + Fr.sg (l + 1) else Fr.sg l)
        (fun l => -Fr.sg (l + 1)) i j := by
  have hs := Fr.sg_mul_self i
  unfold LieSuperalgebraB.chainGram End.cartan
  by_cases hi : i.val + 1 < r <;> by_cases hj : j.val + 1 < r
  · rw [End.genA_of_lt _ hj, End.genT_of_lt _ hi, Fr.tE_sub, if_pos hi]
    simp only [Fin.ext_iff, if_pos hi]
  · rw [End.genA_of_not_lt _ hj, End.genT_of_lt _ hi, if_pos hi]
    show Fr.tE i (r - 1) = _
    rw [tE_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | ring1
  · rw [End.genA_of_lt _ hj, End.genT_of_not_lt _ hi, if_neg hi]
    show (Pi.single (r - 1) (-1) : ℕ → K) j - (Pi.single (r - 1) (-1) : ℕ → K) (j + 1) = _
    rw [Pi.single_apply, Pi.single_apply]
    simp only [Fin.ext_iff]
    have hs' : j.val + 1 = i.val → Fr.sg i * Fr.sg (j + 1) = 1 := fun h => by rw [h, hs]
    split_ifs <;> first
      | omega
      | ring1
      | linear_combination (-1 : K) * hs' (by assumption)
  · rw [End.genA_of_not_lt _ hj, End.genT_of_not_lt _ hi, if_neg hi]
    show (Pi.single (r - 1) (-1) : ℕ → K) (r - 1) = _
    have hij : i = j := Fin.ext (by omega)
    rw [Pi.single_eq_same, if_pos hij]
    dsimp only
    rw [if_neg hi]
    linear_combination hs

end EndB

/-- For a frame of rank `n + m` whose first `n` pairs are odd and whose last `m` pairs are even,
the matrix of the generators of the chain with the end `x_(r-1)` is the Gram matrix of the
simple roots of `osp(2m + 1 | 2n)` up to signs of the rows. -/
theorem endB_cartan_eq_gramB {m n : ℕ} (Fr : HypFrame ε G (n + m)) (hG : IsSuperForm ε G)
    (hr : 0 < n + m) {O : ι → K} (hO : Fr.IsUnitVec O)
    (hpar : ∀ l, Fr.par l = if l < n then 1 else 0) (i j : Fin (n + m)) :
    (Fr.endB hG hr hO).cartan i j = (if i.val + 1 < n + m then Fr.sg i else -Fr.sg i) *
      LieSuperalgebraB.gramB K m n i j := by
  have h : LieSuperalgebraB.chainGram (n + m)
      (fun l => if l + 1 < n + m then Fr.sg l + Fr.sg (l + 1) else Fr.sg l)
      (fun l => -Fr.sg (l + 1)) = LieSuperalgebraB.gramB K m n := by
    refine LieSuperalgebraB.chainGram_congr (fun l hl => ?_) (fun l hl => ?_)
    · simp only [Fr.sg_eq_of_par hpar]
      split_ifs <;> first | omega | norm_num
    · simp only [Fr.sg_eq_of_par hpar]
      split_ifs <;> first | omega | norm_num
  rw [Fr.endB_cartan hG hr hO, h]

/-- The degrees of the generators of the chain with the end `x_(r-1)`, for a frame whose first
`n` pairs are odd and whose other pairs are even: the generator `n - 1` is odd. -/
theorem endB_genP {m n : ℕ} (Fr : HypFrame ε G (n + m)) (hG : IsSuperForm ε G)
    (hr : 0 < n + m) {O : ι → K} (hO : Fr.IsUnitVec O) (hn : 1 ≤ n)
    (hpar : ∀ l, Fr.par l = if l < n then 1 else 0) (i : Fin (n + m)) :
    (Fr.endB hG hr hO).genP i = LieSuperalgebraB.parityAt (n + m) (n - 1) i := by
  unfold LieSuperalgebraB.parityAt
  by_cases hi : i.val + 1 < n + m
  · rw [End.genP_of_lt _ hi, hpar, hpar]
    split_ifs <;> first | omega | decide
  · rw [End.genP_of_not_lt _ hi]
    show Fr.par (n + m - 1) = _
    rw [hpar]
    split_ifs <;> first | omega | rfl

/-! ### The end `2 x_(r-1)` -/

section EndC

variable (hG : IsSuperForm ε G) (hr : 0 < r) (hpar : Fr.par (r - 1) = 1)

/-- The end `2 x_(r-1)` of the chain of a frame whose last pair is odd: the operators
`P (r - 1) ∧ P (r - 1)` and `Q (r - 1) ∧ Q (r - 1)`. -/
def endC : Fr.End where
  e := wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.P (r - 1))
  f := wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.Q (r - 1)) (Fr.Q (r - 1))
  p := 0
  τ := Pi.single (r - 1) (-4)
  a := (2 : K) • (LinearMap.proj (r - 1) : (ℕ → K) →ₗ[K] K)
  e_mem := by
    have h := hG.wedge_mem_parityPart (Fr.P_mem (r - 1)) (Fr.P_mem (r - 1))
    rwa [Fr.par_add_self] at h
  f_mem := by
    have h := hG.wedge_mem_parityPart (Fr.Q_mem (r - 1)) (Fr.Q_mem (r - 1))
    rwa [Fr.par_add_self] at h
  superCommutator_e_f := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hG.superCommutator_wedge_wedge (Fr.P_mem (r - 1)) (Fr.P_mem (r - 1)) (Fr.Q_mem (r - 1))
      (Fr.Q_mem (r - 1)), Fr.formPair_P_Q hG, if_pos ⟨rfl, by omega⟩,
      wedge_swap (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.Q (r - 1)),
      Fr.T_single (by omega), D, sg, hpar]
    simp only [exSign_one_one, h11, exSign_zero_left]
    module
  superCommutator_T_e := fun t => by
    rw [Fr.superCommutator_T_wedge hG t (Fr.P_mem (r - 1)) (Fr.P_mem (r - 1))
      (Fr.T_mulVec_P t (by omega)) (Fr.T_mulVec_P t (by omega)), ← two_mul]
    rfl
  superCommutator_T_f := fun t => by
    rw [Fr.superCommutator_T_wedge hG t (Fr.Q_mem (r - 1)) (Fr.Q_mem (r - 1))
      (Fr.T_mulVec_Q hG t (by omega)) (Fr.T_mulVec_Q hG t (by omega)), ← two_mul, mul_neg]
    rfl
  superCommutator_e_F := fun l hl => by
    have h : formPair G (Fr.P (r - 1)) (Fr.Q l) = 0 := by
      rw [Fr.formPair_P_Q hG, if_neg]
      omega
    exact hG.superCommutator_wedge_wedge_eq_zero (Fr.P_mem _) (Fr.P_mem _) (Fr.P_mem _)
      (Fr.Q_mem _) (Fr.formPair_P_P _ _) (Fr.formPair_P_P _ _) h h
  superCommutator_E_f := fun l hl => by
    have h : formPair G (Fr.P l) (Fr.Q (r - 1)) = 0 := by
      rw [Fr.formPair_P_Q hG, if_neg]
      omega
    exact hG.superCommutator_wedge_wedge_eq_zero (Fr.P_mem _) (Fr.Q_mem _) (Fr.Q_mem _)
      (Fr.Q_mem _) (Fr.formPair_Q_Q _ _) h (Fr.formPair_Q_Q _ _) h

variable {N : Submodule K (Matrix ι ι K)}

include hG hpar in
/-- The operators `P i ∧ P j`, from the operator `P (r - 1) ∧ P (r - 1)` of an odd last
vector. -/
theorem wedge_P_P_mem_of_endC (h2 : (2 : K) ≠ 0)
    (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    (hEm : ∀ l, l + 1 < r → Fr.E l ∈ N)
    (he : wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.P (r - 1)) ∈ N)
    (hsc : ∀ X ∈ N, superCommutator (parityPart (R := K) ε)
      (wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.P (r - 1))) X ∈ N)
    {i j : ℕ} (hi : i < r) (hj : j < r) :
    wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.P j) ∈ N := by
  refine Fr.wedge_P_P_mem hG hE (fun j hj => ?_) hi hj
  rcases Nat.lt_or_ge j (r - 1) with hlt | hge
  · have h1 : wedge G (Fr.par (r - 1)) (Fr.par j) (Fr.Q (r - 1)) (Fr.P j) ∈ N :=
      wedge_mem_swap (Fr.wedge_P_Q_mem_of_lt hG hE hEm hlt (by omega))
    have h3 := hsc _ h1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hG.superCommutator_wedge_wedge (Fr.P_mem (r - 1)) (Fr.P_mem (r - 1))
      (Fr.Q_mem (r - 1)) (Fr.P_mem j), Fr.formPair_P_Q hG, if_pos ⟨rfl, by omega⟩,
      Fr.formPair_P_P, sg, hpar] at h3
    simp only [exSign_one_one, h11, exSign_zero_left, mul_zero, zero_smul, sub_zero,
      smul_zero, add_zero] at h3
    rw [hpar]
    have h4 : (-1 : K) • wedge G 1 (Fr.par j) (Fr.P (r - 1)) (Fr.P j) -
        ((-1 : K) * -1) • wedge G 1 (Fr.par j) (Fr.P (r - 1)) (Fr.P j) =
        (-2 : K) • wedge G 1 (Fr.par j) (Fr.P (r - 1)) (Fr.P j) := by
      module
    rw [h4] at h3
    exact (N.smul_mem_iff (neg_ne_zero.2 h2)).1 h3
  · have h : j = r - 1 := by omega
    rw [h]
    exact he

/-- The generators of the chain and of the end `2 x_(r-1)` generate the operators of all the
vectors of the frame. -/
theorem endC_wedge_mem (h2 : (2 : K) ≠ 0) (hN : (Fr.endC hG hr hpar).IsStable N)
    {ix iy : ZMod 2} {x y : ι → K} (hx : x ∈ Fr.vecs ix) (hy : y ∈ Fr.vecs iy) :
    wedge G ix iy x y ∈ N := by
  have he : wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.P (r - 1)) ∈ N :=
    hN.e_mem hr
  have hf : wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.Q (r - 1)) (Fr.Q (r - 1)) ∈ N :=
    hN.f_mem hr
  have hse : ∀ X ∈ N, superCommutator (parityPart (R := K) ε)
      (wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.P (r - 1))) X ∈ N :=
    hN.superCommutator_e_mem hr
  have hsf : ∀ X ∈ N, superCommutator (parityPart (R := K) ε)
      (wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.Q (r - 1)) (Fr.Q (r - 1))) X ∈ N :=
    hN.superCommutator_f_mem hr
  have h4 : (-4 : K) ≠ 0 := by
    have h := mul_ne_zero h2 h2
    norm_num at h
    exact neg_ne_zero.2 h
  have hD : Fr.D (r - 1) ∈ N := by
    have h := hse _ hf
    have h' : superCommutator (parityPart (R := K) ε)
        (wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.P (r - 1)) (Fr.P (r - 1)))
        (wedge G (Fr.par (r - 1)) (Fr.par (r - 1)) (Fr.Q (r - 1)) (Fr.Q (r - 1))) =
          Fr.T (Pi.single (r - 1) (-4)) :=
      (Fr.endC hG hr hpar).superCommutator_e_f
    rw [h', Fr.T_single (by omega)] at h
    exact (N.smul_mem_iff h4).1 h
  exact Fr.wedge_mem_of_mem_vecs hG hN.E_mem hN.F_mem hN.superCommutator_E_mem
    hN.superCommutator_F_mem hD
    (fun i j hi hj => Fr.wedge_P_P_mem_of_endC hG hpar h2 hN.superCommutator_E_mem hN.E_mem
      he hse hi hj)
    (fun i j hi hj => (Fr.swap hG).wedge_P_P_mem_of_endC hG hpar h2
      (Fr.superCommutator_swap_E_mem hG hN.superCommutator_F_mem) (Fr.swap_E_mem hG hN.F_mem)
      hf hsf hi hj) hx hy

/-- For the chain with the end `2 x_(r-1)` over a field with `2 ≠ 0`, the coordinates `genT i` of
the supercommutators of the generators are linearly independent: they are triangular with diagonal
`1, …, 1, -4`. -/
theorem endC_eq_zero_of_genT (h2 : (2 : K) ≠ 0) (v : Fin r → K)
    (hv : ∀ l, l < r → ∑ i, v i * (Fr.endC hG hr hpar).genT i l = 0) : v = 0 := by
  funext i
  refine (Fr.endC hG hr hpar).eq_zero_of_genT_triangular le_rfl (fun i l hli _ hi => ?_)
    (fun i hi => ?_) v hv i i.2
  · by_cases h : i + 1 < r
    · rw [End.genT_of_lt _ h, tE_apply, if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [End.genT_of_not_lt _ h]
      show (Pi.single (r - 1) (-4) : ℕ → K) l = 0
      rw [Pi.single_apply, if_neg (by omega)]
  · by_cases h : i + 1 < r
    · rw [End.genT_of_lt _ h, tE_apply, if_pos rfl, if_neg (by omega), sub_zero]
      exact one_ne_zero
    · rw [End.genT_of_not_lt _ h]
      show (Pi.single (r - 1) (-4) : ℕ → K) i ≠ 0
      rw [Pi.single_apply, if_pos (by omega)]
      have h4 := mul_ne_zero h2 h2
      norm_num at h4
      exact neg_ne_zero.2 h4

/-- For the chain with the end `2 x_(r-1)` over a field with `2 ≠ 0`, a sequence on which the
weights `x_l - x_(l+1)` and `2 x_(r-1)` of all the raising generators vanish has its first `r` terms
zero. -/
theorem endC_eq_zero_of_genA (h2 : (2 : K) ≠ 0) (t : ℕ → K)
    (ht : ∀ j, j < r → (Fr.endC hG hr hpar).genA j t = 0) : ∀ l, l < r → t l = 0 := by
  refine eq_zero_of_chain_eq (fun j hj => ?_) ?_
  · have h := ht j (by omega)
    rw [End.genA_of_lt _ hj] at h
    exact sub_eq_zero.1 h
  · have h := ht (r - 1) (by omega)
    rw [End.genA_of_not_lt _ (by omega)] at h
    have h' : (2 : K) * t (r - 1) = 0 := h
    exact (mul_eq_zero.1 h').resolve_left h2

/-- The matrix of the generators of the chain with the end `2 x_(r-1)` is, up to scalars on the
rows, the Gram matrix of the roots `x_l - x_(l+1)` and `2 x_(r-1)` for the form with
`(x_l, x_l) = sg l`. -/
theorem endC_cartan (i j : Fin r) :
    (Fr.endC hG hr hpar).cartan i j = (if i.val + 1 < r then Fr.sg i else 2) *
      LieSuperalgebraB.chainGram r
        (fun l => if l + 1 < r then Fr.sg l + Fr.sg (l + 1) else -4)
        (fun l => if l + 2 < r then -Fr.sg (l + 1) else 2) i j := by
  have hs := Fr.sg_mul_self i
  have hlast : Fr.sg (r - 1) = -1 := by
    rw [sg, hpar, exSign_one_one]
  unfold LieSuperalgebraB.chainGram End.cartan
  by_cases hi : i.val + 1 < r <;> by_cases hj : j.val + 1 < r
  · rw [End.genA_of_lt _ hj, End.genT_of_lt _ hi, Fr.tE_sub, if_pos hi]
    simp only [Fin.ext_iff, if_pos hi]
    split_ifs <;> first | omega | rfl
  · rw [End.genA_of_not_lt _ hj, End.genT_of_lt _ hi, if_pos hi]
    show (2 : K) * Fr.tE i (r - 1) = _
    rw [tE_apply]
    simp only [Fin.ext_iff]
    have hs' : r - 1 = i.val + 1 → Fr.sg (i + 1) = -1 := fun h => by rw [← h, hlast]
    split_ifs <;> first
      | omega
      | ring1
      | (rw [hs' (by assumption)]; ring1)
  · rw [End.genA_of_lt _ hj, End.genT_of_not_lt _ hi, if_neg hi]
    show (Pi.single (r - 1) (-4) : ℕ → K) j - (Pi.single (r - 1) (-4) : ℕ → K) (j + 1) = _
    rw [Pi.single_apply, Pi.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first
      | omega
      | ring1
  · rw [End.genA_of_not_lt _ hj, End.genT_of_not_lt _ hi, if_neg hi]
    show (2 : K) * (Pi.single (r - 1) (-4) : ℕ → K) (r - 1) = _
    have hij : i = j := Fin.ext (by omega)
    rw [Pi.single_eq_same, if_pos hij]
    dsimp only
    rw [if_neg hi]

end EndC

omit [DecidableEq ι] in
/-- The signs of a frame whose first `m` pairs are even and whose other pairs are odd: `sg l = 1`
for `l < m` and `sg l = -1` otherwise. -/
theorem sg_eq_of_par' {m : ℕ} (hpar : ∀ l, Fr.par l = if l < m then 0 else 1) (l : ℕ) :
    Fr.sg l = if l < m then 1 else -1 := by
  rw [sg, hpar]
  split_ifs <;> simp

/-- For a frame of rank `n + 1` whose first pair is even and whose other pairs are odd, the
matrix of the generators of the chain with the end `2 x_(r-1)` is the Gram matrix of the simple
roots of `osp(2 | 2n)` up to scalars on the rows. -/
theorem endC_cartan_eq_gramC {n : ℕ} (Fr : HypFrame ε G (n + 1)) (hG : IsSuperForm ε G)
    (hn : 1 ≤ n) (hpar : ∀ l, Fr.par l = if l < 1 then 0 else 1)
    (hlast : Fr.par (n + 1 - 1) = 1) (i j : Fin (n + 1)) :
    (Fr.endC hG (Nat.succ_pos n) hlast).cartan i j =
      (if i.val + 1 < n + 1 then Fr.sg i else 2) * LieSuperalgebraB.gramC K n i j := by
  have h : LieSuperalgebraB.chainGram (n + 1)
      (fun l => if l + 1 < n + 1 then Fr.sg l + Fr.sg (l + 1) else -4)
      (fun l => if l + 2 < n + 1 then -Fr.sg (l + 1) else 2) = LieSuperalgebraB.gramC K n := by
    refine LieSuperalgebraB.chainGram_congr (fun l hl => ?_) (fun l hl => ?_)
    · simp only [Fr.sg_eq_of_par' hpar]
      split_ifs <;> first | omega | norm_num
    · simp only [Fr.sg_eq_of_par' hpar]
      split_ifs <;> first | omega | norm_num
  rw [Fr.endC_cartan hG (Nat.succ_pos n) hlast, h]

/-- The degrees of the generators of the chain with the end `2 x_(r-1)`, for a frame whose first
pair is even and whose other pairs are odd: the generator `0` is odd. -/
theorem endC_genP {n : ℕ} (Fr : HypFrame ε G (n + 1)) (hG : IsSuperForm ε G)
    (hn : 1 ≤ n) (hpar : ∀ l, Fr.par l = if l < 1 then 0 else 1)
    (hlast : Fr.par (n + 1 - 1) = 1) (i : Fin (n + 1)) :
    (Fr.endC hG (Nat.succ_pos n) hlast).genP i = LieSuperalgebraB.parityAt (n + 1) 0 i := by
  unfold LieSuperalgebraB.parityAt
  by_cases hi : i.val + 1 < n + 1
  · rw [End.genP_of_lt _ hi, hpar, hpar]
    split_ifs <;> first | omega | decide
  · rw [End.genP_of_not_lt _ hi]
    show (0 : ZMod 2) = _
    rw [if_neg (by omega)]

/-! ### The end `x_(r-2) + x_(r-1)` -/

section EndD

variable (hG : IsSuperForm ε G) (hr : 2 ≤ r) (hpar1 : Fr.par (r - 1) = 0)
  (hpar2 : Fr.par (r - 2) = 0)

/-- The end `x_(r-2) + x_(r-1)` of the chain of a frame whose last two pairs are even: the
operators `P (r - 2) ∧ P (r - 1)` and `Q (r - 2) ∧ Q (r - 1)`. -/
def endD : Fr.End where
  e := wedge G (Fr.par (r - 2)) (Fr.par (r - 1)) (Fr.P (r - 2)) (Fr.P (r - 1))
  f := wedge G (Fr.par (r - 2)) (Fr.par (r - 1)) (Fr.Q (r - 2)) (Fr.Q (r - 1))
  p := 0
  τ := Pi.single (r - 2) (-1) + Pi.single (r - 1) (-1)
  a := (LinearMap.proj (r - 2) : (ℕ → K) →ₗ[K] K) + LinearMap.proj (r - 1)
  e_mem := by
    have h := hG.wedge_mem_parityPart (Fr.P_mem (r - 2)) (Fr.P_mem (r - 1))
    have hp : Fr.par (r - 2) + Fr.par (r - 1) = 0 := by rw [hpar1, hpar2, add_zero]
    rwa [hp] at h
  f_mem := by
    have h := hG.wedge_mem_parityPart (Fr.Q_mem (r - 2)) (Fr.Q_mem (r - 1))
    have hp : Fr.par (r - 2) + Fr.par (r - 1) = 0 := by rw [hpar1, hpar2, add_zero]
    rwa [hp] at h
  superCommutator_e_f := by
    have e1 : formPair G (Fr.P (r - 1)) (Fr.Q (r - 2)) = 0 := by
      rw [Fr.formPair_P_Q hG, if_neg]
      omega
    have e2 : formPair G (Fr.P (r - 2)) (Fr.Q (r - 1)) = 0 := by
      rw [Fr.formPair_P_Q hG, if_neg]
      omega
    have e3 : formPair G (Fr.P (r - 2)) (Fr.Q (r - 2)) = 1 := by
      rw [Fr.formPair_P_Q hG, if_pos ⟨rfl, by omega⟩, sg, hpar2, exSign_zero_left]
    have e4 : formPair G (Fr.P (r - 1)) (Fr.Q (r - 1)) = 1 := by
      rw [Fr.formPair_P_Q hG, if_pos ⟨rfl, by omega⟩, sg, hpar1, exSign_zero_left]
    rw [hG.superCommutator_wedge_wedge (Fr.P_mem (r - 2)) (Fr.P_mem (r - 1)) (Fr.Q_mem (r - 2))
      (Fr.Q_mem (r - 1)), e1, e2, e3, e4, T_add, Fr.T_single (by omega), Fr.T_single (by omega),
      D, D, wedge_swap (Fr.par (r - 2)) (Fr.par (r - 2)) (Fr.P (r - 2)) (Fr.Q (r - 2)),
      hpar1, hpar2]
    simp only [exSign_zero_left, add_zero]
    module
  superCommutator_T_e := fun t => by
    rw [Fr.superCommutator_T_wedge hG t (Fr.P_mem (r - 2)) (Fr.P_mem (r - 1))
      (Fr.T_mulVec_P t (by omega)) (Fr.T_mulVec_P t (by omega))]
    simp only [LinearMap.add_apply, LinearMap.proj_apply]
  superCommutator_T_f := fun t => by
    rw [Fr.superCommutator_T_wedge hG t (Fr.Q_mem (r - 2)) (Fr.Q_mem (r - 1))
      (Fr.T_mulVec_Q hG t (by omega)) (Fr.T_mulVec_Q hG t (by omega)), ← neg_add]
    simp only [LinearMap.add_apply, LinearMap.proj_apply]
  superCommutator_e_F := fun l hl => by
    have e1 : formPair G (Fr.P (r - 1)) (Fr.Q l) = 0 := by
      rw [Fr.formPair_P_Q hG, if_neg]
      omega
    by_cases hl2 : l = r - 2
    · have h21 : l + 1 = r - 1 := by omega
      rw [F, hG.superCommutator_wedge_wedge (Fr.P_mem (r - 2)) (Fr.P_mem (r - 1))
        (Fr.P_mem (l + 1)) (Fr.Q_mem l), e1, Fr.formPair_P_P, Fr.formPair_P_P, h21, hpar1,
        wedge_self_zero]
      simp only [mul_zero, zero_smul, sub_zero, smul_zero, add_zero]
    · refine hG.superCommutator_wedge_wedge_eq_zero (Fr.P_mem _) (Fr.P_mem _) (Fr.P_mem _)
        (Fr.Q_mem _) (Fr.formPair_P_P _ _) (Fr.formPair_P_P _ _) e1 ?_
      rw [Fr.formPair_P_Q hG, if_neg]
      omega
  superCommutator_E_f := fun l hl => by
    have e1 : formPair G (Fr.P l) (Fr.Q (r - 1)) = 0 := by
      rw [Fr.formPair_P_Q hG, if_neg]
      omega
    by_cases hl2 : l = r - 2
    · have h21 : l + 1 = r - 1 := by omega
      rw [E, hG.superCommutator_wedge_wedge (Fr.P_mem l) (Fr.Q_mem (l + 1))
        (Fr.Q_mem (r - 2)) (Fr.Q_mem (r - 1)), e1, Fr.formPair_Q_Q, Fr.formPair_Q_Q, h21, hpar1,
        wedge_self_zero]
      simp only [mul_zero, zero_smul, sub_zero, smul_zero, add_zero]
    · refine hG.superCommutator_wedge_wedge_eq_zero (Fr.P_mem _) (Fr.Q_mem _) (Fr.Q_mem _)
        (Fr.Q_mem _) (Fr.formPair_Q_Q _ _) ?_ (Fr.formPair_Q_Q _ _) e1
      rw [Fr.formPair_P_Q hG, if_neg]
      omega

variable {N : Submodule K (Matrix ι ι K)}

include hG hpar1 in
/-- The operators `P i ∧ P j`, from the operator `P (r - 2) ∧ P (r - 1)` of two even last
vectors. -/
theorem wedge_P_P_mem_of_endD
    (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    (he : wedge G (Fr.par (r - 2)) (Fr.par (r - 1)) (Fr.P (r - 2)) (Fr.P (r - 1)) ∈ N)
    {i j : ℕ} (hi : i < r) (hj : j < r) :
    wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.P j) ∈ N := by
  refine Fr.wedge_P_P_mem hG hE (fun j hj => ?_) hi hj
  rcases Nat.lt_or_ge j (r - 1) with hlt | hge
  · obtain ⟨k, hk⟩ : ∃ k, r - 2 = j + k := ⟨r - 2 - j, by omega⟩
    rw [hk] at he
    refine wedge_mem_swap (Fr.wedge_P_mem_of_add hG hE (Fr.P_mem (r - 1)) k j (by omega)
      (fun l h1 h2 => ⟨?_, Fr.formPair_P_P _ _⟩) he)
    rw [Fr.formPair_Q_P, if_neg]
    omega
  · have h : j = r - 1 := by omega
    rw [h, hpar1, wedge_self_zero]
    exact N.zero_mem

/-- The generators of the chain and of the end `x_(r-2) + x_(r-1)` generate the operators of all
the vectors of the frame. -/
theorem endD_wedge_mem (h2 : (2 : K) ≠ 0) (hN : (Fr.endD hG hr hpar1 hpar2).IsStable N)
    {ix iy : ZMod 2} {x y : ι → K} (hx : x ∈ Fr.vecs ix) (hy : y ∈ Fr.vecs iy) :
    wedge G ix iy x y ∈ N := by
  have hr0 : 0 < r := by omega
  have he : wedge G (Fr.par (r - 2)) (Fr.par (r - 1)) (Fr.P (r - 2)) (Fr.P (r - 1)) ∈ N :=
    hN.e_mem hr0
  have hf : wedge G (Fr.par (r - 2)) (Fr.par (r - 1)) (Fr.Q (r - 2)) (Fr.Q (r - 1)) ∈ N :=
    hN.f_mem hr0
  have hD : Fr.D (r - 1) ∈ N := by
    have h := hN.superCommutator_e_mem hr0 _ (hN.f_mem hr0)
    rw [(Fr.endD hG hr hpar1 hpar2).superCommutator_e_f] at h
    have h' : Fr.T (Pi.single (r - 2) (-1) + Pi.single (r - 1) (-1)) ∈ N := h
    rw [T_add, Fr.T_single (by omega), Fr.T_single (by omega)] at h'
    have h3 := hN.superCommutator_E_mem (r - 2) (by omega) _ (hN.F_mem (r - 2) (by omega))
    have h21 : r - 2 + 1 = r - 1 := by omega
    rw [Fr.superCommutator_E_F hG (by omega), Fr.T_tE (by omega), h21, sg, sg, hpar1, hpar2,
      exSign_zero_left, mul_one, one_smul] at h3
    have h4 := N.add_mem h' h3
    have h5 : (-1 : K) • Fr.D (r - 2) + (-1 : K) • Fr.D (r - 1) +
        (Fr.D (r - 2) - Fr.D (r - 1)) = (-2 : K) • Fr.D (r - 1) := by
      module
    rw [h5] at h4
    exact (N.smul_mem_iff (neg_ne_zero.2 h2)).1 h4
  exact Fr.wedge_mem_of_mem_vecs hG hN.E_mem hN.F_mem hN.superCommutator_E_mem
    hN.superCommutator_F_mem hD
    (fun i j hi hj => Fr.wedge_P_P_mem_of_endD hG hpar1 hN.superCommutator_E_mem he hi hj)
    (fun i j hi hj => (Fr.swap hG).wedge_P_P_mem_of_endD hG hpar1
      (Fr.superCommutator_swap_E_mem hG hN.superCommutator_F_mem) hf hi hj) hx hy

/-- For the chain with the end `x_(r-2) + x_(r-1)` over a field with `2 ≠ 0`, the coordinates
`genT i` of the supercommutators of the generators are linearly independent: they are triangular
before the place `r - 2`, and the last two have the block `1, -1; -1, -1` of determinant `-2` at the
places `r - 2`, `r - 1`. -/
theorem endD_eq_zero_of_genT (h2 : (2 : K) ≠ 0) (v : Fin r → K)
    (hv : ∀ l, l < r → ∑ i, v i * (Fr.endD hG hr hpar1 hpar2).genT i l = 0) : v = 0 := by
  have h21 : r - 2 + 1 = r - 1 := by omega
  have hne : r - 2 ≠ r - 1 := by omega
  have key := (Fr.endD hG hr hpar1 hpar2).eq_zero_of_genT_triangular (Nat.sub_le r 2)
    (fun i l hli hl hi => ?_) (fun i hi => ?_) v hv
  · have e1 : (Fr.endD hG hr hpar1 hpar2).genT (r - 2) (r - 2) = 1 := by
      rw [End.genT_of_lt _ (by omega), tE_apply, if_pos rfl, if_neg (by omega), sub_zero]
    have e2 : (Fr.endD hG hr hpar1 hpar2).genT (r - 1) (r - 2) = -1 := by
      rw [End.genT_of_not_lt _ (by omega)]
      show (Pi.single (r - 2) (-1) + Pi.single (r - 1) (-1) : ℕ → K) (r - 2) = -1
      simp [hne]
    have e3 : (Fr.endD hG hr hpar1 hpar2).genT (r - 2) (r - 1) = -1 := by
      rw [End.genT_of_lt _ (by omega), tE_apply, if_neg (by omega), if_pos h21.symm, h21, sg, sg,
        hpar1, hpar2, exSign_zero_left, mul_one, zero_sub]
    have e4 : (Fr.endD hG hr hpar1 hpar2).genT (r - 1) (r - 1) = -1 := by
      rw [End.genT_of_not_lt _ (by omega)]
      show (Pi.single (r - 2) (-1) + Pi.single (r - 1) (-1) : ℕ → K) (r - 1) = -1
      simp [hne.symm]
    have hsum : ∀ l, l < r → v ⟨r - 2, by omega⟩ *
        (Fr.endD hG hr hpar1 hpar2).genT (r - 2) l + v ⟨r - 1, by omega⟩ *
        (Fr.endD hG hr hpar1 hpar2).genT (r - 1) l = 0 := by
      intro l hl
      rw [← hv l hl]
      symm
      refine Fintype.sum_eq_add (⟨r - 2, by omega⟩ : Fin r) ⟨r - 1, by omega⟩
        (fun h => hne (Fin.ext_iff.1 h)) fun x hx => ?_
      have hx2 : x.val < r - 2 := by
        have h1 : x.val ≠ r - 2 := fun h => hx.1 (Fin.ext h)
        have h2 : x.val ≠ r - 1 := fun h => hx.2 (Fin.ext h)
        omega
      have h3 : v x = 0 := key x.val hx2
      rw [h3, zero_mul]
    have ha := hsum (r - 2) (by omega)
    have hb := hsum (r - 1) (by omega)
    rw [e1, e2] at ha
    rw [e3, e4] at hb
    have hv1 : v ⟨r - 1, by omega⟩ = 0 := by
      have h : (2 : K) * v ⟨r - 1, by omega⟩ = 0 := by linear_combination -ha - hb
      exact (mul_eq_zero.1 h).resolve_left h2
    have hv2 : v ⟨r - 2, by omega⟩ = 0 := by linear_combination ha + hv1
    funext i
    by_cases hi1 : i.val = r - 1
    · have h : i = ⟨r - 1, by omega⟩ := Fin.ext hi1
      rw [h, hv1]
      rfl
    · by_cases hi2 : i.val = r - 2
      · have h : i = ⟨r - 2, by omega⟩ := Fin.ext hi2
        rw [h, hv2]
        rfl
      · exact key i.val (by omega)
  · by_cases h : i + 1 < r
    · rw [End.genT_of_lt _ h, tE_apply, if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [End.genT_of_not_lt _ h]
      show (Pi.single (r - 2) (-1) + Pi.single (r - 1) (-1) : ℕ → K) l = 0
      rw [Pi.add_apply, Pi.single_apply, Pi.single_apply, if_neg (by omega), if_neg (by omega),
        add_zero]
  · rw [End.genT_of_lt _ (by omega), tE_apply, if_pos rfl, if_neg (by omega), sub_zero]
    exact one_ne_zero

/-- For the chain with the end `x_(r-2) + x_(r-1)` over a field with `2 ≠ 0`, a sequence on which
the weights `x_l - x_(l+1)` and `x_(r-2) + x_(r-1)` of all the raising generators vanish has its
first `r` terms zero. -/
theorem endD_eq_zero_of_genA (h2 : (2 : K) ≠ 0) (t : ℕ → K)
    (ht : ∀ j, j < r → (Fr.endD hG hr hpar1 hpar2).genA j t = 0) :
    ∀ l, l < r → t l = 0 := by
  have hch : ∀ j, j + 1 < r → t j = t (j + 1) := fun j hj => by
    have h := ht j (by omega)
    rw [End.genA_of_lt _ hj] at h
    exact sub_eq_zero.1 h
  refine eq_zero_of_chain_eq hch ?_
  have h := ht (r - 1) (by omega)
  rw [End.genA_of_not_lt _ (by omega)] at h
  have h' : t (r - 2) + t (r - 1) = 0 := h
  have h21 : r - 2 + 1 = r - 1 := by omega
  have h3 := hch (r - 2) (by omega)
  rw [h21] at h3
  have h4 : (2 : K) * t (r - 1) = 0 := by linear_combination h' - h3
  exact (mul_eq_zero.1 h4).resolve_left h2

end EndD

omit [DecidableEq ι] in
/-- The coordinates of the supercommutator of the operators of the end `x_(r-2) + x_(r-1)`. -/
theorem endD_tau_apply (r l : ℕ) :
    (Pi.single (r - 2) (-1) + Pi.single (r - 1) (-1) : ℕ → K) l =
      (if l = r - 2 then -1 else 0) + if l = r - 1 then -1 else 0 := by
  rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]

section GramD

variable {m n : ℕ} (Fr : HypFrame ε G (n + m)) (hG : IsSuperForm ε G) (hm : 2 ≤ m)
  (hpar : ∀ l, Fr.par l = if l < n then 1 else 0) (hpar1 : Fr.par (n + m - 1) = 0)
  (hpar2 : Fr.par (n + m - 2) = 0) (i j : Fin (n + m))

include hpar in
/-- For a frame of rank `n + m` whose first `n` pairs are odd and whose other pairs are even, the
entry `i`, `j` of the matrix of the generators of the chain with the end `x_(r-2) + x_(r-1)`, for
`i` and `j` in the chain, is `sg i` times the entry of `gramD`. -/
theorem endD_cartan_aux1 (hi : i.val + 1 < n + m) (hj : j.val + 1 < n + m) :
    (Fr.endD hG (le_trans hm (Nat.le_add_left m n)) hpar1 hpar2).cartan i j =
      Fr.sg i * LieSuperalgebraB.gramD K m n i j := by
  unfold LieSuperalgebraB.gramD End.cartan
  rw [End.genA_of_lt _ hj, End.genT_of_lt _ hi, Fr.tE_sub]
  simp only [Fr.sg_eq_of_par hpar, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

include hpar in
/-- For a frame of rank `n + m` whose first `n` pairs are odd and whose other pairs are even, the
entry `i`, `j` of the matrix of the generators of the chain with the end `x_(r-2) + x_(r-1)`, for
`i` in the chain and `j` the end, is `sg i` times the entry of `gramD`. -/
theorem endD_cartan_aux2 (hi : i.val + 1 < n + m) (hj : ¬j.val + 1 < n + m) :
    (Fr.endD hG (le_trans hm (Nat.le_add_left m n)) hpar1 hpar2).cartan i j =
      Fr.sg i * LieSuperalgebraB.gramD K m n i j := by
  have hg : LieSuperalgebraB.gramD K m n i j = if i.val + 3 = n + m then -1 else 0 := by
    unfold LieSuperalgebraB.gramD
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | rfl
  have ha : n ≤ i.val → Fr.sg i = 1 := fun h => by
    rw [Fr.sg_eq_of_par hpar, if_neg (by omega)]
  have hb : n ≤ i.val + 1 → Fr.sg (i + 1) = 1 := fun h => by
    rw [Fr.sg_eq_of_par hpar, if_neg (by omega)]
  unfold End.cartan
  rw [End.genA_of_not_lt _ hj, End.genT_of_lt _ hi, hg]
  show Fr.tE i (n + m - 2) + Fr.tE i (n + m - 1) = _
  rw [tE_apply, tE_apply]
  split_ifs <;> first
    | omega
    | ring1
    | (rw [ha (by omega), hb (by omega)]; ring1)
    | (rw [hb (by omega)]; ring1)

include hm in
/-- For a frame of rank `n + m` with `2 ≤ m`, the entry `i`, `j` of the matrix of the generators of
the chain with the end `x_(r-2) + x_(r-1)`, for `i` the end and `j` in the chain, is minus the entry
of `gramD`. -/
theorem endD_cartan_aux3 (hi : ¬i.val + 1 < n + m) (hj : j.val + 1 < n + m) :
    (Fr.endD hG (le_trans hm (Nat.le_add_left m n)) hpar1 hpar2).cartan i j =
      -1 * LieSuperalgebraB.gramD K m n i j := by
  have hg : LieSuperalgebraB.gramD K m n i j = if j.val + 3 = n + m then -1 else 0 := by
    unfold LieSuperalgebraB.gramD
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | rfl
  unfold End.cartan
  rw [End.genA_of_lt _ hj, End.genT_of_not_lt _ hi, hg]
  show (Pi.single (n + m - 2) (-1) + Pi.single (n + m - 1) (-1) : ℕ → K) j -
    (Pi.single (n + m - 2) (-1) + Pi.single (n + m - 1) (-1) : ℕ → K) (j + 1) = _
  rw [endD_tau_apply, endD_tau_apply]
  split_ifs <;> first | omega | norm_num

include hm in
/-- For a frame of rank `n + m` with `2 ≤ m`, the diagonal entry at the end of the matrix of the
generators of the chain with the end `x_(r-2) + x_(r-1)` is minus the entry of `gramD`, that is
`-2`. -/
theorem endD_cartan_aux4 (hi : ¬i.val + 1 < n + m) (hj : ¬j.val + 1 < n + m) :
    (Fr.endD hG (le_trans hm (Nat.le_add_left m n)) hpar1 hpar2).cartan i j =
      -1 * LieSuperalgebraB.gramD K m n i j := by
  have hg : LieSuperalgebraB.gramD K m n i j = 2 := by
    unfold LieSuperalgebraB.gramD
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | rfl
  unfold End.cartan
  rw [End.genA_of_not_lt _ hj, End.genT_of_not_lt _ hi, hg]
  show (Pi.single (n + m - 2) (-1) + Pi.single (n + m - 1) (-1) : ℕ → K) (n + m - 2) +
    (Pi.single (n + m - 2) (-1) + Pi.single (n + m - 1) (-1) : ℕ → K) (n + m - 1) = _
  rw [endD_tau_apply, endD_tau_apply]
  split_ifs <;> first | omega | norm_num

include hpar in
/-- For a frame of rank `n + m`, `m ≥ 2`, whose first `n` pairs are odd and whose last `m` pairs
are even, the matrix of the generators of the chain with the end `x_(r-2) + x_(r-1)` is the Gram
matrix of the simple roots of `osp(2m | 2n)` up to signs of the rows. -/
theorem endD_cartan_eq_gramD :
    (Fr.endD hG (le_trans hm (Nat.le_add_left m n)) hpar1 hpar2).cartan i j =
      (if i.val + 1 < n + m then Fr.sg i else -1) * LieSuperalgebraB.gramD K m n i j := by
  by_cases hi : i.val + 1 < n + m <;> by_cases hj : j.val + 1 < n + m
  · rw [if_pos hi]
    exact Fr.endD_cartan_aux1 hG hm hpar hpar1 hpar2 i j hi hj
  · rw [if_pos hi]
    exact Fr.endD_cartan_aux2 hG hm hpar hpar1 hpar2 i j hi hj
  · rw [if_neg hi]
    exact Fr.endD_cartan_aux3 hG hm hpar1 hpar2 i j hi hj
  · rw [if_neg hi]
    exact Fr.endD_cartan_aux4 hG hm hpar1 hpar2 i j hi hj

end GramD

/-- The degrees of the generators of the chain with the end `x_(r-2) + x_(r-1)`, for a frame
whose first `n` pairs are odd and whose other pairs are even: the generator `n - 1` is odd. -/
theorem endD_genP {m n : ℕ} (Fr : HypFrame ε G (n + m)) (hG : IsSuperForm ε G)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hpar : ∀ l, Fr.par l = if l < n then 1 else 0)
    (hpar1 : Fr.par (n + m - 1) = 0) (hpar2 : Fr.par (n + m - 2) = 0) (i : Fin (n + m)) :
    (Fr.endD hG (le_trans hm (Nat.le_add_left m n)) hpar1 hpar2).genP i =
      LieSuperalgebraB.parityAt (n + m) (n - 1) i := by
  unfold LieSuperalgebraB.parityAt
  by_cases hi : i.val + 1 < n + m
  · rw [End.genP_of_lt _ hi, hpar, hpar]
    split_ifs <;> first | omega | decide
  · rw [End.genP_of_not_lt _ hi]
    show (0 : ZMod 2) = _
    rw [if_neg (by omega)]

end HypFrame

end LieSuper
