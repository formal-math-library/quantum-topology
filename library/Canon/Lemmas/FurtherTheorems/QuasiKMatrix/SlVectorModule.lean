/-
The vector representation of quantum `sl_(n + 1)` as an object of `O_int`.
-/
import Canon.Lemmas.QuantumGroup.GlVectorRep
import Canon.Lemmas.QuantumGroup.KMatrix.Braid
import Canon.Lemmas.QuantumGroup.RepFd.QuasiLegs

/-!
# The vector representation of quantum `sl_(n + 1)`

The representation of `U_q(sl_(n + 1))` on `k ^ (n + 1)` is an object of `O_int`: `E_i` maps the
basis vector `e_(i + 1)` to `e_i` and `F_i` maps `e_i` to `e_(i + 1)`.

## Main definitions

* `FurtherTheorems.SlVectorModule.slVector k n q`: this object.
* `FurtherTheorems.SlVectorModule.basisVector k n q a`: the basis vector `e_a`.

## Main results

* `FurtherTheorems.SlVectorModule.braidOp_basisVector`: Lusztig's operators `T_i` on the basis.
-/

universe u

namespace FurtherTheorems.SlVectorModule

open QuantumGroup QuantumGroup.OIntRep

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ}

/-- The coordinates of the weight of the basis vector `e_a`. -/
def vectorWeight (a : Fin (n + 1)) (i : Fin n) : ℤ :=
  (if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0

/-- The entry of an element of the root lattice in `ℤ ^ (n + 1)`. -/
theorem rootSum_apply (μ : Fin n →₀ ℤ) (a : Fin (n + 1)) :
    Uq.rootSum (glLattice (n + 1)) μ a = (CartanDatum.typeA n).weight (vectorWeight a) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, map_add]
  | single i m =>
    have h : Uq.rootSum (glLattice (n + 1)) (Finsupp.single i m) =
        m • (glLattice (n + 1)).root i := by
      simp [Uq.rootSum]
    have hr : (glLattice (n + 1)).root i a = (Pi.single i.castSucc 1 : Fin (n + 1) → ℤ) a -
        (Pi.single i.succ 1 : Fin (n + 1) → ℤ) a := rfl
    rw [h, Pi.smul_apply, hr]
    simp [CartanDatum.weight, vectorWeight, CartanDatum.typeA, CartanDatum.ofSymm, Pi.single_apply]

variable [Fact (CartanDatum.typeA n).IsFiniteType] [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

variable (k n q) in
/-- The action of `U_q(sl_(n + 1))` on `k ^ (n + 1)`. -/
noncomputable def vectorRho : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
    Module.End k (Fin (n + 1) → k) :=
  (glVectorRep q (n + 1) (hq.out 2 two_ne_zero)).comp (Uq.ofRootLattice q (glLattice (n + 1)))

omit [Fact (CartanDatum.typeA n).IsFiniteType] in
/-- The torus on the multiples of the basis vectors. -/
theorem vectorRho_K_single (μ : Fin n →₀ ℤ) (a : Fin (n + 1)) (c : k) :
    vectorRho k n q (Uq.K k q _ μ) (Pi.single a c) =
      ((q ^ (CartanDatum.typeA n).weight (vectorWeight a) μ : kˣ) : k) • Pi.single a c := by
  have h : Uq.ofRootLattice q (glLattice (n + 1))
      (Uq.K k q (RootDatum.rootLattice (glCartan (n + 1))) μ) = _ := Uq.ofRootLattice_K q _ μ
  rw [← rootSum_apply]
  refine (LinearMap.congr_fun (congrArg (glVectorRep q (n + 1) (hq.out 2 two_ne_zero)) h) _).trans
    ?_
  funext b
  rcases eq_or_ne b a with rfl | h
  · simp [glVectorRep, Uq.lift_K, Matrix.mulVec_diagonal]
  · simp [glVectorRep, Uq.lift_K, Matrix.mulVec_diagonal, h]

variable (k n q) in
/-- The vector representation of `U_q(sl_(n + 1))` on `k ^ (n + 1)`, an object of `O_int`. -/
noncomputable def slVector : OIntRep (CartanDatum.typeA n) q where
  V := Fin (n + 1) → k
  ρ := vectorRho k n q
  iSup_weightSpace := eq_top_iff.2 fun v _ => by
    rw [← Finset.univ_sum_single (v : Fin (n + 1) → k)]
    exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem (vectorWeight a)
      fun μ => vectorRho_K_single μ a _
  finiteDimensional := inferInstanceAs (FiniteDimensional k (Fin (n + 1) → k))

variable (k n q) in
/-- The basis vector `e_a` of the vector representation. -/
noncomputable def basisVector (a : Fin (n + 1)) : (slVector k n q).V :=
  (Pi.single a 1 : Fin (n + 1) → k)

/-- `e_a` is a weight vector. -/
theorem basisVector_mem (a : Fin (n + 1)) :
    basisVector k n q a ∈ (slVector k n q).weightPiece (vectorWeight a) :=
  fun μ => vectorRho_K_single μ a 1

/-- The basis vectors are linearly independent. -/
theorem linearIndependent_basisVector : LinearIndependent k (basisVector k n q) :=
  Pi.linearIndependent_single_one (Fin (n + 1)) k

/-- `E_i` maps `e_(i + 1)` to `e_i` and the other basis vectors to `0`. -/
theorem E_basisVector (i : Fin n) (a : Fin (n + 1)) :
    (slVector k n q).ρ (Uq.E k q _ i) (basisVector k n q a) =
      if a = i.succ then basisVector k n q i.castSucc else 0 := by
  have h : Uq.ofRootLattice q (glLattice (n + 1))
      (Uq.E k q (RootDatum.rootLattice (glCartan (n + 1))) i) = _ := Uq.ofRootLattice_E q _ i
  refine (LinearMap.congr_fun (congrArg (glVectorRep q (n + 1) (hq.out 2 two_ne_zero)) h)
    (Pi.single a 1)).trans ((GlVectorRep.vector_E (N := n + 1) (hq.out 2 two_ne_zero) i _).trans ?_)
  split_ifs with h
  · subst h
    exact congrArg (Pi.single (M := fun _ => k) i.castSucc) (Pi.single_eq_same i.succ 1)
  · exact (congrArg (Pi.single (M := fun _ => k) i.castSucc)
      (Pi.single_eq_of_ne (Ne.symm h) 1)).trans (Pi.single_zero _)

/-- `F_i` maps `e_i` to `e_(i + 1)` and the other basis vectors to `0`. -/
theorem F_basisVector (i : Fin n) (a : Fin (n + 1)) :
    (slVector k n q).ρ (Uq.F k q _ i) (basisVector k n q a) =
      if a = i.castSucc then basisVector k n q i.succ else 0 := by
  have h : Uq.ofRootLattice q (glLattice (n + 1))
      (Uq.F k q (RootDatum.rootLattice (glCartan (n + 1))) i) = _ := Uq.ofRootLattice_F q _ i
  refine (LinearMap.congr_fun (congrArg (glVectorRep q (n + 1) (hq.out 2 two_ne_zero)) h)
    (Pi.single a 1)).trans ((GlVectorRep.vector_F (N := n + 1) (hq.out 2 two_ne_zero) i _).trans ?_)
  split_ifs with h
  · subst h
    exact congrArg (Pi.single (M := fun _ => k) i.succ) (Pi.single_eq_same i.castSucc 1)
  · exact (congrArg (Pi.single (M := fun _ => k) i.succ)
      (Pi.single_eq_of_ne (Ne.symm h) 1)).trans (Pi.single_zero _)

/-- `K_i ^ m` multiplies `e_a` by a power of `q`. -/
theorem K_basisVector (i : Fin n) (m : ℤ) (a : Fin (n + 1)) :
    (slVector k n q).ρ (Uq.K k q _ (.single i m)) (basisVector k n q a) =
      ((q ^ (m * vectorWeight a i) : kˣ) : k) • basisVector k n q a := by
  refine (vectorRho_K_single _ a 1).trans ?_
  have h : (CartanDatum.typeA n).weight (vectorWeight a) (.single i m) = m * vectorWeight a i := by
    simp [CartanDatum.weight, CartanDatum.typeA, CartanDatum.ofSymm]
  rw [h]
  rfl

/-- The element of `𝒰` given by `E_i` maps `e_(i + 1)` to `e_i` and the other basis vectors to
`0`. -/
theorem ofUq_E_basisVector (i : Fin n) (a : Fin (n + 1)) :
    (ofUq (CartanDatum.typeA n) q (Uq.E k q _ i)).1 (slVector k n q) (basisVector k n q a) =
      if a = i.succ then basisVector k n q i.castSucc else 0 :=
  E_basisVector i a

/-- The element of `𝒰` given by `F_i` maps `e_i` to `e_(i + 1)` and the other basis vectors to
`0`. -/
theorem ofUq_F_basisVector (i : Fin n) (a : Fin (n + 1)) :
    (ofUq (CartanDatum.typeA n) q (Uq.F k q _ i)).1 (slVector k n q) (basisVector k n q a) =
      if a = i.castSucc then basisVector k n q i.succ else 0 :=
  F_basisVector i a

/-- The element of `𝒰` given by `K_i ^ m` multiplies `e_a` by a power of `q`. -/
theorem ofUq_K_basisVector (i : Fin n) (m : ℤ) (a : Fin (n + 1)) :
    (ofUq (CartanDatum.typeA n) q (Uq.K k q _ (.single i m))).1 (slVector k n q)
        (basisVector k n q a) =
      ((q ^ (m * vectorWeight a i) : kˣ) : k) • basisVector k n q a :=
  K_basisVector i m a

/-- Lusztig's operator `T_i` on the vector representation: `e_i ↦ -q e_(i + 1)`,
`e_(i + 1) ↦ e_i`, and the other basis vectors are fixed. -/
theorem braidOp_basisVector (i : Fin n) (a : Fin (n + 1)) :
    braidOp (slVector k n q) i (basisVector k n q a) =
      if a = i.castSucc then (-(q : k)) • basisVector k n q i.succ
      else if a = i.succ then basisVector k n q i.castSucc
      else basisVector k n q a := by
  have hM := (slVector k n q).finiteDimensional
  have h := isSl2WeightModule (slVector k n q) i
  have hd : ((q ^ (CartanDatum.typeA n).d i : kˣ) : k) = q := by
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
  have hK : ∀ (b : Fin (n + 1)) (m : ℕ), vectorWeight b i = m →
      (slVector k n q).ρ (Uq.K k q _ (Finsupp.single i 1)) (basisVector k n q b) =
        ((q ^ (CartanDatum.typeA n).d i : kˣ) : k) ^ (m : ℤ) • basisVector k n q b :=
    fun b m hb => by rw [K_single_apply (basisVector_mem b), hb]
  have hne : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
  have h1 : vectorWeight i.castSucc i = (1 : ℕ) := by simp [vectorWeight, hne]
  have hE : (slVector k n q).ρ (Uq.E k q _ i) (basisVector k n q i.castSucc) = 0 := by
    rw [E_basisVector, if_neg hne]
  have hF : (slVector k n q).ρ (Uq.F k q _ i) (basisVector k n q i.castSucc) =
      basisVector k n q i.succ := by
    rw [F_basisVector, if_pos rfl]
  have h2 := h.braidElt_apply_string (hK _ 1 h1) hE (Nat.zero_le 1)
  have h3 := h.braidElt_apply_string (hK _ 1 h1) hE le_rfl
  rw [dividedPower_zero, dividedPower_one, Module.End.one_apply, hF, hd] at h2
  rw [Nat.sub_self, dividedPower_zero, dividedPower_one, Module.End.one_apply, hF, hd] at h3
  split_ifs with h0 h4
  · rw [h0]
    exact h2.trans (by norm_num)
  · rw [h4]
    exact h3.trans (by norm_num)
  · have h5 := h.braidElt_apply_string (hK a 0 (by simp [vectorWeight, h0, h4]))
      (by rw [E_basisVector, if_neg h4]) le_rfl
    rw [dividedPower_zero, Module.End.one_apply] at h5
    exact h5.trans (by norm_num)

end FurtherTheorems.SlVectorModule
