/-
Invariant pairings of the fundamental modules of `U_q(g_2)` are symmetric up to `K_{2ρ}`.
-/
import Canon.Lemmas.FurtherNotions.G2Fundamental.Irreducible
import Canon.Lemmas.QuantumGroup.AntipodeSquare

/-!
# The symmetry of invariant pairings

On `U_q(g_2)` the square of the antipode is the conjugation by `K_{2ρ}`.  For an invariant pairing
of a module with itself the vectors that can be exchanged with all others, up to the action of
`K_{2ρ}`, form a submodule.  So on an irreducible module one such vector is enough.

## Main results

* `FurtherNotions.G2Fundamental.pairing_antipode`: the antipode is the adjoint of the action.
* `FurtherNotions.G2Fundamental.pairing_swap`: the criterion for irreducible modules.
* `FurtherNotions.G2Fundamental.pairing_swap_V₂`: the fourteen-dimensional module.
-/

open CategoryTheory MonoidalCategory QuantumGroup
open scoped TensorProduct

namespace FurtherNotions.G2Fundamental

variable {K : Type} [Field K] {q : Kˣ}

/-- For an invariant pairing the antipode is the adjoint of the action. -/
theorem pairing_antipode {C : CartanDatum (Fin 2)}
    {M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice C))} (b : M ⊗ M ⟶ 𝟙_ _)
    (a : Uq K q (RootDatum.rootLattice C)) :
    ∀ x y : M.V, b.1 (M.ρ a x ⊗ₜ[K] y) = b.1 (x ⊗ₜ[K] M.ρ (HopfAlgebra.antipode K a) y) := by
  let R := RootDatum.rootLattice C
  have hb (a) (x y : M.V) : b.1 (Hopf.tensorRep M.ρ M.ρ a (x ⊗ₜ[K] y)) =
      Coalgebra.counit (R := K) a * b.1 (x ⊗ₜ[K] y) := LinearMap.congr_fun (b.2 a) (x ⊗ₜ[K] y)
  have hK (μ) (x y : M.V) : b.1 (M.ρ (Uq.K K q R μ) x ⊗ₜ[K] M.ρ (Uq.K K q R μ) y) =
      b.1 (x ⊗ₜ[K] y) := by
    have h := hb (Uq.K K q R μ) x y
    rwa [Hopf.tensorRep_of_isGroupLikeElem M.ρ M.ρ (Uq.isGroupLikeElem_K μ),
      (Uq.isGroupLikeElem_K μ).counit_eq_one, one_mul] at h
  have hKK (μ) (x : M.V) : M.ρ (Uq.K K q R μ) (M.ρ (Uq.K K q R (-μ)) x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K_neg, map_one, Module.End.one_apply]
  induction a using Uq.induction_on with
  | algebraMap r =>
    intro x y
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | E i =>
    intro x y
    have h := hb (Uq.E K q R i) x (M.ρ (Uq.K K q R (-R.root i)) y)
    rw [Hopf.tensorRep_of_comul_eq M.ρ M.ρ (Uq.comul_E i), Uq.counit_apply, Uq.counit_E, zero_mul,
      LinearMap.add_apply, map_add] at h
    rw [Uq.hopfAntipode_E, map_neg, map_mul, LinearMap.neg_apply, TensorProduct.tmul_neg, map_neg]
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h)
    exact congrArg (fun z => b.1 (M.ρ (Uq.E K q R i) x ⊗ₜ[K] z) + _) (hKK _ y).symm
  | F i =>
    intro x y
    have h := hb (Uq.F K q R i) x y
    rw [Hopf.tensorRep_apply, Uq.comul_apply, Uq.comul_F, Uq.counit_apply, Uq.counit_F, zero_mul,
      map_add, map_add, LinearMap.add_apply, map_add] at h
    have h' : b.1 (M.ρ (Uq.F K q R i) x ⊗ₜ[K] M.ρ 1 y) +
        b.1 (M.ρ (Uq.K K q R (-R.root i)) x ⊗ₜ[K] M.ρ (Uq.F K q R i) y) = 0 := h
    have h2 := hK (R.root i) (M.ρ (Uq.K K q R (-R.root i)) x) (M.ρ (Uq.F K q R i) y)
    rw [hKK] at h2
    rw [← h2, map_one] at h'
    rw [Uq.hopfAntipode_F, map_neg, map_mul, LinearMap.neg_apply, TensorProduct.tmul_neg, map_neg]
    exact eq_neg_of_add_eq_zero_left h'
  | K μ =>
    intro x y
    rw [Uq.hopfAntipode_K]
    have h2 := hK μ x (M.ρ (Uq.K K q R (-μ)) y)
    rwa [hKK] at h2
  | add a a' h h' =>
    intro x y
    simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, h, h']
  | mul a a' h h' =>
    intro x y
    rw [Uq.hopfAntipode_mul, map_mul, map_mul]
    exact (h _ _).trans (h' _ _)

/-- The sum `2ρ` of the positive roots of `G₂`. -/
noncomputable def twoRho : Fin 2 →₀ ℤ :=
  10 • Finsupp.single 0 1 + 6 • Finsupp.single 1 1

/-- `2ρ` pairs with each simple root to its square length. -/
theorem pairing_twoRho (i : Fin 2) : (RootDatum.rootLattice CartanDatum.typeG2).pairing i twoRho =
    2 * (CartanDatum.typeG2.d i : ℤ) := by
  have h (j : Fin 2) : (RootDatum.rootLattice CartanDatum.typeG2).pairing i (Finsupp.single j 1) =
      CartanDatum.typeG2.d j * CartanDatum.typeG2.cartan j i :=
    (RootDatum.rootLattice CartanDatum.typeG2).pairing_root j i
  rw [twoRho, map_add, map_nsmul, map_nsmul, h, h]
  clear h
  revert i
  decide

variable {M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))}

/-- `K_{2ρ}` fixes the vectors of weight zero. -/
theorem rho_twoRho_eq_self {x : M.V} (hx : ∀ i, M.ρ (Uq.K K q _ (Finsupp.single i 1)) x = x) :
    M.ρ (Uq.K K q _ twoRho) x = x := by
  have h (i : Fin 2) (n : ℕ) : (M.ρ (Uq.K K q _ (Finsupp.single i 1)) ^ n) x = x := by
    rw [Module.End.pow_apply]
    exact Function.iterate_fixed (hx i) n
  rw [twoRho, ← Uq.K_mul_K, Uq.K_nsmul, Uq.K_nsmul, map_mul, map_pow, map_pow,
    Module.End.mul_apply, h, h]

/-- The vectors that an invariant pairing exchanges with all others, up to `K_{2ρ}`. -/
def symmetricPart (b : M ⊗ M ⟶ 𝟙_ _) : Submodule K M.V where
  carrier := {x | ∀ y, b.1 (x ⊗ₜ[K] y) = b.1 (y ⊗ₜ[K] M.ρ (Uq.K K q _ twoRho) x)}
  zero_mem' y := by simp
  add_mem' hx hx' y := by simp [TensorProduct.add_tmul, TensorProduct.tmul_add, hx y, hx' y]
  smul_mem' c x hx y := by simp [← TensorProduct.smul_tmul', hx y]

/-- They form a submodule. -/
theorem rho_mem_symmetricPart (b : M ⊗ M ⟶ 𝟙_ _)
    (a : Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) {x : M.V} (hx : x ∈ symmetricPart b) :
    M.ρ a x ∈ symmetricPart b := fun y => by
  rw [pairing_antipode, hx, pairing_antipode, Uq.antipode_antipode_eq_conj twoRho pairing_twoRho,
    ← Module.End.mul_apply, ← map_mul, mul_assoc, mul_assoc, Uq.K_neg_mul_K, mul_one, map_mul]
  rfl

/-- An invariant pairing on an irreducible module is symmetric up to `K_{2ρ}` if it exchanges one
vector of weight zero with all others. -/
theorem pairing_swap (hM : ∀ W : Submodule K M.V, W ≠ ⊥ → (∀ a, ∀ v ∈ W, M.ρ a v ∈ W) → W = ⊤)
    (b : M ⊗ M ⟶ 𝟙_ _) {v : M.V} (hv : v ≠ 0)
    (h0 : ∀ i, M.ρ (Uq.K K q _ (Finsupp.single i 1)) v = v)
    (h : ∀ y, b.1 (v ⊗ₜ[K] y) = b.1 (y ⊗ₜ[K] v)) (x y : M.V) :
    b.1 (x ⊗ₜ[K] y) = b.1 (y ⊗ₜ[K] M.ρ (Uq.K K q _ twoRho) x) := by
  have hmem : v ∈ symmetricPart b := fun y => by rw [rho_twoRho_eq_self h0, h]
  have htop := hM (symmetricPart b) (fun h => hv ((Submodule.mem_bot K).1 (h ▸ hmem)))
    fun a _ hv => rho_mem_symmetricPart b a hv
  exact (htop ▸ Submodule.mem_top : x ∈ symmetricPart b) y

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- An invariant pairing vanishes on two vectors whose weights are not opposite. -/
theorem pairing_eq_zero (b : M ⊗ M ⟶ 𝟙_ _) {x y : M.V} {m n : ℤ} {c : Fin 2} (h : m + n ≠ 0)
    (hx : M.ρ (Uq.K K q _ (Finsupp.single c 1)) x = ((q ^ m : Kˣ) : K) • x)
    (hy : M.ρ (Uq.K K q _ (Finsupp.single c 1)) y = ((q ^ n : Kˣ) : K) • y) :
    b.1 (x ⊗ₜ[K] y) = 0 := by
  have h1 := pairing_antipode b (Uq.K K q _ (Finsupp.single c 1)) x
    (M.ρ (Uq.K K q _ (Finsupp.single c 1)) y)
  rw [Uq.hopfAntipode_K, ← Module.End.mul_apply, ← map_mul, Uq.K_neg_mul_K, map_one, hx, hy,
    Module.End.one_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
    smul_smul, ← Units.val_mul, ← zpow_add, ← sub_eq_zero] at h1
  have h2 : (((q ^ (m + n) : Kˣ) : K) - 1) * b.1 (x ⊗ₜ[K] y) = 0 := by
    rw [sub_mul, one_mul]
    exact h1
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
  have h3 := Units.ext (sub_eq_zero.1 h3 : _ = ((1 : Kˣ) : K))
  rw [← pow_natAbs_eq_one] at h3
  exact hq.out _ (Int.natAbs_ne_zero.2 h) h3

/-- The torus acts on a basis vector of the fourteen-dimensional module by a power of `q`. -/
theorem K_single (c : Fin 2) (j : Fin 14) :
    (V₂ q).ρ (Uq.K K q _ (Finsupp.single c 1)) (Pi.single j 1 : Fin 14 → K) =
      ((q ^ (CartanDatum.typeG2.d c * weight j c) : Kˣ) : K) • (Pi.single j 1 : Fin 14 → K) := by
  rw [K_apply, weightTorus, Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul,
    mul_one, zpow_mul, zpow_natCast]

/-- Exchanging the arguments of an invariant pairing of the fourteen-dimensional module is the
action of `K_{2ρ}`. -/
theorem pairing_swap_V₂ (b : V₂ q ⊗ V₂ q ⟶ 𝟙_ _) (x y : (V₂ q).V) :
    b.1 (x ⊗ₜ[K] y) = b.1 (y ⊗ₜ[K] (V₂ q).ρ (Uq.K K q _ twoRho) x) := by
  let u (j : Fin 14) : (V₂ q).V := (Pi.single j 1 : Fin 14 → K)
  have h0 : ∀ i, weight 6 i = 0 := by decide
  have h67 : b.1 (u 6 ⊗ₜ[K] u 7) = b.1 (u 7 ⊗ₜ[K] u 6) := by
    have hE (j : Fin 14) : (V₂ q).ρ (Uq.E K q _ 0) (u j) = (e q 0).col j :=
      (E_apply q 0 _).trans (Matrix.mulVec_single_one _ _)
    have e8 : (V₂ q).ρ (Uq.E K q _ 0) (u 8) = u 6 := by
      refine (hE 8).trans (funext fun a => ?_)
      fin_cases a <;> simp [e, u]
    have e7 : (V₂ q).ρ (Uq.E K q _ 0) (u 7) = u 4 := by
      refine (hE 7).trans (funext fun a => ?_)
      fin_cases a <;> simp [e, u]
    have e6 : (V₂ q).ρ (Uq.E K q _ 0) (u 6) = qInt q 2 • u 4 := by
      refine (hE 6).trans (Eq.trans (b := qInt q 2 • (Pi.single 4 1 : Fin 14 → K)) ?_ rfl)
      funext a
      fin_cases a <;> simp [e]
    have hS (x : (V₂ q).V) {y : (V₂ q).V} {c : Kˣ}
        (hy : (V₂ q).ρ (Uq.K K q _ (Finsupp.single 0 1)) y = (c : K) • y) :
        (c : K) * b.1 ((V₂ q).ρ (Uq.E K q _ 0) x ⊗ₜ[K] y) =
          -b.1 (x ⊗ₜ[K] (V₂ q).ρ (Uq.E K q _ 0) y) := by
      have hK : (V₂ q).ρ (Uq.K K q _ (-Finsupp.single 0 1)) ((c : K) • y) = y := by
        rw [← hy, ← Module.End.mul_apply, ← map_mul, Uq.K_neg_mul_K, map_one, Module.End.one_apply]
      have h := pairing_antipode b (Uq.E K q _ 0) x ((c : K) • y)
      rw [Uq.hopfAntipode_E, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
        TensorProduct.tmul_neg, map_neg, TensorProduct.tmul_smul, map_smul] at h
      exact h.trans (congrArg (fun z => -b.1 (x ⊗ₜ[K] (V₂ q).ρ (Uq.E K q _ 0) z)) hK)
    have hw (j : Fin 14) (h : weight j 0 = 0) :
        (V₂ q).ρ (Uq.K K q _ (Finsupp.single 0 1)) (u j) = ((1 : Kˣ) : K) • u j := by
      rw [← zpow_zero q, ← mul_zero (CartanDatum.typeG2.d 0 : ℤ), ← h]
      exact K_single 0 j
    have h67 := hS (u 8) (hw 7 rfl)
    have h66 := hS (u 8) (hw 6 rfl)
    have h76 := hS (u 7) (y := u 8) (K_single 0 8)
    have h66' := hS (u 6) (y := u 8) (K_single 0 8)
    rw [e8, e7, Units.val_one, one_mul] at h67
    rw [e8, e6, Units.val_one, one_mul, TensorProduct.tmul_smul, map_smul, smul_eq_mul] at h66
    rw [e7, e8] at h76
    rw [e6, e8, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul, h66, neg_neg,
      mul_left_comm] at h66'
    have h2 : qInt q 2 ≠ 0 := by simpa using qInt_two_ne_zero q one_ne_zero
    rw [h67, ← mul_left_cancel₀ h2 h66', h76, neg_neg]
  refine pairing_swap (eq_top_of_invariant q) b (v := u 6)
    (fun h => one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin 14 => K) 6 1).symm.trans
      (congrFun h 6))) (fun i => (K_single i 6).trans ?_) (fun y => ?_) x y
  · rw [h0, mul_zero, zpow_zero, Units.val_one, one_smul]
  · let B : (Fin 14 → K) →ₗ[K] (Fin 14 → K) →ₗ[K] K :=
      TensorProduct.curry (M := Fin 14 → K) (N := Fin 14 → K) b.1
    have key : B (Pi.single 6 1) = B.flip (Pi.single 6 1) := by
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      by_cases hj : j = 6
      · rw [hj]
        rfl
      by_cases hj' : j = 7
      · rw [hj']
        exact h67
      · have hw : ∀ j : Fin 14, j ≠ 6 → j ≠ 7 →
            ∃ c, (CartanDatum.typeG2.d c * weight j c : ℤ) ≠ 0 := by
          decide
        obtain ⟨c, hc⟩ := hw j hj hj'
        have h3 := K_single (q := q) c 6
        rw [h0, mul_zero] at h3
        exact (pairing_eq_zero b (by rwa [zero_add]) h3 (K_single c j)).trans
          (pairing_eq_zero b (by rwa [add_zero]) (K_single c j) h3).symm
    exact LinearMap.congr_fun key y

end FurtherNotions.G2Fundamental
