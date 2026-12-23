/-
The Lie algebra of a linear algebraic group contains the Jordan parts of its elements.
-/
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity

/-!
# Jordan parts in the Lie algebra of a linear algebraic group

A matrix `X` gives the derivation `f ↦ (g ↦ d/dz f (g exp (z X)))` of the regular functions on
`GL n ℂ`.  For a diagonalisable `X` the algebra is spanned by eigenvectors of this derivation,
for a nilpotent `X` every function is killed by a power of it, and commuting matrices give
commuting derivations.  Hence, for `X` in the Lie algebra of a closed subgroup, the ideal of the
subgroup contains the generalised eigencomponents of its members and is killed at `1` by the
derivative along the nilpotent part of `X`.

## Main results

* `LinearAlgebraicGroup.nilpotent_part_mem_lieAlgebra`: the nilpotent part of a matrix of the Lie
  algebra of a closed subgroup lies in it.
* `LinearAlgebraicGroup.exists_jordan_parts`: every matrix of that Lie algebra is the sum of a
  diagonalisable and a nilpotent matrix of it, both commuting with all that commutes with it.
-/

open scoped Matrix.Norms.L2Operator Topology
open Matrix

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The left invariant derivation of the regular functions given by a matrix. -/
def rightDeriv (X : Matrix n n ℂ) : Module.End ℂ (regularFunctions n ℂ) where
  toFun f := ⟨fun g => deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (g * expUnit (z • X))) 0, by
    obtain ⟨f', hf', h⟩ := exists_regular_deriv X f.2
    convert hf' using 1
    exact funext fun g => (h g).deriv⟩
  map_add' f f' := Subtype.ext (funext fun g =>
    (((differentiable_comp_expUnit (translate_left_mem_regularFunctions g f.2) X) 0).hasDerivAt.fun_add
      ((differentiable_comp_expUnit (translate_left_mem_regularFunctions g f'.2) X)
        0).hasDerivAt).deriv)
  map_smul' c f := Subtype.ext (funext fun g =>
    (((differentiable_comp_expUnit (translate_left_mem_regularFunctions g f.2) X)
      0).hasDerivAt.const_mul c).deriv)

/-- The value of the derivation of a matrix at a group element. -/
theorem rightDeriv_apply (X : Matrix n n ℂ) (f : regularFunctions n ℂ) (g : GL n ℂ) :
    (rightDeriv X f : GL n ℂ → ℂ) g =
      deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (g * expUnit (z • X))) 0 :=
  rfl

/-- The derivation of a matrix satisfies the Leibniz rule. -/
theorem rightDeriv_mul (X : Matrix n n ℂ) (f f' : regularFunctions n ℂ) :
    rightDeriv X (f * f') = rightDeriv X f * f' + f * rightDeriv X f' := by
  refine Subtype.ext (funext fun g => ?_)
  refine ((((differentiable_comp_expUnit (translate_left_mem_regularFunctions g f.2) X)
    0).hasDerivAt.fun_mul ((differentiable_comp_expUnit
      (translate_left_mem_regularFunctions g f'.2) X) 0).hasDerivAt).deriv).trans ?_
  simp [rightDeriv_apply]

/-- The derivation of a matrix kills the constants. -/
theorem rightDeriv_one (X : Matrix n n ℂ) : rightDeriv X (1 : regularFunctions n ℂ) = 0 := by
  refine Subtype.ext (funext fun g => ?_)
  simp [rightDeriv_apply]

/-- The derivation depends additively on the matrix. -/
theorem rightDeriv_add (X Y : Matrix n n ℂ) (f : regularFunctions n ℂ) :
    rightDeriv (X + Y) f = rightDeriv X f + rightDeriv Y f := by
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨L, hL⟩ := exists_linear_deriv_comp_expUnit (translate_left_mem_regularFunctions g f.2)
  simp only [AddMemClass.coe_add, Pi.add_apply, rightDeriv_apply, hL, map_add]

/-- The regular function `g ↦ (g v)_a` of a vector `v` and an index `a`. -/
def vectorFunction (a : n) : (n → ℂ) →ₗ[ℂ] regularFunctions n ℂ :=
  ∑ b, (LinearMap.proj b).smulRight
    (⟨fun g : GL n ℂ => (g : Matrix n n ℂ) a b, entry_mem_regularFunctions ℂ a b⟩ :
      regularFunctions n ℂ)

/-- The value of the function of a vector. -/
theorem vectorFunction_apply (a : n) (v : n → ℂ) (g : GL n ℂ) :
    (vectorFunction a v : GL n ℂ → ℂ) g = ((g : Matrix n n ℂ) *ᵥ v) a := by
  simp [vectorFunction, Matrix.mulVec, dotProduct, mul_comm, AddSubmonoidClass.coe_finsetSum]

/-- The derivation of `X` sends the function of `v` to that of `X v`. -/
theorem rightDeriv_vectorFunction (X : Matrix n n ℂ) (a : n) (v : n → ℂ) :
    rightDeriv X (vectorFunction a v) = vectorFunction a (X *ᵥ v) := by
  refine Subtype.ext (funext fun g => ?_)
  simp only [rightDeriv_apply, vectorFunction_apply]
  have hexp : HasDerivAt (fun z : ℂ => (g : Matrix n n ℂ) * NormedSpace.exp (z • X))
      ((g : Matrix n n ℂ) * X) 0 := by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)).const_mul (g : Matrix n n ℂ)
  let ev : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M *ᵥ v) a
      map_add' := fun M M' => by simp [Matrix.add_mulVec]
      map_smul' := fun c M => by simp [Matrix.smul_mulVec] }
  have h := (LinearMap.toContinuousLinearMap ev).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hexp
  rw [Matrix.mulVec_mulVec]
  exact h.deriv

/-- The inverse of the determinant is an eigenvector of every derivation of a matrix. -/
theorem exists_rightDeriv_detInv (X : Matrix n n ℂ) : ∃ c : ℂ,
    rightDeriv X (⟨_, det_inv_mem_regularFunctions ℂ⟩ : regularFunctions n ℂ) =
      c • ⟨_, det_inv_mem_regularFunctions ℂ⟩ := by
  obtain ⟨L, hL⟩ := exists_linear_deriv_comp_expUnit (det_inv_mem_regularFunctions (n := n) ℂ)
  refine ⟨L X, Subtype.ext (funext fun g => ?_)⟩
  have h := ((differentiable_comp_expUnit (det_inv_mem_regularFunctions (n := n) ℂ) X) 0).hasDerivAt
  rw [hL] at h
  have h' := (h.const_mul ((g : Matrix n n ℂ).det)⁻¹).deriv
  simpa [rightDeriv_apply, Matrix.det_mul, mul_comm] using h'

/-- A subalgebra that contains the functions of a spanning set of vectors and the inverse of the
determinant is everything. -/
theorem eq_top_of_vectorFunction_mem {S : Subalgebra ℂ (regularFunctions n ℂ)}
    {s : Set (n → ℂ)} (hs : Submodule.span ℂ s = ⊤) (h : ∀ a, ∀ v ∈ s, vectorFunction a v ∈ S)
    (hq : (⟨_, det_inv_mem_regularFunctions ℂ⟩ : regularFunctions n ℂ) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨f, hf⟩ -
  refine Algebra.adjoin_induction
    (p := fun f hf => (⟨f, hf⟩ : regularFunctions n ℂ) ∈ S) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨⟨a, b⟩, rfl⟩ | rfl)
    · have hall : ∀ v, vectorFunction a v ∈ S := fun v => by
        have hv : v ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
        induction hv using Submodule.span_induction with
        | mem v hv => exact h a v hv
        | zero => simp
        | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
        | smul c v _ h1 => rw [map_smul]; exact Subalgebra.smul_mem _ h1 c
      convert hall (Pi.single b 1) using 1
      exact Subtype.ext (funext fun g => by simp [vectorFunction_apply])
    · exact hq
  · exact fun c => S.algebraMap_mem c
  · exact fun a b _ _ ha hb => S.add_mem ha hb
  · exact fun a b _ _ ha hb => S.mul_mem ha hb

/-- Products of eigenvectors of a derivation are eigenvectors, so a diagonalisable matrix has a
derivation for which the regular functions are spanned by eigenvectors. -/
theorem iSup_eigenspace_rightDeriv {s : Matrix n n ℂ}
    (hs : ⨆ μ, Module.End.eigenspace (Matrix.toLin' s) μ = ⊤) :
    ⨆ μ, Module.End.eigenspace (rightDeriv s) μ = ⊤ := by
  set E := ⨆ μ, Module.End.eigenspace (rightDeriv s) μ with hE
  have hone : (1 : regularFunctions n ℂ) ∈ E :=
    Submodule.mem_iSup_of_mem 0 (Module.End.mem_eigenspace_iff.2 (by simp [rightDeriv_one]))
  have hmul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E := by
    intro x hx y hy
    induction hx using Submodule.iSup_induction' with
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem b y hy =>
        refine Submodule.mem_iSup_of_mem (a + b) (Module.End.mem_eigenspace_iff.2 ?_)
        rw [rightDeriv_mul, Module.End.mem_eigenspace_iff.1 hx, Module.End.mem_eigenspace_iff.1 hy,
          add_smul, smul_mul_assoc, mul_smul_comm]
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | zero => simp
    | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  let S : Subalgebra ℂ (regularFunctions n ℂ) := Submodule.toSubalgebra E hone fun x y hx hy =>
    hmul x hx y hy
  have hS : S = ⊤ := by
    refine eq_top_of_vectorFunction_mem
      (s := ⋃ μ, (Module.End.eigenspace (Matrix.toLin' s) μ : Set (n → ℂ))) ?_ ?_ ?_
    · rw [Submodule.span_iUnion]
      simpa using hs
    · intro a v hv
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 hv
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [rightDeriv_vectorFunction, ← map_smul]
      congr 1
      rw [← Matrix.toLin'_apply]
      exact Module.End.mem_eigenspace_iff.1 hμ
    · obtain ⟨c, hc⟩ := exists_rightDeriv_detInv s
      exact Submodule.mem_iSup_of_mem c (Module.End.mem_eigenspace_iff.2 hc)
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ S := hS ▸ Algebra.mem_top
  exact hx

/-- The derivations of commuting matrices commute. -/
theorem rightDeriv_comm {X Y : Matrix n n ℂ} (h : Commute X Y) (f : regularFunctions n ℂ) :
    rightDeriv X (rightDeriv Y f) = rightDeriv Y (rightDeriv X f) := by
  let S : Subalgebra ℂ (regularFunctions n ℂ) :=
    { carrier := {f | rightDeriv X (rightDeriv Y f) = rightDeriv Y (rightDeriv X f)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp only [rightDeriv_mul, map_add, ha, hb]
        ring
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, map_add, map_add, ha, hb]
      algebraMap_mem' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one, rightDeriv_one] }
  have hS : S = ⊤ := by
    refine eq_top_of_vectorFunction_mem (s := Set.univ) Submodule.span_univ (fun a v _ => ?_) ?_
    · change rightDeriv X (rightDeriv Y _) = rightDeriv Y (rightDeriv X _)
      simp [rightDeriv_vectorFunction, Matrix.mulVec_mulVec, h.eq]
    · obtain ⟨c, hc⟩ := exists_rightDeriv_detInv X
      obtain ⟨d, hd⟩ := exists_rightDeriv_detInv Y
      change rightDeriv X (rightDeriv Y _) = rightDeriv Y (rightDeriv X _)
      rw [hd, map_smul, hc, map_smul, hd, smul_comm]
  have hf : f ∈ S := hS ▸ Algebra.mem_top
  exact hf

/-- The derivation of a nilpotent matrix is nilpotent on every regular function. -/
theorem exists_pow_rightDeriv_eq_zero {N : Matrix n n ℂ} (hN : IsNilpotent N)
    (f : regularFunctions n ℂ) : ∃ m : ℕ, ((rightDeriv N) ^ m) f = 0 := by
  set D := rightDeriv N with hD
  have hsucc : ∀ (k : ℕ) (x : regularFunctions n ℂ), (D ^ (k + 1)) x = (D ^ k) (D x) :=
    fun k x => by rw [pow_succ, Module.End.mul_apply]
  have hmono : ∀ {a b : ℕ} {x : regularFunctions n ℂ}, a ≤ b → (D ^ a) x = 0 → (D ^ b) x = 0 :=
    fun {a b x} hab hx => by
      rw [← Nat.sub_add_cancel hab, pow_add, Module.End.mul_apply, hx, map_zero]
  have hprod : ∀ k a b : ℕ, a + b = k → ∀ x y : regularFunctions n ℂ,
      (D ^ a) x = 0 → (D ^ b) y = 0 → (D ^ k) (x * y) = 0 := by
    intro k
    induction k with
    | zero =>
      intro a b hab x y hx _
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hab
      simp only [pow_zero, Module.End.one_apply] at hx ⊢
      simp [hx]
    | succ k ih =>
      intro a b hab x y hx hy
      rw [hsucc, hD, rightDeriv_mul, ← hD, map_add]
      have h1 : (D ^ k) (D x * y) = 0 := by
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp only [pow_zero, Module.End.one_apply] at hx
          simp [hx]
        · exact ih (a - 1) b (by omega) _ _
            (by rw [← hsucc, Nat.sub_add_cancel ha]; exact hx) hy
      have h2 : (D ^ k) (x * D y) = 0 := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp only [pow_zero, Module.End.one_apply] at hy
          simp [hy]
        · exact ih a (b - 1) (by omega) _ _ hx
            (by rw [← hsucc, Nat.sub_add_cancel hb]; exact hy)
      rw [h1, h2, add_zero]
  let S : Subalgebra ℂ (regularFunctions n ℂ) :=
    { carrier := {f | ∃ m : ℕ, (D ^ m) f = 0}
      mul_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, hprod _ a b rfl x y ha hb⟩
      add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨max a b, by
        rw [map_add, hmono (le_max_left _ _) ha, hmono (le_max_right _ _) hb, add_zero]⟩
      algebraMap_mem' := fun c => ⟨1, by
        simp [hD, Algebra.algebraMap_eq_smul_one, rightDeriv_one]⟩ }
  obtain ⟨p, hp⟩ := hN
  have hvec : ∀ (a : n) (v : n → ℂ), vectorFunction a v ∈ S := by
    intro a v
    refine ⟨p, ?_⟩
    have h : ∀ k : ℕ, (D ^ k) (vectorFunction a v) = vectorFunction a ((N ^ k) *ᵥ v) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, hD, rightDeriv_vectorFunction,
          Matrix.mulVec_mulVec, ← pow_succ']
    rw [h, hp]
    simp
  let q : regularFunctions n ℂ := ⟨_, det_inv_mem_regularFunctions ℂ⟩
  let δ : regularFunctions n ℂ := ⟨_, det_mem_regularFunctions ℂ⟩
  -- the determinant is killed by a power, so the eigenvalue on its inverse is zero
  have hδ : δ ∈ S := by
    have e : δ = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        ∏ i, vectorFunction (σ i) (Pi.single i 1) := Subtype.ext (funext fun g => by
      simp [δ, Matrix.det_apply', vectorFunction_apply, AddSubmonoidClass.coe_finsetSum,
        SubmonoidClass.coe_finsetProd])
    rw [e]
    exact sum_mem fun σ _ => Subalgebra.smul_mem _ (prod_mem fun i _ => hvec _ _) _
  obtain ⟨c, hc⟩ : ∃ c, D q = c • q := exists_rightDeriv_detInv N
  have hone : δ * q = 1 := Subtype.ext (funext fun g => by
    simp [δ, q, mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero])
  have hq : q ∈ S := by
    have h1 : D δ = (-c) • δ := by
      have h := rightDeriv_mul N δ q
      rw [hone, rightDeriv_one, ← hD, hc] at h
      have h' := congrArg (· * δ) h
      simp only [zero_mul, add_mul, mul_assoc, smul_mul_assoc, mul_comm q δ, hone, mul_one,
        one_mul, mul_smul_comm] at h'
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact h'.symm
    have h2 : ∀ k : ℕ, (D ^ k) δ = (-c) ^ k • δ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1, smul_smul, pow_succ]
    obtain ⟨m, hm⟩ := hδ
    rw [h2] at hm
    have hm1 := congrFun (congrArg Subtype.val hm) 1
    simp [δ] at hm1
    refine ⟨1, ?_⟩
    rw [pow_one, hc, hm1.1, zero_smul]
  have hS : S = ⊤ := eq_top_of_vectorFunction_mem (s := Set.univ) Submodule.span_univ
    (fun a v _ => hvec a v) hq
  have hf : f ∈ S := hS ▸ Algebra.mem_top
  exact hf

/-- A subspace stable under an operator contains the components in distinct generalised
eigenspaces of each of its members. -/
theorem mem_of_sum_mem_of_pow_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : Module.End ℂ M) (I : Submodule ℂ M) (hI : ∀ x ∈ I, T x ∈ I) (s : Finset ℂ) (c : ℂ → M)
    (hc : ∀ μ ∈ s, ∃ m : ℕ, ((T - μ • 1) ^ m) (c μ) = 0) (hsum : ∑ μ ∈ s, c μ ∈ I)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ s) : c μ₀ ∈ I := by
  classical
  choose! m hm using hc
  let P : Polynomial ℂ := ∏ μ ∈ s.erase μ₀, (Polynomial.X - Polynomial.C μ) ^ m μ
  have hcop : IsCoprime P ((Polynomial.X - Polynomial.C μ₀) ^ m μ₀) :=
    IsCoprime.prod_left fun μ hμ => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.2 (Finset.ne_of_mem_erase hμ)).isUnit).pow
  obtain ⟨a, b, hab⟩ := hcop
  have haev : ∀ μ : ℂ,
      Polynomial.aeval T (Polynomial.X - Polynomial.C μ : Polynomial ℂ) = T - μ • 1 := fun μ => by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hstable : ∀ (p : Polynomial ℂ), ∀ x ∈ I, Polynomial.aeval T p x ∈ I := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro x hx; simpa using add_mem (hp x hx) (hq x hx)
    | monomial k r =>
      intro x hx
      have hk : ∀ k : ℕ, (T ^ k) x ∈ I := fun k => by
        induction k with
        | zero => simpa using hx
        | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hI _ ih
      simpa [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one] using I.smul_mem r (hk k)
  have hkill : ∀ μ ∈ s, μ ≠ μ₀ → Polynomial.aeval T P (c μ) = 0 := by
    intro μ hμ hne
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem
      (fun μ => (Polynomial.X - Polynomial.C μ) ^ m μ) (Finset.mem_erase.2 ⟨hne, hμ⟩)
    rw [show P = (Polynomial.X - Polynomial.C μ) ^ m μ * Q from hQ, mul_comm, map_mul,
      Module.End.mul_apply, map_pow, haev, hm μ hμ, map_zero]
  have h0 : Polynomial.aeval T ((Polynomial.X - Polynomial.C μ₀) ^ m μ₀) (c μ₀) = 0 := by
    rw [map_pow, haev]
    exact hm μ₀ hμ₀
  have h1 : Polynomial.aeval T (a * P) (c μ₀) = c μ₀ := by
    have h := LinearMap.congr_fun (congrArg (Polynomial.aeval T) hab) (c μ₀)
    have h' : Polynomial.aeval T (b * (Polynomial.X - Polynomial.C μ₀) ^ m μ₀) (c μ₀) = 0 := by
      rw [map_mul, Module.End.mul_apply, h0, map_zero]
    rwa [map_add, LinearMap.add_apply, h', add_zero, map_one, Module.End.one_apply] at h
  have h2 : Polynomial.aeval T (a * P) (∑ μ ∈ s, c μ) = c μ₀ := by
    rw [map_sum, Finset.sum_eq_single μ₀ (fun μ hμ hne => by
      rw [map_mul, Module.End.mul_apply, hkill μ hμ hne, map_zero]) fun h => absurd hμ₀ h, h1]
  rw [← h2]
  exact hstable _ _ hsum

variable {G : Subgroup (GL n ℂ)}

/-- **The nilpotent part.**  If `s + N` lies in the Lie algebra of a closed subgroup, with `s`
diagonalisable, `N` nilpotent and the two commuting, then so does `N`. -/
theorem nilpotent_part_mem_lieAlgebra (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    {s N : Matrix n n ℂ} (hsum : s + N ∈ lieAlgebra G)
    (hs : ⨆ μ, Module.End.eigenspace (Matrix.toLin' s) μ = ⊤) (hN : IsNilpotent N)
    (hc : Commute s N) : N ∈ lieAlgebra G := by
  classical
  refine mem_lieAlgebra_of_forall_deriv hG N fun f hf hf0 => ?_
  set I : Submodule ℂ (regularFunctions n ℂ) :=
    (AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) (G : Set (GL n ℂ))).restrictScalars ℂ
  set T := rightDeriv (s + N)
  have hT : ∀ x ∈ I, T x ∈ I := by
    intro x hx g hg
    rw [rightDeriv_apply]
    have e : (fun z : ℂ => (x : GL n ℂ → ℂ) (g * expUnit (z • (s + N)))) = fun _ => 0 := by
      funext z
      obtain ⟨g', hg', hgv⟩ := (mem_lieAlgebra_iff_of_isClosed_zariski hG _).1
        ((lieAlgebra G).smul_mem z hsum) 1
      rw [one_smul] at hgv
      rw [show expUnit (z • (s + N)) = g' from Units.ext hgv.symm]
      exact hx _ (mul_mem hg hg')
    rw [e]
    exact deriv_const _ _
  obtain ⟨t, c, hct, hsum'⟩ : ∃ (t : Finset ℂ) (c : ℂ → regularFunctions n ℂ),
      (∀ μ, c μ ∈ Module.End.eigenspace (rightDeriv s) μ) ∧ ∑ μ ∈ t, c μ = ⟨f, hf⟩ := by
    have h : (⟨f, hf⟩ : regularFunctions n ℂ) ∈ ⨆ μ, Module.End.eigenspace (rightDeriv s) μ :=
      iSup_eigenspace_rightDeriv hs ▸ Submodule.mem_top
    obtain ⟨c, hc, hsum⟩ := Submodule.mem_iSup_iff_exists_finsupp _ _ |>.1 h
    exact ⟨c.support, c, hc, hsum⟩
  have hTN : ∀ μ, ∀ x ∈ Module.End.eigenspace (rightDeriv s) μ,
      (T - μ • 1) x = rightDeriv N x := by
    intro μ x hx
    simp [T, rightDeriv_add, Module.End.mem_eigenspace_iff.1 hx]
  have hNE : ∀ μ, ∀ x ∈ Module.End.eigenspace (rightDeriv s) μ,
      rightDeriv N x ∈ Module.End.eigenspace (rightDeriv s) μ := by
    intro μ x hx
    rw [Module.End.mem_eigenspace_iff, rightDeriv_comm hc, Module.End.mem_eigenspace_iff.1 hx,
      map_smul]
  have hgen : ∀ μ ∈ t, ∃ m : ℕ, ((T - μ • 1) ^ m) (c μ) = 0 := by
    intro μ _
    obtain ⟨m, hm⟩ := exists_pow_rightDeriv_eq_zero hN (c μ)
    refine ⟨m, ?_⟩
    have h : ∀ k : ℕ, ((T - μ • 1) ^ k) (c μ) = ((rightDeriv N) ^ k) (c μ) ∧
        ((rightDeriv N) ^ k) (c μ) ∈ Module.End.eigenspace (rightDeriv s) μ := by
      intro k
      induction k with
      | zero => exact ⟨by simp, by simpa using hct μ⟩
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih.1,
          hTN μ _ ih.2]
        exact ⟨rfl, hNE μ _ ih.2⟩
    rw [(h m).1, hm]
  have hfI : ∑ μ ∈ t, c μ ∈ I := by
    rw [hsum']
    exact fun g hg => hf0 g hg
  have hval : ∀ μ ∈ t, (rightDeriv N (c μ) : GL n ℂ → ℂ) 1 = 0 := by
    intro μ hμ
    have hcI : c μ ∈ I := mem_of_sum_mem_of_pow_eq_zero T I hT t c hgen hfI hμ
    have h : (T - μ • 1) (c μ) ∈ I := by
      simpa using sub_mem (hT _ hcI) (I.smul_mem μ hcI)
    rw [← hTN μ _ (hct μ)]
    exact h 1 (one_mem G)
  have h1 : deriv (fun z : ℂ => f (expUnit (z • N))) 0 =
      (rightDeriv N (∑ μ ∈ t, c μ) : GL n ℂ → ℂ) 1 := by
    rw [hsum', rightDeriv_apply]
    simp
  rw [h1, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_eq_zero hval

/-- **Jordan decomposition in the Lie algebra.**  Every matrix of the Lie algebra of a closed
subgroup is the sum of a diagonalisable and a nilpotent matrix of this Lie algebra, which commute
with each other and with every matrix that commutes with it. -/
theorem exists_jordan_parts (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) :
    ∃ s N : Matrix n n ℂ, s ∈ lieAlgebra G ∧ N ∈ lieAlgebra G ∧ X = s + N ∧
      (⨆ μ, Module.End.eigenspace (Matrix.toLin' s) μ = ⊤) ∧ IsNilpotent N ∧ Commute s N ∧
      ∀ Y : Matrix n n ℂ, Commute Y X → Commute Y s ∧ Commute Y N := by
  obtain ⟨ν, hν, σ, hσ, hνn, hσs, he⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := (Matrix.toLinAlgEquiv' X : Module.End ℂ (n → ℂ)))
  let e : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv'
  have hss : ⨆ μ, Module.End.eigenspace (Matrix.toLin' (e.symm σ)) μ = ⊤ := by
    have h : Matrix.toLin' (e.symm σ) = σ := e.apply_symm_apply σ
    rw [h]
    exact hσs.iSup_maxGenEigenspace_eq_top_iff.1 (Module.End.iSup_maxGenEigenspace_eq_top σ)
  have hcomm : ∀ τ ∈ Algebra.adjoin ℂ {e X}, ∀ Y : Matrix n n ℂ, Commute Y X →
      Commute Y (e.symm τ) := by
    intro τ hτ Y hY
    have h := Algebra.commute_of_mem_adjoin_singleton_of_commute hτ (hY.map e)
    have h' := h.map e.symm
    simpa using h'
  have hsum : X = e.symm σ + e.symm ν := by
    rw [← map_add, add_comm, ← he]
    exact (e.symm_apply_apply X).symm
  have hNn : IsNilpotent (e.symm ν) := hνn.map e.symm
  have hc : Commute (e.symm σ) (e.symm ν) :=
    ((hcomm ν hν (e.symm σ) ((hcomm σ hσ X (Commute.refl X)).symm)))
  have hN : e.symm ν ∈ lieAlgebra G :=
    nilpotent_part_mem_lieAlgebra hG (by rwa [← hsum]) hss hNn hc
  refine ⟨e.symm σ, e.symm ν, ?_, hN, hsum, hss, hNn, hc,
    fun Y hY => ⟨hcomm σ hσ Y hY, hcomm ν hν Y hY⟩⟩
  have : e.symm σ = X - e.symm ν := eq_sub_of_add_eq hsum.symm
  rw [this]
  exact sub_mem hX hN

end LinearAlgebraicGroup

end
