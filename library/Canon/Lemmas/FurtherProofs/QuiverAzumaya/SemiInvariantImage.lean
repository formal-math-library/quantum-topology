/-
Semi-invariants near a stable representation of a quiver from polynomials.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.OrbitFamily
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.PolynomialHom
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Semi-invariants near a stable point from polynomials

Let the coordinate ring `O(M_fr(Q, d)°)` act on a representation of `∏ GL_(d v)`, compatibly with
the changes of basis.  An equivariant map from the polynomials in a generic matrix then extends to
the polynomials in the entries of a representation of the quiver and of a matrix.  So near a
`θ`-stable point its image is spanned by semi-invariants.

## Main definitions

* `FurtherProofs.QuiverAzumaya.IsEquivariant`: the compatibility.
* `FurtherProofs.QuiverAzumaya.jointImage`: the extended map.

## Main results

* `FurtherProofs.QuiverAzumaya.mem_semiInvariants_sup`.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum Matrix
  MvPolynomial ShortProofs.QuiverStability ShortProofs.QuiverFinite
  FurtherNotions.QuantumGroup.ReductiveDatum
open RootPairing.Base (WeightRep)

open scoped TensorProduct

section Weight

variable {σ : Type*}

/-- A derivation that scales the variables by a function of their weights scales weight vectors. -/
theorem derivation_of_isWeightedHomogeneous {A : Type*} [AddCommGroup A] {w : σ → A} (L : A →+ ℂ)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) (hD : ∀ a, D (X a) = L (w a) • X a)
    {P : MvPolynomial σ ℂ} {κ : A} (hP : IsWeightedHomogeneous w P κ) : D P = L κ • P := by
  have key : ∀ (β : σ →₀ ℕ) (r : ℂ), D (monomial β r) = L (Finsupp.weight w β) • monomial β r := by
    intro β
    induction β using Finsupp.induction_linear with
    | zero => intro r; simp
    | add β γ hβ hγ =>
      intro r
      have e : monomial (β + γ) r = monomial β r * monomial γ 1 := by simp [monomial_mul]
      rw [e, Derivation.leibniz, hβ, hγ, map_add, map_add, smul_eq_mul, smul_eq_mul]
      simp only [smul_eq_C_mul, map_add]
      ring
    | single a n =>
      intro r
      have e : monomial (Finsupp.single a n) r = r • X a ^ n := by
        rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
      rw [e, Derivation.map_smul, Derivation.leibniz_pow, hD, Finsupp.weight_single, map_nsmul]
      simp only [smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, smul_add]
  | monomial β r hβ => rw [key, hβ]

/-- Eigenvectors of all derivations that scale the variables by their weights are weight vectors. -/
theorem isWeightedHomogeneous_of_derivation {S : Type*} {w : σ → S → ℤ}
    (D : S → Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ s a, D s (X a) = (w a s : ℂ) • X a) {P : MvPolynomial σ ℂ} {κ : S → ℤ}
    (hP : ∀ s, D s P = (κ s : ℂ) • P) : IsWeightedHomogeneous w P κ := by
  intro β hβ
  refine funext fun s => ?_
  have key : ∀ p, coeff β (D s p) = (Finsupp.weight w β s : ℂ) * coeff β p := fun p => by
    induction p using MvPolynomial.induction_on' with
    | monomial γ r =>
      classical
      rw [derivation_of_isWeightedHomogeneous
        ((Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom (fun _ : S => ℤ) s)) (D s) (hD s)
        (isWeightedHomogeneous_monomial w γ r rfl), coeff_smul, coeff_monomial]
      split_ifs with h
      · subst h; rfl
      · simp
    | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, mul_add]
  have h := key P
  rw [hP, coeff_smul, smul_eq_mul] at h
  exact_mod_cast (mul_right_cancel₀ hβ h).symm

end Weight

section Sum

variable {σ τ : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Linear maps that agree on the products of polynomials in the two kinds of variables agree. -/
theorem ext_rename_mul {f g : MvPolynomial (σ ⊕ τ) ℂ →ₗ[ℂ] M}
    (h : ∀ a b, f (rename Sum.inl a * rename Sum.inr b) = g (rename Sum.inl a * rename Sum.inr b)) :
    f = g := by
  let S : Submodule ℂ (MvPolynomial (σ ⊕ τ) ℂ) := Submodule.span ℂ
    {P | ∃ (a : MvPolynomial σ ℂ) (b : MvPolynomial τ ℂ), rename Sum.inl a * rename Sum.inr b = P}
  have hS : ∀ P, P ∈ S := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact Submodule.subset_span ⟨C c, 1, by simp⟩
    | add p q hp hq => exact add_mem hp hq
    | mul_X p e hp =>
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨a, b, rfl⟩ := hp
        rcases e with e | e
        · exact Submodule.subset_span ⟨a * X e, b, by simp only [map_mul, rename_X]; ring⟩
        · exact Submodule.subset_span ⟨a, b * X e, by simp only [map_mul, rename_X]; ring⟩
      | zero => rw [zero_mul]; exact zero_mem _
      | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
      | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
  refine LinearMap.ext fun P => ?_
  have h' : Set.EqOn f g (S : Set (MvPolynomial (σ ⊕ τ) ℂ)) :=
    LinearMap.eqOn_span (by rintro _ ⟨a, b, rfl⟩; exact h a b)
  exact h' (hS P)

/-- A monomial in two kinds of variables is a product, and its weight is the sum. -/
theorem exists_monomial_eq_mul {A : Type*} [AddCommGroup A] (w : σ ⊕ τ → A) (β : σ ⊕ τ →₀ ℕ)
    (r : ℂ) : ∃ (β₁ : σ →₀ ℕ) (β₂ : τ →₀ ℕ),
      monomial β r = rename Sum.inl (monomial β₁ r) * rename Sum.inr (monomial β₂ 1) ∧
        Finsupp.weight w β = Finsupp.weight (w ∘ Sum.inl) β₁ + Finsupp.weight (w ∘ Sum.inr) β₂ := by
  obtain ⟨β₁, β₂, rfl⟩ : ∃ (β₁ : σ →₀ ℕ) (β₂ : τ →₀ ℕ),
      β₁.mapDomain Sum.inl + β₂.mapDomain Sum.inr = β := by
    induction β using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add β γ hβ hγ =>
      obtain ⟨β₁, β₂, rfl⟩ := hβ
      obtain ⟨γ₁, γ₂, rfl⟩ := hγ
      exact ⟨β₁ + γ₁, β₂ + γ₂, by rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]; abel⟩
    | single e n =>
      rcases e with e | e
      · exact ⟨Finsupp.single e n, 0, by simp⟩
      · exact ⟨0, Finsupp.single e n, by simp⟩
  refine ⟨β₁, β₂, by simp [rename_monomial, monomial_mul], ?_⟩
  rw [map_add]
  congr 1 <;>
    exact Finsupp.sum_mapDomain_index (fun _ => zero_smul ℕ _) fun _ _ _ => add_smul _ _ _

/-- The linear map on polynomials in two kinds of variables with given values on products. -/
def productMap (B : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ →ₗ[ℂ] M) :
    MvPolynomial (σ ⊕ τ) ℂ →ₗ[ℂ] M :=
  TensorProduct.lift B ∘ₗ (aeval (Sum.elim (fun e => X e ⊗ₜ 1) fun e => 1 ⊗ₜ X e) :
    MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⊗[ℂ] MvPolynomial τ ℂ).toLinearMap

/-- Its values on products. -/
theorem productMap_mul (B : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ →ₗ[ℂ] M) (a : MvPolynomial σ ℂ)
    (b : MvPolynomial τ ℂ) : productMap B (rename Sum.inl a * rename Sum.inr b) = B a b := by
  have ha : aeval (fun e => (X e ⊗ₜ[ℂ] 1 : MvPolynomial σ ℂ ⊗[ℂ] MvPolynomial τ ℂ)) a = a ⊗ₜ 1 := by
    have h := comp_aeval_apply (f := X) (Algebra.TensorProduct.includeLeft :
      MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⊗[ℂ] MvPolynomial τ ℂ) a
    rw [aeval_X_left_apply] at h
    exact h.symm
  have hb : aeval (fun e => (1 ⊗ₜ[ℂ] X e : MvPolynomial σ ℂ ⊗[ℂ] MvPolynomial τ ℂ)) b = 1 ⊗ₜ b := by
    have h := comp_aeval_apply (f := X) (Algebra.TensorProduct.includeRight :
      MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⊗[ℂ] MvPolynomial τ ℂ) b
    rw [aeval_X_left_apply] at h
    exact h.symm
  have h : aeval (Sum.elim (fun e => (X e ⊗ₜ[ℂ] 1 : MvPolynomial σ ℂ ⊗[ℂ] MvPolynomial τ ℂ))
      fun e => 1 ⊗ₜ X e) (rename Sum.inl a * rename Sum.inr b) = a ⊗ₜ b := by
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, ha, hb,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (congrArg (TensorProduct.lift B) h).trans (TensorProduct.lift.tmul a b)

end Sum

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

/-- The weight of an entry of a representation. -/
def entryWeight (e : Q.Entry d) : (Σ v, Fin (d v)) → ℤ :=
  Pi.single ⟨_, e.2.1⟩ 1 - Pi.single ⟨_, e.2.2⟩ 1

/-- The value of the weight of a vertex on a basis vector. -/
theorem vertexWeight_eq (w r : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) (i : Fin (d r)) :
    vertexWeight w r μ i =
      μ fun j => (Pi.single (⟨r, i⟩ : Σ v, Fin (d v)) 1 : (Σ v, Fin (d v)) → ℤ) ⟨w, j⟩ := by
  by_cases h : r = w
  · subst h
    rw [vertexWeight_self]
    congr 1
    ext j
    simp [Pi.single_apply]
  · have e : (fun j => (Pi.single (⟨r, i⟩ : Σ v, Fin (d v)) 1 : (Σ v, Fin (d v)) → ℤ) ⟨w, j⟩) = 0 :=
      funext fun j => by simp [Ne.symm h]
    rw [e, map_zero, vertexWeight, dif_neg h]

variable [Fintype Q.I₁]

/-- The action on a polynomial in the entries. -/
theorem act_polyToFramed (v : Q.I₀) (X' : (gl (d v)).lieAlgebra ℂ)
    (a : MvPolynomial (Q.Entry d) ℂ) :
    ((FramedCoordinateRing.action Q d).atVertex v).act (envelopingAlgebra.ι _ ℂ X')
      (polyToFramed a) = polyToFramed (naturalDerivation v X' a) :=
  (framedAction_toFramed v _ a).trans (congrArg polyToFramed
    (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ (naturalDerivation v) X' a))

/-- The diagonal part of the action on a weight vector. -/
theorem act_h_polyToFramed {a : MvPolynomial (Q.Entry d) ℂ} {κ : (Σ v, Fin (d v)) → ℤ}
    (ha : IsWeightedHomogeneous entryWeight a κ) (v : Q.I₀) (η : (Fin (d v) → ℤ) →+ ℤ) :
    ((FramedCoordinateRing.action Q d).atVertex v).act
        (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ η)) (polyToFramed a) =
      (η (fun i => κ ⟨v, i⟩) : ℂ) • polyToFramed a := by
  let L : ((Σ v, Fin (d v)) → ℤ) →+ ℂ := (Int.castAddHom ℂ).comp (η.comp
    { toFun := fun κ i => κ ⟨v, i⟩, map_zero' := rfl, map_add' := fun _ _ => rfl })
  rw [act_polyToFramed, derivation_of_isWeightedHomogeneous L _ (fun e => ?_) ha, map_smul]
  · rfl
  · refine (naturalDerivation_h v e.1 e.2.1 e.2.2 η).trans ?_
    rw [vertexWeight_eq, vertexWeight_eq, ← map_sub]
    rfl

omit [DecidableEq Q.I₀] [Fintype Q.I₁] in
/-- The joint derivation on the entries of a representation. -/
theorem jointDerivation_rename_inl {κ : Type} (A : VertexMatrices Q d ℂ)
    (a : MvPolynomial (Q.Entry d) ℂ) :
    jointDerivation (κ := κ) A (rename Sum.inl a) = rename Sum.inl (familyDerivation A a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p e hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, jointDerivation_inl, smul_eq_mul, map_add]

omit [Fintype Q.I₁] in
/-- The joint derivation of a matrix unit on the entries of a matrix. -/
theorem jointDerivation_rename_inr (v : Q.I₀) (i j : Fin (d v))
    (b : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :
    jointDerivation (actingFamily v (Matrix.single i j 1)) (rename Sum.inr b) =
      rename Sum.inr (rowDerivation ⟨v, j⟩ ⟨v, i⟩ b) := by
  induction b using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p e hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, jointDerivation_inr, smul_eq_mul, map_add,
      rowDerivation_X]
    congr 2
    obtain ⟨⟨r, k⟩, c⟩ := e
    by_cases h : r = v
    · subst h
      simp only [actingFamily, LieHom.coe_mk, vertexMatrix_self, Matrix.single_apply]
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk, Ne.symm hk]
    · simp [actingFamily, vertexMatrix_of_ne h, h]

variable [Fintype Q.I₀] {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- An action of the coordinate ring on a representation of `∏ GL_(d v)` that commutes with the
changes of basis. -/
structure IsEquivariant (ρ : WeightRep ℂ (base (vertexDatum d)) M)
    (T : FramedCoordinateRing ℂ Q d →ₗ[ℂ] M →ₗ[ℂ] M) : Prop where
  one : ∀ m, T 1 m = m
  map_e : ∀ p z m, ρ.e (simpleEquiv _ p) (T z m) =
    T (((FramedCoordinateRing.action Q d).atVertex p.1).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl (d p.1)) ℂ p.2)) z) m +
        T z (ρ.e (simpleEquiv _ p) m)
  map_f : ∀ p z m, ρ.f (simpleEquiv _ p) (T z m) =
    T (((FramedCoordinateRing.action Q d).atVertex p.1).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl (d p.1)) ℂ p.2)) z) m +
        T z (ρ.f (simpleEquiv _ p) m)
  mem_wt : ∀ z κ μ m, (∀ v η, ((FramedCoordinateRing.action Q d).atVertex v).act
      (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ η)) z =
        (η (fun i => κ ⟨v, i⟩) : ℂ) • z) → m ∈ ρ.wt μ → T z m ∈ ρ.wt (κ + μ)

variable {ρ : WeightRep ℂ (base (vertexDatum d)) M} (h : PolynomialHom ρ)
  (T : FramedCoordinateRing ℂ Q d →ₗ[ℂ] M →ₗ[ℂ] M)

/-- The image of a polynomial in the entries of a representation and of a matrix. -/
def jointImage : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ →ₗ[ℂ] M :=
  productMap ((T ∘ₗ polyToFramed.toLinearMap).compl₂ h.ν)

/-- Its values on products. -/
theorem jointImage_mul (a : MvPolynomial (Q.Entry d) ℂ)
    (b : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :
    jointImage h T (rename Sum.inl a * rename Sum.inr b) = T (polyToFramed a) (h.ν b) :=
  productMap_mul _ a b

variable {T} (hT : IsEquivariant ρ T)
include hT

/-- The image commutes with the raising operators. -/
theorem jointImage_e (p : Σ v, Fin (d v - 1))
    (H : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :
    jointImage h T (jointDerivation (actingFamily p.1
      (Matrix.single (lowIndex (d p.1) p.2) (highIndex (d p.1) p.2) 1)) H) =
        ρ.e (simpleEquiv _ p) (jointImage h T H) := by
  refine LinearMap.congr_fun (f := jointImage h T ∘ₗ (jointDerivation (actingFamily p.1
    (Matrix.single (lowIndex (d p.1) p.2) (highIndex (d p.1) p.2) 1))).toLinearMap)
    (g := ρ.e (simpleEquiv _ p) ∘ₗ jointImage h T) (ext_rename_mul fun a b => ?_) H
  change jointImage h T (jointDerivation _ (rename Sum.inl a * rename Sum.inr b)) =
    ρ.e _ (jointImage h T (rename Sum.inl a * rename Sum.inr b))
  have e₁ : naturalDerivation p.1 (lieAlgebra.e (gl (d p.1)) ℂ p.2) a = familyDerivation
      (actingFamily p.1 (Matrix.single (lowIndex (d p.1) p.2) (highIndex (d p.1) p.2) 1)) a := by
    rw [← lieVectorRep_e]
    rfl
  rw [Derivation.leibniz, jointDerivation_rename_inl, jointDerivation_rename_inr,
    smul_eq_mul, smul_eq_mul, map_add, mul_comm (rename Sum.inr b), jointImage_mul, jointImage_mul,
    jointImage_mul, hT.map_e, act_polyToFramed, e₁, add_comm, ← h.map_e]
  rfl

/-- The image commutes with the lowering operators. -/
theorem jointImage_f (p : Σ v, Fin (d v - 1))
    (H : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :
    jointImage h T (jointDerivation (actingFamily p.1
      (Matrix.single (highIndex (d p.1) p.2) (lowIndex (d p.1) p.2) 1)) H) =
        ρ.f (simpleEquiv _ p) (jointImage h T H) := by
  refine LinearMap.congr_fun (f := jointImage h T ∘ₗ (jointDerivation (actingFamily p.1
    (Matrix.single (highIndex (d p.1) p.2) (lowIndex (d p.1) p.2) 1))).toLinearMap)
    (g := ρ.f (simpleEquiv _ p) ∘ₗ jointImage h T) (ext_rename_mul fun a b => ?_) H
  change jointImage h T (jointDerivation _ (rename Sum.inl a * rename Sum.inr b)) =
    ρ.f _ (jointImage h T (rename Sum.inl a * rename Sum.inr b))
  have e₁ : naturalDerivation p.1 (lieAlgebra.f (gl (d p.1)) ℂ p.2) a = familyDerivation
      (actingFamily p.1 (Matrix.single (highIndex (d p.1) p.2) (lowIndex (d p.1) p.2) 1)) a := by
    rw [← lieVectorRep_f]
    rfl
  rw [Derivation.leibniz, jointDerivation_rename_inl, jointDerivation_rename_inr,
    smul_eq_mul, smul_eq_mul, map_add, mul_comm (rename Sum.inr b), jointImage_mul, jointImage_mul,
    jointImage_mul, hT.map_f, act_polyToFramed, e₁, add_comm, ← h.map_f]
  rfl

/-- The image of a weight vector. -/
theorem jointImage_mem_wt {κ : (Σ v, Fin (d v)) → ℤ}
    {H : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ}
    (hH : IsWeightedHomogeneous (Sum.elim entryWeight rowWeight) H κ) :
    jointImage h T H ∈ ρ.wt fun s => κ s - h.N s.1 := by
  induction hH using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | monomial β r hβ =>
    obtain ⟨β₁, β₂, e, hw⟩ := exists_monomial_eq_mul (Sum.elim entryWeight rowWeight) β r
    rw [e, jointImage_mul]
    have h₁ := act_h_polyToFramed (Q := Q) (d := d)
      (isWeightedHomogeneous_monomial entryWeight β₁ r rfl)
    have h₂ := h.mem_wt _ _ (isWeightedHomogeneous_monomial rowWeight β₂ 1 rfl)
    have h₃ := hT.mem_wt _ _ _ _ h₁ h₂
    convert h₃ using 2
    funext s
    rw [← hβ, hw, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact add_sub_assoc _ _ _

/-- **Semi-invariant polynomials have semi-invariant images.** -/
theorem jointImage_semiInvariant {χ : Q.I₀ → ℤ}
    {H : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ}
    (hH : ∀ A, jointDerivation A H = (∑ v, (χ v : ℂ) * (A v).trace) • H) :
    jointImage h T H ∈ ρ.wt (fun s => χ s.1 - h.N s.1) ∧
      ∀ i, ρ.e i (jointImage h T H) = 0 ∧ ρ.f i (jointImage h T H) = 0 := by
  have htrace : ∀ (v : Q.I₀) (A : Matrix (Fin (d v)) (Fin (d v)) ℂ),
      ∑ w, (χ w : ℂ) * (actingFamily v A w).trace = χ v * A.trace := fun v A => by
    rw [Finset.sum_eq_single v (fun w _ hw => by simp [actingFamily, vertexMatrix_of_ne hw])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp [actingFamily, vertexMatrix_self]
  refine ⟨jointImage_mem_wt h hT (isWeightedHomogeneous_of_derivation (fun s => jointDerivation
    (actingFamily s.1 (Matrix.single s.2 s.2 1))) (fun s a => ?_) fun s => ?_), fun i => ?_⟩
  · obtain ⟨v, i⟩ := s
    rcases a with e | x
    · let η : (Fin (d v) → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) i
      have e₁ : naturalDerivation v (lieAlgebra.h (gl (d v)) ℂ η) =
          familyDerivation (Q := Q) (actingFamily v (Matrix.single i i 1)) := by
        have : Matrix.single i i (1 : ℂ) =
            lieVectorRep (d v) (lieAlgebra.h (gl (d v)) ℂ η) := by
          rw [lieVectorRep_h]
          ext j k
          by_cases hj : j = i
          · subst hj
            simp [η, coweightMatrix, Matrix.single_apply, Matrix.diagonal_apply]
          · simp [η, coweightMatrix, Matrix.diagonal_apply, Ne.symm hj]
        rw [this]
        rfl
      have e₂ := naturalDerivation_h v e.1 e.2.1 e.2.2 η
      rw [jointDerivation_inl, ← e₁]
      refine (congrArg _ e₂).trans ?_
      rw [vertexWeight_eq, vertexWeight_eq, map_smul]
      exact congrArg (_ • ·) (rename_X _ _)
    · have e₁ := jointDerivation_rename_inr (Q := Q) v i i (X x)
      rw [rename_X, rowDerivation_X] at e₁
      rw [e₁]
      obtain ⟨r, c⟩ := x
      by_cases hx : r = ⟨v, i⟩
      · subst hx
        simp
      · simp [hx]
  · rw [hH, htrace, Matrix.trace_single_eq_same, mul_one]
  · obtain ⟨p, rfl⟩ := (simpleEquiv (vertexDatum d)).surjective i
    rw [← jointImage_e h hT, ← jointImage_f h hT, hH, hH, htrace, htrace,
      Matrix.trace_single_eq_of_ne _ _ _ (by simp [Fin.ext_iff]),
      Matrix.trace_single_eq_of_ne _ _ _ (by simp [Fin.ext_iff])]
    simp

omit [Fintype Q.I₀] hT in
/-- The value of a polynomial at a point. -/
theorem apply_polyToFramed (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ)
    (a : MvPolynomial (Q.Entry d) ℂ) :
    x (polyToFramed a) = eval (coordinates x) a := by
  rw [← coe_aeval_eq_eval]
  have h : (x.comp polyToFramed : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] ℂ) = aeval (coordinates x) :=
    MvPolynomial.algHom_ext fun e => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h a

/-- **Semi-invariants near a stable point**: modulo the functions that vanish there the image of a
polynomial is a sum of semi-invariants. -/
theorem exists_semiInvariant_sub_mem {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : FramedCoordinateRing.IsStablePoint θ x) (hn : h.n = ∑ v, h.N v * d v)
    (ψ : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ) :
    ∃ (J : ℕ) (s : Fin J → M), (∀ j : Fin J, s j ∈ ρ.wt (fun t => (j : ℕ) * θ t.1) ∧
        ∀ i, ρ.e i (s j) = 0 ∧ ρ.f i (s j) = 0) ∧
      h.ν ψ - ∑ j, s j ∈ Submodule.span ℂ {m | ∃ z m', x z = 0 ∧ T z m' = m} := by
  have hψ : h.ν ψ = h.ν (homogeneousComponent h.n ψ) := by
    conv_lhs => rw [← sum_homogeneousComponent ψ]
    rw [map_sum]
    refine Finset.sum_eq_single _ (fun k _ hk => h.eq_zero _ k hk
      (homogeneousComponent_isHomogeneous k ψ)) fun hk => ?_
    rw [homogeneousComponent_eq_zero _ _ (by simpa using hk), map_zero]
  have hhom : (homogeneousComponent h.n ψ).IsHomogeneous (∑ v, h.N v * d v) :=
    hn ▸ homogeneousComponent_isHomogeneous h.n ψ
  obtain ⟨J, H, hH, hA⟩ := exists_semiInvariant_family hx h.N hhom
  refine ⟨J, fun j => jointImage h T (H j), fun j => ?_, ?_⟩
  · simpa using jointImage_semiInvariant h hT (χ := fun v => (j : ℕ) * θ v + h.N v) (hA j)
  set P := Submodule.span ℂ {m | ∃ z m', x z = 0 ∧ T z m' = m}
  let ev : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ →ₐ[ℂ]
      MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ :=
    aeval (Sum.elim (C ∘ coordinates x) X)
  have hev : ∑ j, ev (H j) = homogeneousComponent h.n ψ := MvPolynomial.funext fun k => by
    have e : (eval k).comp ev.toRingHom = eval (Sum.elim (coordinates x) k) :=
      MvPolynomial.ringHom_ext (fun c => by simp [ev]) (by rintro (e | e) <;> simp [ev])
    rw [← hH, map_sum]
    exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun e (H j)
  have key : P.mkQ ∘ₗ jointImage h T = P.mkQ ∘ₗ h.ν ∘ₗ ev.toLinearMap :=
    ext_rename_mul fun a b => by
      have e : ev (rename Sum.inl a * rename Sum.inr b) = eval (coordinates x) a • b := by
        rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
          aeval_X_left_apply, smul_eq_C_mul]
        exact congrArg (· * b) (comp_aeval_apply (f := coordinates x)
          (Algebra.ofId ℂ (MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ)) a).symm
      change P.mkQ (jointImage h T (rename Sum.inl a * rename Sum.inr b)) =
        P.mkQ (h.ν (ev (rename Sum.inl a * rename Sum.inr b)))
      rw [jointImage_mul, e, map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine Submodule.subset_span ⟨polyToFramed a - algebraMap ℂ _ (eval (coordinates x) a), h.ν b,
        ?_, ?_⟩
      · rw [map_sub, apply_polyToFramed, AlgHom.commutes]
        exact sub_self _
      · rw [map_sub, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, map_smul,
          LinearMap.smul_apply, hT.one]
  rw [← Submodule.Quotient.mk_eq_zero, hψ, ← hev, ← Submodule.mkQ_apply, map_sub, map_sum, map_sum,
    map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => (LinearMap.congr_fun key (H j)).symm

omit h in
/-- **A locally finite representation is spanned by semi-invariants near a stable point.** -/
theorem mem_semiInvariants_sup {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : FramedCoordinateRing.IsStablePoint θ x)
    (hfin : ∀ m : M, ∃ W : Submodule ℂ M, m ∈ W ∧ Module.Finite ℂ W ∧ ρ.IsStable W)
    (hwt : ∀ μ, ρ.wt μ ≠ ⊥ → ∑ s, μ s = 0) (m : M) :
    m ∈ Submodule.span ℂ {s | ∃ j : ℕ, s ∈ ρ.wt (fun t => j * θ t.1) ∧
        ∀ i, ρ.e i s = 0 ∧ ρ.f i s = 0} ⊔
      Submodule.span ℂ {m | ∃ z m', x z = 0 ∧ T z m' = m} := by
  refine Submodule.span_le.2 ?_ (mem_span_polynomialHom ρ hfin hwt m)
  rintro _ ⟨h, ψ, hn, rfl⟩
  obtain ⟨J, s, hs, hsub⟩ := exists_semiInvariant_sub_mem h hT hx hn ψ
  rw [SetLike.mem_coe, ← sub_add_cancel (h.ν ψ) (∑ j, s j)]
  exact add_mem (Submodule.mem_sup_right hsub) (sum_mem fun j _ =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨j, hs j⟩))

end FurtherProofs.QuiverAzumaya

end
