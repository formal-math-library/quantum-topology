/-
The group algebra of the first Frobenius kernel as a quotient of `U(gl)`.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.RegularQuotient
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The group algebra of height one and `U(gl)`

A matrix acts on the coordinate algebra of the first Frobenius kernel by the derivation that
multiplies the generic matrix on the right.  It commutes with the coproduct, so followed by the
counit it gives a homomorphism of `U(gl)` to the dual.  It is onto, as the derivations of the
elementary matrices lower the degree by the partial derivatives, and it kills the central family.

## Main definitions

* `GarsideBaxter.FiniteGeneration.GeneralLinear.envelopingToDistribution`: the homomorphism.

## Main results

* `GarsideBaxter.FiniteGeneration.GeneralLinear.isQuotientBy_envelopingToDistribution`: it
  presents the quotient by the central family.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.isFiniteOver_memberClass`: so finite-dimensional
  modules are finite over the classes of the members.
-/

noncomputable section

universe u

open MvPolynomial CentralRegular Coalgebra CategoryTheory
open scoped TensorProduct ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration.GeneralLinear

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p]

/-- Right multiplication of the generic matrix `1 + x` by a matrix, as a derivation. -/
def polyDerivation (X : Matrix ι ι k) : Derivation k (MvPolynomial (ι × ι) k)
    (MvPolynomial (ι × ι) k) :=
  mkDerivation k fun v => C (X v.1 v.2) + ∑ a, X a v.2 • MvPolynomial.X (v.1, a)

omit hp [DecidableEq ι] in
/-- The derivation kills the relations. -/
theorem polyDerivation_mem_powerIdeal (X : Matrix ι ι k) {f : MvPolynomial (ι × ι) k}
    (hf : f ∈ powerIdeal k ι p 1) : polyDerivation X f ∈ powerIdeal k ι p 1 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hg
    show polyDerivation X (monomial _ 1) ∈ _
    rw [← X_pow_eq_monomial, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, Nat.cast_pow,
      CharP.cast_eq_zero, zero_pow one_ne_zero, zero_smul]
    exact zero_mem _
  | zero => simp
  | add g h _ _ hg hh => rw [map_add]; exact add_mem hg hh
  | smul r g hg' hg =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_right _ _ hg')

/-- The linear map of the coordinate algebra induced by the derivation. -/
def coordAction (X : Matrix ι ι k) : Coordinate k ι p 1 →ₗ[k] (Coordinate k ι p 1) :=
  ((powerIdeal k ι p 1).restrictScalars k).mapQ ((powerIdeal k ι p 1).restrictScalars k)
      (polyDerivation X).toLinearMap fun _ hf => polyDerivation_mem_powerIdeal X hf

omit hp [DecidableEq ι] in
/-- The induced map on a class. -/
theorem coordAction_mk (X : Matrix ι ι k) (f : MvPolynomial (ι × ι) k) :
    coordAction X (Coordinate.mk k ι p 1 f) = Coordinate.mk k ι p 1 (polyDerivation X f) :=
  rfl

/-- The derivation of the coordinate algebra given by a matrix. -/
def coordDerivation (X : Matrix ι ι k) : Derivation k (Coordinate k ι p 1) (Coordinate k ι p 1) :=
  Derivation.mk' (coordAction X) fun a b => by
    obtain ⟨f, rfl⟩ := Coordinate.mk_surjective k ι p 1 a
    obtain ⟨g, rfl⟩ := Coordinate.mk_surjective k ι p 1 b
    rw [← map_mul, coordAction_mk, coordAction_mk, coordAction_mk, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]

omit hp [DecidableEq ι] in
/-- The induced derivation on a class. -/
theorem coordDerivation_mk (X : Matrix ι ι k) (f : MvPolynomial (ι × ι) k) :
    coordDerivation X (Coordinate.mk k ι p 1 f) = Coordinate.mk k ι p 1 (polyDerivation X f) :=
  rfl

omit [Fintype ι] [DecidableEq ι] hp [CharP k p] in
/-- Maps with the rule of Leibniz over a homomorphism are determined by the coordinates. -/
theorem eq_of_leibniz {T : Type*} [CommRing T] [Algebra k T] (Φ : Coordinate k ι p 1 →ₐ[k] T)
    {F G : Coordinate k ι p 1 →ₗ[k] T} (hF : ∀ a b, F (a * b) = Φ a * F b + Φ b * F a)
    (hG : ∀ a b, G (a * b) = Φ a * G b + Φ b * G a)
    (h : ∀ v, F (Coordinate.coord k p 1 v) = G (Coordinate.coord k p 1 v)) : F = G := by
  have hone : F 1 = 0 ∧ G 1 = 0 := ⟨by simpa using hF 1 1, by simpa using hG 1 1⟩
  refine LinearMap.ext fun a => ?_
  obtain ⟨f, rfl⟩ := Coordinate.mk_surjective k ι p 1 a
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul, hone.1, hone.2]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, hF, hG, hf, show Coordinate.mk k ι p 1 (MvPolynomial.X v) =
      Coordinate.coord k p 1 v from rfl, h v]

omit hp in
/-- The derivation multiplies the generic matrix on the right. -/
theorem coordDerivation_entry (X : Matrix ι ι k) (i j : ι) :
    coordDerivation X (Coordinate.entry k ι p 1 i j) =
      ∑ a, X a j • Coordinate.entry k ι p 1 i a := by
  have hd : coordDerivation X ((1 : Matrix ι ι (Coordinate k ι p 1)) i j) = 0 := by
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  rw [Coordinate.entry_apply, map_add, hd, zero_add, Coordinate.coord, coordDerivation_mk,
    polyDerivation, mkDerivation_X, map_add, map_sum]
  simp only [map_smul, Coordinate.entry_apply, smul_add, Finset.sum_add_distrib,
    Coordinate.coord]
  congr 1
  simp [Matrix.one_apply, ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]

omit [Fintype ι] hp [CharP k p] in
/-- Two derivations of the coordinate algebra that agree on the entries are equal. -/
theorem derivation_ext_entry {D D' : Derivation k (Coordinate k ι p 1) (Coordinate k ι p 1)}
    (h : ∀ i j, D (Coordinate.entry k ι p 1 i j) = D' (Coordinate.entry k ι p 1 i j)) : D = D' := by
  refine Derivation.ext fun a => LinearMap.congr_fun (eq_of_leibniz
      (AlgHom.id k (Coordinate k ι p 1))
    (F := D.toLinearMap) (G := D'.toLinearMap) (fun a b => ?_) (fun a b => ?_) fun v => ?_) a
  · exact (D.leibniz a b).trans (by simp [smul_eq_mul])
  · exact (D'.leibniz a b).trans (by simp [smul_eq_mul])
  · have := h v.1 v.2
    have hd : ∀ E : Derivation k (Coordinate k ι p 1) (Coordinate k ι p 1), E
        ((1 : Matrix ι ι (Coordinate k ι p 1)) v.1 v.2) = 0 := fun E => by
      rcases eq_or_ne v.1 v.2 with hv | hv <;> simp [Matrix.one_apply, hv]
    rwa [Coordinate.entry_apply, map_add, map_add, hd, hd, zero_add, zero_add] at this

variable (k ι p) in
/-- The action of the matrices. -/
def coordLieHom : Matrix ι ι k →ₗ⁅k⁆ Module.End k (Coordinate k ι p 1) where
  toFun X := (coordDerivation X).toLinearMap
  map_add' X Y := by
    have h : coordDerivation (p := p) (X + Y) = coordDerivation X + coordDerivation Y :=
      derivation_ext_entry fun i j => by
        simp [coordDerivation_entry, add_smul, Finset.sum_add_distrib]
    rw [h]
    rfl
  map_smul' c X := by
    have h : coordDerivation (p := p) (c • X) = c • coordDerivation X :=
      derivation_ext_entry fun i j => by simp [coordDerivation_entry, smul_smul, Finset.smul_sum]
    rw [h]
    rfl
  map_lie' {X Y} := by
    have h : coordDerivation (p := p) ⁅X, Y⁆ = ⁅coordDerivation X, coordDerivation Y⁆ :=
      derivation_ext_entry fun i j => by
        simp only [Derivation.commutator_apply, coordDerivation_entry, map_sum, Derivation.map_smul,
          LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, sub_smul,
          Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
        congr 1 <;> (rw [Finset.sum_comm]; simp [mul_comm])
    rw [h]
    exact Derivation.commutator_coe_linear_map

variable (k ι p) in
/-- The action of the enveloping algebra on the coordinate algebra. -/
def coordRep : UniversalEnvelopingAlgebra k (Matrix ι ι k) →ₐ[k] Module.End k (Coordinate k ι p 1)
    :=
  UniversalEnvelopingAlgebra.lift k (coordLieHom k ι p)

omit hp in
/-- A matrix acts by its derivation. -/
theorem coordRep_ι (X : Matrix ι ι k) (z : Coordinate k ι p 1) :
    coordRep k ι p (UniversalEnvelopingAlgebra.ι k X) z = coordDerivation X z :=
  congrArg (fun F : Module.End k (Coordinate k ι p 1) => F z)
      (UniversalEnvelopingAlgebra.lift_ι_apply k _ X)

/-- The action of a derivation commutes with the coproduct. -/
theorem comul_coordDerivation (X : Matrix ι ι k) :
    comul (R := k) ∘ₗ (coordDerivation X : Derivation k (Coordinate k ι p 1)
        (Coordinate k ι p 1)).toLinearMap =
      (coordDerivation X).toLinearMap.lTensor (Coordinate k ι p 1) ∘ₗ comul := by
  have key : ∀ s t : (Coordinate k ι p 1) ⊗[k] (Coordinate k ι p 1),
      (coordDerivation X).toLinearMap.lTensor (Coordinate k ι p 1) (s * t) =
      s * (coordDerivation X).toLinearMap.lTensor (Coordinate k ι p 1) t +
        t * (coordDerivation X).toLinearMap.lTensor (Coordinate k ι p 1) s := fun s t => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]; abel
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [mul_add, map_add, hc, hd, add_mul]; abel
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add, mul_comm c]
  refine eq_of_leibniz (Bialgebra.comulAlgHom k (Coordinate k ι p 1)) (fun a b => ?_)
      (fun a b => ?_) fun v => ?_
  · simp [Derivation.leibniz, smul_eq_mul, Bialgebra.comul_mul]
  · simp [Bialgebra.comul_mul, key]
  · have hentry : Coordinate.coord k p 1 v =
        Coordinate.entry k ι p 1 v.1 v.2 - (1 : Matrix ι ι (Coordinate k ι p 1)) v.1 v.2 := by
      simp [Coordinate.entry_apply]
    rw [hentry, map_sub, map_sub]
    have hone : (comul (R := k) ∘ₗ (coordDerivation X : Derivation k (Coordinate k ι p 1)
        (Coordinate k ι p 1)).toLinearMap)
        ((1 : Matrix ι ι (Coordinate k ι p 1)) v.1 v.2) =
        ((coordDerivation X).toLinearMap.lTensor (Coordinate k ι p 1) ∘ₗ comul)
            ((1 : Matrix ι ι (Coordinate k ι p 1)) v.1 v.2) := by
      rcases eq_or_ne v.1 v.2 with h | h <;>
        simp [Matrix.one_apply, h, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    rw [hone]
    congr 1
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, coordDerivation_entry, map_sum,
      map_smul, Coordinate.comul_entry, LinearMap.lTensor_tmul, Finset.smul_sum,
      TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    exact Finset.sum_comm

/-- The action of the enveloping algebra commutes with the coproduct. -/
theorem comul_coordRep (u : UniversalEnvelopingAlgebra k (Matrix ι ι k)) :
    comul (R := k) ∘ₗ coordRep k ι p u = (coordRep k ι p u).lTensor (Coordinate k ι p 1) ∘ₗ comul :=
        by
  have hu : u ∈ Submodule.span k (Set.range
      (DerivationPairing.exponentWord (Matrix.stdBasis k ι ι))) := by
    rw [span_exponentWord_matrix]
    trivial
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [DerivationPairing.exponentWord]
    generalize (Finsupp.toMultiset a).toList = l
    induction l with
    | nil => simp [Module.End.one_eq_id]
    | cons v l ih =>
      have hgen : coordRep k ι p (UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k ι ι v)) =
          (coordDerivation (Matrix.stdBasis k ι ι v)).toLinearMap :=
        LinearMap.ext (coordRep_ι _)
      rw [List.map_cons, List.prod_cons, map_mul, hgen, Module.End.mul_eq_comp, ←
          LinearMap.comp_assoc,
        comul_coordDerivation, LinearMap.comp_assoc, ih, LinearMap.lTensor_comp,
        LinearMap.comp_assoc]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.comp_add, ha, hb, LinearMap.lTensor_add,
      LinearMap.add_comp]
  | smul c a _ ha => rw [map_smul, LinearMap.comp_smul, ha, LinearMap.lTensor_smul,
      LinearMap.smul_comp]

variable (k ι p) in
/-- The functional of an element: its action followed by the counit. -/
def evalRep : UniversalEnvelopingAlgebra k (Matrix ι ι k) →ₗ[k] Distribution k ι p 1 where
  toFun u := (Hopf.Dual.linearEquiv k (Coordinate k ι p 1)).symm
      (Coalgebra.counit ∘ₗ coordRep k ι p u)
  map_add' u v := by rw [map_add, LinearMap.comp_add, map_add]
  map_smul' c u := by rw [map_smul, LinearMap.comp_smul, map_smul]; rfl

/-- The values of the functional of an element. -/
theorem evalRep_apply (u : UniversalEnvelopingAlgebra k (Matrix ι ι k)) (z : Coordinate k ι p 1) :
    evalRep k ι p u z = Coalgebra.counit (R := k) (coordRep k ι p u z) :=
  rfl

/-- The action is recovered from the functional. -/
theorem coordRep_eq_rid (v : UniversalEnvelopingAlgebra k (Matrix ι ι k)) (z : Coordinate k ι p 1) :
    coordRep k ι p v z = ∑ i ∈ (ℛ k z).index,
      evalRep k ι p v ((ℛ k z).right i) • (ℛ k z).left i := by
  have h := LinearMap.congr_fun (comul_coordRep v) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k z).eq, map_sum] at h
  have h' := congrArg (fun t => TensorProduct.rid k (Coordinate k ι p 1)
      ((Coalgebra.counit (R := k)).lTensor (Coordinate k ι p 1) t)) h
  simp only [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, map_sum,
    LinearMap.lTensor_tmul] at h'
  exact h'

/-- The functional of a product is the product of the functionals. -/
theorem evalRep_mul (u v : UniversalEnvelopingAlgebra k (Matrix ι ι k)) :
    evalRep k ι p (u * v) = evalRep k ι p u * evalRep k ι p v := by
  refine Hopf.Dual.ext fun z => ?_
  rw [Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k z).eq.symm, evalRep_apply, map_mul,
    Module.End.mul_apply, coordRep_eq_rid v z, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

variable (k ι p) in
/-- **The homomorphism of `U(gl)` to the group algebra of height one.** -/
def envelopingToDistribution :
    UniversalEnvelopingAlgebra k (Matrix ι ι k) →ₐ[k] Distribution k ι p 1 :=
  AlgHom.ofLinearMap (evalRep k ι p)
    (Hopf.Dual.ext fun z => by rw [evalRep_apply, map_one, Hopf.Dual.one_apply]; rfl) evalRep_mul

/-- The values of the homomorphism. -/
theorem envelopingToDistribution_apply (u : UniversalEnvelopingAlgebra k (Matrix ι ι k))
    (z : Coordinate k ι p 1) : envelopingToDistribution k ι p u z = Coalgebra.counit (R := k)
        (coordRep k ι p u z) :=
  rfl

omit hp in
/-- The iterate of a derivation on the generic matrix. -/
theorem coordRep_pow_entry (X : Matrix ι ι k) (n : ℕ) (i j : ι) :
    coordRep k ι p (UniversalEnvelopingAlgebra.ι k X ^ n) (Coordinate.entry k ι p 1 i j) =
      ∑ a, (X ^ n) a j • Coordinate.entry k ι p 1 i a := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, coordRep_ι, coordDerivation_entry, map_sum]
    simp only [map_smul, ih, Finset.smul_sum, smul_smul, pow_succ, Matrix.mul_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [mul_comm]

/-- The homomorphism kills the central family. -/
theorem envelopingToDistribution_glCentralFamily (v : ι × ι) :
    envelopingToDistribution k ι p (glCentralFamily k ι p v) = 0 := by
  set X := Matrix.single v.1 v.2 (1 : k)
  suffices h : coordRep k ι p (glCentralElement p X) = 0 by
    refine Hopf.Dual.ext fun z => ?_
    rw [envelopingToDistribution_apply]
    show Coalgebra.counit (R := k) (coordRep k ι p (glCentralElement p X) z) = _
    rw [h, LinearMap.zero_apply, map_zero]
    rfl
  have hp0 := hp.out.ne_zero
  let T : Module.End k (Coordinate k ι p 1) := coordRep k ι p (UniversalEnvelopingAlgebra.ι k X)
  have hmul : ∀ a : (Coordinate k ι p 1), T * LinearMap.mulLeft k a - LinearMap.mulLeft k a * T =
      LinearMap.mulLeft k (T a) := fun a => LinearMap.ext fun b => by
    have hT : ∀ c, T c = coordDerivation X c := coordRep_ι X
    simp [hT, Derivation.leibniz, smul_eq_mul, mul_comm b]
  have hsemi : Function.Semiconj (fun a : (Coordinate k ι p 1) => LinearMap.mulLeft k a) (⇑T)
      (fun F : Module.End k (Coordinate k ι p 1) => T * F - F * T) := fun a => (hmul a).symm
  have hleib : ∀ a b : (Coordinate k ι p 1), (T ^ p) (a * b) = a * (T ^ p) b + b * (T ^ p) a := fun
      a b => by
    have h := LinearMap.congr_fun ((hsemi.iterate_right p).eq a) b
    rw [iterate_commutator_char (k := k) p T, ← Module.End.coe_pow] at h
    simp only [LinearMap.mulLeft_apply, LinearMap.sub_apply, Module.End.mul_apply] at h
    rw [mul_comm b, h]
    abel
  have hzero : coordRep k ι p (glCentralElement p X) = T ^ p -
      (coordDerivation (X ^ p) : Derivation k (Coordinate k ι p 1) (Coordinate k ι p 1)).toLinearMap
          := by
    rw [glCentralElement, map_sub, map_pow]
    congr 1
    exact LinearMap.ext (coordRep_ι _)
  rw [hzero, sub_eq_zero]
  refine eq_of_leibniz (AlgHom.id k (Coordinate k ι p 1)) hleib
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul]) fun w => ?_
  have hentry : Coordinate.coord k p 1 w =
      Coordinate.entry k ι p 1 w.1 w.2 - (1 : Matrix ι ι (Coordinate k ι p 1)) w.1 w.2 := by
    simp [Coordinate.entry_apply]
  have hTone : (T ^ p) (1 : Coordinate k ι p 1) = 0 := by simpa using hleib 1 1
  rw [hentry, map_sub, map_sub, Derivation.coeFn_coe, coordDerivation_entry, ← map_pow,
    coordRep_pow_entry, map_pow]
  congr 1
  rcases eq_or_ne w.1 w.2 with h | h
  · rw [h, Matrix.one_apply_eq, Derivation.map_one_eq_zero]
    exact hTone
  · rw [Matrix.one_apply_ne h, map_zero, map_zero]

omit [Fintype ι] [DecidableEq ι] hp [CharP k p] in
/-- A derivation that keeps the variables in degree one keeps the high degrees. -/
theorem coeff_eq_zero_of_degree_lt {g : ι × ι → (MvPolynomial (ι × ι) k)}
    (hg : ∀ v, ∀ a ∈ (g v).support, 1 ≤ a.degree) {n : ℕ} {f : MvPolynomial (ι × ι) k}
    (hf : ∀ a ∈ f.support, n ≤ a.degree) {b : (ι × ι) →₀ ℕ} (hb : b.degree < n) :
    coeff b (mkDerivation k g f) = 0 := by
  classical
  rw [f.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [mkDerivation_monomial, Finsupp.sum, coeff_smul, coeff_sum,
    Finset.sum_eq_zero (fun v hv => ?_), smul_zero]
  rw [smul_eq_mul, coeff_monomial_mul']
  split_ifs with hle
  · have hone : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv))
    have hc : (b - (a - Finsupp.single v 1)).degree < 1 := by
      have h₁ := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      have h₂ := congrArg Finsupp.degree (tsub_add_cancel_of_le hone)
      rw [map_add] at h₁ h₂
      rw [Finsupp.degree_single] at h₂
      have := hf a ha
      omega
    rw [notMem_support_iff.1 fun h => absurd (hg v _ h) (not_le.2 hc), mul_zero]
  · rfl

/-- The elementary derivation is the partial derivative plus one that keeps the degree. -/
theorem polyDerivation_single (v : ι × ι) :
    polyDerivation (Matrix.single v.1 v.2 (1 : k)) = pderiv v + mkDerivation k fun w : ι × ι =>
      ∑ a, Matrix.single v.1 v.2 (1 : k) a w.2 • (MvPolynomial.X (w.1, a) : MvPolynomial (ι × ι) k)
          := by
  refine derivation_ext fun w => ?_
  rw [polyDerivation, mkDerivation_X, Derivation.add_apply, mkDerivation_X, pderiv_X]
  congr 1
  rcases eq_or_ne v w with rfl | h
  · simp
  · have : ¬(v.1 = w.1 ∧ v.2 = w.2) := fun h' => h (Prod.ext h'.1 h'.2)
    simp [Ne.symm h, this]

/-- Some element of the enveloping algebra does not vanish on a polynomial whose part of least
degree has an exponent below `p`. -/
theorem exists_counit_coordRep_ne_zero {n : ℕ} {f : MvPolynomial (ι × ι) k} {b : (ι × ι) →₀ ℕ}
    (hf : ∀ a ∈ f.support, n ≤ a.degree) (hb : coeff b f ≠ 0) (hn : b.degree = n)
    (hlt : ∀ v, b v < p) :
    ∃ u, Coalgebra.counit (R := k) (coordRep k ι p u (Coordinate.mk k ι p 1 f)) ≠ 0 := by
  classical
  induction n generalizing f b with
  | zero =>
    refine ⟨1, ?_⟩
    have hb0 : b = 0 := (Finsupp.degree_eq_zero_iff b).1 hn
    have he : (Bialgebra.counitAlgHom k (Coordinate k ι p 1)).comp (Coordinate.mk k ι p 1) =
        aeval fun _ => (0 : k) := MvPolynomial.algHom_ext fun v => by
      rw [AlgHom.comp_apply, aeval_X, show Coordinate.mk k ι p 1 (MvPolynomial.X v) =
        Coordinate.entry k ι p 1 v.1 v.2 - (1 : Matrix ι ι (Coordinate k ι p 1)) v.1 v.2 by
          simp [Coordinate.entry_apply, Coordinate.coord], map_sub, Bialgebra.counitAlgHom_apply,
        Coordinate.counit_entry]
      rcases eq_or_ne v.1 v.2 with h | h <;> simp [Matrix.one_apply, h]
    have h := AlgHom.congr_fun he f
    rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, aeval_zero', Algebra.algebraMap_self,
      RingHom.id_apply] at h
    rw [map_one, Module.End.one_apply, h, constantCoeff_eq, ← hb0]
    exact hb
  | succ n ih =>
    obtain ⟨v, hv⟩ : ∃ v, b v ≠ 0 := by
      by_contra! h
      rw [show b = 0 from Finsupp.ext h, map_zero] at hn
      omega
    have hone : Finsupp.single v 1 ≤ b := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv)
    set D := polyDerivation (Matrix.single v.1 v.2 (1 : k)) with hD
    have hlin : ∀ w : ι × ι, ∀ a ∈ (∑ c, Matrix.single v.1 v.2 (1 : k) c w.2 •
        (MvPolynomial.X (w.1, c) : MvPolynomial (ι × ι) k)).support, 1 ≤ a.degree := fun w a ha =>
            by
      obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 (support_sum ha)
      have := support_smul hc
      rw [support_X, Finset.mem_singleton] at this
      rw [this, Finsupp.degree_single]
    have hdeg : ∀ a ∈ (D f).support, n ≤ a.degree := fun a ha => by
      by_contra! h
      refine mem_support_iff.1 ha ?_
      rw [hD, polyDerivation_single, Derivation.add_apply, coeff_add, coeff_pderiv,
        coeff_eq_zero_of_degree_lt hlin hf (by omega), add_zero,
        notMem_support_iff.1 (fun h' => absurd (hf _ h')
          (by rw [map_add, Finsupp.degree_single]; omega)), zero_mul]
    have hb' : coeff (b - Finsupp.single v 1) (D f) ≠ 0 := by
      have hdeg' : (b - Finsupp.single v 1).degree < n + 1 := by
        have := congrArg Finsupp.degree (tsub_add_cancel_of_le hone)
        rw [map_add, Finsupp.degree_single] at this
        omega
      rw [hD, polyDerivation_single, Derivation.add_apply, coeff_add, coeff_pderiv,
        coeff_eq_zero_of_degree_lt hlin hf hdeg', add_zero, tsub_add_cancel_of_le hone]
      refine mul_ne_zero hb ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_add_one,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hv), Ne, CharP.cast_eq_zero_iff k p]
      exact fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) h) (not_le.2 (hlt v))
    obtain ⟨u, hu⟩ := ih hdeg hb' (by
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le hone)
      rw [map_add, Finsupp.degree_single] at this
      omega) fun w => lt_of_le_of_lt (Nat.sub_le _ _) (hlt w)
    refine ⟨u * UniversalEnvelopingAlgebra.ι k (Matrix.single v.1 v.2 (1 : k)), ?_⟩
    rwa [map_mul, Module.End.mul_apply, coordRep_ι, coordDerivation_mk]

/-- The homomorphism is onto. -/
theorem envelopingToDistribution_surjective :
    Function.Surjective (envelopingToDistribution k ι p) := by
  classical
  have hker : ∀ z : (Coordinate k ι p 1), (∀ u, envelopingToDistribution k ι p u z = 0) → z = 0 :=
      by
    intro z hz
    by_contra hz0
    obtain ⟨f, rfl⟩ := Coordinate.mk_surjective k ι p 1 z
    have hc : Coordinate.coeffs k ι p 1 f ≠ 0 := fun h => hz0 <| by
      have hf : f ∈ LinearMap.ker (Coordinate.coeffs k ι p 1) := h
      rw [← Coordinate.ker_mk] at hf
      exact hf
    let g : (MvPolynomial (ι × ι) k) := f.support.sum fun a => if ∀ v, a v < p then monomial a
        (coeff a f) else 0
    have hgc : ∀ a, (∀ v, a v < p) → coeff a g = coeff a f := fun a ha => by
      rw [coeff_sum, Finset.sum_eq_single a (fun c _ hca => by
        split_ifs with h
        · rw [coeff_monomial, if_neg hca]
        · exact coeff_zero _) (fun h => by simp [notMem_support_iff.1 h]), if_pos ha,
        coeff_monomial, if_pos rfl]
    have hgs : ∀ a ∈ g.support, ∀ v, a v < p := fun a ha => by
      obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 (support_sum ha)
      split_ifs at hc with h
      · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
        exact h
      · simp at hc
    have hfg : Coordinate.mk k ι p 1 f = Coordinate.mk k ι p 1 g := by
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      have : f - g ∈ LinearMap.ker (Coordinate.coeffs k ι p 1) := by
        refine LinearMap.mem_ker.2 (funext fun e => ?_)
        show coeff _ (f - g) = 0
        rw [coeff_sub, hgc _ (fun v => by
          have := (e v).2
          simpa [Coordinate.exponent, pow_one] using this), sub_self]
      rw [← Coordinate.ker_mk] at this
      exact this
    have hg0 : g ≠ 0 := fun h => hz0 (by rw [hfg, h, map_zero])
    obtain ⟨b, hb, hmin⟩ := g.support.exists_min_image Finsupp.degree
      (support_nonempty.2 hg0)
    obtain ⟨u, hu⟩ := exists_counit_coordRep_ne_zero hmin (mem_support_iff.1 hb) rfl (hgs b hb)
    exact hu (by rw [← hfg]; exact hz u)
  rw [← AlgHom.range_eq_top]
  refine eq_top_iff.2 fun φ _ => ?_
  by_contra hφ
  let W : Submodule k (Module.Dual k (Coordinate k ι p 1)) := (Subalgebra.toSubmodule
    (envelopingToDistribution k ι p).range).map (Hopf.Dual.linearEquiv k
        (Coordinate k ι p 1)).toLinearMap
  have hW : W = ⊤ := by
    have hbot : W.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz => hker z fun u =>
      (Submodule.mem_dualCoannihilator z).1 hz _ ⟨_, AlgHom.mem_range_self _ u, rfl⟩
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hbot,
      Submodule.dualAnnihilator_bot]
  exact hφ (by
    obtain ⟨ψ, hψ, he⟩ := (hW.ge (Submodule.mem_top (x := Hopf.Dual.linearEquiv k
        (Coordinate k ι p 1) φ)) :)
    rwa [← (Hopf.Dual.linearEquiv k (Coordinate k ι p 1)).injective he])

/-- The counit of the group algebra kills the matrices. -/
theorem counit_envelopingToDistribution_ι (X : Matrix ι ι k) :
    Bialgebra.counitAlgHom k (Distribution k ι p 1)
      (envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k X)) = 0 := by
  show Coalgebra.counit (R := k) (coordRep k ι p (UniversalEnvelopingAlgebra.ι k X) 1) = 0
  rw [coordRep_ι, Derivation.map_one_eq_zero, map_zero]

/-- **The group algebra of height one is the quotient of `U(gl)` by the central family.** -/
theorem isQuotientBy_envelopingToDistribution :
    IsQuotientBy (glCentralFamily k ι p) (envelopingToDistribution k ι p) Finset.univ :=
  isQuotientBy_glCentralFamily p _ envelopingToDistribution_surjective
    envelopingToDistribution_glCentralFamily (by rw [finrank_distribution, pow_one])

/-- **Every finite-dimensional module of the group algebra of height one is finite over the
classes of the members.** -/
theorem isFiniteOver_memberClass (V : ModuleCat.{u} (Distribution k ι p 1))
    [FiniteDimensional k V] :
    IsFiniteOver (glMemberClass (isQuotientBy_envelopingToDistribution (k := k) (ι := ι) (p := p)))
      V :=
  isFiniteOver_glMemberClass _ V

end GarsideBaxter.FiniteGeneration.GeneralLinear

end
