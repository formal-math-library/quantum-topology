/-
The central family of the enveloping algebra of `gl` in positive characteristic.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.Enveloping
import Canon.Lemmas.RingTheory.RegularQuotientExt.FreeExtension
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

/-!
# The central family `ι X ^ p - ι (X ^ p)` of `U(gl)`

In characteristic `p` the elements `ι X ^ p - ι (X ^ p)` are central.  Those of the elementary
matrices act on `1` by the `p`-th powers of the entries up to lower degree, so the enveloping
algebra is free over the polynomials in them, with the exponents below `p` as a basis.

## Main definitions

* `GarsideBaxter.FiniteGeneration.glCentralFamily`: the family of the elementary matrices.

## Main results

* `GarsideBaxter.FiniteGeneration.isRegularFamily_glCentralFamily`: it is regular.
* `GarsideBaxter.FiniteGeneration.isQuotientBy_glCentralFamily`: a surjection of dimension
  `p ^ (m * m)` killing it is the quotient by it.
-/

noncomputable section

universe u

open MvPolynomial CentralRegular

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

/-- In characteristic `p` the iterated commutator with `a` is that with `a ^ p`. -/
theorem iterate_commutator_char {k A : Type*} [Field k] [Ring A] [Nontrivial A] [Algebra k A]
    (p : ℕ) [Fact p.Prime] [CharP k p] (a b : A) :
    (fun x => a * x - x * a)^[p] b = a ^ p * b - b * a ^ p := by
  have : Nontrivial (Module.End k A) := inferInstance
  have : CharP (Module.End k A) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k _) p
  have e : (fun x : A => a * x - x * a) = ⇑(LinearMap.mulLeft k a - LinearMap.mulRight k a) :=
    funext fun x => by simp
  rw [e, ← Module.End.coe_pow,
    sub_pow_char_of_commute (p := p) (LinearMap.commute_mulLeft_right (R := k) a a),
        LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight]
  simp

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m] (p : ℕ) [hp : Fact p.Prime]
  [CharP k p]

/-- The enveloping algebra is nontrivial. -/
instance : Nontrivial (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
  (glValueEquiv k m).toEquiv.nontrivial

/-- The element `ι X ^ p - ι (X ^ p)`. -/
def glCentralElement (X : Matrix m m k) : (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
  UniversalEnvelopingAlgebra.ι k X ^ p - UniversalEnvelopingAlgebra.ι k (X ^ p)

/-- It commutes with the Lie algebra. -/
theorem commute_glCentralElement (X Y : Matrix m m k) :
    Commute (glCentralElement p X) (UniversalEnvelopingAlgebra.ι k Y) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [Subsingleton.elim Y 0, map_zero]
    exact Commute.zero_right _
  let ι' := UniversalEnvelopingAlgebra.ι k (L := Matrix m m k)
  have hsemi : Function.Semiconj ι' (fun Z : Matrix m m k => X * Z - Z * X)
      (fun x : (UniversalEnvelopingAlgebra k (Matrix m m k)) => ι' X * x - x * ι' X) := fun Z => by
    show ι' (X * Z - Z * X) = _
    rw [← LieRing.of_associative_ring_bracket X Z, LieHom.map_lie]
    rfl
  have h := (hsemi.iterate_right p).eq Y
  rw [iterate_commutator_char (k := k) p X Y, iterate_commutator_char (k := k) p (ι' X) (ι' Y),
    ← LieRing.of_associative_ring_bracket, LieHom.map_lie,
    LieRing.of_associative_ring_bracket] at h
  rw [glCentralElement, commute_iff_eq, sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact h.symm

/-- It is central. -/
theorem glCentralElement_mem_center (X : Matrix m m k) :
    glCentralElement p X ∈ Subalgebra.center k (UniversalEnvelopingAlgebra k (Matrix m m k)) := by
  refine Subalgebra.mem_center_iff.2 fun u => ?_
  have hu : u ∈ Submodule.span k (Set.range
      (DerivationPairing.exponentWord (Matrix.stdBasis k m m))) := by
    rw [span_exponentWord_matrix]
    trivial
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact (Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact commute_glCentralElement p X _).eq.symm
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul c a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

variable (k m) in
/-- The central family of the elementary matrices. -/
def glCentralFamily (v : m × m) : Subalgebra.center k (UniversalEnvelopingAlgebra k (Matrix m m k))
    :=
  ⟨glCentralElement p (Matrix.single v.1 v.2 1), glCentralElement_mem_center p _⟩

/-- An element acts on `1` by a polynomial of degree at most `d` up to lower degree. -/
def LeadsTo (u : UniversalEnvelopingAlgebra k (Matrix m m k)) (d : ℕ) (f : MvPolynomial (m × m) k) :
    Prop :=
  glValue k m u - f ∈ degreeBelow k (m × m) d ∧ f ∈ degreeBelow k (m × m) (d + 1)

omit hp [CharP k p] in
/-- The value of an element with a leading term has bounded degree. -/
theorem LeadsTo.glValue_mem {u : UniversalEnvelopingAlgebra k (Matrix m m k)} {d : ℕ}
    {f : MvPolynomial (m × m) k} (h : LeadsTo u d f) :
    glValue k m u ∈ degreeBelow k (m × m) (d + 1) := by
  simpa using add_mem (degreeBelow_mono (Nat.le_succ d) h.1) h.2

omit hp [CharP k p] in
/-- The leading term of `1`. -/
theorem LeadsTo.one : LeadsTo (1 : UniversalEnvelopingAlgebra k (Matrix m m k)) 0 1 :=
  ⟨by simp [glValue_one], monomial_mem_degreeBelow (a := 0) (by simp) (1 : k)⟩

omit hp [CharP k p] in
/-- Leading terms multiply. -/
theorem LeadsTo.mul {u v : UniversalEnvelopingAlgebra k (Matrix m m k)} {d e : ℕ}
    {f g : MvPolynomial (m × m) k} (hu : LeadsTo u d f) (hv : LeadsTo v e g) :
    LeadsTo (u * v) (d + e) (f * g) := by
  refine ⟨?_, mul_mem_degreeBelow (d := d) (e := e + 1) hu.2 hv.2⟩
  have h₁ := glValue_mul_sub_mem hu.glValue_mem hv.glValue_mem
  have h₂ := mul_mem_degreeBelow hu.glValue_mem hv.1
  have h₃ := mul_mem_degreeBelow hv.2 hu.1
  rw [add_comm e d] at h₃
  have := add_mem (add_mem h₁ h₂) h₃
  convert this using 1
  ring

omit hp [CharP k p] in
/-- Leading terms of powers. -/
theorem LeadsTo.pow {u : UniversalEnvelopingAlgebra k (Matrix m m k)} {d : ℕ}
    {f : MvPolynomial (m × m) k} (h : LeadsTo u d f) (n : ℕ) :
    LeadsTo (u ^ n) (n * d) (f ^ n) := by
  induction n with
  | zero => simpa using LeadsTo.one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul h

omit hp [CharP k p] in
/-- The leading term of an elementary matrix is its variable. -/
theorem leadsTo_ι (v : m × m) :
    LeadsTo (UniversalEnvelopingAlgebra.ι k (Matrix.single v.1 v.2 1)) 1
        (X v : MvPolynomial (m × m) k) := by
  refine ⟨?_, X_mem_degreeBelow v⟩
  rw [glValue_ι, entryForm_single, one_smul, sub_self]
  exact zero_mem _

/-- A member of the family acts on `1` by the power of its entry up to lower degree. -/
theorem leadsTo_glCentralFamily (v : m × m) :
    LeadsTo (glCentralFamily k m p v : UniversalEnvelopingAlgebra k (Matrix m m k)) p
        (X v ^ p : MvPolynomial (m × m) k) := by
  have h := (leadsTo_ι (k := k) v).pow p
  rw [mul_one] at h
  refine ⟨?_, h.2⟩
  show glValue k m (glCentralElement p _) - _ ∈ _
  rw [glCentralElement, map_sub, sub_right_comm, glValue_ι]
  exact sub_mem h.1 (degreeBelow_mono hp.out.two_le (entryForm_mem_degreeBelow _))

variable (k m) in
/-- The monomials of the family. -/
def glCentralMonomial : Multiplicative (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ)) →*
    Subalgebra.center k (UniversalEnvelopingAlgebra k (Matrix m m k)) where
  toFun a := a.toAdd.1.prod fun v e => glCentralFamily k m p v ^ e
  map_one' := by simp
  map_mul' a b := by
    classical
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

variable (k m) in
/-- The polynomials in the family. -/
def glCentralHom : AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ)) →ₐ[k]
    Subalgebra.center k (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
  AddMonoidAlgebra.lift k _ _ (glCentralMonomial k m p)

/-- The image of a monomial in the central subalgebra. -/
theorem glCentralHom_single (a : (m × m) →₀ ℕ) :
    glCentralHom k m p (AddMonoidAlgebra.single (a, 0) 1) =
      a.prod fun v e => glCentralFamily k m p v ^ e := by
  rw [glCentralHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- A monomial of the family acts on `1` by its powers up to lower degree. -/
theorem leadsTo_glCentralMonomial (a : (m × m) →₀ ℕ) :
    LeadsTo ((a.prod fun v e => glCentralFamily k m p v ^ e : Subalgebra.center k
        (UniversalEnvelopingAlgebra k (Matrix m m k))) : UniversalEnvelopingAlgebra k
            (Matrix m m k))
      (p * a.degree) (monomial (p • a) (1 : k)) := by
  induction a using Finsupp.induction with
  | zero => simpa using LeadsTo.one
  | single_add v e a hv he ih =>
    classical
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => glCentralFamily k m p v ^ e) (pow_zero _),
      MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      map_add, Finsupp.degree_single, mul_add, mul_comm p e, smul_add, ← mul_one (1 : k),
      ← monomial_mul, Finsupp.smul_single, smul_eq_mul, mul_comm p e]
    have hX : (monomial (Finsupp.single v (e * p)) (1 : k) : MvPolynomial (m × m) k) = (X v ^ p) ^ e
        := by
      rw [← pow_mul, X_pow_eq_monomial, mul_comm]
    rw [hX]
    exact ((leadsTo_glCentralFamily p v).pow e).mul ih

variable (k m) in
/-- The element of an exponent. -/
def glMonomial (a : (m × m) →₀ ℕ) : (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
  (glValueEquiv k m).symm (monomial a 1)

omit hp [CharP k p] in
/-- The leading term of an ordered monomial. -/
theorem leadsTo_glMonomial (a : (m × m) →₀ ℕ) :
    LeadsTo (glMonomial k m a) a.degree (monomial a 1 : MvPolynomial (m × m) k) := by
  refine ⟨?_, monomial_mem_degreeBelow (Nat.lt_succ_self _) 1⟩
  rw [glMonomial, ← glValueEquiv_apply, LinearEquiv.apply_symm_apply, sub_self]
  exact zero_mem _

/-- The exponent below `p` of a function to `Fin p`. -/
def restrictedExponent (q : m × m → Fin p) : (m × m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (q v : ℕ)

/-- The remainder of an exponent by `p`. -/
def residue (a : (m × m) →₀ ℕ) : m × m → Fin p := fun v =>
  ⟨a v % p, Nat.mod_lt _ hp.out.pos⟩

omit [DecidableEq m] in
/-- An exponent splits into the quotient and the residue by `p`. -/
theorem div_add_residue (a : (m × m) →₀ ℕ) :
    p • a.mapRange (· / p) (Nat.zero_div p) + restrictedExponent p (residue p a) = a := by
  ext v
  simp [restrictedExponent, residue, Nat.div_add_mod]

/-- The scalars of the family and the monomials below `p` give every element in one way. -/
theorem bijective_glCentral_combination :
    Function.Bijective fun c : (m × m → Fin p) →₀
        AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ)) =>
      c.sum fun q r => (glCentralHom k m p r : UniversalEnvelopingAlgebra k (Matrix m m k)) *
          glMonomial k m (restrictedExponent p q) := by
  classical
  let R := AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ))
  let F : ((m × m → Fin p) →₀ R) →ₗ[k] (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
    Finsupp.lsum k fun q => (LinearMap.mulRight k (glMonomial k m (restrictedExponent p q))).comp
      ((Subalgebra.val _).comp (glCentralHom k m p)).toLinearMap
  let T : MvPolynomial (m × m) k →ₗ[k] (m × m → Fin p) →₀ R := (basisMonomials (m × m) k).constr k
      fun a =>
    Finsupp.single (residue p a) (AddMonoidAlgebra.single (a.mapRange (· / p) (Nat.zero_div p), 0)
        1)
  have hT : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range, eq_top_iff]
    intro c _
    induction c using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add c d hc hd => exact add_mem (hc trivial) (hd trivial)
    | single q r =>
      induction r using AddMonoidAlgebra.induction_on with
      | of a =>
        obtain ⟨b, c⟩ := a
        refine Submodule.subset_span ⟨p • b + restrictedExponent p q, ?_⟩
        have h₁ : residue p (p • b + restrictedExponent p q) = q := funext fun v => Fin.ext (by
          simp [residue, restrictedExponent, Nat.mod_eq_of_lt])
        have h₂ : (p • b + restrictedExponent p q).mapRange (· / p) (Nat.zero_div p) = b := by
          ext v
          simp [restrictedExponent, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt]
        simp only [h₁, h₂, Subsingleton.elim c 0, AddMonoidAlgebra.of_apply]
        congr
      | add r s hr hs => rw [Finsupp.single_add]; exact add_mem (hr trivial) (hs trivial)
      | smul c r hr => rw [← Finsupp.smul_single]; exact Submodule.smul_mem _ _ (hr trivial)
  have hFT : Function.Bijective ((glValue k m).comp (F.comp T)) := by
    refine bijective_of_sub_mem_degreeBelow _ fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, show (monomial a (1 : k)) =
      basisMonomials (m × m) k a from (congrFun (coe_basisMonomials (m × m) k) a).symm,
      Module.Basis.constr_basis, congrFun (coe_basisMonomials (m × m) k) a]
    have h := (leadsTo_glCentralMonomial (k := k) p (a.mapRange (· / p) (Nat.zero_div p))).mul
      (leadsTo_glMonomial (k := k) (restrictedExponent p (residue p a)))
    rw [monomial_mul, mul_one, div_add_residue] at h
    have hdeg := congrArg Finsupp.degree (div_add_residue p a)
    rw [map_add, map_nsmul, smul_eq_mul] at hdeg
    rw [hdeg] at h
    simp only [F, Finsupp.lsum_single, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val]
    rw [glCentralHom_single]
    exact h.1
  rw [LinearMap.coe_comp] at hFT
  have hFT' : Function.Bijective (F.comp T) :=
    (Function.Bijective.of_comp_iff' glValue_bijective _).1 hFT
  have hF : Function.Bijective F := ⟨fun a b h => by
    obtain ⟨a, rfl⟩ := hT a
    obtain ⟨b, rfl⟩ := hT b
    rw [hFT'.1 h], fun u => by
    obtain ⟨f, rfl⟩ := hFT'.2 u
    exact ⟨_, rfl⟩⟩
  exact hF

variable (k m) in
/-- The action of the polynomials in the family. -/
abbrev glCentralAlgebra :
    Algebra (AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ)))
        (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
  ((Subalgebra.val _).comp (glCentralHom k m p)).toRingHom.toAlgebra' fun r u =>
    (Subalgebra.mem_center_iff.1 (glCentralHom k m p r).2 u).symm

/-- The value of a variable. -/
theorem glCentralHom_regularElem (v : m × m) :
    glCentralHom k m p (MonoidAlgebraRegular.regularElem (Sum.inl v)) = glCentralFamily k m p v :=
        by
  rw [MonoidAlgebraRegular.regularElem, Sum.elim_inl, glCentralHom_single,
    Finsupp.prod_single_index (h := fun v e => glCentralFamily k m p v ^ e) (pow_zero _), pow_one]

variable (k m) in
/-- The monomials below `p` are a basis over the polynomials in the family. -/
theorem exists_glCentralBasis :
    letI := glCentralAlgebra k m p
    Nonempty (Module.Basis (m × m → Fin p)
      (AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ)))
          (UniversalEnvelopingAlgebra k (Matrix m m k))) :=
  letI := glCentralAlgebra k m p
  ⟨.ofRepr (LinearEquiv.ofBijective
    (Finsupp.linearCombination _ fun q => glMonomial k m (restrictedExponent p q))
    (bijective_glCentral_combination p)).symm⟩

/-- The family is regular. -/
theorem isRegularFamily_glCentralFamily : IsRegularFamily (glCentralFamily k m p) := by
  classical
  let := glCentralAlgebra k m p
  obtain ⟨β⟩ := exists_glCentralBasis k m p
  refine isRegularFamily_of_basis β _ (fun v => MonoidAlgebraRegular.regularElem (Sum.inl v))
    (fun v => congrArg Subtype.val (glCentralHom_regularElem p v)) fun s v hv a ha => ?_
  have e : (fun v => MonoidAlgebraRegular.regularElem (k := k) (τ := PEmpty.{1}) (Sum.inl v)) ''
      (s : Set (m × m)) = MonoidAlgebraRegular.regularElem ''
          ↑(s.image Sum.inl : Finset ((m × m) ⊕ PEmpty.{1})) := by
    rw [Finset.coe_image, Set.image_image]
  rw [e] at ha ⊢
  exact MonoidAlgebraRegular.mul_mem_span_imp _ (by simpa using hv) ha

/-- A surjection of the right dimension killing the family is the quotient by it. -/
theorem isQuotientBy_glCentralFamily {H : Type u} [Ring H] [Algebra k H]
    (π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H) (hsurj : Function.Surjective π)
    (hkill : ∀ v, π (glCentralFamily k m p v) = 0)
    (hdim : Module.finrank k H = p ^ Fintype.card (m × m)) :
    IsQuotientBy (glCentralFamily k m p) π Finset.univ := by
  classical
  let := glCentralAlgebra k m p
  have : IsScalarTower k (AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ)))
      (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
    IsScalarTower.of_algebraMap_eq fun c =>
      (((Subalgebra.val _).comp (glCentralHom k m p)).commutes c).symm
  obtain ⟨β⟩ := exists_glCentralBasis k m p
  refine isQuotientBy_univ_of_basis β _ (fun v => MonoidAlgebraRegular.regularElem (Sum.inl v))
    (fun v => congrArg Subtype.val (glCentralHom_regularElem p v)) (fun x => ?_) π hsurj hkill
    (by rw [hdim, Fintype.card_fun, Fintype.card_fin])
  obtain ⟨c, hc⟩ := MonoidAlgebraRegular.exists_sub_algebraMap_mem
    (σ := m × m) (τ := PEmpty.{1}) x
  refine ⟨c, Ideal.span_mono ?_ hc⟩
  rintro _ ⟨v | v, -, rfl⟩
  · exact ⟨v, Finset.mem_univ v, rfl⟩
  · exact v.elim

end GarsideBaxter.FiniteGeneration

end
