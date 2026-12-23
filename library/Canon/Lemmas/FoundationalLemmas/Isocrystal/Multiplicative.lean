import Canon.Lemmas.FoundationalLemmas.Isocrystal.GIsocrystalLaws
import Canon.Lemmas.FoundationalLemmas.Isocrystal.Groups
import Canon.Lemmas.FoundationalLemmas.Isocrystal.KottwitzSet
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# `G`-isocrystals for the multiplicative group

Every vector of a representation of `𝔾ₘ` is a finite sum of vectors on which `z` acts by a power
`zⁿ`.  Hence a `G`-isocrystal for `G = 𝔾ₘ` is `b σ` for exactly one `b ∈ Lˣ`, and two of them are
isomorphic exactly when these elements are `σ`-conjugate.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

section Weights

variable {F : Type} [Field F] {M : Type} [AddCommMonoid M]

/-- The algebra map out of a monoid algebra given by a monoid homomorphism to units. -/
def evalHom {R : CommAlgCat.{0} F} (χ : Multiplicative M →* Rˣ) :
    CommAlgCat.of F (AddMonoidAlgebra F M) ⟶ R :=
  CommAlgCat.ofHom (AddMonoidAlgebra.lift F R M ((Units.coeHom R).comp χ))

/-- The unit of a monoid algebra attached to an element of a commutative group. -/
def groupPoint {A : Type} [AddCommGroup A] (a : A) : (AddMonoidAlgebra F A)ˣ :=
  ((AddMonoidAlgebra.of F A).toHomUnits) (Multiplicative.ofAdd a)

variable {V : Type} [AddCommGroup V] [Module F V]

/-- The coefficient at `a` of an element of `F[M] ⊗ V`. -/
def coefficient (a : M) : (AddMonoidAlgebra F M ⊗[F] V) →ₗ[F] V :=
  (TensorProduct.lid F V).toLinearMap ∘ₗ
    (Finsupp.lapply a ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap).rTensor V

omit [AddCommMonoid M] in
/-- The coefficient of a simple tensor. -/
theorem coefficient_tmul (a : M) (x : AddMonoidAlgebra F M) (v : V) :
    coefficient a (x ⊗ₜ v) = x.coeff a • v := by
  simp [coefficient]

omit [AddCommMonoid M] in
/-- An element of `F[M] ⊗ V` is the sum of its coefficients times monomials. -/
theorem exists_sum_coefficient (x : AddMonoidAlgebra F M ⊗[F] V) :
    ∃ s : Finset M, x = ∑ a ∈ s, AddMonoidAlgebra.single a (1 : F) ⊗ₜ coefficient a x ∧
      ∀ a ∉ s, coefficient a x = 0 := by
  classical
  let e : AddMonoidAlgebra F M ⊗[F] V ≃ₗ[F] (M →₀ V) :=
    (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv F) (LinearEquiv.refl F V)).trans
      (TensorProduct.finsuppScalarLeft F V M)
  have he : ∀ (y : AddMonoidAlgebra F M ⊗[F] V) (a : M), e y a = coefficient a y := fun y a => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul z v => simp [e, coefficient_tmul]
    | add y z hy hz => simp [hy, hz]
  refine ⟨(e x).support, e.injective (Finsupp.ext fun b => ?_), fun a ha => ?_⟩
  · simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, he, coefficient_tmul]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      simp [Ne.symm hab]
    · intro hb
      rw [Finsupp.notMem_support_iff, he] at hb
      simp [hb]
  · rwa [Finsupp.notMem_support_iff, he] at ha

/-- The weight-`n` component of a vector in a representation of `𝔾ₘ`. -/
def weightComponent (ρ : AlgebraicGroup.Representation (multiplicative F) V) (n : ℤ) :
    V →ₗ[F] V :=
  coefficient n ∘ₗ
    ((ρ.act (CommAlgCat.of F (AddMonoidAlgebra F ℤ))
        (groupPoint (F := F) (1 : ℤ))).1.restrictScalars F) ∘ₗ
      TensorProduct.mk F (AddMonoidAlgebra F ℤ) V 1

variable (ρ : AlgebraicGroup.Representation (multiplicative F) V)

/-- The action of `g` on `1 ⊗ v` is the sum of `gⁿ` times the weight components of `v`. -/
theorem exists_act_eq_sum (v : V) : ∃ s : Finset ℤ, (∀ n ∉ s, weightComponent ρ n v = 0) ∧
    ∀ (R : CommAlgCat.{0} F) (g : Rˣ),
      (ρ.act R g).1 (1 ⊗ₜ v) = ∑ n ∈ s, ((g ^ n : Rˣ) : R) ⊗ₜ weightComponent ρ n v := by
  obtain ⟨s, hs, hs'⟩ := exists_sum_coefficient
    ((ρ.act (CommAlgCat.of F (AddMonoidAlgebra F ℤ)) (groupPoint (F := F) (1 : ℤ))).1 (1 ⊗ₜ v))
  refine ⟨s, hs', fun R g => ?_⟩
  let f := evalHom (F := F) (zpowersHom Rˣ g)
  have hf : ∀ n : ℤ, f.hom (AddMonoidAlgebra.single n (1 : F)) = ((g ^ n : Rˣ) : R) := fun n => by
    refine (AddMonoidAlgebra.lift_single _ n 1).trans ((one_smul _ _).trans ?_)
    rfl
  have hgen : (multiplicative F).map f (groupPoint (F := F) (1 : ℤ)) = g := by
    refine Units.ext ((hf 1).trans ?_)
    rw [zpow_one]
  have h := ρ.natural f (groupPoint (F := F) (1 : ℤ)) (1 ⊗ₜ v)
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
  refine ((congrArg (fun u => (ρ.act R u).1 (1 ⊗ₜ v)) hgen.symm).trans h).trans ?_
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hf]
  rfl

/-- Every vector is the sum of its weight components. -/
theorem exists_sum_weightComponent (v : V) : ∃ s : Finset ℤ,
    (∀ n ∉ s, weightComponent ρ n v = 0) ∧ v = ∑ n ∈ s, weightComponent ρ n v := by
  obtain ⟨s, hs', hs⟩ := exists_act_eq_sum ρ v
  refine ⟨s, hs', ?_⟩
  have h := congrArg (TensorProduct.lid F V) (hs (CommAlgCat.of F F) 1)
  rw [show ρ.act (CommAlgCat.of F F) (1 : Fˣ) = 1 from map_one _] at h
  simpa using h

/-- The weight-`n` component is multiplied by `gⁿ`. -/
theorem act_weightComponent (n : ℤ) (v : V) (R : CommAlgCat.{0} F) (g : Rˣ) :
    (ρ.act R g).1 (1 ⊗ₜ weightComponent ρ n v) = ((g ^ n : Rˣ) : R) ⊗ₜ weightComponent ρ n v := by
  classical
  obtain ⟨s, hs', hs⟩ := exists_act_eq_sum ρ v
  let R₂ := CommAlgCat.of F (AddMonoidAlgebra F (ℤ × ℤ))
  let g₁ : (AddMonoidAlgebra F (ℤ × ℤ))ˣ := groupPoint (1, 0)
  let g₂ : (AddMonoidAlgebra F (ℤ × ℤ))ˣ := groupPoint (0, 1)
  have hpow : ∀ (a : ℤ × ℤ) (m : ℤ),
      (((groupPoint a : (AddMonoidAlgebra F (ℤ × ℤ))ˣ) ^ m : (AddMonoidAlgebra F (ℤ × ℤ))ˣ) :
        AddMonoidAlgebra F (ℤ × ℤ)) = AddMonoidAlgebra.single (m • a) 1 := fun a m => by
    rw [groupPoint, ← map_zpow, ← ofAdd_zsmul]
    rfl
  have h12 : (ρ.act R₂ g₁).1 ((ρ.act R₂ g₂).1 (1 ⊗ₜ v)) = (ρ.act R₂ (g₁ * g₂ : _ˣ)).1 (1 ⊗ₜ v) :=
    (congrArg (fun u => u.1 (1 ⊗ₜ v)) (map_mul (ρ.act R₂) g₁ g₂)).symm
  rw [hs R₂ g₂, hs R₂ (g₁ * g₂), map_sum] at h12
  have hval : ∀ m, (ρ.act R₂ g₁).1 ((((g₂ ^ m : _ˣ) : AddMonoidAlgebra F (ℤ × ℤ))) ⊗ₜ
      weightComponent ρ m v) =
        (((g₂ ^ m : _ˣ) : AddMonoidAlgebra F (ℤ × ℤ))) •
          (ρ.act R₂ g₁).1 (1 ⊗ₜ weightComponent ρ m v) := fun m => by
    rw [← LinearMap.map_smul, smul_tmul', smul_eq_mul, mul_one]
  simp only [hval] at h12
  -- compare the coefficients in the two variables
  have hcomp : ∀ i j : ℤ, weightComponent ρ i (weightComponent ρ j v) =
      if i = j then weightComponent ρ j v else 0 := by
    intro i j
    have h := congrArg (coefficient (i, j)) h12
    simp only [map_sum] at h
    have hsum : ∀ m ∈ s, coefficient (i, j) ((((g₂ ^ m : _ˣ) : AddMonoidAlgebra F (ℤ × ℤ))) •
        (ρ.act R₂ g₁).1 (1 ⊗ₜ weightComponent ρ m v)) =
          if m = j then weightComponent ρ i (weightComponent ρ m v) else 0 := fun m _ => by
      obtain ⟨t, ht', ht⟩ := exists_act_eq_sum ρ (weightComponent ρ m v)
      rw [ht R₂ g₁, Finset.smul_sum, map_sum]
      have hterm : ∀ l ∈ t, coefficient (i, j) ((((g₂ ^ m : _ˣ) : AddMonoidAlgebra F (ℤ × ℤ))) •
          ((((g₁ ^ l : _ˣ) : AddMonoidAlgebra F (ℤ × ℤ))) ⊗ₜ[F]
            weightComponent ρ l (weightComponent ρ m v))) =
              if l = i ∧ m = j then weightComponent ρ l (weightComponent ρ m v) else 0 :=
        fun l _ => by
          rw [smul_tmul', smul_eq_mul, coefficient_tmul, hpow, hpow,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          simp [Prod.ext_iff]
      refine (Finset.sum_congr rfl hterm).trans ?_
      split_ifs with hm
      · rw [Finset.sum_eq_single i]
        · simp [hm]
        · intro l _ hl
          simp [hl]
        · intro hi
          simp [ht' i hi]
      · simp [hm]
    rw [Finset.sum_congr rfl hsum] at h
    have hprod : g₁ * g₂ = groupPoint ((1 : ℤ), (1 : ℤ)) := Units.ext <|
      (AddMonoidAlgebra.single_mul_single _ _ _ _).trans (by simp [groupPoint])
    have hr : ∀ m ∈ s, coefficient (i, j) ((((g₁ * g₂) ^ m : _ˣ) :
        AddMonoidAlgebra F (ℤ × ℤ)) ⊗ₜ weightComponent ρ m v) =
          if m = j then (if i = j then weightComponent ρ m v else 0) else 0 := fun m _ => by
      rw [hprod, coefficient_tmul, hpow, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        show m • ((1 : ℤ), (1 : ℤ)) = (m, m) by simp]
      by_cases hm : m = j
      · subst hm
        by_cases hij : i = m
        · subst hij
          rw [if_pos rfl, if_pos rfl, if_pos rfl, one_smul]
        · rw [if_neg fun e => hij (congrArg Prod.fst e).symm, if_pos rfl, if_neg hij, zero_smul]
      · rw [if_neg fun e => hm (congrArg Prod.snd e), if_neg hm, zero_smul]
    replace h := h.trans (Finset.sum_congr rfl hr)
    rw [Finset.sum_ite_eq' s j, Finset.sum_ite_eq' s j] at h
    by_cases hj : j ∈ s
    · rwa [if_pos hj, if_pos hj] at h
    · simp [hs' j hj]
  obtain ⟨t, ht', ht⟩ := exists_act_eq_sum ρ (weightComponent ρ n v)
  rw [ht R g, Finset.sum_eq_single n]
  · rw [hcomp, if_pos rfl]
  · intro l _ hl
    rw [hcomp, if_neg hl, tmul_zero]
  · intro hn
    rw [ht' n hn, tmul_zero]

omit ρ in
/-- A vector on which `𝔾ₘ` acts by the power `n` gives an equivariant map from that character. -/
theorem toSpanSingleton_equivariant (ρ : AlgebraicGroup.Representation (multiplicative F) V)
    (n : ℤ) (w : V)
    (hw : ∀ (R : CommAlgCat.{0} F) (g : Rˣ),
      (ρ.act R g).1 (1 ⊗ₜ w) = ((g ^ n : Rˣ) : R) ⊗ₜ w)
    (R : CommAlgCat.{0} F) (g : Rˣ) (x : R ⊗[F] F) :
    (ρ.act R g).1 ((LinearMap.toSpanSingleton F V w).lTensor R x) =
      (LinearMap.toSpanSingleton F V w).lTensor R (((character F n).act R g).1 x) := by
  obtain ⟨r, rfl⟩ : ∃ r : R, x = r • ((1 : R) ⊗ₜ[F] (1 : F)) := by
    refine ⟨AlgebraTensorModule.rid F R R x, ?_⟩
    apply (AlgebraTensorModule.rid F R R).injective
    simp
  have h : (LinearMap.toSpanSingleton F V w).baseChange R ((1 : R) ⊗ₜ[F] (1 : F)) =
      (1 : R) ⊗ₜ w := by simp
  change (ρ.act R g).1 ((LinearMap.toSpanSingleton F V w).baseChange R (r • _)) =
    (LinearMap.toSpanSingleton F V w).baseChange R ((scaling F F n R g).1 (r • _))
  rw [scaling_apply, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, h, hw R g, smul_comm _ r]
  congr 1
  rw [smul_tmul', smul_eq_mul, mul_one]

end Weights

section Isocrystals

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

/-- The coordinate of the Frobenius on the character of weight `n` in the basis `1 ⊗ 1`. -/
def characterValue (N : WittVector.GIsocrystal p k (multiplicative (FixedField p k))) (n : ℤ) :
    K(p, k) :=
  AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)
      (N.frob (character (FixedField p k) n) (1 ⊗ₜ 1))

/-- The Frobenius on the character of weight `n` takes `1 ⊗ 1` to its coordinate times `1 ⊗ 1`. -/
theorem frob_character_eq (N : WittVector.GIsocrystal p k (multiplicative (FixedField p k)))
    (n : ℤ) :
    N.frob (character (FixedField p k) n) (1 ⊗ₜ 1) = characterValue N n ⊗ₜ 1 := by
  apply (AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)).injective
  rw [AlgebraTensorModule.rid_tmul, one_smul, characterValue]

/-- The character of weight zero is the trivial representation. -/
theorem character_zero_act (R : CommAlgCat.{0} (FixedField p k)) :
    (character (FixedField p k) 0).act R = 1 := by
  have h : ∀ g : Rˣ, scaling (FixedField p k) (FixedField p k) 0 R g = 1 := fun g =>
    Units.ext (LinearMap.ext fun x => by
      rw [scaling_apply, zpow_zero, Units.val_one, one_smul, Units.val_one, Module.End.one_apply])
  exact MonoidHom.ext fun g => h g

/-- The value on the character of weight zero is `1`. -/
theorem characterValue_zero (N : WittVector.GIsocrystal p k (multiplicative (FixedField p k))) :
    characterValue N 0 = 1 := by
  rw [characterValue, N.unit (character (FixedField p k) 0) character_zero_act,
    AlgebraTensorModule.rid_tmul, one_smul]

/-- The product of two characters, as an equivariant statement on `1 ⊗ (v ⊗ w)`. -/
theorem distribBaseChange_character (m n : ℤ) (R : CommAlgCat.{0} (FixedField p k)) (g : Rˣ)
    (v w : (FixedField p k)) :
    AlgebraTensorModule.distribBaseChange (FixedField p k) R (FixedField p k) (FixedField p k)
        (((powerRepresentation (FixedField p k) ((FixedField p k) ⊗[FixedField p k]
            (FixedField p k)) (m + n)).act R g).1 (1 ⊗ₜ (v ⊗ₜ w))) =
      ((character (FixedField p k) m).act R g).1 (1 ⊗ₜ v) ⊗ₜ
          ((character (FixedField p k) n).act R g).1 (1 ⊗ₜ w) := by
  simp only [character, powerRepresentation_act]
  rw [zpow_add, Units.val_mul, LinearEquiv.map_smul, AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.smul_tmul_smul]

/-- Any linear map between spaces on which `𝔾ₘ` acts by the same power is equivariant. -/
theorem powerRepresentation_equivariant {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [AddCommGroup W] [Module (FixedField p k) W] (f : V →ₗ[FixedField p k] W) (n : ℤ)
        (R : CommAlgCat.{0} (FixedField p k)) (g : Rˣ)
    (x : R ⊗[FixedField p k] V) :
    ((powerRepresentation (FixedField p k) W n).act R g).1 (f.lTensor R x) =
      f.lTensor R (((powerRepresentation (FixedField p k) V n).act R g).1 x) :=
  ((f.baseChange R).map_smul _ x).symm

/-- The values on the characters are multiplicative in the weight, by the tensor law. -/
theorem characterValue_add (N : WittVector.GIsocrystal p k (multiplicative (FixedField p k)))
    (m n : ℤ) :
    characterValue N (m + n) = characterValue N m * characterValue N n := by
  let τ := powerRepresentation (FixedField p k) ((FixedField p k) ⊗[FixedField p k]
      (FixedField p k)) (m + n)
  let e : (FixedField p k) →ₗ[FixedField p k] (FixedField p k) ⊗[FixedField p k] (FixedField p k) :=
      (TensorProduct.mk (FixedField p k) (FixedField p k) (FixedField p k)).flip 1
  have hn := N.natural (character (FixedField p k) (m + n)) τ e
    (fun R g x => powerRepresentation_equivariant e (m + n) R g x) (1 ⊗ₜ 1)
  have ht := N.tensor (character (FixedField p k) m) (character (FixedField p k) n) τ
    (fun R g v w => distribBaseChange_character m n R g v w) 1 1
  rw [frob_character_eq, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    show e 1 = (1 : (FixedField p k)) ⊗ₜ[FixedField p k] (1 : (FixedField p k)) from rfl] at hn
  rw [hn, frob_character_eq, frob_character_eq, AlgebraTensorModule.distribBaseChange_tmul] at ht
  have h' := congrArg (fun z => LinearMap.mul' K(p, k) K(p, k)
    (TensorProduct.map (AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)).toLinearMap
      (AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)).toLinearMap z)) ht
  simpa using h'

/-- The Frobenius of a `G`-isocrystal for `𝔾ₘ` on the character of weight `n` is `cⁿ σ`, where
`c σ` is the one on the character of weight one. -/
theorem exists_frob_character (N : WittVector.GIsocrystal p k (multiplicative (FixedField p k))) :
    ∃ c : K(p, k)ˣ, ∀ n : ℤ,
      N.frob (character (FixedField p k) n) (1 ⊗ₜ 1) = ((c ^ n : K(p, k)ˣ) : K(p, k)) ⊗ₜ 1 := by
  let C : Multiplicative ℤ →* K(p, k) :=
    { toFun := fun n => characterValue N n.toAdd
      map_one' := characterValue_zero N
      map_mul' := fun a b => characterValue_add N _ _ }
  refine ⟨C.toHomUnits (Multiplicative.ofAdd 1), fun n => ?_⟩
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, frob_character_eq]
  simp [C]

/-- Every `G`-isocrystal for `G = 𝔾ₘ` is `b σ` on every representation, for some `b ∈ Lˣ`. -/
theorem exists_eq_ofElement (N : WittVector.GIsocrystal p k (multiplicative (FixedField p k))) :
    ∃ b : (multiplicative (FixedField p k)).obj (fieldL p k),
        ∀ {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
      [FiniteDimensional (FixedField p k) V]
      (ρ : AlgebraicGroup.Representation (multiplicative (FixedField p k)) V),
      N.frob ρ = (WittVector.GIsocrystal.ofElement b).frob ρ := by
  obtain ⟨c, hc⟩ := exists_frob_character N
  refine ⟨(c : K(p, k)ˣ), fun {V} _ _ _ ρ => frob_ext fun v => ?_⟩
  obtain ⟨s, -, hv⟩ := exists_sum_weightComponent ρ v
  rw [hv, tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hw := act_weightComponent ρ n v
  generalize weightComponent ρ n v = w at hw ⊢
  have h := N.natural (character (FixedField p k) n) ρ 
      (LinearMap.toSpanSingleton (FixedField p k) V w)
    (fun R g x => toSpanSingleton_equivariant ρ n w hw R g x) (1 ⊗ₜ 1)
  rw [hc, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
    one_smul] at h
  rw [h, ofElement_frob_tmul, map_one, one_smul]
  exact (hw (fieldL p k) c).symm

/-- For `𝔾ₘ`, elements whose isocrystals are isomorphic on the character of weight one are
`σ`-conjugate. -/
theorem mk_eq_of_iso_character {b d : (multiplicative (FixedField p k)).obj (fieldL p k)}
    (θ : (K(p, k) ⊗[FixedField p k] (FixedField p k)) ≃ₗ[K(p, k)]
        (K(p, k) ⊗[FixedField p k] (FixedField p k)))
    (hθ : ∀ x, (WittVector.GIsocrystal.ofElement d).frob (character (FixedField p k) 1) (θ x) =
      θ ((WittVector.GIsocrystal.ofElement b).frob (character (FixedField p k) 1) x)) :
    (Quot.mk _ b : WittVector.KottwitzSet p k (multiplicative (FixedField p k))) = Quot.mk _ d := by
  let r := AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)
  let b' : K(p, k)ˣ := b
  let d' : K(p, k)ˣ := d
  have hb : ∀ (c : K(p, k)ˣ) (a : K(p, k)),
      (WittVector.GIsocrystal.ofElement (G := multiplicative (FixedField p k)) c).frob
          (character (FixedField p k) 1)
        (a ⊗ₜ 1) = (φ(p, k) a * c) ⊗ₜ 1 := fun c a => by
    rw [ofElement_frob_tmul]
    exact (congrArg (φ(p, k) a • ·) (character_act_one (FixedField p k) 1 (fieldL p k) c)).trans (by
      rw [zpow_one, smul_tmul', smul_eq_mul])
  have hx : ∀ y : K(p, k) ⊗[FixedField p k] (FixedField p k), y = r y ⊗ₜ 1 := fun y => by
    apply r.injective
    simp [r]
  let c : K(p, k) := r (θ (1 ⊗ₜ 1))
  have hc : c ≠ 0 := by
    intro hc
    have h := hx (θ (1 ⊗ₜ 1))
    rw [show r (θ (1 ⊗ₜ 1)) = 0 from hc, zero_tmul, LinearEquiv.map_eq_zero_iff] at h
    have h' := congrArg r h
    simp [r] at h'
  have hθ' : ∀ a : K(p, k), θ (a ⊗ₜ 1) = (a * c) ⊗ₜ 1 := fun a => by
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', LinearEquiv.map_smul, hx (θ (1 ⊗ₜ 1)),
      smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
  have h := hθ (1 ⊗ₜ 1)
  rw [hθ' 1, hb d' (1 * c), hb b' 1, hθ'] at h
  replace h := congrArg r h
  simp only [r, AlgebraTensorModule.rid_tmul, one_smul, one_mul, map_one] at h
  refine kottwitzSet_mk_eq_iff.2 ⟨(Units.mk0 c hc : K(p, k)ˣ), ?_⟩
  change d' = Units.mk0 c hc * b' * (Units.map φ(p, k).toMonoidHom (Units.mk0 c hc))⁻¹
  have hσ : φ(p, k) c ≠ 0 := (map_ne_zero _).2 hc
  refine Units.ext ?_
  simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  field_simp
  linear_combination h

end Isocrystals

end FoundationalLemmas.Isocrystal
