import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.ConstantTensor
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ProetaleSheaf

/-!
# Tensor products of sheaves of modules with `ℚ̄_ℓ`

Let `O` be the ring of integers of a finite extension `E` of `ℚ_ℓ`. The tensor product with `ℚ̄_ℓ`
is an exact functor from sheaves of modules over the functions with values in `O`, on the pro-étale
site of a scheme, to sheaves of `ℚ̄_ℓ`-modules. If the Čech complexes of affine covers of a sheaf
are exact, then its tensor product with `ℚ̄_ℓ` has the expected sections over affine schemes.

## Main definitions

* `rationalization`: the tensor product with `ℚ̄_ℓ`.
* `rationalizationAdjunction`: it is left adjoint to restriction of scalars.
* `toRationalization`: the map from a sheaf of modules to its tensor product with `ℚ̄_ℓ`.

## Main results

* `isCechAcyclic_rationalization`: the tensor product keeps Čech complexes exact.
* `exists_eq_constantCombination`, `smul_eq_zero_of_constantCombination`: the sections over affine
  schemes.
* `AdicLattice.nonempty_iso`: the tensor product of a lattice with `ℚ̄_ℓ`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct
  StatementNotions.EtaleCohomology.FunctorComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) {X : Scheme.{u}}

section Integers

/-- An extension of `ℚ_ℓ` as an algebra over its ring of integers. -/
local instance : Algebra (integerRing ℓ E) E :=
  ((integerRing ℓ E).subtype.codRestrict E.toSubring fun x ↦ x.2.1).toAlgebra

local instance : IsScalarTower (integerRing ℓ E) E (PadicAlgCl ℓ) := .of_algebraMap_eq fun _ ↦ rfl

/-- An extension of `ℚ_ℓ` arises from its ring of integers by inverting `ℓ`. -/
theorem isLocalization_integerRing :
    IsLocalization (Submonoid.powers (ℓ : integerRing ℓ E)) E := by
  have hℓ := norm_prime ℓ
  have h (n : ℕ) : ((algebraMap (integerRing ℓ E) E (ℓ ^ n) : E) : PadicAlgCl ℓ) = ℓ ^ n := by
    rw [map_pow, map_natCast]
    push_cast
    rfl
  refine (isLocalization_iff _ _).2 ⟨?_, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    refine isUnit_iff_ne_zero.2 fun h0 ↦ pow_ne_zero n (norm_pos_iff.1 hℓ.1) ?_
    rw [← h]
    exact congrArg Subtype.val h0
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : 0 < ‖z.1‖ + 1)) hℓ.2
    refine ⟨⟨⟨z.1 * ℓ ^ n, mul_mem z.2 (pow_mem (natCast_mem E ℓ) n), ?_⟩, ⟨_, n, rfl⟩⟩,
      Subtype.ext ?_⟩
    · rw [norm_mul, norm_pow]
      calc ‖z.1‖ * ‖(ℓ : PadicAlgCl ℓ)‖ ^ n ≤ (‖z.1‖ + 1) * (‖z.1‖ + 1)⁻¹ := by
            gcongr
            linarith
        _ = 1 := mul_inv_cancel₀ (by positivity)
    · exact congrArg (z.1 * ·) (h n)
  · exact congrArg (_ * ·) (Subtype.ext (congrArg (fun a : E ↦ a.1) hxy))

/-- If a combination with coefficients in `ℚ̄_ℓ` that are linearly independent over a ring of
integers vanishes, then the elements are killed by a power of `ℓ`. -/
theorem exists_pow_smul_eq_zero {N : Type*} [AddCommGroup N] [Module (integerRing ℓ E) N] {n : ℕ}
    {a : Fin n → PadicAlgCl ℓ} (ha : LinearIndependent (integerRing ℓ E) a) {t : Fin n → N}
    (h : ∑ i, a i ⊗ₜ[integerRing ℓ E] t i = 0) (i : Fin n) : ∃ k : ℕ, ℓ ^ k • t i = 0 := by
  have := isLocalization_integerRing E
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_smul_eq_zero_of_sum_tmul_eq_zero
    (Submonoid.powers (ℓ : integerRing ℓ E)) E ha h i
  refine ⟨k, ?_⟩
  rwa [← Nat.cast_smul_eq_nsmul (integerRing ℓ E), Nat.cast_pow]

end Integers

section Local

variable {P Q : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (α : P ⟶ Q)

/-- A morphism of presheaves on the pro-étale site that is injective on the sections over affine
schemes is locally injective. -/
theorem isLocallyInjective_of_affine
    (h : ∀ U : X.ProEt, IsAffine U.left → Function.Injective (α.app (op U))) :
    Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) α where
  equalizerSieve_mem {U} x y hxy := mem_topology_of_forall_affine fun V f hV ↦ by
    have hf : Presheaf.equalizerSieve x y f := h V hV ((NatTrans.naturality_apply α f.op x).trans
      ((congrArg _ hxy).trans (NatTrans.naturality_apply α f.op y).symm))
    rw [(Sieve.mem_iff_pullback_eq_top f).1 hf]
    exact (Scheme.ProEt.topology X).top_mem V

/-- A morphism of presheaves on the pro-étale site that is surjective on the sections over affine
schemes is locally surjective. -/
theorem isLocallySurjective_of_affine
    (h : ∀ U : X.ProEt, IsAffine U.left → Function.Surjective (α.app (op U))) :
    Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) α where
  imageSieve_mem {U} s := mem_topology_of_forall_affine fun V f hV ↦ by
    have hf : Presheaf.imageSieve α s f := h V hV _
    rw [(Sieve.mem_iff_pullback_eq_top f).1 hf]
    exact (Scheme.ProEt.topology X).top_mem V

end Local

variable (X) in
/-- The tensor product with `ℚ̄_ℓ`, from sheaves of modules over the functions with values in the
ring of integers of `E` to sheaves of `ℚ̄_ℓ`-modules. -/
def rationalization : SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) X) ⥤ AdicSheaf ℓ X :=
  SheafOfModules.forget _ ⋙ extendScalars (integerRing ℓ E) X ⋙
    PresheafOfModules.sheafification (R₀ := (coefficientSheaf ℓ X).obj) (R := coefficientSheaf ℓ X)
      (𝟙 (coefficientSheaf ℓ X).obj)

variable (X) in
/-- The tensor product with `ℚ̄_ℓ` is left adjoint to restriction of scalars. -/
def rationalizationAdjunction :
    rationalization E X ⊣ SheafOfModules.restrictScalars (subringSheafι (integerRing ℓ E) X) :=
  let φ : subringSheaf (integerRing ℓ E) X ⟶
      ((𝟭 X.ProEt).sheafPushforwardContinuous RingCat.{u + 1} (Scheme.ProEt.topology X)
        (Scheme.ProEt.topology X)).obj (coefficientSheaf ℓ X) :=
    { hom := (subringSheafι (integerRing ℓ E) X).hom }
  have : (PresheafOfModules.pushforward.{u + 1} φ.hom).IsRightAdjoint :=
    isRightAdjoint_pushforward (subringMap (integerRing ℓ E) X)
  SheafOfModules.PullbackConstruction.adjunction φ

/-- The map from a sheaf of modules to its tensor product with `ℚ̄_ℓ`. -/
def toRationalization : 𝟭 (SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) X)) ⟶
    rationalization E X ⋙ SheafOfModules.restrictScalars (subringSheafι _ X) :=
  (rationalizationAdjunction E X).unit

section Exact

instance : (rationalization E X).Additive := (rationalizationAdjunction E X).left_adjoint_additive

instance : PreservesFiniteColimits (rationalization E X) :=
  have : PreservesColimitsOfSize.{0, 0} (rationalization E X) :=
    (rationalizationAdjunction E X).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

variable [FiniteDimensional ℚ_[ℓ] E]

instance : (rationalization E X).PreservesMonomorphisms where
  preserves {M N} f _ := by
    refine (SheafOfModules.toSheaf (coefficientSheaf ℓ X)).mono_of_mono_map ?_
    let g := (PresheafOfModules.toPresheaf _).map ((extendScalars (integerRing ℓ E) X).map f.val)
    have h : Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) g :=
      have : Mono f.val := inferInstanceAs (Mono ((SheafOfModules.forget _).map f))
      isLocallyInjective_of_affine _ fun U _ ↦ injective_extendScalars_map f.val
        (PresheafOfModules.injective_of_mono f.val (op U))
    have := (Presheaf.isLocallyInjective_presheafToSheaf_map_iff (Scheme.ProEt.topology X) g).2 h
    exact Sheaf.mono_of_isLocallyInjective ((presheafToSheaf (Scheme.ProEt.topology X) _).map g)

instance : PreservesFiniteLimits (rationalization E X) :=
  have := (rationalization E X).preservesHomology_of_preservesMonos_and_cokernels
  (rationalization E X).preservesFiniteLimits_of_preservesHomology

end Exact

variable {E}

section Sections

variable (M : SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) X))

/-- The map from the tensor products of the sections with `ℚ̄_ℓ` to the sections of the tensor
product. -/
def rationalTensor : constantModule (integerRing ℓ E) M.val ⋙ tensorGroup (PadicAlgCl ℓ) ⟶
    ((rationalization E X).obj M).val.presheaf :=
  constantTensor _ M.val ≫
    toSheafify (Scheme.ProEt.topology X) ((extendScalars _ X).obj M.val).presheaf

/-- Finite sums of tensors go to the combinations of the sections with constant coefficients. -/
theorem rationalTensor_sum {U : X.ProEtᵒᵖ} {n : ℕ} (a : Fin n → PadicAlgCl ℓ)
    (t : Fin n → M.val.obj U) : (rationalTensor M).app U (∑ i, a i ⊗ₜ[integerRing ℓ E]
      (show (constantModule (integerRing ℓ E) M.val).obj U from t i)) =
        constantCombination a fun i ↦ ((toRationalization E).app M).val.app U (t i) :=
  (map_sum ((rationalTensor M).app U).hom _ _).trans (Finset.sum_congr rfl fun _ _ ↦
    (((PresheafOfModules.sheafificationAdjunction (R₀ := (coefficientSheaf ℓ X).obj)
      (R := coefficientSheaf ℓ X) (𝟙 (coefficientSheaf ℓ X).obj)).unit.app
        ((extendScalars (integerRing ℓ E) X).obj M.val)).app U).hom.map_smul _ _)

variable [FiniteDimensional ℚ_[ℓ] E]

instance : Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) (rationalTensor M) :=
  have : Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) (constantTensor _ M.val) :=
    isLocallyInjective_of_affine _ fun U _ ↦ (bijective_constantTensorApp M.val (op U)).1
  Presheaf.isLocallyInjective_comp (Scheme.ProEt.topology X) (constantTensor _ M.val)
    (toSheafify (Scheme.ProEt.topology X) _)

instance : Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) (rationalTensor M) :=
  have : Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) (constantTensor _ M.val) :=
    isLocallySurjective_of_affine _ fun U _ ↦ (bijective_constantTensorApp M.val (op U)).2
  Presheaf.isLocallySurjective_comp (Scheme.ProEt.topology X) (constantTensor _ M.val)
    (toSheafify (Scheme.ProEt.topology X) _)

end Sections

section Acyclic

variable [FiniteDimensional ℚ_[ℓ] E] {M : SheafOfModules.{u + 1} (subringSheaf (integerRing ℓ E) X)}
  (hM : IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X) M.val.presheaf)

include hM

/-- The tensor products of the sections with `ℚ̄_ℓ` have exact Čech complexes. -/
theorem isCechAcyclic_constantModule : IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X)
    (constantModule (integerRing ℓ E) M.val ⋙ tensorGroup (PadicAlgCl ℓ)) :=
  fun U _ _ hU hV hp ↦ IsAmitsurExact.tensorGroup
    (P := (Over.forget U).op ⋙ constantModule (integerRing ℓ E) M.val) (hM _ hU hV hp)

/-- The sections of the tensor product over affine schemes. -/
theorem bijective_rationalTensor_app {U : X.ProEt} (hU : IsAffine U.left) :
    Function.Bijective ((rationalTensor M).app (op U)) :=
  bijective_app_of_isLocallySurjective (rationalTensor M) (isCechAcyclic_constantModule hM)
    (fun _ V _ ↦ bijective_lTensor_pi (PadicAlgCl ℓ) (f := fun i ↦
      ((constantModule (integerRing ℓ E) M.val).map (disjointUnionι V i).op).hom)
        ((Function.bijective_iff_existsUnique _).2 fun s ↦ by
          obtain ⟨t, ht, ht'⟩ := existsUnique_disjointUnion M.isSheaf s
          exact ⟨t, funext ht, fun t' h ↦ ht' t' (congrFun h)⟩))
    hU ((rationalization E X).obj M).isSheaf

/-- The tensor product with `ℚ̄_ℓ` keeps the Čech complexes of affine covers exact. -/
theorem isCechAcyclic_rationalization : IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X)
    ((rationalization E X).obj M).val.presheaf := fun U V p hU hV hp ↦
  have h (q : ℕ) : IsAffine (power (fibreProduct p) (op (Over.mk (𝟙 U))) q).unop.left.left := by
    induction q with
    | zero => exact hU
    | succ q ih => exact isAffine_pullback _ _ hU hV ih
  (IsAmitsurExact.iff_of_bijective (α := Functor.whiskerLeft (Over.forget U).op
    (rationalTensor M)) fun q ↦ bijective_rationalTensor_app hM (h q)).1
      (isCechAcyclic_constantModule hM p hU hV hp)

variable {U : X.ProEt} (hU : IsAffine U.left)

include hU

/-- The sections of the tensor product over an affine scheme are combinations of sections with
constant coefficients. -/
theorem exists_eq_constantCombination (s : ((rationalization E X).obj M).val.obj (op U)) :
    ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ) (t : Fin n → M.val.obj (op U)), s =
      constantCombination a fun i ↦ ((toRationalization E).app M).val.app (op U) (t i) := by
  obtain ⟨x, rfl⟩ := (bijective_rationalTensor_app hM hU).2 s
  obtain ⟨n, a, t, -, rfl⟩ := exists_linearIndependent_sum_tmul x
  exact ⟨n, a, t, rationalTensor_sum M a t⟩

/-- If a combination of sections over an affine scheme with linearly independent constant
coefficients vanishes in the tensor product, then the sections are killed by a power of `ℓ`. -/
theorem smul_eq_zero_of_constantCombination {n : ℕ} {a : Fin n → PadicAlgCl ℓ}
    (ha : LinearIndependent (integerRing ℓ E) a) {t : Fin n → M.val.obj (op U)}
    (h : constantCombination (L := (rationalization E X).obj M) a
      (fun i ↦ ((toRationalization E).app M).val.app (op U) (t i)) = 0) (i : Fin n) :
    ∃ k : ℕ, ℓ ^ k • t i = 0 :=
  exists_pow_smul_eq_zero E (N := (constantModule (integerRing ℓ E) M.val).obj (op U)) ha
    ((bijective_rationalTensor_app hM hU).1 ((rationalTensor_sum M a t).trans
      (h.trans (map_zero ((rationalTensor M).app (op U)).hom).symm))) i

end Acyclic

namespace AdicLattice

variable {ϖ : PadicAlgCl ℓ} {L : AdicSheaf ℓ X} (L₀ : AdicLattice (integerRing ℓ E) ϖ L)

/-- The map from the tensor product of a lattice with `ℚ̄_ℓ`. -/
def fromRationalization : (rationalization E X).obj L₀.sheaf ⟶ L :=
  ((rationalizationAdjunction E X).homEquiv _ _).symm { val := L₀.submodule.ι }

/-- The map from the rationalization of a lattice sends finite sums of tensors to the combinations
of the sections of the lattice. -/
theorem fromRationalization_sum {U : X.ProEtᵒᵖ} {n : ℕ} (a : Fin n → PadicAlgCl ℓ)
    (t : Fin n → L₀.obj U.unop) : L₀.fromRationalization.val.app U ((rationalTensor L₀.sheaf).app U
      (∑ i, a i ⊗ₜ[integerRing ℓ E]
        (show (constantModule (integerRing ℓ E) L₀.sheaf.val).obj U from t i))) =
          constantCombination a fun i ↦ (t i).1 := by
  refine (congrArg _ (rationalTensor_sum L₀.sheaf a t)).trans ?_
  refine (map_sum (L₀.fromRationalization.val.app U).hom _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine ((L₀.fromRationalization.val.app U).hom.map_smul _ _).trans (congrArg _ ?_)
  have h := ((rationalizationAdjunction E X).homEquiv_unit (X := L₀.sheaf) (Y := L)
    (f := L₀.fromRationalization)).symm.trans (Equiv.apply_symm_apply _ _)
  exact ConcreteCategory.congr_hom (congrArg (fun g ↦ g.val.app U) h)
    (show L₀.sheaf.val.obj U from t i)

/-- The tensor product of a lattice in `L` with `ℚ̄_ℓ` is `L`. -/
theorem nonempty_iso [FiniteDimensional ℚ_[ℓ] E] :
    Nonempty ((rationalization E X).obj L₀.sheaf ≅ L) := by
  let α := rationalTensor L₀.sheaf
  let β := ((SheafOfModules.toSheaf _).map L₀.fromRationalization).hom
  have h₁ : Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) (α ≫ β) :=
    isLocallyInjective_of_affine _ fun U _ ↦ by
      refine (injective_iff_map_eq_zero ((α ≫ β).app (op U)).hom).2 fun x hx ↦ ?_
      obtain ⟨n, a, t, ha, rfl⟩ := exists_linearIndependent_sum_tmul x
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h : t i = 0 := Subtype.ext (L₀.eq_zero_of_combination ha (fun i ↦ (t i).2)
        ((L₀.fromRationalization_sum a t).symm.trans hx) i)
      exact (congrArg (a i ⊗ₜ[integerRing ℓ E] ·) h).trans (tmul_zero _ _)
  have h₂ : Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) (α ≫ β) := ⟨fun {U} s ↦ by
    obtain ⟨S, hS, h⟩ := L₀.exists_eq_combination s
    refine (Scheme.ProEt.topology X).superset_covering (fun V f hf ↦ ?_) hS
    obtain ⟨n, a, t, ht, h⟩ := h f hf
    exact ⟨_, (L₀.fromRationalization_sum a fun i ↦ ⟨t i, ht i⟩).trans h.symm⟩⟩
  have := (Sheaf.isLocallyBijective_iff_isIso ((SheafOfModules.toSheaf _).map
    L₀.fromRationalization)).1 ⟨(Presheaf.comp_isLocallyInjective_iff _ α β).1 h₁,
      (Presheaf.comp_isLocallySurjective_iff _ α β).1 h₂⟩
  have := isIso_of_reflects_iso L₀.fromRationalization (SheafOfModules.toSheaf _)
  exact ⟨asIso L₀.fromRationalization⟩

end AdicLattice

end ComparisonTheorems.GeometricCanonicalBasis
