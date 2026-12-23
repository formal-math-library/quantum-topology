/-
Weights outside the root lattice do not occur in the tensor powers of the coend.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.FurtherProofs.ModuliAlgebra.MonoidalAutomorphism
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Lemmas.Tilting.WeightSeparation
import Canon.Tilting.Category
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The root lattice and the coend of the category of a quantum group

The centre of the simply connected group acts on the tilting modules of the quantum group: a
character `χ` of the weights that is trivial on the roots gives a monoidal automorphism of the
identity functor, which multiplies the vectors of weight `x` by `χ x`.  A monoidal automorphism is
the identity on the coend `∫ Vᘁ ⊗ V` and on its tensor powers.  So an indecomposable tilting module
whose highest weight lies outside the root lattice does not occur there.

## Main results

* `FurtherProofs.ModuliAlgebra.exists_weightAutomorphism`: the automorphism of a character.
* `FurtherProofs.ModuliAlgebra.hom_tensorPow_eq_zero`: there are no nonzero morphisms from a
  module of highest weight outside the root lattice to a tensor power of the coend.
-/

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct

namespace FurtherProofs.ModuliAlgebra

universe u

section Operator

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ} {V : Type*}
  [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

/-- On a module of type 1 there is a linear map with given eigenvalues on the weight spaces. -/
theorem exists_weightOperator (hρ : RestrictedUq.IsTypeOne ρ) (χ : (I → ℤ) → k) :
    ∃ f : V →ₗ[k] V, ∀ x, ∀ v ∈ RestrictedUq.weightSpace ρ x, f v = χ x • v := by
  classical
  have h : DirectSum.IsInternal (RestrictedUq.weightSpace ρ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (RestrictedUq.iSupIndep_weightSpace ρ) hρ
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (RestrictedUq.weightSpace ρ)) h
  refine ⟨DirectSum.toModule k (I → ℤ) V
    (fun x => χ x • (RestrictedUq.weightSpace ρ x).subtype) ∘ₗ e.symm.toLinearMap,
    fun x v hv => ?_⟩
  have he : e.symm v = DirectSum.lof k (I → ℤ) (fun x => RestrictedUq.weightSpace ρ x) x ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq e).2 (by
      change v = DirectSum.coeLinearMap (RestrictedUq.weightSpace ρ) _
      exact (DirectSum.coeLinearMap_lof (RestrictedUq.weightSpace ρ) x ⟨v, hv⟩).symm)
  simp [he]

/-- Two linear maps that agree on the weight vectors of a module of type 1 are equal. -/
theorem linearMap_ext_weight {W : Type*} [AddCommGroup W] [Module k W]
    (hρ : RestrictedUq.IsTypeOne ρ) {f g : V →ₗ[k] W}
    (h : ∀ x, ∀ v ∈ RestrictedUq.weightSpace ρ x, f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ x, RestrictedUq.weightSpace ρ x := hρ ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem x v hv => exact h x v hv
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

/-- A linear map that acts on the vectors of weight `x` by `χ x`, for a character `χ` of the weights
that is trivial on the roots, is a homomorphism of representations. -/
theorem isRepHom_of_weight (hρ : RestrictedUq.IsTypeOne ρ) {χ : (I → ℤ) → k}
    (hroot : ∀ x i (n : ℤ), χ (x + n • C.simpleRoot i) = χ x) {f : V →ₗ[k] V}
    (hf : ∀ x, ∀ v ∈ RestrictedUq.weightSpace ρ x, f v = χ x • v) : Hopf.IsRepHom ρ ρ f := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators _ k ζ) fun a ha =>
    linearMap_ext_weight hρ fun x v hv => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf x v hv, map_smul]
  obtain ⟨n, i, h⟩ : ∃ (n : ℤ) (i : Option I), ρ a v ∈ RestrictedUq.weightSpace ρ
      (i.elim x fun i => x + n • C.simpleRoot i) := by
    rcases ha with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨μ, rfl⟩
    · refine ⟨r, some i, ?_⟩
      have h := RestrictedUq.E_apply_mem_weightSpace_add hv i r
      convert h using 2
      funext l
      simp [CartanDatum.simpleRoot, mul_comm]
    · refine ⟨-r, some i, ?_⟩
      have h := RestrictedUq.F_apply_mem_weightSpace_sub hv i r
      convert h using 2
      funext l
      simp [CartanDatum.simpleRoot, mul_comm, sub_eq_add_neg]
    · refine ⟨0, none, ?_⟩
      rw [RestrictedUq.K_apply_of_mem_weightSpace hv]
      exact Submodule.smul_mem _ _ hv
  rw [hf _ _ h]
  cases i with
  | none => rfl
  | some i => exact congrArg (· • ρ a v) (hroot x i n)

end Operator

section Automorphism

variable {I : Type*} {C : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))}

/-- **The automorphism of a character.** On a class of representations of type 1 that is closed
under tensor products, a character `χ` of the weights that is trivial on the roots gives a monoidal
automorphism of the identity functor, which multiplies the vectors of weight `x` by `χ x`. -/
theorem exists_weightAutomorphism [P.IsMonoidal] (hP : ∀ M, P M → RestrictedUq.IsTypeOne M.ρ)
    (χ : (I → ℤ) → kˣ) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (hroot : ∀ i, χ (C.simpleRoot i) = 1) :
    ∃ u : 𝟭 P.FullSubcategory ≅ 𝟭 P.FullSubcategory,
      (∀ (X : P.FullSubcategory) (x : I → ℤ), ∀ v ∈ RestrictedUq.weightSpace X.obj.ρ x,
        (u.hom.app X).hom v = (χ x : k) • v) ∧
      ∀ X Y : P.FullSubcategory, u.hom.app (X ⊗ Y) = (u.hom.app X ⊗ₘ u.hom.app Y) := by
  let Χ : Multiplicative (I → ℤ) →* kˣ := MonoidHom.mk' (fun x => χ x.toAdd) fun x y => hadd _ _
  have hΧ : ∀ x i (n : ℤ), χ (x + n • C.simpleRoot i) = χ x := fun x i n => by
    have h : χ (n • C.simpleRoot i) = χ (C.simpleRoot i) ^ n :=
      map_zpow Χ (Multiplicative.ofAdd (C.simpleRoot i)) n
    rw [hadd, h, hroot, one_zpow, mul_one]
  have h0 : χ 0 = 1 := map_one Χ
  choose f hf using fun X : P.FullSubcategory =>
    exists_weightOperator (hP _ X.property) fun x => (χ x : k)
  choose f' hf' using fun X : P.FullSubcategory =>
    exists_weightOperator (hP _ X.property) fun x => ((χ x)⁻¹ : kˣ).1
  have hrep : ∀ X, Hopf.IsRepHom X.obj.ρ X.obj.ρ (f X) := fun X =>
    isRepHom_of_weight (hP _ X.property) (fun x i n => congrArg Units.val (hΧ x i n)) (hf X)
  have hrep' : ∀ X, Hopf.IsRepHom X.obj.ρ X.obj.ρ (f' X) := fun X =>
    isRepHom_of_weight (hP _ X.property)
      (fun x i n => congrArg (fun a : kˣ => (a⁻¹ : kˣ).1) (hΧ x i n)) (hf' X)
  have h1 : ∀ X, f' X ∘ₗ f X = LinearMap.id := fun X =>
    linearMap_ext_weight (hP _ X.property) fun x v hv => by
      rw [LinearMap.comp_apply, hf X x v hv, map_smul, hf' X x v hv, smul_smul, Units.mul_inv,
        one_smul, LinearMap.id_apply]
  have h2 : ∀ X, f X ∘ₗ f' X = LinearMap.id := fun X =>
    linearMap_ext_weight (hP _ X.property) fun x v hv => by
      rw [LinearMap.comp_apply, hf' X x v hv, map_smul, hf X x v hv, smul_smul, Units.inv_mul,
        one_smul, LinearMap.id_apply]
  let u : 𝟭 P.FullSubcategory ≅ 𝟭 P.FullSubcategory := NatIso.ofComponents
    (fun X =>
      { hom := ObjectProperty.homMk ⟨f X, hrep X⟩
        inv := ObjectProperty.homMk ⟨f' X, hrep' X⟩
        hom_inv_id := ObjectProperty.hom_ext _ (Subtype.ext (h1 X))
        inv_hom_id := ObjectProperty.hom_ext _ (Subtype.ext (h2 X)) })
    fun {X Y} g => ObjectProperty.hom_ext _ (Subtype.ext
      (linearMap_ext_weight (hP _ X.property) fun x v hv => by
        change f Y (g.hom.1 v) = g.hom.1 (f X v)
        rw [hf X x v hv, map_smul, hf Y x _ (RestrictedUq.map_weightSpace_le g.hom.2 _
          ⟨v, hv, rfl⟩)]))
  refine ⟨u, fun X x v hv => hf X x v hv, fun X Y => ObjectProperty.hom_ext _ (Subtype.ext ?_)⟩
  refine TensorProduct.ext (linearMap_ext_weight (hP _ X.property) fun x v hv =>
    linearMap_ext_weight (hP _ Y.property) fun y w hw => ?_)
  change f (X ⊗ Y) (v ⊗ₜ[k] w) = f X v ⊗ₜ[k] f Y w
  rw [hf X x v hv, hf Y y w hw, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← hadd]
  exact hf (X ⊗ Y) (x + y) (v ⊗ₜ[k] w) (RestrictedUq.tmul_mem_weightSpace hv hw)

end Automorphism

section Occurrence

variable {I : Type*} {C : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k] {ζ : kˣ}
  [(Tilting.isTilting C ζ).IsMonoidal] [BraidedCategory (Tilting.isTilting C ζ).FullSubcategory]

/-- A module whose highest weight is not in the kernel of a character that is trivial on the roots
does not occur in the tensor powers of the coend. -/
theorem hom_tensorPow_eq_zero_of_character
    (N : TensorIdeal k (Tilting.isTilting C ζ).FullSubcategory)
    (F : BraidedCategory.CoendAlgebra N.Quotient) (χ : (I → ℤ) → kˣ)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y) (hroot : ∀ i, χ (C.simpleRoot i) = 1) {x : I → ℤ}
    (hx : χ x ≠ 1) {T : (Tilting.isTilting C ζ).FullSubcategory}
    (hT : Tilting.IsIndecomposableTilting C ζ x T.obj) (g : ℕ)
    (f : N.quotientFunctor.obj T ⟶ GluingPattern.tensorPow F.X g) : f = 0 := by
  obtain ⟨u, hu, hmon⟩ := exists_weightAutomorphism (P := Tilting.isTilting C ζ)
    (fun M hM => hM.1) χ hadd hroot
  let Χ : Multiplicative (I → ℤ) →* kˣ := MonoidHom.mk' (fun x => χ x.toAdd) fun x y => hadd _ _
  have hlat : ∀ y ∈ AddSubmonoid.closure (Set.range C.simpleRoot), χ y = 1 := fun y hy => by
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hroot i
    | zero => exact map_one Χ
    | add y z _ _ hy hz => rw [hadd, hy, hz, one_mul]
  have hT' : u.hom.app T = (χ x : k) • 𝟙 T := by
    refine ObjectProperty.hom_ext _ (Subtype.ext (linearMap_ext_weight hT.1.1 fun y v hv => ?_))
    rcases eq_or_ne v 0 with rfl | h0
    · exact (map_zero _).trans (map_zero _).symm
    · have hy := hlat _ (hT.2.2.2 y ((Submodule.ne_bot_iff _).2 ⟨v, hv, h0⟩))
      have hxy : χ x = χ y := by
        rw [← sub_add_cancel x y, hadd, hy, one_mul]
      exact (hu T y v hv).trans (by rw [hxy]; rfl)
  have h1 := (TensorIdeal.Quotient.natIsoId N u).hom.naturality f
  rw [app_tensorPow (natIsoId_tensor N hmon)] at h1
  have h2 : (TensorIdeal.Quotient.natIsoId N u).hom.app (N.quotientFunctor.obj T) =
      (χ x : k) • 𝟙 _ := by
    change N.quotientFunctor.map (u.hom.app T) = _
    rw [hT']
    exact (N.quotientFunctor.map_smul _ _).trans (congrArg _ (N.quotientFunctor.map_id T))
  rw [h2] at h1
  simp only [Functor.id_map, Functor.id_obj, Category.comp_id, Linear.smul_comp,
    Category.id_comp] at h1
  have h3 : ((χ x : k) - 1) • f = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact h1.symm
  exact (smul_eq_zero.1 h3).resolve_left fun h => hx (Units.ext (sub_eq_zero.1 h))

end Occurrence

/-- A character of an abelian group that is trivial on a subgroup and not at a given element outside
it. -/
theorem exists_character_ne_one {A : Type*} [AddCommGroup A] (Q : AddSubgroup A) {a : A}
    (ha : a ∉ Q) : ∃ χ : A → ℂˣ, (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x ∈ Q, χ x = 1) ∧ χ a ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (QuotientAddGroup.mk' Q a)) (by simpa using ha)
  let r : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, by simp⟩)
  have hr : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).2 fun x hx => ?_
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).1 hx
      refine (QuotientAddGroup.eq_zero_iff _).2 ⟨n, ?_⟩
      have : ((n : ℚ) : ℝ) = (x : ℝ) := by simpa using hn
      simpa using Rat.cast_injective this
  refine ⟨fun x => Circle.toUnits (r (c (QuotientAddGroup.mk' Q x))).toCircle, fun x y => ?_,
    fun x hx => ?_, fun h => hc (hr ?_)⟩
  · simp only [map_add, AddCircle.toCircle_add, map_mul]
  · have : QuotientAddGroup.mk' Q x = 0 := by simpa using hx
    simp only [this, map_zero, AddCircle.toCircle_zero, map_one]
  · rw [map_zero]
    refine AddCircle.injective_toCircle one_ne_zero ?_
    rw [AddCircle.toCircle_zero]
    exact Circle.ext (by simpa using congrArg Units.val h)

/-- **A module whose highest weight lies outside the root lattice does not occur in the tensor
powers of the coend.** -/
theorem hom_tensorPow_eq_zero {I : Type*} {C : CartanDatum I} {ζ : ℂˣ}
    [(Tilting.isTilting C ζ).IsMonoidal] [BraidedCategory (Tilting.isTilting C ζ).FullSubcategory]
    (N : TensorIdeal ℂ (Tilting.isTilting C ζ).FullSubcategory)
    (F : BraidedCategory.CoendAlgebra N.Quotient) {x : I → ℤ}
    (hx : x ∉ AddSubgroup.closure (Set.range C.simpleRoot))
    {T : (Tilting.isTilting C ζ).FullSubcategory}
    (hT : Tilting.IsIndecomposableTilting C ζ x T.obj) (g : ℕ)
    (f : N.quotientFunctor.obj T ⟶ GluingPattern.tensorPow F.X g) : f = 0 := by
  obtain ⟨χ, hadd, hroot, hχ⟩ := exists_character_ne_one _ hx
  exact hom_tensorPow_eq_zero_of_character N F χ hadd
    (fun i => hroot _ (AddSubgroup.subset_closure ⟨i, rfl⟩)) hχ hT g f

end FurtherProofs.ModuliAlgebra
