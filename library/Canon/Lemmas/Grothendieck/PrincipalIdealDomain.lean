/-
The Grothendieck ring of finitely generated modules over a principal ideal domain.
-/
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The Grothendieck ring of finitely generated modules over a principal ideal domain

For a principal ideal domain `R`, the rank of a finitely generated module is additive on short
exact sequences and multiplicative on tensor products, and every finitely generated module is
the quotient of a free module of finite rank by a free submodule. So the Grothendieck ring of
`FGModuleCat R` is the ring of integers, by the rank. When `R` is not a field, a simple module
is a torsion module, so its class is zero: the Grothendieck ring is that of finite-dimensional
vector spaces over a field, but the classes of the simple objects are not.

* `Module.finrank_tensorProduct_of_isDomain`: over a commutative domain the rank is
  multiplicative on tensor products.
* `TensorCat.GrothendieckRing.mk_fgModuleCat_of_exact`: an exact sequence of finitely generated
  modules over a Noetherian commutative ring gives the relation between the classes.
* `TensorCat.GrothendieckRing.rankHom R`: the rank homomorphism, for a Noetherian domain.
* `TensorCat.GrothendieckRing.rankEquiv R`: for a principal ideal domain the rank is an
  isomorphism from the Grothendieck ring to the integers.
* `TensorCat.GrothendieckRing.simpleClasses_fgModuleCat_of_not_isField`: if `R` is not a field,
  the only class of a simple object is zero.
* `TensorCat.GrothendieckRing.nonempty_ringEquiv_fgModuleCat_int_rat`,
  `TensorCat.GrothendieckRing.simpleClasses_fgModuleCat_int`: the case of abelian groups,
  compared with rational vector spaces.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

/-- Over a commutative domain the rank of a tensor product of two modules is the product of
their ranks. -/
theorem Module.finrank_tensorProduct_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    finrank R (TensorProduct R M N) = finrank R M * finrank R N := by
  rw [← (TensorProduct.isBaseChange R (TensorProduct R M N) (FractionRing R)).finrank_eq,
    ← (TensorProduct.isBaseChange R M (FractionRing R)).finrank_eq,
    ← (TensorProduct.isBaseChange R N (FractionRing R)).finrank_eq,
    ← Module.finrank_tensorProduct]
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange R (FractionRing R) M N).finrank_eq

namespace TensorCat

namespace GrothendieckRing

section Noetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- In the Grothendieck ring of finitely generated modules over a Noetherian commutative ring,
the class of the middle term of an exact sequence of modules `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is the sum
of the classes of its two ends. -/
theorem mk_fgModuleCat_of_exact {X₁ X₂ X₃ : FGModuleCat.{u} R} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hf : Function.Injective f.hom.hom) (hg : Function.Surjective g.hom.hom)
    (h : LinearMap.range f.hom.hom = LinearMap.ker g.hom.hom) :
    (mk X₂ : GrothendieckRing (FGModuleCat.{u} R)) = mk X₁ + mk X₃ := by
  have w : f ≫ g = 0 := by
    ext x
    have hx : f.hom.hom x ∈ LinearMap.ker g.hom.hom := h ▸ LinearMap.mem_range_self _ x
    exact LinearMap.mem_ker.1 hx
  let S : ShortComplex (FGModuleCat.{u} R) := ShortComplex.mk f g w
  have hS : S.Exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful S
      (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact h
  have := FiniteModules.mono_of_injective f hf
  have := FiniteModules.epi_of_surjective g hg
  exact mk_shortExact (S := S) (ShortComplex.ShortExact.mk' hS ‹_› ‹_›)

end Noetherian

section Domain

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]

omit [IsDomain R] [IsNoetherianRing R] in
/-- Isomorphic finitely generated modules have the same rank. -/
theorem finrank_eq_of_fgModuleCat_iso {V W : FGModuleCat.{u} R} (e : V ≅ W) :
    finrank R V = finrank R W :=
  LinearEquiv.finrank_eq ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).mapIso e).toLinearEquiv

/-- Over a Noetherian domain the rank of finitely generated modules is additive on short exact
sequences. -/
theorem finrank_of_fgModuleCat_shortExact {S : ShortComplex (FGModuleCat.{u} R)}
    (hS : S.ShortExact) : finrank R S.X₂ = finrank R S.X₁ + finrank R S.X₃ := by
  have hS' := hS.map_of_exact (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R))
  have hinj : Function.Injective S.f.hom.hom := hS'.moduleCat_injective_f
  have hsurj : Function.Surjective S.g.hom.hom := hS'.moduleCat_surjective_g
  have hex : LinearMap.range S.f.hom.hom = LinearMap.ker S.g.hom.hom :=
    hS'.exact.moduleCat_range_eq_ker
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker S.g.hom.hom)
  have h2 := LinearMap.finrank_range_of_inj hinj
  have h3 := (S.g.hom.hom.quotKerEquivOfSurjective hsurj).finrank_eq
  rw [h3, ← hex, h2] at h1
  exact h1.symm.trans (add_comm _ _)

/-- The rank, as a multiplicative map from the monoid of isomorphism classes of finitely
generated modules over a Noetherian domain to the integers. -/
noncomputable def rankMonoidHom : Skeleton (FGModuleCat.{u} R) →* ℤ where
  toFun g := (finrank R ((fromSkeleton (FGModuleCat.{u} R)).obj g) : ℤ)
  map_one' := by
    rw [Skeleton.one_eq, finrank_eq_of_fgModuleCat_iso R (fromSkeletonToSkeletonIso _)]
    exact congrArg Nat.cast (Module.finrank_self R)
  map_mul' X Y := by
    rw [Skeleton.mul_eq, finrank_eq_of_fgModuleCat_iso R (fromSkeletonToSkeletonIso _),
      ← Nat.cast_mul]
    exact congrArg Nat.cast (Module.finrank_tensorProduct_of_isDomain _ _)

omit [IsNoetherianRing R] in
/-- The value of the rank map on the class of a module. -/
theorem rankMonoidHom_toSkeleton (V : FGModuleCat.{u} R) :
    rankMonoidHom R (toSkeleton V) = finrank R V :=
  congrArg Nat.cast (finrank_eq_of_fgModuleCat_iso R (fromSkeletonToSkeletonIso V))

/-- The rank homomorphism from the Grothendieck ring of finitely generated modules over a
Noetherian domain to the integers. -/
noncomputable def rankHom : GrothendieckRing (FGModuleCat.{u} R) →+* ℤ :=
  liftRingHom (rankMonoidHom R) fun S hS => by
    rw [rankMonoidHom_toSkeleton, rankMonoidHom_toSkeleton, rankMonoidHom_toSkeleton,
      finrank_of_fgModuleCat_shortExact R hS, Nat.cast_add]

/-- The rank homomorphism sends the class of a module to its rank. -/
theorem rankHom_mk (V : FGModuleCat.{u} R) : rankHom R (mk V) = finrank R V := by
  rw [rankHom, liftRingHom_mk, rankMonoidHom_toSkeleton]

end Domain

section PrincipalIdealDomain

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a principal ideal domain the class of a free module of finite rank is its rank. -/
theorem mk_fgModuleCat_of_free (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M], finrank R M = n →
    (mk (FGModuleCat.of R M) : GrothendieckRing (FGModuleCat.{u} R)) = n := by
  induction n with
  | zero =>
    intro M _ _ _ _ h
    have hM : Subsingleton M := Module.finrank_zero_iff.1 h
    rw [mk_eq_zero_of_isZero ((FiniteModules.isZero_iff_subsingleton _).2 hM), Nat.cast_zero]
  | succ n ih =>
    intro M _ _ _ _ h
    let b := Module.Free.chooseBasis R M
    have hne : Nonempty (Module.Free.ChooseBasisIndex R M) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      rw [Module.finrank_eq_card_chooseBasisIndex, Fintype.card_eq_zero] at h
      exact Nat.succ_ne_zero n h.symm
    obtain ⟨i⟩ := hne
    let φ : M →ₗ[R] R := b.coord i
    have hφ : Function.Surjective φ := fun r => ⟨r • b i, by simp [φ]⟩
    have hker : finrank R (LinearMap.ker φ) = n := by
      have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
      have h2 : finrank R (M ⧸ LinearMap.ker φ) = 1 := by
        rw [(φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_self]
      omega
    have h3 := mk_fgModuleCat_of_exact (FGModuleCat.ofHom (LinearMap.ker φ).subtype)
      (FGModuleCat.ofHom φ) (Submodule.injective_subtype _) hφ (Submodule.range_subtype _)
    rw [h3, ih _ hker, Nat.cast_succ]
    exact congrArg _ mk_unit

/-- Over a principal ideal domain the class of every finitely generated module is an integer
multiple of the identity: a module with `n` generators is the quotient of a free module of rank
`n` by a free submodule. -/
theorem exists_mk_fgModuleCat_eq_intCast (X : FGModuleCat.{u} R) :
    ∃ n : ℤ, (mk X : GrothendieckRing (FGModuleCat.{u} R)) = n := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R X
  have h := mk_fgModuleCat_of_exact (X₃ := X) (FGModuleCat.ofHom (LinearMap.ker π).subtype)
    (FGModuleCat.ofHom π) (Submodule.injective_subtype _) hπ (Submodule.range_subtype _)
  rw [mk_fgModuleCat_of_free R _ _ (Module.finrank_fin_fun R),
    mk_fgModuleCat_of_free R _ _ rfl] at h
  refine ⟨n - finrank R (LinearMap.ker π), ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h, add_sub_cancel_left]

/-- Every element of the Grothendieck ring of finitely generated modules over a principal ideal
domain is an integer multiple of the identity. -/
theorem exists_eq_intCast_fgModuleCat (x : GrothendieckRing (FGModuleCat.{u} R)) :
    ∃ n : ℤ, x = n := by
  induction x using induction_on with
  | h_mk X => exact exists_mk_fgModuleCat_eq_intCast R X
  | h_add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (Int.cast_add a b).symm⟩
  | h_neg x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨-a, (Int.cast_neg a).symm⟩

/-- The rank homomorphism from the Grothendieck ring of finitely generated modules over a
principal ideal domain to the integers is bijective. -/
theorem rankHom_bijective : Function.Bijective (rankHom R) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, rfl⟩ := exists_eq_intCast_fgModuleCat R x
    rw [map_intCast, Int.cast_id] at hx
    rw [hx, Int.cast_zero]
  · intro n
    exact ⟨(n : GrothendieckRing (FGModuleCat.{u} R)), map_intCast _ n⟩

/-- The Grothendieck ring of finitely generated modules over a principal ideal domain is the
ring of integers, by the rank. -/
noncomputable def rankEquiv : GrothendieckRing (FGModuleCat.{u} R) ≃+* ℤ :=
  RingEquiv.ofBijective (rankHom R) (rankHom_bijective R)

/-- The isomorphism with the integers sends the class of a module to its rank. -/
theorem rankEquiv_mk (X : FGModuleCat.{u} R) : rankEquiv R (mk X) = finrank R X :=
  rankHom_mk R X

/-- The class of a finitely generated module over a principal ideal domain is its rank. -/
theorem mk_fgModuleCat_eq_finrank (X : FGModuleCat.{u} R) :
    (mk X : GrothendieckRing (FGModuleCat.{u} R)) = (finrank R X : ℤ) := by
  apply (rankEquiv R).injective
  rw [rankEquiv_mk, map_intCast, Int.cast_id]

omit [IsPrincipalIdealRing R] in
/-- A simple module over a commutative domain that is not a field is a torsion module:
otherwise the ring itself would be a simple module. -/
theorem isTorsion_of_isSimpleModule (h : ¬ IsField R) (M : Type*) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : Module.IsTorsion R M := by
  intro x
  by_cases hx : x = 0
  · exact ⟨1, by rw [hx, smul_zero]⟩
  by_contra hcon
  have hinj : Function.Injective (LinearMap.toSpanSingleton R M x) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    exact hcon ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ha⟩
  have hsurj := IsSimpleModule.toSpanSingleton_surjective R hx
  have hR : IsSimpleModule R R :=
    IsSimpleModule.congr (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  exact h (Ring.isField_iff_isSimpleOrder_ideal.2 ((isSimpleModule_iff R R).1 hR))

/-- Over a principal ideal domain that is not a field, the only class of a simple object in the
Grothendieck ring of finitely generated modules is zero: a simple module is a torsion module,
so its rank is zero, and the quotient by a maximal ideal is a simple module. -/
theorem simpleClasses_fgModuleCat_of_not_isField (h : ¬ IsField R) :
    simpleClasses (FGModuleCat.{u} R) = {0} := by
  have key : ∀ X : FGModuleCat.{u} R, Simple X →
      (mk X : GrothendieckRing (FGModuleCat.{u} R)) = 0 := by
    intro X hX
    have := (FiniteModules.simple_iff_isSimpleModule X).1 hX
    rw [mk_fgModuleCat_eq_finrank, (isTorsion_of_isSimpleModule R h X).finrank_eq_zero,
      Nat.cast_zero, Int.cast_zero]
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact key X hX
  · rintro rfl
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    have hs : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hm)
    have hX : Simple (FGModuleCat.of R (R ⧸ m)) :=
      (FiniteModules.simple_iff_isSimpleModule _).2 hs
    exact ⟨_, hX, (key _ hX).symm⟩

end PrincipalIdealDomain

/-- The Grothendieck rings of finitely generated abelian groups and of finite-dimensional
rational vector spaces are isomorphic: both are the ring of integers. -/
theorem nonempty_ringEquiv_fgModuleCat_int_rat :
    Nonempty (GrothendieckRing (FGModuleCat.{0} ℤ) ≃+* GrothendieckRing (FGModuleCat.{0} ℚ)) :=
  ⟨(rankEquiv ℤ).trans (intEquivFGModuleCat ℚ)⟩

/-- The only class of a simple object in the Grothendieck ring of finitely generated abelian
groups is zero. -/
theorem simpleClasses_fgModuleCat_int : simpleClasses (FGModuleCat.{0} ℤ) = {0} :=
  simpleClasses_fgModuleCat_of_not_isField ℤ Int.not_isField

end GrothendieckRing

end TensorCat
