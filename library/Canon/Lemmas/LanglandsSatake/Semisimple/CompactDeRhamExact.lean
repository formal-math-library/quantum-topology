/-
Exactness of compactly supported de Rham cohomology.
-/
import Canon.Lemmas.LanglandsStatement.DeRhamStrata
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Exactness of compactly supported de Rham cohomology

With a perfect trace, `H_c^j(Z, -)` is on each part the dual of the extensions with supports in
`Z`, so it is exact in the middle on short exact sequences of D-modules, and it keeps injections
and surjections when the extensions in the neighbouring degree vanish.

## Main results

* `LanglandsSatake.exact_compactDeRham`
* `LanglandsSatake.injective_compactDeRham`, `LanglandsSatake.surjective_compactDeRham`
-/

noncomputable section

universe u v w

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement DerivedCategory

namespace LanglandsSatake

section Degree

variable {k : Type u} [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt C]
  {S : ShortComplex C} (hS : S.ShortExact) (O : C)

include hS in
/-- Extensions into a fixed object are exact in the middle in an integer degree. -/
theorem exact_intExt_precomp (i : ℤ) :
    Function.Exact (IntExt.precomp (k := k) S.g O i) (IntExt.precomp (k := k) S.f O i) := by
  refine fun φ => ⟨fun h => ?_, ?_⟩
  · choose ψ hψ using fun m => Ext.contravariant_sequence_exact₂ hS O (φ m) (congrFun h m)
    exact ⟨ψ, funext hψ⟩
  · rintro ⟨ψ, rfl⟩
    rw [← IntExt.precomp_comp, S.zero]
    exact funext fun m => by simp [IntExt.precomp]

include hS in
/-- Extensions into a fixed object from the quotient inject when those from the submodule vanish
one degree below. -/
theorem injective_intExt_precomp (i : ℤ)
    (h : ∀ p : ℕ, (p : ℤ) + 1 = i → Subsingleton (Ext S.X₁ O p)) :
    Function.Injective (IntExt.precomp (k := k) S.g O i) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => funext fun ⟨m, hm⟩ => ?_
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi O S.g ((congrFun hφ ⟨0, hm⟩).trans
      (map_zero ((Ext.mk₀ S.g).precomp O (zero_add 0))).symm)
  · obtain ⟨p, rfl⟩ : ∃ p, m = 1 + p := ⟨m - 1, by omega⟩
    have := h p (by push_cast at hm; omega)
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS O (φ ⟨1 + p, hm⟩)
      (congrFun hφ ⟨1 + p, hm⟩) rfl
    rw [← ha, Subsingleton.elim a 0, Ext.comp_zero]
    rfl

include hS in
/-- Extensions into a fixed object restrict onto those from the submodule when those from the
quotient vanish one degree above. -/
theorem surjective_intExt_precomp (i : ℤ)
    (h : ∀ p : ℕ, (p : ℤ) = i + 1 → Subsingleton (Ext S.X₃ O p)) :
    Function.Surjective (IntExt.precomp (k := k) S.f O i) := by
  intro φ
  choose ψ hψ using fun m : { m : ℕ // (m : ℤ) = i } =>
    have := h (1 + m.1) (by have := m.2; push_cast; omega)
    Ext.contravariant_sequence_exact₁ hS O (φ m) rfl (Subsingleton.elim _ _)
  exact ⟨ψ, funext hψ⟩

end Degree

section Trace

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {O : SheafOfModules.{u} R} {n : ℕ}
  (τ : Ext.{u} O O (2 * n) →ₗ[k] k)
  (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
  {Z : Set T} (hZ : IsLocallyClosed Z) (j : ℤ) {S : ShortComplex (SheafOfModules.{u} R)}
  (hS : S.ShortExact)

/-- The functionals of equivariant maps are natural in the module. -/
theorem functional_map {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (φ : (SupportDual.equivariantFunctor k O hZ n j).obj M) :
    SupportDual.functional τ hZ j (((SupportDual.equivariantFunctor k O hZ n j).map f).hom φ) =
      (IntExt.precomp (k := k) ((extendByZero hZ).map f) O _).dualMap
        (SupportDual.functional τ hZ j φ) :=
  rfl

include hτ hS in
/-- Equivariant maps are exact in the middle. -/
theorem exact_equivariant :
    Function.Exact ((SupportDual.equivariantFunctor k O hZ n j).map S.f).hom
      ((SupportDual.equivariantFunctor k O hZ n j).map S.g).hom := by
  have hx := exact_intExt_precomp (k := k) (shortExact_map_extendByZero hZ hS) O ((n : ℤ) - j)
  have hb := fun M => SupportDual.bijective_functional (M := M) τ hτ hZ j
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · have hzero := (functional_map τ hZ j S.g y).symm.trans ((congrArg _ hy).trans (map_zero _))
    have hmem : SupportDual.functional τ hZ j y ∈
        (IntExt.precomp (k := k) ((extendByZero hZ).map S.f) O ((n : ℤ) - j)).dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro b hb'
      obtain ⟨c, rfl⟩ := (hx b).1 hb'
      exact LinearMap.congr_fun hzero c
    obtain ⟨ξ, hξ⟩ := hmem
    obtain ⟨x, rfl⟩ := (hb S.X₁).2 ξ
    exact ⟨x, (hb S.X₂).1 ((functional_map τ hZ j _ x).trans hξ)⟩
  · rintro ⟨x, rfl⟩
    refine (hb S.X₃).1 (LinearMap.ext fun c => ?_)
    refine ((LinearMap.congr_fun (functional_map τ hZ j S.g _) c).trans
      (LinearMap.congr_fun (functional_map τ hZ j S.f x) _)).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (map_zero (SupportDual.functional τ hZ j)) c).symm
    exact (congrArg (SupportDual.functional τ hZ j x) (hx.apply_apply_eq_zero c)).trans
      (map_zero (SupportDual.functional τ hZ j x))

include hτ hS in
/-- Equivariant maps keep injections when the extensions of the quotient vanish one degree
above. -/
theorem injective_equivariant
    (h : ∀ p : ℕ, (p : ℤ) = n - j + 1 → Subsingleton (Ext ((extendByZero hZ).obj S.X₃) O p)) :
    Function.Injective ((SupportDual.equivariantFunctor k O hZ n j).map S.f).hom := fun a b hab =>
  (SupportDual.bijective_functional τ hτ hZ j).1
    (LinearMap.dualMap_injective_of_surjective
      (surjective_intExt_precomp (k := k) (shortExact_map_extendByZero hZ hS) O _ h)
      (((functional_map τ hZ j _ a).symm.trans (congrArg _ hab)).trans (functional_map τ hZ j _ b)))

include hτ hS in
/-- Equivariant maps keep surjections when the extensions of the submodule vanish one degree
below. -/
theorem surjective_equivariant
    (h : ∀ p : ℕ, (p : ℤ) + 1 = n - j → Subsingleton (Ext ((extendByZero hZ).obj S.X₁) O p)) :
    Function.Surjective ((SupportDual.equivariantFunctor k O hZ n j).map S.g).hom := by
  intro y
  obtain ⟨ξ, hξ⟩ := LinearMap.dualMap_surjective_of_injective
    (injective_intExt_precomp (k := k) (shortExact_map_extendByZero hZ hS) O _ h)
    (SupportDual.functional τ hZ j y)
  obtain ⟨x, rfl⟩ := (SupportDual.bijective_functional τ hτ hZ j).2 ξ
  exact ⟨x, (SupportDual.bijective_functional τ hτ hZ j).1 ((functional_map τ hZ j _ x).trans hξ)⟩

end Trace

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsClosedUnderIsomorphisms]
  (hO : ∀ n (a : ℤ), P (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧))
  (hd : ∀ n, HasNatDuality P k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
    (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧))
  {Z : Set X.left} (hZ : IsLocallyClosed Z) (j : ℤ)
  {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
include hO hd in
/-- Each part of `O` has a perfect trace. -/
theorem exists_perfect_trace_self (n : ℕ) :
    ∃ τ : Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n) →ₗ[k] k,
      Function.Bijective ((yonedaMap k (structureModuleOfDim X n) (2 * n)
          (structureModuleOfDim X n) (2 * n) 0 (add_zero _)).compr₂ τ) :=
  (exists_perfect_yonedaMap (M := structureModuleOfDim X n) P hO hd (hO n) n).elim fun τ h =>
    ⟨τ, h.1⟩

include hO hd in
/-- Vanishing compactly supported cohomology kills the extensions with supports. -/
theorem subsingleton_ext_of_compactDeRham {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : Subsingleton ((compactDeRham X hZ j).obj M)) (n p : ℕ) (hp : (p : ℤ) = n - j) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n) p) := by
  obtain ⟨τ, hτ⟩ := exists_perfect_trace_self P hO hd n
  have h' : Subsingleton (∀ m, SupportDual.equivariant (k := k) (structureModuleOfDim X m) M
    hZ m j) := h
  have : Subsingleton (SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ n j) :=
    (Function.surjective_eval (β := fun m => ↥(SupportDual.equivariant (k := k)
      (structureModuleOfDim X m) M hZ m j)) n).subsingleton
  exact subsingleton_ext_of_equivariant τ hτ hZ hp

include hO hd hS in
/-- **Compactly supported cohomology is exact in the middle.** -/
theorem exact_compactDeRham :
    Function.Exact ((compactDeRham X hZ j).map S.f).hom ((compactDeRham X hZ j).map S.g).hom := by
  have key := fun n => (exists_perfect_trace_self P hO hd n).elim fun τ hτ =>
    exact_equivariant τ hτ hZ j hS
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx using fun n => (key n (y n)).1 (congrFun hy n)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun n => (key n _).2 ⟨x n, rfl⟩

include hO hd hS in
/-- **Compactly supported cohomology keeps injections** when the quotient has none one degree
below. -/
theorem injective_compactDeRham (h : Subsingleton ((compactDeRham X hZ (j - 1)).obj S.X₃)) :
    Function.Injective ((compactDeRham X hZ j).map S.f).hom := fun a b hab => funext fun n =>
  (exists_perfect_trace_self P hO hd n).elim fun τ hτ =>
    injective_equivariant τ hτ hZ j hS (fun p hp =>
      subsingleton_ext_of_compactDeRham P hO hd hZ (j - 1) h n p (by omega)) (congrFun hab n)

include hO hd hS in
/-- **Compactly supported cohomology keeps surjections** when the submodule has none one degree
above. -/
theorem surjective_compactDeRham (h : Subsingleton ((compactDeRham X hZ (j + 1)).obj S.X₁)) :
    Function.Surjective ((compactDeRham X hZ j).map S.g).hom := by
  intro y
  choose x hx using fun n => (exists_perfect_trace_self P hO hd n).elim fun τ hτ =>
    surjective_equivariant τ hτ hZ j hS (fun p hp =>
      subsingleton_ext_of_compactDeRham P hO hd hZ (j + 1) h n p (by omega)) (y n)
  exact ⟨x, funext hx⟩

end LanglandsSatake

end
