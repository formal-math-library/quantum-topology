/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.SchubertVariety
import Canon.Lemmas.LanglandsSatake.Fibre.WeightBijOn
import Canon.Lemmas.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.LanglandsSatake.Semisimple.WeightFunctorExact
import Canon.Lemmas.LanglandsStatement.Satake.SimpleObjects

/-!
# The cohomology of Satake modules at a level

The splitting of `H^e` of a Satake module into the weight spaces with `⟨2ρ, l⟩ = e` is natural,
so `H^e` is exact on short exact sequences of Satake modules, as the weight functors are, and has
finite dimension, almost all of these being zero. The subspace of weight `l` is the summand `F_l`.

## Main results

* `LanglandsSatake.exists_weightSplitting`: the natural splitting.
* `LanglandsSatake.injective_totalPointPushforward`, `LanglandsSatake.exact_totalPointPushforward`,
  `LanglandsSatake.surjective_totalPointPushforward`: exactness.
* `LanglandsSatake.finite_totalPointPushforward`: finite dimension.
* `LanglandsSatake.eq_zero_of_totalPointPushforward_map`: faithfulness.
* `LanglandsSatake.finrank_closureWeights`: the subspace of weight `l` has the dimension of `F_l`.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement Semipurity TopologicalSpace Topology DerivedCategory DirectSum

namespace LanglandsSatake

open MatrixRealisation

/-- A direct sum with almost all summands zero and the others finite is finite. -/
theorem finite_directSum_of_finset {k : Type*} [CommRing k] {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (s : Finset ι)
    (hs : ∀ i ∉ s, Subsingleton (M i)) [∀ i, Module.Finite k (M i)] :
    Module.Finite k (⨁ i, M i) := by
  classical
  refine Module.Finite.of_surjective
    (∑ i : s, (DirectSum.lof k ι M i.1).comp (LinearMap.proj (φ := fun i : s => M i.1) i))
    fun x => ⟨fun i => x i.1, ?_⟩
  refine DFinsupp.ext fun j => ?_
  by_cases hj : j ∈ s
  · rw [LinearMap.sum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single ⟨j, hj⟩]
    · exact DFinsupp.single_eq_same
    · exact fun i _ hi => DFinsupp.single_eq_of_ne fun h => hi (Subtype.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact (hs j hj).elim _ _

/-- Direct sums of exact pairs are exact. -/
theorem exact_lmap {k : Type*} [CommRing k] {ι : Type*} {M N Q : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] [∀ i, AddCommGroup (Q i)] [∀ i, Module k (Q i)]
    {f : ∀ i, M i →ₗ[k] N i} {g : ∀ i, N i →ₗ[k] Q i} (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  classical
  intro x
  constructor
  · intro hx
    have hc : ∀ i, ∃ y, f i y = x i := fun i => (h i (x i)).1
      ((DirectSum.lmap_apply g x i).symm.trans (congrArg (fun z => z i) hx))
    choose y hy using hc
    refine ⟨∑ i ∈ DFinsupp.support x, DirectSum.lof k ι M i (y i), DFinsupp.ext fun j => ?_⟩
    rw [map_sum, DFinsupp.finsetSum_apply]
    simp only [DirectSum.lmap_lof, hy]
    rw [Finset.sum_eq_single j]
    · exact DFinsupp.single_eq_same
    · exact fun i _ hi => DFinsupp.single_eq_of_ne hi.symm
    · exact fun hj => by rw [DFinsupp.notMem_support_iff.1 hj, map_zero]; rfl
  · rintro ⟨y, rfl⟩
    refine DFinsupp.ext fun i => ?_
    rw [DirectSum.lmap_apply, DirectSum.lmap_apply, (h i).apply_apply_eq_zero]
    rfl

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section Middle

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}

/-- The pushforward to the point is exact in the middle. -/
theorem exact_pointPushforward (hS : S.ShortExact) (e : ℤ) :
    Function.Exact ((pointPushforward X e).map S.f).hom ((pointPushforward X e).map S.g).hom := by
  intro x
  constructor
  · intro hx
    have hc : ∀ (n : ℕ) (m : { m : ℕ // (m : ℤ) = (n : ℤ) + e }),
        ∃ y : Ext.{u} (structureModuleOfDim X n) S.X₁ m.1, y.comp (Ext.mk₀ S.f) (add_zero m.1) = x n m := fun n m =>
      Ext.covariant_sequence_exact₂ _ hS (x n m) (congrFun (congrFun hx n) m)
    choose y hy using hc
    exact ⟨fun n m => y n m, funext fun n => funext fun m => hy n m⟩
  · rintro ⟨y, rfl⟩
    funext n m
    exact (Ext.comp_assoc_of_third_deg_zero (y n m) _ _ (add_zero m.1)).trans
      (by rw [Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]; rfl)

end Middle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (N : ℕ)
include hG

/-- **The splitting by weights is natural**: there are identifications of `H^e` of every Satake
module with the sum of its weight spaces of that degree, with components read by restriction to
the closures, which commute with all maps. -/
theorem exists_weightSplitting :
    ∃ f : ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      ρ.IsSatakeModule P N A → ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
        ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
    (∀ A hA (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
      ((ρ.weightFunctorToClosure P N l).app A).hom (f A hA (l P.twoRho) a ⟨l, rfl⟩) =
        ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
          (l P.twoRho)).app A).hom a) ∧
    ∀ A B hA hB (φ : A ⟶ B) e a,
      f B hB e (((pointPushforward (ρ.latticeAmbient N k) e).map φ).hom a) =
        DirectSum.lmap (fun l : {l : X →+ ℤ // l P.twoRho = e} =>
          ((ρ.weightFunctor P N l.1).map φ).hom) (f A hA e a) := by
  choose f hf using fun (A : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient N k))) (hA : ρ.IsSatakeModule P N A) => (weightClauses hG ρ P N hA).2.2
  refine ⟨f, hf, fun A B hA hB φ e a => DFinsupp.ext fun ⟨l, hl⟩ => ?_⟩
  subst hl
  rw [DirectSum.lmap_apply]
  refine ((weightClauses hG ρ P N hB).2.1 l).1 ?_
  rw [hf B hB l]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
      (l P.twoRho)).naturality φ)) a).trans ?_
  refine Eq.trans ?_ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((ρ.weightFunctorToClosure P N l).naturality φ)) (f A hA (l P.twoRho) a ⟨l, rfl⟩)).symm
  exact congrArg (((compactDeRham _ _ _).map φ).hom) (hf A hA l a).symm

/-- Only finitely many weight functors are non-zero at a level. -/
theorem exists_finset_subsingleton_weightFunctor :
    ∃ s : Finset (X →+ ℤ), ∀ l ∉ s,
      ∀ A, Subsingleton ((ρ.weightFunctor P N l).obj A) := by
  have hfin := ρ.finite_setOf_semiInfiniteCell_nonempty hG P (N := N)
  refine ⟨hfin.toFinset, fun l hl A => ?_⟩
  have hemp : ρ.semiInfiniteCell P N l = ∅ :=
    Set.not_nonempty_iff_eq_empty.1 fun h => hl (hfin.mem_toFinset.2 h)
  refine subsingleton_compactDeRham_of_ext (ρ.isLocallyClosed_semiInfiniteCell P N l) _
    fun n q _ => ?_
  have h : VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) (q + 1)
      ((dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
        ρ.semiInfiniteCell P N l) := by
    rw [hemp, Set.inter_empty]
    exact vanishBelow_empty (M := A)
  exact h _ q (lt_add_one q)

section Exact

variable {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))}
  (hS : S.ShortExact) (h₁ : ρ.IsSatakeModule P N S.X₁) (h₂ : ρ.IsSatakeModule P N S.X₂)
  (h₃ : ρ.IsSatakeModule P N S.X₃)
include hS h₁ h₂ h₃

/-- Cohomology keeps injections of Satake modules with Satake quotient. -/
theorem injective_pointPushforward (e : ℤ) :
    Function.Injective ((pointPushforward (ρ.latticeAmbient N k) e).map S.f).hom := fun a b hab => by
  obtain ⟨f, -, hnat⟩ := exists_weightSplitting hG P ρ N
  refine (f S.X₁ h₁ e).injective (((DirectSum.lmap_injective
    fun l : {l : X →+ ℤ // l P.twoRho = e} => ((ρ.weightFunctor P N l.1).map S.f).hom).2
      fun l => injective_weightFunctor hG P ρ N l.1 hS h₃) ?_)
  rw [← hnat _ _ h₁ h₂, ← hnat _ _ h₁ h₂, hab]

/-- Cohomology keeps surjections of Satake modules with Satake kernel. -/
theorem surjective_pointPushforward (e : ℤ) :
    Function.Surjective ((pointPushforward (ρ.latticeAmbient N k) e).map S.g).hom := fun b => by
  obtain ⟨f, -, hnat⟩ := exists_weightSplitting hG P ρ N
  obtain ⟨y, hy⟩ := (DirectSum.lmap_surjective
    fun l : {l : X →+ ℤ // l P.twoRho = e} => ((ρ.weightFunctor P N l.1).map S.g).hom).2
      (fun l => surjective_weightFunctor hG P ρ N l.1 hS h₁) (f S.X₃ h₃ e b)
  refine ⟨(f S.X₂ h₂ e).symm y, (f S.X₃ h₃ e).injective ?_⟩
  rw [hnat _ _ h₂ h₃, LinearEquiv.apply_symm_apply, hy]

/-- Total cohomology keeps injections of Satake modules with Satake quotient. -/
theorem injective_totalPointPushforward :
    Function.Injective ((totalPointPushforward (ρ.latticeAmbient N k)).map S.f).hom :=
  (DirectSum.lmap_injective _).2 fun e => injective_pointPushforward hG P ρ N hS h₁ h₂ h₃ e

/-- Total cohomology keeps surjections of Satake modules with Satake kernel. -/
theorem surjective_totalPointPushforward :
    Function.Surjective ((totalPointPushforward (ρ.latticeAmbient N k)).map S.g).hom :=
  (DirectSum.lmap_surjective _).2 fun e => surjective_pointPushforward hG P ρ N hS h₁ h₂ h₃ e

omit hG h₁ h₂ h₃ [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Total cohomology is exact in the middle. -/
theorem exact_totalPointPushforward :
    Function.Exact ((totalPointPushforward (ρ.latticeAmbient N k)).map S.f).hom
      ((totalPointPushforward (ρ.latticeAmbient N k)).map S.g).hom :=
  exact_lmap fun e => exact_pointPushforward hS e

end Exact

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsSatakeModule P N A)
include hA

/-- **The cohomology of a Satake module is finite dimensional.** -/
theorem finite_totalPointPushforward :
    Module.Finite k ((totalPointPushforward (ρ.latticeAmbient N k)).obj A) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_subsingleton_weightFunctor hG P ρ N
  obtain ⟨f, -, -⟩ := exists_weightSplitting hG P ρ N
  have := fun l => finite_weightFunctor hG P ρ N l hA
  have hfin : ∀ e, Module.Finite k ((pointPushforward (ρ.latticeAmbient N k) e).obj A) := fun e =>
    have := finite_directSum_of_finset (k := k)
      (fun l : {l : X →+ ℤ // l P.twoRho = e} => ((ρ.weightFunctor P N l.1).obj A : Type u))
      (s.subtype _) fun l hl => hs l.1 (fun h => hl (Finset.mem_subtype.2 h)) A
    Module.Finite.equiv (f A hA e).symm
  refine finite_directSum_of_finset (k := k)
    (fun e => ((pointPushforward (ρ.latticeAmbient N k) e).obj A : Type u))
    (s.image fun l => l P.twoRho) fun e he => ?_
  have : ∀ l : {l : X →+ ℤ // l P.twoRho = e},
      Subsingleton ((ρ.weightFunctor P N l.1).obj A) :=
    fun l => hs l.1 (fun h => he (Finset.mem_image.2 ⟨l.1, h, l.2⟩)) A
  exact ⟨fun a b => (f A hA e).injective (DFinsupp.ext fun l => Subsingleton.elim _ _)⟩

/-- The subspace of weight `l` has the dimension of the weight space. -/
theorem finrank_closureWeights (l : X →+ ℤ) :
    Module.finrank k (ρ.closureWeights P N l A) =
      Module.finrank k ((ρ.weightFunctor P N l).obj A) := by
  let r := ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
    (l P.twoRho)).app A).hom.domRestrict (ρ.closureWeights P N l A)
  have hb := (weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l).2
  have hr : Function.Bijective r := ⟨fun a b h => Subtype.ext (hb.injOn a.2 b.2 h),
    fun z => by obtain ⟨a, ha, rfl⟩ := hb.surjOn (Set.mem_univ z); exact ⟨⟨a, ha⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective r hr).finrank_eq.trans
    (LinearEquiv.ofBijective _ ((weightClauses hG ρ P N hA).2.1 l)).finrank_eq.symm

omit hA in
/-- Weight spaces vanish with cohomology. -/
theorem subsingleton_weightFunctor_of_totalPointPushforward (hA : ρ.IsSatakeModule P N A)
    (h : Subsingleton ((totalPointPushforward (ρ.latticeAmbient N k)).obj A)) (l : X →+ ℤ) :
    Subsingleton ((ρ.weightFunctor P N l).obj A) := by
  classical
  obtain ⟨f, -, -⟩ := exists_weightSplitting hG P ρ N
  have : Subsingleton
      (⨁ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A : Type u)) := h
  have : Subsingleton ((pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A) :=
    Function.Injective.subsingleton (f := DirectSum.lof k ℤ
      (fun e => ((pointPushforward (ρ.latticeAmbient N k) e).obj A : Type u))
      (l P.twoRho))
      (Function.LeftInverse.injective (g := DirectSum.component k ℤ
        (fun e => ((pointPushforward (ρ.latticeAmbient N k) e).obj A : Type u)) (l P.twoRho))
        fun y => DirectSum.component.lof_self k
          (M := fun e => ((pointPushforward (ρ.latticeAmbient N k) e).obj A : Type u)) _ y)
  have := (f A hA (l P.twoRho)).toEquiv.symm.subsingleton
  exact Function.Injective.subsingleton (f := DirectSum.lof k
    {m : X →+ ℤ // m P.twoRho = l P.twoRho}
    (fun m => ((ρ.weightFunctor P N m.1).obj A : Type u)) ⟨l, rfl⟩)
    (Function.LeftInverse.injective (g := DirectSum.component k
      {m : X →+ ℤ // m P.twoRho = l P.twoRho}
      (fun m => ((ρ.weightFunctor P N m.1).obj A : Type u)) ⟨l, rfl⟩)
      fun y => DirectSum.component.lof_self k (ι := {m : X →+ ℤ // m P.twoRho = l P.twoRho})
        (M := fun m => ((ρ.weightFunctor P N m.1).obj A : Type u)) ⟨l, rfl⟩ y)

/-- **Total cohomology detects zero Satake modules.** -/
theorem isZero_of_totalPointPushforward
    (h : Subsingleton ((totalPointPushforward (ρ.latticeAmbient N k)).obj A)) : IsZero A := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  by_contra hne
  let K : DModule (ρ.latticeAmbient N k) := ⟨A, hA.1.1.1⟩
  have hK : ¬ IsZero K := fun hz =>
    hne ((isQuasicoherentDModule (ρ.latticeAmbient N k)).ι.map_isZero hz)
  have : IsArtinianObject K := hA.1.hasFiniteLengthDModule.choose_spec.2
  let T := simpleSubobject hK
  let t : T.obj ⟶ A := (simpleSubobjectArrow hK).hom
  have : Mono t := inferInstanceAs (Mono ((isQuasicoherentDModule _).ι.map (simpleSubobjectArrow hK)))
  obtain ⟨ν, hν, hT⟩ := exists_isIntersectionCohomology_of_mono hG P ρ t hA
    ⟨T.property, inferInstanceAs (Simple T)⟩
  have hTs := IsIntersectionCohomology.isSatakeModule hG P ρ hν hT
  have hQ := isSatakeModule_of_epi hA (cokernel.π t)
    (isQuasicoherentDModule_cokernel t T.property hA.1.1.1)
  have hS : (ShortComplex.mk t (cokernel.π t) (cokernel.condition t)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have := (injective_totalPointPushforward hG P ρ N hS hTs hA hQ).subsingleton
  have := subsingleton_weightFunctor_of_totalPointPushforward hG P ρ N hTs this ν
  have h0 := (finrank_weightFunctor_intersectionCohomology hG P ρ N ν hν hT
    (P.grassmannianPoint_mem_arcOrbit ν)).2
  rw [Module.finrank_zero_of_subsingleton] at h0
  exact lt_irrefl 0 h0

/-- **Total cohomology is faithful on Satake modules.** -/
theorem eq_zero_of_totalPointPushforward_map
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hB : ρ.IsSatakeModule P N B) (φ : A ⟶ B)
    (h : (totalPointPushforward (ρ.latticeAmbient N k)).map φ = 0) : φ = 0 := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have hKq := isQuasicoherentDModule_kernel φ hA.1.1.1 hB.1.1.1
  have hK := isSatakeModule_of_mono hA (kernel.ι φ) hKq
  have hI := isSatakeModule_of_epi hA (Abelian.coimage.π φ)
    (isQuasicoherentDModule_cokernel (kernel.ι φ) hKq hA.1.1.1)
  have hQ := isSatakeModule_of_epi hB (cokernel.π (Abelian.factorThruCoimage φ))
    (isQuasicoherentDModule_cokernel _ hI.1.1.1 hB.1.1.1)
  have hp : Function.Surjective ((totalPointPushforward (ρ.latticeAmbient N k)).map
      (Abelian.coimage.π φ)).hom :=
    surjective_totalPointPushforward hG P ρ N
      (S := ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ } hK hA hI
  have hi : Function.Injective ((totalPointPushforward (ρ.latticeAmbient N k)).map
      (Abelian.factorThruCoimage φ)).hom :=
    injective_totalPointPushforward hG P ρ N
      (S := ShortComplex.mk (Abelian.factorThruCoimage φ) _ (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ } hI hB hQ
  have hz : IsZero (Abelian.coimage φ) := by
    refine isZero_of_totalPointPushforward hG P ρ N hI (subsingleton_of_forall_eq 0 fun z => ?_)
    obtain ⟨a, rfl⟩ := hp z
    refine hi (Eq.trans ?_ (map_zero _).symm)
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, Abelian.coimage.fac, h]
    rfl
  rw [← Abelian.coimage.fac φ, hz.eq_of_src (Abelian.factorThruCoimage φ) 0, comp_zero]

end LanglandsSatake

end
