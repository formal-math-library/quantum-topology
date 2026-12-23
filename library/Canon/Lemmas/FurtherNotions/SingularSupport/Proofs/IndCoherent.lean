import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.SupportedClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.YonedaSupport
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.FurtherNotions.SingularSupport.ConicClosed
import Mathlib.Topology.NoetherianSpace

/-!
# Singular supports of ind-coherent sheaves

Over a quasi-smooth algebra of finite type over a field of characteristic zero every ind-coherent
sheaf has a smallest conic closed set in which it is supported, and for the image of a coherent
module this set is the support of the graded endomorphisms of the module.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, 3.3.4, 3.4.4 and 4.1.7.

## Main results

* `FurtherNotions.indSingularSupport_coherentVertex`: the two descriptions agree on coherent modules.
* `FurtherNotions.isLeast_indSingularSupport`: the smallest conic closed set.
* `FurtherNotions.supportedObjects_eq_supportedAlong`.
-/

universe u

open CategoryTheory Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations
open DerivedGeometry DerivedGeometry.DG DerivedGeometry.DGModule

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section Factor

variable {C : SSet.{u + 1}} [Quasicategory C] [Quasicategory (coherentModules R : SSet.{u + 1})]
  {j : coherentModules R ⟶ C} (hff : SSet.Quasicategory.IsFullyFaithful j)
  {Ψ : C ⟶ moduleCategory R} (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R))
  [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  (hcone : ∀ T ∈ distTriang (hoFunctor.obj C),
    (∃ x, Nonempty (hoObj (j.app _ x) ≅ T.obj₁)) → (∃ x, Nonempty (hoObj (j.app _ x) ≅ T.obj₂)) →
      ∃ x, Nonempty (hoObj (j.app _ x) ≅ T.obj₃))
  [IsNoetherianRing (SingularityRing R.1)] [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]

include hff hψ hcone

/-- A map from a coherent module to an object supported in `N` factors through a coherent module
whose singular support lies in `N` and in that of the first module. -/
theorem exists_factor_of_mem_supportedAlong {N : Set (PrimeSpectrum (SingularityRing R.1))}
    (hN : IsConicClosed N) {F : C _⦋0⦌} (hF : F ∈ supportedAlong j N) {P : SemifreeModule R.1.obj}
    (hP : P.toDGModule.IsCoherent)
    (y : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶ hoObj F) :
    ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
      (a : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶
        hoObj (j.app _ (coherentVertex K hK))) (b : _ ⟶ hoObj F),
      mapSupport K ⊆ N ∧ mapSupport K ⊆ mapSupport P ∧ a ≫ b = y := by
  classical
  rw [mem_supportedObjects_iff hff hψ] at hF
  obtain ⟨T, hT, hsupp⟩ := hN.exists_finite_equations
  suffices ∀ T' ⊆ T, ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
      (a : (hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ⟶
        hoObj (j.app _ (coherentVertex K hK))) (b : _ ⟶ hoObj F), a ≫ b = y ∧
      (∀ t ∈ T', ∃ e : ℕ, t.2 ^ e • DirectSum.of
        (fun m => homHomology K.toDGModule K.toDGModule m) 0 (homId K.toDGModule) = 0) ∧
      mapSupport K ⊆ mapSupport P by
    obtain ⟨K, hK, a, b, hab, hkill, hKP⟩ := this T subset_rfl
    exact ⟨K, hK, a, b, hsupp K hkill, hKP, hab⟩
  intro T'
  induction T' using Finset.induction_on with
  | empty => exact fun _ => ⟨P, hP, 𝟙 _, y, Category.id_comp _, by simp, subset_rfl⟩
  | insert t T' _ ih =>
    intro hsub
    obtain ⟨K, hK, a, b, hab, hkill, hKP⟩ := ih fun s hs => hsub (Finset.mem_insert_of_mem hs)
    obtain ⟨ht, htN⟩ := hT t (hsub (Finset.mem_insert_self t T'))
    obtain ⟨e, g, hg, h0⟩ := hF t.1 t.2 ht htN K hK b
    obtain ⟨K', hK', a', b', hab', hsq, hsq'⟩ :=
      exists_supported_extension hff hψ hK hcone (DG.pow_mem_degreePart ht e) b hg h0
    refine ⟨K', hK', a ≫ a', b', (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) hab').trans hab), fun s hs => ?_, fun q hq => hKP ?_⟩
    · obtain rfl | hs := Finset.mem_insert.1 hs
      · exact ⟨e * 2, by rw [pow_mul]; exact hsq⟩
      · obtain ⟨e', he'⟩ := hkill s hs
        exact ⟨e' * 2, by rw [pow_mul]; exact hsq' _ he'⟩
    · by_contra hqK
      obtain ⟨s, hs, hs0⟩ := (notMem_mapSupport_iff hK).1 hqK
      exact (notMem_mapSupport_iff hK').2
        ⟨s ^ 2, fun h => hs (q.isPrime.mem_of_pow_mem 2 h), hsq' s hs0⟩ hq

/-- An object supported in two conic closed sets is supported in their intersection. -/
theorem mem_supportedAlong_inter {N N' : Set (PrimeSpectrum (SingularityRing R.1))}
    (hN : IsConicClosed N) (hN' : IsConicClosed N') {F : C _⦋0⦌} (hF : F ∈ supportedAlong j N)
    (hF' : F ∈ supportedAlong j N') : F ∈ supportedAlong j (N ∩ N') := by
  refine (mem_supportedObjects_iff_factors hff hψ hcone (isConicClosed_inter hN hN') F).2
    fun P hP y => ?_
  obtain ⟨K, hK, a, b, hKN, -, rfl⟩ :=
    exists_factor_of_mem_supportedAlong hff hψ hcone hN hF hP y
  obtain ⟨K', hK', a', b', hKN', hKK, rfl⟩ :=
    exists_factor_of_mem_supportedAlong hff hψ hcone hN' hF' hK b
  exact ⟨K', hK', a ≫ a', b', Set.subset_inter (hKK.trans hKN) hKN', Category.assoc _ _ _⟩

end Factor

variable [Algebra.FiniteType k (CommDGAlgCat.zeroHomology R.1)]
  (hA : (differentials R.1).IsPerfectOfTorAmplitude 0 1)
  {j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1})}
  (hy : IsYonedaEmbedding (j ≫ (indCoherentModules R).ι))

include hA hy

/-- The image of a coherent module is supported in a conic closed set exactly when the singular
support of the module lies there; every ind-coherent sheaf is supported in the whole spectrum, and
one supported in two conic closed sets is supported in their intersection. -/
theorem supportedAlong_coherentVertex_and_inter :
    (∀ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent)
      (N : Set (PrimeSpectrum (SingularityRing R.1))), IsConicClosed N →
        (j.app _ (coherentVertex P hP) ∈ supportedAlong j N ↔ mapSupport P ⊆ N)) ∧
      (∀ F, F ∈ supportedAlong j Set.univ) ∧
      ∀ (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌)
        (N N' : Set (PrimeSpectrum (SingularityRing R.1))), IsConicClosed N → IsConicClosed N' →
          F ∈ supportedAlong j N → F ∈ supportedAlong j N' →
            F ∈ supportedAlong j (N ∩ N') := by
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_singularityRing R.2 hA
  have hj := isIndCompletion_of_isYonedaEmbedding R hy
  have hC := isStableCategory_indCoherentModules R hj
  obtain ⟨_, _, -, hff, -, -⟩ := id hj
  obtain ⟨Ψ, -, hψ⟩ := exists_isFilteredExtension_indCoherentModules R hj
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := fun n => additive_shiftFunctor_hoFunctor hC n
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  have := isTriangulated_valueObjects hj (suspensionShiftIso hC) (fun _ => Iff.rfl) hC
    (isCocomplete_indCoherentModules R hj) (isCardinalCompact_indCoherentModules_iff R hj)
  have hcone := (valueObjects j).ext_of_isTriangulatedClosed₃
  exact ⟨fun P hP N hN => coherentVertex_mem_supportedCoherentObjects_iff hff hψ.2 hP hcone hN,
    fun F => (mem_supportedObjects_iff_factors hff hψ.2 hcone isConicClosed_univ F).2
      fun P hP y => ⟨P, hP, 𝟙 _, y, Set.subset_univ _, Category.id_comp _⟩,
    fun F N N' hN hN' => mem_supportedAlong_inter hff hψ.2 hcone hN hN'⟩

/-- **The two descriptions agree.** The singular support of the image of a coherent module is the
support of the graded endomorphisms of the module. -/
theorem indSingularSupport_coherentVertex (P : SemifreeModule R.1.obj)
    (hP : P.toDGModule.IsCoherent) :
    indSingularSupport (j.app _ (coherentVertex P hP)) = mapSupport P := by
  have h := (supportedAlong_coherentVertex_and_inter hA hy).1 P hP
  rw [indSingularSupport_eq_sInter hy]
  exact Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨isConicClosed_mapSupport P hP,
      (h _ (isConicClosed_mapSupport P hP)).2 subset_rfl⟩)
    (Set.subset_sInter fun N hN => (h N hN.1).1 hN.2)

/-- The singular support of an ind-coherent sheaf is the smallest conic closed set in which it is
supported. -/
theorem isLeast_indSingularSupport (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    IsLeast {N | IsConicClosed N ∧ F ∈ supportedAlong j N} (indSingularSupport F) := by
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_singularityRing R.2 hA
  obtain ⟨-, huniv, hinter⟩ := supportedAlong_coherentVertex_and_inter hA hy
  rw [indSingularSupport_eq_sInter hy]
  refine ⟨?_, fun N hN => Set.sInter_subset_of_mem hN⟩
  obtain ⟨M, ⟨hM, hFM⟩, hmin⟩ := (wellFounded_lt
    (α := TopologicalSpace.Closeds (PrimeSpectrum (SingularityRing R.1)))).has_min
    {M | IsConicClosed (M : Set (PrimeSpectrum (SingularityRing R.1))) ∧
      F ∈ supportedAlong j M} ⟨⊤, isConicClosed_univ, huniv F⟩
  suffices h : ⋂₀ {N | IsConicClosed N ∧ F ∈ supportedAlong j N} = M by rw [h]; exact ⟨hM, hFM⟩
  refine Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨hM, hFM⟩)
    (Set.subset_sInter fun N ⟨hN, hFN⟩ => ?_)
  have hMN := isConicClosed_inter hM hN
  have h := hmin ⟨_, hMN.1⟩ ⟨hMN, hinter F M N hM hN hFM hFN⟩
  by_contra hsub
  exact h (lt_of_le_of_ne Set.inter_subset_left fun he =>
    hsub (Set.inter_eq_left.1 (congrArg SetLike.coe he)))

variable {N : Set (PrimeSpectrum (SingularityRing R.1))} (hN : IsConicClosed N)

include hN

/-- The ind-coherent sheaves with singular support in a conic closed set are those supported there
along the Yoneda embedding. -/
theorem supportedObjects_eq_supportedAlong : supportedObjects j hy N = supportedAlong j N :=
  Set.ext fun F => ⟨fun h p f hf hfN => (isLeast_indSingularSupport hA hy F).1.2 p f hf
    (PrimeSpectrum.vanishingIdeal_anti_mono h hfN),
      fun h => (isLeast_indSingularSupport hA hy F).2 ⟨hN, h⟩⟩

/-- The coherent sheaves with singular support in a conic closed set are those with image supported
there along the Yoneda embedding. -/
theorem supportedCoherentObjects_eq_supportedCoherentAlong :
    supportedCoherentObjects j hy N = supportedCoherentAlong j N :=
  Set.ext fun x => (mem_supportedCoherentObjects_iff hy N x).trans
    (Set.ext_iff.1 (supportedObjects_eq_supportedAlong hA hy hN) (j.app _ x))

end FurtherNotions

end
