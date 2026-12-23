import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges

/-!
# Vanishing of homology descends along coCartesian edges

A coCartesian edge of modules over a flat map of semifree algebras exhibits the homology at its
target as the base change of that at its source, so for maps whose spectra cover that of `H₀` the
homology at a common source vanishes when it does at all targets.

## Main results

* `LanglandsTheory.homologyVanishes_of_coCartesianEdges`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Jointly surjective maps on the spectra of the homology in degree zero are so in the other
reading of it. -/
theorem forall_mem_range_zeroHomologyMap {A : {R : CommDGAlgCat.{u} k // IsSemifree R}} {ι : Type*}
    {T : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : ∀ i, A.1 ⟶ (T i).1)
    (hcover : ∀ p : PrimeSpectrum A.1.homologyZero, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (φ i))))
    (p : PrimeSpectrum A.1.zeroHomology) : ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (φ i)).toRingHom) := by
  obtain ⟨i, q, hq⟩ := hcover (PrimeSpectrum.comap (zeroClassEquiv A.1).symm.toRingHom p)
  refine ⟨i, PrimeSpectrum.comap (zeroClassEquiv (T i).1).toRingHom q, ?_⟩
  have hnat : (zeroClassEquiv (T i).1).toRingHom.comp (zeroHomologyMap (φ i)).toRingHom =
      (homologyZeroMap (φ i)).comp (zeroClassEquiv A.1).toRingHom :=
    RingHom.ext fun r => zeroClassEquiv_zeroHomologyMap (φ i) r
  rw [← PrimeSpectrum.comap_comp_apply, hnat, PrimeSpectrum.comap_comp_apply, hq,
    ← PrimeSpectrum.comap_comp_apply, RingEquiv.symm_toRingHom_comp_toRingHom,
    PrimeSpectrum.comap_id]

/-- **Vanishing of homology descends along coCartesian edges** over a flat covering family. -/
theorem homologyVanishes_of_coCartesianEdges {R : (semifreeAlgebras k).Obj}
    {x : (moduleFamily k) _⦋0⦌} {ι : Type*} {T : ι → (semifreeAlgebras k).Obj}
    (φ : ∀ i, R.1 ⟶ (T i).1) (hφ : ∀ i, IsFlatMap (φ i))
    (hcover : ∀ p : PrimeSpectrum R.1.homologyZero, ∃ i q,
      PrimeSpectrum.comap (homologyZeroMap (φ i)) q = p)
    (hx : (moduleFamilyToAlgebra k).app _ x = algebraVertex R)
    (hx₁ : (moduleFamilyToNFin k).app _ x = NFin.pt.{u + 1} 1) {j : ℤ}
    (h : ∀ i, ∃ e : (moduleFamily k) _⦋1⦌, (moduleFamily k).δ 1 e = x ∧
      IsCoCartesianEdge (moduleFamilyProj k) e ∧
      (moduleFamilyToAlgebra k).app _ e = (algebraEdge (φ i)).edge ∧
      (moduleFamilyToNFin k).app _ e = NFin.{u + 1}.σ 0 (NFin.pt 1) ∧
      ∀ a, ((tupleOf ((moduleFamily k).δ 0 e)).obj a).toDGModule.HomologyVanishes j) :
    ∀ a, ((tupleOf x).obj a).toDGModule.HomologyVanishes j := by
  obtain ⟨⟨A, I, M⟩, rfl⟩ : ∃ X', x = tupleVertex X' := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain rfl : A = R :=
    congrArg (fun v : (DGAlgebra k) _⦋0⦌ => simplexAlgebra v (0 : Fin 1)) hx
  obtain ⟨n⟩ := I
  obtain rfl : n = 1 := congrArg (fun v : NFin.{u + 1} _⦋0⦌ => (nerveEquiv v).card) hx₁
  intro a
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hcover' := forall_mem_range_zeroHomologyMap φ hcover
  refine SemifreeModule.homologyVanishes_of_baseChange φ hφ hcover' (M (0 : Fin 1)) fun i => ?_
  obtain ⟨e, he₁, hc, heR, hen, he⟩ := h i
  let w : (singleModules k : SSet.{u + 1}) _⦋1⦌ := ⟨e, (mem_ofSimplex_vertex_iff _ _).2 hen⟩
  obtain ⟨⟨A', N⟩, ⟨B, N'⟩, f, hf⟩ := SemifreePair.exists_edge_eq w
  change SemifreePair.edge f = e at hf
  subst hf
  have halg := (Prestack.moduleFamilyToAlgebra_edge f).symm.trans heR
  obtain rfl : A' = A := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (0 : Fin 2)) halg
  obtain rfl : B = T i := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (1 : Fin 2)) halg
  obtain hφf : SemifreePair.algMap f = φ i := by
    rw [← simplexMap_algebraEdge (φ i), ← simplexMap_algebraEdge (SemifreePair.algMap f)]
    congr 1
  have hN : SemifreePair.tuple ⟨A', N⟩ = (⟨A', FinPtd.of 1, M⟩ : SemifreeTuple k) :=
    congrArg tupleOf he₁
  injection hN with _ _ hN
  obtain rfl : N = M (0 : Fin 1) := congrFun hN (0 : Fin 1)
  have hg := (SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange f
    (hφf ▸ hφ i)).1 hc j
  rw [← hφf]
  have hb := SemifreeModule.isSemilinearBaseChange_baseChangeHomology
    (f := SemifreePair.algMap f) (hf := hφf ▸ hφ i) (M (0 : Fin 1)) j
  rw [LinearMap.isSemilinearBaseChange_iff] at hg hb
  have := (DGModule.homologyVanishes_iff_subsingleton j).1 (he (0 : Fin 1))
  refine (DGModule.homologyVanishes_iff_subsingleton j).2 ?_
  exact @Function.Surjective.subsingleton _ _ _ (@Function.Injective.subsingleton _ _ _
    hg.injective this) hb.surjective

end LanglandsTheory

end
