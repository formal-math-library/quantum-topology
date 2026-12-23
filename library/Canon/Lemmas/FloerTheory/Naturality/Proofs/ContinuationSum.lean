/-
The count of continuation as a sum over classes, for regular families of admissible diagrams.
-/
import Canon.Lemmas.FloerTheory.Naturality.Proofs.RegularStripFamilies
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StronglyAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.FloerAnalysis.Naturality.ContinuationCount

/-!
# The count of continuation for an admissible diagram

The continuation map of a regular family `K` between two generic paths sends `[x, i]` to the sum of
`#M_K(φ) [y, i - n_z(φ)]` over the classes `φ` of index zero.  On an admissible diagram only
finitely many strips have index zero and a given multiplicity at the basepoint, so the coefficient
at each multiplicity is a finite sum.

See more: Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, formula (14).

## Main results

* `FloerAnalysis.IsRegularStripFamily.finite_biUnion_continuationModuli`: the finiteness.
* `FloerAnalysis.IsRegularStripFamily.continuationCount_eq_finsum`: the sum.
-/

open scoped Manifold ContDiff ENNReal
open HeegaardFloer Set
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerAnalysis.IsRegularStripFamily

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) M}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}

/-- **Finitely many strips of each multiplicity.**  For a regular family between two generic paths
of an admissible diagram, finitely many strips from `x` to `y` have index zero and multiplicity `n`
at the basepoint. -/
theorem finite_biUnion_continuationModuli
    (hK : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) (hadm : D.IsAdmissibleFor f s)
    (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D)
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T
      K) {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s) (n : ℤ) :
    (⋃ φ ∈ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y |
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ ↔
        μ = 0) ∧ ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint φ m ↔ m = n},
      continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) y φ).Finite := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Subsingleton D.SymProduct := ⟨fun x y => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)⟩
    have : Subsingleton C(Metric.closedBall (0 : ℂ) 1, D.SymProduct) :=
      ⟨fun u v => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
    exact Set.subsingleton_of_subsingleton.finite
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hμ := AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s))
  have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators s) := by
    by_cases hf : (-1 : ℤ) ∈ f.levels
    · exact (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
        (hadm.1 hf) hμ).hasDomainAntichain
    · exact AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hadm.2 hf) hμ
  obtain ⟨N, R, hjoin, hN, hNK⟩ :=
    FurtherTheory.FloerNaturality.exists_isPathJoining_of_isStripFamily (data D hd) h
  have hKN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = (fun s t => N t s) s t := fun s hs t =>
    (hNK s hs t).symm
  have hreg := FloerTheory.ContinuationEdge.isRegularMember_of_isTransverseStripFamily (data D hd)
    hp hp' hjoin hN (D.isStraightJoining hd hjoin hN) fun x hx y hy φ u hu =>
      FurtherTheory.FloerNaturality.IsTransverseStrip.congr (hK.1 x hx y hy φ u
        ((FurtherTheory.FloerNaturality.continuationModuli_congr hKN φ).symm ▸ hu)) hKN
  have hr := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  have hr' := FloerTheory.GenericPaths.isRegular_of_mem hd hJ'
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hfin := Continuation.finite_points_of_exponent (data D hd) rfl
    ((data D hd).one_le_index_of_isMinusRegular hp hp' hr.1 hr.2)
    ((data D hd).one_le_index_of_isMinusRegular hp hp' hr'.1 hr'.2) (fun x y φ u hu μ hμ => by
      obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id (hreg x y hu)
      have hs := Continuation.surjective_fderiv_equation_of_isRegularMember hjoin hN hp hp' hu
        (hreg x y hu) hc hξ
      exact (Continuation.finrank_ker_of_surjective hjoin hN hp hp' hu hc hξ hs hμ).2 ▸
        Int.natCast_nonneg _)
    hjoin hN hw x y fun χ hχ u => Continuation.exists_chart_of_isRegularMember hjoin
      hN hp hp' u (hreg _ _ u.2) fun _ _ _ _ _ _ hc _ hξ hs =>
        (Continuation.finrank_ker_of_surjective hjoin hN hp hp' u.2 hc hξ hs hχ).imp_right
          Nat.cast_inj.1
  have hoff := (data D hd).mem_offCurves_of_range_eq hw
  have hnonneg : ∀ t : Degeneration.Point (Degeneration.familyPoints (D := pointed D hd) N) x y,
      ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) t.1.1 r → 0 ≤ r :=
    fun t i r hr => Degeneration.nonneg_familyPoints (data D hd) hN ⟨_, t.2.2⟩ (hoff i) hr
  have hall := DiscLevels.finite_of_exponent_antichain
    (T := Degeneration.Point (Degeneration.familyPoints (D := pointed D hd) N) x y)
    (fun t => Degeneration.exponent D.lower D.upper w t.1.1) hfin
    (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n)
    fun t t' ht ht' => (data D hd).exponent_eq_of_le rfl (0 : Fin 1) hw hanti hx hy t.1.2 t'.1.2
      (hnonneg t) (hnonneg t') ht ht'
  refine (Set.finite_range fun t : {t : Degeneration.Point
    (Degeneration.familyPoints (D := pointed D hd) N) x y // IsClassMultiplicity (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint t.1.1 n} => t.1.2.1).subset fun u hu => ?_
  obtain ⟨φ, hφ, hu⟩ := Set.mem_iUnion₂.1 hu
  rw [FurtherTheory.FloerNaturality.continuationModuli_congr hKN φ] at hu
  exact ⟨⟨⟨⟨φ, (hφ.1 0).2 rfl⟩, u, hu⟩, (hφ.2 n).2 rfl⟩, rfl⟩

/-- **The coefficients of the continuation map.**  For a regular family `K` between two generic
paths of an admissible diagram the count in multiplicity `n` is the sum of the numbers of strips in
`M_K(φ)` over the classes `φ` from `x` to `y` of index zero with `n_z(φ) = n`. -/
theorem continuationCount_eq_finsum
    (hK : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) (hadm : D.IsAdmissibleFor f s)
    (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D)
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T
      K) {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s) (n : ℤ) :
    continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K (x : D.SymProduct) y n =
      ∑ᶠ φ ∈ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y |
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ ↔
          μ = 0) ∧ ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
            (range ∘ D.upper) D.basepoint φ m ↔ m = n},
        ((continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) y φ).ncard : ZMod 2) :=
  FloerAnalysis.continuationCount_eq_finsum _ _ _ K _ _ n
    (hK.finite_biUnion_continuationModuli hadm hJ hJ' h hx hy n)

end FloerAnalysis.IsRegularStripFamily

end
