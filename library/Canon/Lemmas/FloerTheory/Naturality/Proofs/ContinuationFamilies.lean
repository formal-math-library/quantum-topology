/-
Regular strip families join regular paths of a diagram.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerTheory.Naturality.ContinuationTransverse
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.JoiningInputs

/-!
# Regular families between regular paths

Two paths of the data of a diagram with analytic data, both regular, are joined by a family over
the strip that is nearly symmetric at each point, has transversally cut out moduli spaces and has
finitely many strips in each class of index zero.

## Main results

* `FloerTheory.ContinuationEdge.isStripFamily_of_isPathJoining`: joinings are families over the strip.
* `FloerTheory.ContinuationEdge.exists_regular_joining`: the joining, with its properties.
* `FloerTheory.ContinuationEdge.exists_isRegularStripFamily`: regular families exist.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.ContinuationEdge

open FloerAnalysis.Continuation (IsPathJoining IsRegularMember discs exists_genericFamily)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A joining of two paths by paths of the data is a family over the strip between them. -/
theorem isStripFamily_of_isPathJoining {J J' : D.StructurePath} {K : ℝ → D.StructurePath} {T : ℝ}
    (h : IsPathJoining K J J' T) (hK : ∀ t, (data D hd).IsPath (K t)) :
    IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ J J' T
      fun s t => K t s :=
  ⟨h.isAlmostComplexFamily, fun s hs t =>
    ⟨⟨⟨(data D hd).isData, isNearlySymmetricPathFor_const (hK t) hs⟩, mem_univ _⟩,
      fun ht => congrFun (h.eq_bot t ht.le) s, fun ht => congrFun (h.eq_top t ht.le) s⟩⟩

/-- Two regular paths of the data are joined by paths of the data whose non-constant solutions
are regular, and which form a regular family. -/
theorem exists_regular_joining {J J' : D.StructurePath} (hJ : (data D hd).IsPath J)
    (hr : (pointed D hd).IsMinusRegular 3 J) (hJ' : (data D hd).IsPath J')
    (hr' : (pointed D hd).IsMinusRegular 3 J') :
    ∃ K, IsPathJoining K J J' 1 ∧ (∀ t, (data D hd).IsPath (K t)) ∧
      (∀ (a b : (pointed D hd).Generator)
        (φ : WhitneyClass (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd)) a.1 b.1),
        ∀ u ∈ discs K (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd)) a.1 b.1 φ,
          (∃ z z', u z ≠ u z') → IsRegularMember 3 K (TR.lowerTorus (pointed D hd))
            (TR.upperTorus (pointed D hd)) a.1 b.1 u) ∧
      IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) fun s t => K t s := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨K, hjoin, hK, hreg⟩ := exists_genericFamily (data D hd) hp hp' hJ hJ'
  refine ⟨K, hjoin, hK, hreg, isTransverseStripFamily (data D hd) hp hp' hjoin hK
    (D.isStraightJoining hd hjoin hK) hreg, fun x hx y hy φ hφ => ?_⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hfin := Degeneration.finite_familyPoints rfl (data D hd) hp hp' hJ hr hJ' hr' hjoin hK hreg
    hw ⟨x, hx⟩ ⟨y, hy⟩ (Degeneration.exponent (pointed D hd).lower (pointed D hd).upper w
      (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) φ)
  exact Set.finite_coe_iff.1 (@Finite.of_injective _ _ hfin (fun u => ⟨⟨⟨φ, hφ⟩, u⟩, rfl⟩)
    fun u v huv => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val huv)).2)

/-- **Regular families exist**: any two regular paths of the data are joined by a regular family
over the strip. -/
theorem exists_isRegularStripFamily {J J' : D.StructurePath} (hJ : (data D hd).IsPath J)
    (hr : (pointed D hd).IsMinusRegular 3 J) (hJ' : (data D hd).IsPath J')
    (hr' : (pointed D hd).IsMinusRegular 3 J') :
    ∃ T K, IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ
      J J' T K ∧ IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K := by
  obtain ⟨K, hjoin, hK, -, hR⟩ := exists_regular_joining D hd hJ hr hJ' hr'
  exact ⟨1, _, isStripFamily_of_isPathJoining D hd hjoin hK, hR⟩

end FloerTheory.ContinuationEdge

end
