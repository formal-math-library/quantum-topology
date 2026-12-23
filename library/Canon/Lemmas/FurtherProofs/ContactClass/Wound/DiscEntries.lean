/-
Lemmas only: the entries of the hat differential of the lower circles and the wound family.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Ladder

/-!
# Entries of the differential of the wound family

An entry of the hat differential of the lower circles and the wound family comes from a class of
discs with a non-negative domain that vanishes at the basepoint.  So it is zero when every function
with the jumps of such an edge is positive there, and the entries for two positions of the basepoint
are equal when these functions vanish at both or at neither.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_isEdgeDomain_of_hatDifferential`: an entry that is not
  zero.
* `FloerAnalysis.Surgery.WindingFrame.hatDifferential_apply_congr`: two basepoints.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

section Pair

variable {N : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M) {i j : Fin N} (hij : i ≠ j)
  {J : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
  (hJ : (Δ.pairData i j hij).IsPath J) {x y : M.Generator i j}
include hJ

/-- A class with a disc has a non-negative domain. -/
theorem exists_nonneg_isDomain_of_moduli
    {φ : WhitneyClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j)) x.1 y.1}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin M.d → ℂ) J (torus (range ∘ M.curve i))
      (torus (range ∘ M.curve j)) x.1 y.1 φ).Nonempty) :
    ∃ g, IsDomain (range ∘ M.curve i) (range ∘ M.curve j) φ g ∧
      ∀ p ∉ circleSet (M.curve i) ∪ circleSet (M.curve j), 0 ≤ g p := by
  obtain ⟨-, u, hu, -⟩ := hne
  have hac : ∀ i k, IsClosed (range (M.curve i k)) := fun i k =>
    (isCompact_range ((M.isCurveFamily_curve i).continuous k)).isClosed
  let P := (Δ.pairData i j hij).toNearlySymmetricData
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := P.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (hac i) (hac j) P.meetsEveryRegion hV hBV
    hJ.2.1 hu
  exact ⟨f, hf, fun p hp => hpos p fun h => hp h⟩

/-- **An entry that is not zero** comes from a class with a non-negative domain that vanishes at the
basepoints. -/
theorem exists_nonneg_isDomain_of_hatDifferential
    (h : (M.pair i j hij).hatDifferential J (Finsupp.single x 1) y ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j)) x.1 y.1)
      (g : M.Surface → ℤ), IsDomain (range ∘ M.curve i) (range ∘ M.curve j) φ g ∧
      (∀ p ∉ circleSet (M.curve i) ∪ circleSet (M.curve j), 0 ≤ g p) ∧ ∀ m, g (M.w m) = 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ M.curve i) ∩
      torus.model SymmetricProductSpace.mk (range ∘ M.curve j)) :=
    (M.pair i j hij).finite_generator
  obtain ⟨φ, -, ⟨-, hw⟩, hne⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne h)
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain_of_moduli Δ hij hJ hne
  exact ⟨φ, f, hf, hpos, fun m => ((hf _ (fun h => h.elim (M.w_notMem m i) (M.w_notMem m j)) _).1
    ((hw m _).2 rfl)).symm⟩

end Pair

/-- **Two basepoints.**  The entries of the hat differentials for two families of points are equal
when every class with a disc avoids both of them or neither. -/
theorem hatFloerDifferential_apply_congr {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d k k' : ℕ} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {w : Fin k → S}
    {w' : Fin k' → S}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus.model q a ∩ torus.model q b)] {x y : ↥(torus.model q a ∩ torus.model q b)}
    (h : ∀ φ : WhitneyClass (torus.model q a) (torus.model q b) x.1 y.1,
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x.1 y.1
        φ).Nonempty → ((∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) ↔
          ∀ i n, HasClassMultiplicity q a b (w' i) φ n ↔ n = 0)) :
    hatFloerDifferential q a b w w J (Finsupp.single x 1) y =
      hatFloerDifferential q a b w' w' J (Finsupp.single x 1) y := by
  classical
  rw [HatDifferential.single_apply, HatDifferential.single_apply]
  unfold diskCount
  refine finsum_congr fun φ => ?_
  rcases (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x.1 y.1
    φ).eq_empty_or_nonempty with h0 | h0
  · rw [h0, ncard_empty, Nat.cast_zero, ite_self, ite_self]
  · simp only [h φ h0]
    congr

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {n : ℕ} {w w' : S}
  {hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  {hw' : w' ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  (Δ : MultiAnalyticData (F.bumpTriple n hw))
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ : (Δ.pairData 0 1 (by decide)).IsPath J) {x y : (F.bumpTriple n hw).Generator 0 1}
  {τ τ' : Fin d → Circle}
  (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ j))
  (hy : y.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (τ' j))
include hJ hx hy

/-- **An entry that is not zero** comes from a non-negative function with the jumps of the edge that
vanishes at the basepoint. -/
theorem exists_isEdgeDomain_of_hatDifferential
    (h : ((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential J (Finsupp.single x 1) y ≠ 0) :
    ∃ g, F.IsEdgeDomain n τ τ' g ∧ g w = 0 := by
  obtain ⟨φ, g, hg, hpos, h0⟩ := exists_nonneg_isDomain_of_hatDifferential Δ (by decide) hJ h
  exact ⟨g, isEdgeDomain_of_isDomain hx hy hg hpos, h0 ⟨0, one_pos⟩⟩

/-- **Two basepoints**: the entries are equal when the non-negative functions with the jumps of the
edge vanish at both points or at neither. -/
theorem hatDifferential_apply_congr (h : ∀ g, F.IsEdgeDomain n τ τ' g → (g w = 0 ↔ g w' = 0)) :
    ((F.bumpTriple n hw').pair 0 1 (by decide)).hatDifferential J (Finsupp.single x 1) y =
      ((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential J (Finsupp.single x 1) y := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.wound (bumpShift n))) :=
    ((F.bumpTriple n hw).pair 0 1 (by decide)).finite_generator
  refine hatFloerDifferential_apply_congr (a := range ∘ F.lower)
    (b := range ∘ F.wound (bumpShift n)) (q := SymmetricProductSpace.mk) fun φ hne => ?_
  obtain ⟨g, hg, hpos⟩ := exists_nonneg_isDomain_of_moduli Δ (by decide) hJ hne
  have key : ∀ {v : S}, v ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core → ((∀ (i : Fin 1) m, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) v φ m ↔ m = 0) ↔ g v = 0) :=
    fun {v} hv => by
      have h1 := hg v fun h1 => hv (Or.inl h1)
      exact ⟨fun h2 => ((h1 _).1 ((h2 0 _).2 rfl)).symm, fun h2 _ m => (h1 m).trans (by rw [h2])⟩
  exact (key hw').trans ((h g (isEdgeDomain_of_isDomain hx hy hg hpos)).symm.trans (key hw).symm)

end WindingFrame

end FloerAnalysis.Surgery

end
