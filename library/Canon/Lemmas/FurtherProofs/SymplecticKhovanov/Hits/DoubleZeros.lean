/-
The zeros of a function along discs of small index are simple.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.GenericJets

/-!
# Double zeros along discs

Where the derivative of a holomorphic function `E` of the manifold is zero along the first factor,
let two of finitely many further functions be zero with independent derivatives.  Then a double zero
of `E` along a disc is a zero of two functions, or of a function and its derivative.  So for generic
structures there are no double zeros on the middle line along discs of index at most two.

## Main definitions

* `SymplecticKhovanov.HasSimpleHits A Tα Tβ R E`: there are no such double zeros.

## Main results

* `SymplecticKhovanov.exists_isGδ_dense_hasSimpleHits`: this holds for generic structures.
-/

open Set Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- The derivative of a function that is holomorphic for multiplication by `i` is complex linear. -/
theorem derivAt_smul_of_isHolomorphicFunction {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {O : Set X} {f : X → ℂ}
    (hf : IsHolomorphicFunction (complexStructurePath (d := d) X) O f) {x : X} (hx : x ∈ O) (c : ℂ)
    (v : Fin d → ℂ) : derivAt (E := Fin d → ℂ) f x (c • v) =
      c * derivAt (E := Fin d → ℂ) f x v := by
  let L : (Fin d → ℂ) →L[ℝ] ℂ := derivAt (E := Fin d → ℂ) f x
  have h1 : L (Complex.I • v) = Complex.I * L v := hf.holomorphic 0 (by simp) x hx v
  have h2 : c • v = c.re • v + c.im • Complex.I • v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    nth_rw 1 [← Complex.re_add_im c]
    ring
  change L (c • v) = c * L v
  rw [h2, map_add, map_smul, map_smul, h1, Complex.real_smul, Complex.real_smul]
  nth_rw 3 [← Complex.re_add_im c]
  ring

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : Type*}

/-- Where the derivative of `E` along the first factor is zero, two of the functions `e a` are zero
and have independent derivatives along the first factor. -/
def SplitsDoubleZeros (R : Set (ℝ × M × PlanePair)) (E : M × PlanePair → ℂ)
    (e : ι → M × PlanePair → ℂ) : Prop :=
  ∀ b ∈ R, E b.2 = 0 →
    (∀ v ∈ verticalVectors d (1 + 1), derivAt (E := Fin (d + (1 + 1)) → ℂ) E b.2 v = 0) →
      ∃ i j, e i b.2 = 0 ∧ e j b.2 = 0 ∧ ∀ c c' : ℂ, ∃ v ∈ verticalVectors d (1 + 1),
        derivAt (E := Fin (d + (1 + 1)) → ℂ) (e i) b.2 v = c ∧
          derivAt (E := Fin (d + (1 + 1)) → ℂ) (e j) b.2 v = c'

/-- The functions of which a double zero of `E` is a zero. -/
def splitFunction (E : M × PlanePair → ℂ) (e : ι → M × PlanePair → ℂ) :
    Option (ι × ι) → Fin 2 → M × PlanePair → ℂ
  | none => ![E, E]
  | some (i, j) => ![e i, e j]

/-- The orders of these zeros. -/
def splitOrder : Option (ι × ι) → Fin 2 → ℕ
  | none => ![0, 1]
  | some _ => 0

theorem finrank_two_values : Module.finrank ℝ (Fin 2 → ℂ) = 4 := by
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]

theorem splitOrder_le (k : Option (ι × ι)) (i : Fin 2) : splitOrder k i ≤ 1 := by
  rcases k with _ | k <;> fin_cases i <;> simp [splitOrder]

/-- **A double zero** of `E` along a disc is a zero of the functions of one of the pairs. -/
theorem SplitsDoubleZeros.exists_isJetPair {R : Set (ℝ × M × PlanePair)} {E : M × PlanePair → ℂ}
    {e : ι → M × PlanePair → ℂ} (h : SplitsDoubleZeros (d := d) R E e)
    (hE : IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ E) {P : Type}
    {q : P → ℂ} {v : P × C(closedBall (0 : ℂ) 1, M × PlanePair)} (hre : (q v.1).re ∈ Ioo (0 : ℝ) 1)
    (hR : ((q v.1).re, stripForm v.2 (Complex.equivRealProdCLM (q v.1))) ∈ R)
    (h0 : planeForm E (stripForm v.2) (q v.1) = 0)
    (h1 : deriv (planeForm E (stripForm v.2)) (q v.1) = 0) :
    ∃ k, IsJetPair (jetRegion (d := d) R (splitFunction E e k) (splitOrder k))
      (splitFunction E e k) (splitOrder k) q v := by
  by_cases hd : ∀ w ∈ verticalVectors d (1 + 1), derivAt (E := Fin (d + (1 + 1)) → ℂ) E
      (stripForm v.2 (Complex.equivRealProdCLM (q v.1))) w = 0
  · obtain ⟨i, j, hi, hj, hij⟩ := h _ hR h0 hd
    refine ⟨some (i, j), hre, ⟨hR, fun k c => ?_⟩, fun l => ?_⟩
    · obtain ⟨w, hw, h2, h3⟩ := hij (c 0) (c 1)
      refine ⟨w, hw, fun l _ => ?_⟩
      fin_cases l
      exacts [h2, h3]
    · fin_cases l
      exacts [hi, hj]
  · push Not at hd
    obtain ⟨w, hw, hne⟩ := hd
    refine ⟨none, hre, ⟨hR, fun k c => ?_⟩, fun l => ?_⟩
    · set L := derivAt (E := Fin (d + (1 + 1)) → ℂ) E
        (stripForm v.2 (Complex.equivRealProdCLM (q v.1)))
      set b := if k = 0 then c 0 else c 1 with hb
      have h2 : L ((b / L w) • w) = b := (derivAt_smul_of_isHolomorphicFunction hE
        (mem_univ (stripForm v.2 (Complex.equivRealProdCLM (q v.1)))) _ w).trans
          (div_mul_cancel₀ _ hne)
      refine ⟨(b / L w) • w, (verticalVectors d (1 + 1)).smul_mem _ hw, fun l hl => ?_⟩
      subst hl
      fin_cases l
      exacts [h2, h2]
    · fin_cases l
      exacts [h0, h1]

/-- In the region `R` the zeros of `E` on the middle line along the discs of index at most two that
leave the region of rest are simple. -/
structure HasSimpleHits (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))
    (Tα Tβ : Set (M × PlanePair)) (R : Set (ℝ × M × PlanePair)) (E : M × PlanePair → ℂ) : Prop where
  deriv_ne_zero : ∀ {x y u}, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) → ∀ n ≤ 2,
    IsRegularOfIndex 4 Tα Tβ A x y u n → ∀ s ∈ Ioo (0 : ℝ) 1, (s, stripForm u (s, 0)) ∈ R →
      planeForm E (stripForm u) s = 0 → deriv (planeForm E (stripForm u)) s ≠ 0

theorem isHolomorphicFunction_splitFunction {E : M × PlanePair → ℂ}
    (hE : IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ E)
    {e : ι → M × PlanePair → ℂ}
    (he : ∀ a, IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ (e a))
    (k : Option (ι × ι)) (l : Fin 2) :
    IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ
      (splitFunction E e k l) := by
  rcases k with _ | k <;> fin_cases l
  exacts [hE, hE, he _, he _]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {L V : Set M}
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O U : Set (M × PlanePair)}
  {A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L) (movingSet (fun _ => id) V))
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
    (complexStructurePath (d := d + (1 + 1)) (M × PlanePair)))
  {N : ℕ} {e₀ : M × PlanePair → EuclideanSpace ℝ (Fin N)}
  (T : IsStripTarget (E := Fin (d + (1 + 1)) → ℂ) (movingSet (fun _ => id) V) (restingSet L) e₀)
  (hU : IsOpen U) (hUO : U ⊆ O)
  (htame : ∀ A ∈ shearedOff J O U A₀, IsTamedPath (restingSet L) (movingSet (fun _ => id) V) A)
  (hmeet : ∀ A ∈ shearedOff J O U A₀, ∀ x y u,
    IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u →
      (∃ z, (u z).2 ∉ restRegion) → ∃ q ∈ HeegaardFloer.strip, stripForm u q ∈ U)
  {R : Set (ℝ × M × PlanePair)} (hR : ∀ A ∈ shearedOff J O U A₀, IsComplexOn A R) (hRo : IsOpen R)
  [Countable ι] {E : M × PlanePair → ℂ}
  (hE : IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ E)
  {e : ι → M × PlanePair → ℂ}
  (he : ∀ a, IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ (e a))
  (hs : SplitsDoubleZeros (d := d) R E e)
include hT hI T hU hUO htame hmeet hR hRo hE he hs

/-- **Generic structures have no double zeros** on the middle line along discs of index at most
two. -/
theorem exists_isGδ_dense_hasSimpleHits :
    ∃ G : Set (shearedOff J O U A₀), IsGδ G ∧ Dense G ∧
      ∀ A ∈ G, HasSimpleHits A.1 (restingSet L) (movingSet (fun _ => id) V) R E := by
  choose G hG hGd hreg using fun k : Option (ι × ι) => exists_isGδ_dense_isRegularAt hT hI T hU hUO
    htame hmeet hR hRo (isHolomorphicFunction_splitFunction hE he k) (splitOrder_le k)
      (Complex.ofRealCLM.contDiff (n := ∞))
  have := T.isClosedEmbedding.isEmbedding.t2Space
  have := T.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : BaireSpace (shearedOff J O U A₀) := baireSpace_shearedOff
  refine ⟨⋂ k, G k, .iInter hG, dense_iInter_of_Gδ hG hGd, fun A hA => ⟨?_⟩⟩
  intro x y u hu hne n hn hn' s hs hsR h0 h1
  obtain ⟨k, hk⟩ := SplitsDoubleZeros.exists_isJetPair ‹_› hE (v := (s, u)) hs hsR h0 h1
  obtain ⟨L₀, hL₀⟩ := hreg k A (mem_iInter.1 hA k) x y _ hu hne hk
  have := hL₀.finrank_le _ hn'
  rw [finrank_two_values, Module.finrank_self] at this
  omega

end SymplecticKhovanov
