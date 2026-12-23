/-
A transversally cut out strip of a family of a diagram has exactly one sign.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.StripSignUnique
import Mathlib.Tactic

/-!
# Existence of the sign of a strip of a family

The families cut off at the successive times form a norm continuous path of Fredholm operators
along every representative, so a framing at the incoming path is transported to the empty framing
of an invertible linearisation.  With uniqueness this gives exactly one sign to every strip of a
family of a diagram whose linearised operator is invertible, the family being constant or not.

## Main results

* `FloerTheory.OrientationTransport.exists_transportSign_cutPath`: transport along the cuts.
* `FloerTheory.OrientationTransport.existsUnique_hasStripSign`: exactly one sign.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (cutClock familyPaths sweepTime cutPath cutFamily emptyBorder
  HasStripSign)

noncomputable section

namespace FloerTheory.OrientationTransport

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {om : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram om}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}
  {x y : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
  {r : StripRep (D.genus + 1 - 1) D.SymProduct}

/-- **The cuts transport every border**: along any representative over a class the families cut
off at successive times are a continuous path of Fredholm operators. -/
theorem exists_transportSign_cutPath
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J₀ J₁ T K) (hr : r.IsOver φ) (f b : StripBorder (D.genus + 1 - 1)) :
    ∃ σ : ℤ, TransportSign (fun τ => familyOperator r (cutPath K T τ))
      (stripSections _) (stripTargets _) (stripForms _) f b σ := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have hP := FarFloer.ContactIndependence.isTamedJoining_familyPaths hK
  set P := familyPaths K J₀
  let L : ℝ → ℝ → EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct := fun τ t =>
    P (cutClock (sweepTime T τ) t)
  have hL : ∀ τ, IsTamedJoining (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (L τ)
      (|(|T| + 1)| + |sweepTime T τ| + 1) := fun τ =>
    FarFloer.ContactIndependence.isTamedJoining_cutClock hP _
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let A : ℝ × ℝ → StripW (D.genus + 1 - 1) →L[ℝ] StripE (D.genus + 1 - 1) := fun z =>
    TR.linOperator (familyLead r fun t => Scaling.scaledPath (fun _ _ => z.2) (L z.1 t))
      r.potential
  have hA : ContinuousOn A S := by
    have hB := (hasUniformDerivBounds_coefficients hr (hP.tamed 0).1).2
    refine continuousOn_linOperator_of_isSupContinuous
      (fun z hz => (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).1.continuousOn)
      (fun _ _ => (hB.1 ()).continuousOn) (fun z hz => ?_)
      (FarFloer.ContactIndependence.isSupContinuous_cut hP hr)
      (isSupContinuous_potential (r := fun _ => r) (g := fun _ => (0 : ℝ)) continuousOn_const
        (fun _ _ => left_mem_Icc.2 zero_le_one) (isContinuousFamily_const hr))
    obtain ⟨C, -, hC⟩ := (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).uniform.exists_norm_le
    obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
    exact ⟨max C C', fun q hq => ⟨(hC () q hq).trans (le_max_left _ _),
      (hC' () q hq).trans (le_max_right _ _)⟩⟩
  have hc : ContinuousOn (fun τ => A (τ, 1)) (Icc (0 : ℝ) 1) :=
    hA.comp (f := fun τ : ℝ => (τ, (1 : ℝ))) (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ => ⟨hτ, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨σ, hσ⟩ := (realisation (D.genus + 1 - 1)).exists_transportSign
    (Dt := fun τ => familyScaling r (L τ) 1) (Lt := fun τ => A (τ, 1))
    (fun τ _ => ((hL τ).scaled (right_mem_Icc.2 zero_le_one)).realises two_lt_four four_ne_top hF
      hr)
    (fun τ _ => ((hL τ).scaled (right_mem_Icc.2 zero_le_one)).isFredholm two_lt_four four_ne_top hF
      hr) hc f b
  refine ⟨σ, transportSign_congr (fun τ _ v _ => ?_) hσ⟩
  rw [(hL τ).familyScaling_one, ← familyOperator_eq_fieldOperator]
  funext p
  simp only [familyOperator, StripRep.operator, cutPath, cutFamily, L, P, cutClock]
  split
  · next hp => simp only [familyPaths, if_pos hp.1]
  · rfl

/-- **A strip of a family whose linearisation is invertible has exactly one sign**, whether or
not the family is constant. -/
theorem existsUnique_hasStripSign {o : D.Orientations}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J₀ J₁ T K)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J₀)
    {u : C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y φ)
    (hr : r.IsOver φ) (hm : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hl : IsFamilyLinearization r K)
    (he : (emptyBorder _).IsFraming (familyOperator r K) (stripSections _) (stripTargets _)
      (stripForms _)) :
    (∃! ε, HasStripSign o J₀ K T φ u ε) ∧
      ∀ ε, HasStripSign o J₀ K T φ u ε → ε = 1 ∨ ε = -1 := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have hJt := D.isTamedPath hJ
  obtain ⟨f, hf⟩ := hJt.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_cutPath hK hr f (emptyBorder _)
  have h₀ : HasStripSign o J₀ K T φ u (σ * o.sign φ J₀ r f) :=
    ⟨hJ, hu, r, f, σ, hr, hm, hl, he, hf, hσ, rfl⟩
  have huniq := fun ε (h : HasStripSign o J₀ K T φ u ε) =>
    FarFloer.ContactIndependence.hasStripSign_unique hK h h₀
  refine ⟨⟨_, h₀, huniq⟩, fun ε h => ?_⟩
  rw [huniq ε h]
  have hT := le_abs_self T
  -- at the start the family is the path, at the end the family itself
  have e₀ : familyOperator r (cutPath K T 0) = r.operator J₀ := by
    funext ξ p
    simp only [familyOperator, StripRep.operator, cutPath, cutFamily]
    split
    · next hp =>
      have h1 := FarFloer.ContactIndependence.cutClock_le (sweepTime T 0) p.2
      rw [cutClock] at h1
      rw [((hK.2 p.1 hp.1 _).2.1 (h1.trans_lt (by simp only [sweepTime]; linarith)))]
    · rfl
  have e₁ : familyOperator r (cutPath K T 1) = familyOperator r K := by
    funext ξ p
    simp only [familyOperator, StripRep.operator, cutPath, cutFamily]
    split
    · next hp =>
      rcases le_total p.2 (sweepTime T 1) with ht | ht
      · have h1 := FarFloer.ContactIndependence.cutClock_of_le ht
        rw [cutClock] at h1
        rw [h1]
      · have h1 := FarFloer.ContactIndependence.le_cutClock ht
        rw [cutClock] at h1
        have hs : T < sweepTime T 1 := by
          simp only [sweepTime]
          linarith
        rw [(hK.2 p.1 hp.1 _).2.2 (hs.trans_le h1), (hK.2 p.1 hp.1 _).2.2 (hs.trans_le ht)]
    · rfl
  obtain ⟨⟨E, hE, -⟩, W, hW⟩ := hσ.1 0 ⟨le_rfl, zero_le_one⟩
  rw [← hE, ← hW] at hσ hf he
  have hu' : IsUnit σ := hσ.isUnit (fun τ hτ => (hσ.1 τ hτ).isLinearMap) (e₀.symm ▸ hf)
    (e₁.symm ▸ he)
  rw [hE, hW] at hf
  rcases Int.isUnit_iff.1 hu' with rfl | rfl <;>
    rcases o.sign_eq_one_or φ J₀ r f hJ hr hf with h | h <;> simp [h]

end FloerTheory.OrientationTransport

end
