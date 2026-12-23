import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.BandTranslate
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.GuardedMoves

/-!
# Guarded small translates as diffeotopies

A small translate of cores crossing a system is carried from the cores by a diffeotopy that fixes
the basepoint and keeps each circle of that system, and stays admitted beside a guard off the
bands.  So a relation that follows diffeotopies holds for guarded small translates, and one that
holds also for guarded fingers relates isotopic admitted pairs (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Theorem 7.3).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.isGuardedTranslateInvariant_of_diffeotopy`: translates
  follow diffeotopies.
* `FurtherProofs.DInvariant.FloerTheory.isIsotopyRelation_of_fingers`: only fingers are left. -/

open Set Function Filter Topology Canon HeegaardFloer

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {R : (Fin A.diagram.d → Circle → A.diagram.Surface) →
    (Fin A.diagram.d → Circle → A.diagram.Surface) →
    (Fin A.diagram.d → Circle → A.diagram.Surface) →
    (Fin A.diagram.d → Circle → A.diagram.Surface) → Prop}

/-- **Guarded small translates follow diffeotopies.** -/
theorem isGuardedTranslateInvariant_of_diffeotopy (hside : IsSide A.side)
    (hdiff : ∀ a b a' b' (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b')
      (Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s → IsBasedDiffeotopy A Φ →
      Carries (Φ 1) a a' → Carries (Φ 1) b b' → R a b a' b') :
    IsGuardedTranslateInvariant o f s A R := by
  intro a Q G g hQ hguard hG _
  have := g.stage.diagram.isOfType.compactSpace
  have : CompactSpace A.diagram.Surface := A.diagram.isOfType.compactSpace
  have hcore : IsCircleSystem (range A.diagram.w ∪ Q) (waveGraph G 0) :=
    hG.isCircleSystem_waveGraph (by simp)
  have hcorer : ∀ i, range (bandCurve G 0 i) = range (waveGraph G 0 i) := fun i =>
    _root_.Manifold.range_circleDescent (hcore.periodic i)
  have hα : IsCircleSystem ∅ fun i => a i ∘ Circle.exp :=
    isCircleSystem_comp_exp g.lower.isSmoothEmbedding g.lower.disjoint fun i => disjoint_empty _
  have hαr : ∀ i, range (a i ∘ Circle.exp) = range (a i) := fun i =>
    Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) (a i)
  have hT : IsTransverse (fun i => a i ∘ Circle.exp) (waveGraph G 0) :=
    (isTransverse_comp_exp g.lower.isSmoothEmbedding g.upper.isSmoothEmbedding
      g.crosses).of_range_eq
      (isCircleSystem_comp_exp (K := ∅) g.upper.isSmoothEmbedding g.upper.disjoint
        fun i => disjoint_empty _) hcore fun i => ⟨i, ((hcorer i).symm.trans
        (Surjective.range_comp (f := Circle.exp)
        (fun u => ⟨_, Circle.exp_arg u⟩) (bandCurve G 0 i)).symm)⟩
  rw [FarFloer.Signs.waveGraph_zero] at hT
  filter_upwards [nhdsWithin_le_nhds (SmallTranslate.eventually_exists_translateIsotopy hG hα hT
      (h := fun _ => Real.sin) (fun _ => Real.contDiff_sin)
      (fun _ => Real.sin_periodic)),
    nhdsWithin_le_nhds ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
      (show |(0 : ℝ)| < 1 by simp))] with c hc hc1 g'
  obtain ⟨Φ, hΦ, hΦ', hΦ0, -, -, hfix, hkeep, hcarry⟩ := hc
  have hdiffeo : IsBasedDiffeotopy A Φ := ⟨hΦ, hΦ', fun x => by rw [hΦ0]; rfl,
    fun t m => hfix t (Or.inl (mem_range_self m))⟩
  have hc' := hG.isCircleSystem_waveGraph (v := (c, 0)) (by simpa using hc1)
  refine hdiff a (bandCurve G 0) a (bandCurve G (c, 0)) g g' Φ
    (hguard.isAdmissibleFor g hside) ((hguard.move hQ (hG.isSmoothCircleIsotopy_bandCurve
      (by simp) (by simpa using hc1))).isAdmissibleFor g' hside) hdiffeo ?_ ?_
  · refine congrArg range (funext fun i => ?_)
    simpa only [hαr, comp_apply] using hkeep 1 i
  · refine congrArg range (funext fun i => ?_)
    simp only [comp_apply]
    rw [hcorer, FarFloer.Signs.waveGraph_zero, hcarry, bandCurve,
      _root_.Manifold.range_circleDescent (hc'.periodic i)]
    exact congrArg range (funext fun u => by
      simp [FarFloer.Signs.bandGraph, waveGraph, FloerAnalysis.Isotopy.wave])

/-- **Only fingers are left**: a symmetric relation that is transitive through admitted pairs,
follows diffeotopies and holds across guarded fingers is a relation of isotopies. -/
theorem isIsotopyRelation_of_fingers (hside : IsSide A.side)
    (hsymm : ∀ a b a' b', R a b a' b' → R a' b' a b)
    (htrans : ∀ a₁ b₁ a₂ b₂ a₃ b₃ (g₁ : A.IsSystemPair a₁ b₁) (g₂ : A.IsSystemPair a₂ b₂)
      (g₃ : A.IsSystemPair a₃ b₃), g₁.stage.IsAdmissibleFor o f s →
      g₂.stage.IsAdmissibleFor o f s → g₃.stage.IsAdmissibleFor o f s →
      R a₁ b₁ a₂ b₂ → R a₂ b₂ a₃ b₃ → R a₁ b₁ a₃ b₃)
    (hdiff : ∀ a b a' b' (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b')
      (Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s → IsBasedDiffeotopy A Φ →
      Carries (Φ 1) a a' → Carries (Φ 1) b b' → R a b a' b')
    (hfi : IsGuardedFingerInvariant o f s A R) : IsIsotopyRelation o f s A R :=
  isIsotopyRelation_of_small_moves hside hsymm htrans hdiff
    (isGuardedTranslateInvariant_of_diffeotopy hside hdiff) hfi

end FurtherProofs.DInvariant.FloerTheory

end
