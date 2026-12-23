/-
Band models give the comparison of minus complexes along a short step.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCycles
import Canon.Lemmas.FloerAnalysis.ISO.BandQuadrupleModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.IsotopyStep

/-!
# Band models for the minus complex

The top generator of two waves has the greatest degree: every generator of the pair is the end
of a class from it that avoids the basepoints and has index at least zero.  The model of a short
step at this generator compares minus complexes as soon as the triangles through it do.

## Main results

* `FloerAnalysis.Isotopy.IsBandModel.exists_class_from_bandTop`: the degree of the top.
* `FloerAnalysis.MinusMoves.hasMinusBandModels_of_computations`: the models.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **The top has the greatest degree**: every generator of two waves of a band model is the end
of a class from their top that avoids the basepoints and has index at least zero. -/
theorem Isotopy.IsBandModel.exists_class_from_bandTop {D : PointedDiagram} {z Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v : Fin 3 → ℝ × ℝ} (h : Isotopy.IsBandModel D z Q G v)
    (l l' : Fin 3) (hl : l.succ ≠ l'.succ)
    (y : (Isotopy.bandQuadruple h).Generator l.succ l'.succ) :
    ∃ (φ : WhitneyClass (torus (range ∘ (Isotopy.bandQuadruple h).curve l.succ))
        (torus (range ∘ (Isotopy.bandQuadruple h).curve l'.succ))
        (Isotopy.bandTop h l l').1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ (Isotopy.bandQuadruple h).curve l.succ)
        (range ∘ (Isotopy.bandQuadruple h).curve l'.succ) φ μ ∧
      IsWFree (range ∘ (Isotopy.bandQuadruple h).curve l.succ)
        (range ∘ (Isotopy.bandQuadruple h).curve l'.succ) D.w φ ∧ 0 ≤ μ := by
  set E := (Isotopy.bandQuadruple h).pair l.succ l'.succ hl
  have hne : v l ≠ v l' := h.wave_ne fun e => hl (congrArg Fin.succ e)
  obtain ⟨G', hG', htop⟩ := Isotopy.exists_isBandPair_wave (D := E) h.bands_w (h.small l)
    (h.small l') hne (fun _ => rfl) fun _ => rfl
  obtain ⟨R, hc⟩ := hG'.exists_pairRealisation
  have hθ : (R.generator fun _ => true).1 = (Isotopy.bandTop h l l').1 :=
    congrArg SymmetricProductSpace.mk (funext fun k => (hc (k, true)).1.trans (htop k))
  obtain ⟨b, rfl⟩ := R.bijective_generator.surjective y
  set val : Fin E.d × Bool → ℤ :=
    fun c => if c.2 then Isotopy.choiceDiff (fun _ => true) b c.1 else 0
  have hval : ∀ i, Isotopy.pairValue val i = Isotopy.choiceDiff (fun _ => true) b i := fun i => by
    simp [val, Isotopy.pairValue]
  obtain ⟨φ, hf⟩ := hG'.exists_isDomain_spread hc (fun _ => true) b hval fun i => Or.inr rfl
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  have hw := (hf.isWFree_iff E.w_notMem).2 (R.spread_w val)
  rw [(R.index_eq hf hμ).trans (Finset.sum_congr rfl fun i _ => hval i)] at hμ
  obtain ⟨ψ, hψ⟩ := hθ ▸ (⟨φ, hμ, hw⟩ : ∃ φ : WhitneyClass (torus (range ∘ E.lower))
    (torus (range ∘ E.upper)) (R.generator fun _ => true).1 (R.generator b).1,
      IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ
        (∑ i, Isotopy.choiceDiff (fun _ => true) b i) ∧
      IsWFree (range ∘ E.lower) (range ∘ E.upper) E.w φ)
  exact ⟨ψ, _, hψ.1, hψ.2, Finset.sum_nonneg fun i _ => by
    cases hb : b i <;> simp [Isotopy.choiceDiff, hb]⟩

namespace MinusMoves

open _root_.FloerAnalysis.MinusMoves

variable {Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop}

open Isotopy

/-- **Band models for the minus complex** exist as soon as the computations hold for all small
third waves and the triangles through the top compare the minus complexes. -/
theorem hasMinusBandModels_of_computations
    (H : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
      Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
      ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
          ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
    (hequiv : ∀ (P : DoublyPointed) (Q : Set P.D.Surface)
      (G : Fin P.D.d → ℝ × ℝ → P.D.Surface) (u u' : ℝ × ℝ)
      (h : IsBandModel P.D (({P.z} : Finset P.D.Surface) : Set P.D.Surface) Q G ![0, u, u']),
      (∀ i k, P.z ∉ range ((bandQuadruple h).curve i k)) →
      BandComputations h →
      (DoublyPointed.ofPair (bandQuadruple h) P.m P.k_eq_one P.z 0 1 (by decide)).IsValid →
      (DoublyPointed.ofPair (bandQuadruple h) P.m P.k_eq_one P.z 0 2 (by decide)).IsValid →
      ∀ Δ : MultiAnalyticData (bandQuadruple h),
        HasTriangleEquivalence Good (M := bandQuadruple h) P.k_eq_one P.m P.z Δ (bandTop h 0 1)) :
    HasMinusBandModels Good := by
  intro P Q G r φ η₀ hr hr1 hη₀ hφ hz h
  have hzs : ∀ p ∈ ({P.z} : Finset P.D.Surface), p ∉ circleSet P.D.lower := fun p hp => by
    rwa [Finset.mem_singleton.1 hp]
  obtain ⟨η, hC, hη⟩ :=
    ((H P.D {P.z} Q G r φ η₀ hr hr1 hη₀ hφ hzs h).and (Ioo_mem_nhdsGT hη₀)).exists
  refine ⟨η, hη, fun Δ => ?_⟩
  obtain ⟨O, hO⟩ := (hC hη).exists_quadrupleModel hzs Δ
  refine ⟨O, _, _, _, hO, fun v1 v2 => hequiv P Q G _ _ (h η hη) (fun i k hk =>
    hO.notMem P.z (Finset.mem_singleton_self _) (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, hk⟩⟩))
    (hC hη) v1 v2 Δ⟩

end MinusMoves

end FurtherProofs.RationalSurgery.FloerAnalysis

end
