/-
The sign of an instanton on a cobordism under reversing the orientation of one of its ends.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.FloerApplications.Taubes.FramingReversal
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Reversing an end reverses the sign of an instanton

An equation of the framing that orients the start or the finish of an instanton may be reversed;
placed on the cobordism this reverses one equation of one of the two framings that are compared,
so the sign changes.  So the sign is no constant: an instanton with the sign `σ` has `-σ` between
the same connections with one orientation reversed.

## Main results

* `GaugeAnalysis.Excision.isInstantonSign_negRow_left`: reversing the start.
* `GaugeAnalysis.Excision.isInstantonSign_negRow_right`: reversing the finish.
-/

noncomputable section

namespace SingularInstanton.Border

/-- A carried border with a reversed equation is the carried border with that equation
reversed. -/
theorem carryBorder_negRow {U U' T T' : Type*} (j : T → T') (r : U' → U) (b : Border U T)
    (i : Fin b.n) : ∃ k : Fin (FarTopology.Excision.carryBorder j r b).n,
      FarTopology.Excision.carryBorder j r (b.negRow i) =
        (FarTopology.Excision.carryBorder j r b).negRow k := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact ⟨i, rfl⟩

end SingularInstanton.Border

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff
open Set
open InstantonWeb FarTopology.Excision
open SingularInstanton (Border IsLinearOn TransportSign)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W]
  [IsManifold (𝓡 4) ∞ W] {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}
  {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
  {φ₄ : AddSubgroup (signClasses W)} {X : CobordismData a b left right S₄ w₄ φ₄}
  {c : MarkedConnection X.atlas univ w₄}

omit [T2Space W] [IsManifold (𝓡 4) ∞ W] in
/-- Minus an evaluation of one-forms at a point is one. -/
theorem neg_mem_oneFormEvals {S : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}
    {q : FrameOneForm A → ℝ} (hq : q ∈ oneFormEvals A) :
    (fun u => -q u) ∈ oneFormEvals A := by
  obtain ⟨i, z, v, hz, rfl⟩ := hq
  exact ⟨i, z, fun μ => -v μ, hz, funext fun u => by
    simp [innerEnd, Finset.sum_neg_distrib, neg_div]⟩

/-- **Reversing an equation that orients the start reverses the sign of the instanton.** -/
theorem isInstantonSign_negRow_left {p p' : a.OrientedPoint} {q : b.OrientedPoint} {σ : ℤ}
    (hp : p'.point = p.point) (i : Fin p.framing.n) (hf : p'.framing = p.framing.negRow i)
    (h : X.IsInstantonSign c p q σ) : X.IsInstantonSign c p' q (-σ) := by
  obtain ⟨point', framing', isFraming'⟩ := p'
  dsimp only at hp hf
  subst hp hf
  refine h.mono fun ε ⟨f, hf', hT⟩ => ⟨f, hf', hT.mono fun T hT₀ => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, X.placeEarly c T (p.framing.negRow i) =
      (X.placeEarly c T p.framing).negRow k := Border.carryBorder_negRow _ _ _ i
  show TransportSign _ _ _ _ (X.placeEarly c T (p.framing.negRow i)) _ (-σ)
  rw [hk]
  obtain ⟨-, F, hF⟩ := hT₀.1 0 ⟨le_rfl, zero_le_one⟩
  refine hT₀.negRow_left (fun _ => neg_mem_oneFormEvals) ?_ ?_ k
  · exact hF ▸ F.zero_mem
  · exact hF ▸ fun _ hu _ hv => F.sub_mem hu hv

/-- **Reversing an equation that orients the finish reverses the sign of the instanton.** -/
theorem isInstantonSign_negRow_right {p : a.OrientedPoint} {q q' : b.OrientedPoint} {σ : ℤ}
    (hq : q'.point = q.point) (i : Fin q.framing.n) (hf : q'.framing = q.framing.negRow i)
    (h : X.IsInstantonSign c p q σ) : X.IsInstantonSign c p q' (-σ) := by
  obtain ⟨point', framing', isFraming'⟩ := q'
  dsimp only at hq hf
  subst hq hf
  refine h.mono fun ε ⟨f, hf', hT⟩ => ⟨f, hf', hT.mono fun T h' => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, X.placeLate c T (q.framing.negRow i) =
      (X.placeLate c T q.framing).negRow j := Border.carryBorder_negRow _ _ _ i
  obtain ⟨k, hk⟩ := FarFloer.Taubes.Reversal.exists_append_negRow f _ j
  show TransportSign _ _ _ _ _ (f.append (X.placeLate c T (q.framing.negRow i))) (-σ)
  rw [hj, hk]
  obtain ⟨⟨E, hE, hlin⟩, F, hF⟩ := h'.1 1 ⟨zero_le_one, le_rfl⟩
  rw [← hE, ← hF] at h' ⊢
  exact h'.negRow_right hlin (fun _ => neg_mem_oneFormEvals) k

end GaugeAnalysis.Excision

end
