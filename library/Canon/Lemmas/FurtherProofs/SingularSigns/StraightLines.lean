/-
Straight lines of operators over a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexFinish
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedEvaluations
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedFormulas

/-!
# Straight lines to complex linear operators

On the weighted Sobolev spaces of a cobordism with data of singular instanton homology consider the
straight line from an operator which gains one derivative to a complex linear one, which differs
from it by a limit of operators of finite rank and loses no regularity.  All operators on the line
gain one derivative, with one bound for all of them.

## Main results

* `FarTopology.Excision.CobordismData.IsWeighted.areControlled`: evaluations are controlled.
* `FarTopology.Excision.CobordismData.IsWeighted.isPathToComplex`: **straight lines.**
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (approximable)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T W E X Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
  {N : Seminorm ℝ U0} {N' : Seminorm ℝ T0} {i : X →ₗ[ℝ] W} {j : Y →ₗ[ℝ] E} {ν : ℕ → Seminorm ℝ X}
  {μ : ℕ → Seminorm ℝ Y} {k : ℕ}

/-- **Straight lines** from an operator which gains one derivative to a complex linear one. -/
private theorem isPathToComplex (hi : ∀ u, R.emb u ∈ limitSpace i (ν (k + 1)))
    (hi' : limitSpace i (ν (k + 1)) ≤ R.emb.range) (hj : ∀ f, R.tgt f ∈ limitSpace j (μ k))
    (hN : ∀ u, N u = limitSize i (ν (k + 1)) ⟨R.emb u, hi u⟩)
    (hN' : ∀ f, N' f = limitSize j (μ k) ⟨R.tgt f, hj f⟩) {L L' : W →L[ℝ] E}
    (hL : IsGaining i j ν μ L) (ht : ∃ K, IsTame i j ν μ k K (L' - L))
    (hc : L' - L ∈ approximable W E) {J : W →L[ℝ] W} {J' : E →L[ℝ] E} (hJ : L' ∘L J = J' ∘L L')
    {D : ℝ → U → T} {A B : U → T} (hD : ∀ t u, D t u = A u + t • (B u - A u))
    (hA : ∀ u : U0, ∃ v : T0, (v : T) = A u ∧ R.tgt v = L (R.emb u))
    (hB : ∀ u : U0, ∃ v : T0, (v : T) = B u ∧ R.tgt v = L' (R.emb u)) :
    R.IsPathToComplex N N' D (fun t => L + t • (L' - L)) J J' := by
  obtain ⟨K, hK⟩ := ht
  obtain ⟨C, hC⟩ := hL.exists_limitSize_le k K
  have hK' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsTame i j ν μ k K (t • (L' - L)) := by
    refine (hK.smul t).mono (mul_le_of_le_one_left K.2 ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have h (t : ℝ) (u : U0) : ∃ v : T0, (v : T) = D t u ∧
      R.tgt v = (L + t • (L' - L)) (R.emb u) := by
    obtain ⟨v, hv, hv'⟩ := hA u
    obtain ⟨w, hw, hw'⟩ := hB u
    refine ⟨v + t • (w - v), ?_, ?_⟩
    · rw [hD, ← hv, ← hw]
      rfl
    · rw [map_add, map_smul, map_sub, hv', hw']
      rfl
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : R.Realises (D t) (L + t • (L' - L)) :=
    realises_of_exists (h t) fun x f hx => hi' (hC _ (hK' t ht) x (hx ▸ hj f)).1
  refine ⟨hr, by fun_prop, ⟨C, eventually_principal.2 fun t ht u f hf => ?_⟩, fun t _ => ?_, ?_⟩
  · have h2 : (L + t • (L' - L)) (R.emb u) = R.tgt f :=
      ((hr t ht).comm u).trans (congrArg R.tgt (Subtype.ext hf))
    obtain ⟨h3, h4⟩ := hC _ (hK' t ht) (R.emb u) (h2 ▸ hj f)
    simp only [h2] at h4
    rwa [hN, hN']
  · rw [zero_smul, add_zero, add_sub_cancel_left]
    exact Submodule.smul_mem _ t hc
  · rwa [one_smul, add_sub_cancel]

end FloerAnalysis.Orientation.Realisation

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {κ : Type}
  [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  (hR : IsWeighted m η R)
include hR

/-- **The evaluations** at points are controlled by the norms. -/
theorem IsWeighted.areControlled (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) :
    R.AreControlled hR.formSize (oneFormEvals E.atlas) := fun _ hq =>
  ⟨((isLinearMap_oneFormEvals hq).mk' _ ∘ₗ U.subtype).isLinear,
    fun _ hd => hR.exists_abs_le hδ hτ hq hd⟩

/-- **Straight lines** from an operator which gains one derivative to a complex linear one. -/
theorem IsWeighted.isPathToComplex
    {L L' : m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume}
    (hL : IsGaining m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize L)
    (ht : ∃ K, IsTame m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize 4 K
      (L' - L))
    (hc : L' - L ∈
      approximable m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume))
    {J : m.bundle.imaginaryForms.jets →L[ℝ] m.bundle.imaginaryForms.jets}
    {J' : Lp (ImaginaryForm 4) 2 m.frame.volume →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume}
    (hJ : L' ∘L J = J' ∘L L')
    {D : ℝ → FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    {A B : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hD : ∀ t u, D t u = A u + t • (B u - A u))
    (hA : ∀ u : U, ∃ v : V, (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = A u ∧
      R.tgt v = L (R.emb u))
    (hB : ∀ u : U, ∃ v : V, (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = B u ∧
      R.tgt v = L' (R.emb u)) :
    R.IsPathToComplex hR.formSize hR.valueSize D (fun t => L + t • (L' - L)) J J' :=
  FloerAnalysis.Orientation.Realisation.isPathToComplex (fun u => hR.range_emb.le ⟨u, rfl⟩)
    hR.range_emb.ge (fun f => hR.range_tgt.le ⟨f, rfl⟩) (fun _ => rfl) (fun _ => rfl) hL ht hc hJ hD
      hA hB

end FarTopology.Excision.CobordismData
