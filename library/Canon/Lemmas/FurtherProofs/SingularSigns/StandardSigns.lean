/-
Orientations over a cobordism from homotopies to different complex linear operators.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexHomotopies
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedDeformation
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexEnds
import Canon.Lemmas.FurtherProofs.SingularSigns.PlacedSections

/-!
# Homotopies to different complex linear operators over a cobordism

The linearised operator of a cobordism with data of singular instanton homology is orientated by a
homotopy to a complex linear operator.  There are several such operators, for example its complex
linear part and `∂̄ + ∂̄*`.  If the framings of the limits have the same signs for coherent signs
over the cylinders, then all these homotopies give the same orientation.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.exists_forall_transportSign_iff`
-/

open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.QuaternionBundle (Ends)
open SingularInstanton (Border endTransition)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {w : m.bundle.TwoForm} {𝓛 : Type*} {γ : ∀ e, 𝓛 → ((E.slices α β e).datum (S e)).ZeroTerm}
  {C : Set 𝓛} {σ : ∀ e, 𝓛 → 𝓛 →
    BorderFunction (E.slices α β e).quaternions.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (E.slices α β e).frame.cylinder.volume)}
  {K : 𝓛 → m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume}

/-- **The transported signs** for all homotopies from the operator `K x` to complex linear operators
`K y`, for coherent signs over the cylinders. -/
theorem IsWeighted.exists_forall_transportSign_iff (hR : IsWeighted m η R) (hδ : δ = 1)
    (hτ : m.ends.IsClock (time left right)
      fun e => Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * (1 + δ))
    (hw : m.IsFormOf E.complexField sliceFields w)
    (hσ : ∀ e, SliceDatum.AreCoherentSigns (BifoldSlice.unitForm (sliceFields e) (S e))
      (fun s => γ e s - η • .id ℝ _) C (σ e))
    (hK : ∀ s, K s ∈ m.ends.operators fun e => γ e s) {x : 𝓛}
    {D : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hD : R.Realises D (m.bundle.withWeight (hτ.isExponent.const_mul η) (K x)))
    {g : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
    (hg : g.IsFraming D (E.variations c η) (E.values c η) (oneFormEvals E.atlas)) :
    ∃ s : ℤ, ∀ y ∈ C,
      ∀ {f : ∀ e, Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)}
        {b : ∀ e, BoundedContinuousFunction ℝ ((E.slices α β e).datum (S e)).ZeroTerm}
        {z : Fin 1 ⊕ Fin 1 → ℤ},
      (∀ e i, (fun u => (f e).Q u i) ∈ pointEvaluations (E.slices α β e).atlas) →
      (∀ e t, b e t = (1 - endTransition t) • γ e x + endTransition t • γ e y) →
      (∀ e, R.HasPlacedSign hR.formSize hR.valueSize atTop
        (fun r : Ioi (0 : ℝ) => (m.ends.pieces e r).swap)
        (((E.slices α β e).datum (S e)).line (b e - .const ℝ (η • .id ℝ _))) (σ e x y)
        (fun r j => E.placed α β c e (2 * r + 4 + δ) ((f e).ψ j))
        (fun r u => (f e).Q (E.readBack α β e (2 * r + 4 + δ) u)) (f e).M (z e)) →
      IsUnit (s * (z (.inl 0) * z (.inr 0))) ∧
      (K y ∘L w.jetStructure = w.lpStructure ∘L K y →
      ∀ {A : ℝ → FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
        {A₀ A₁ : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas},
      Ends.IsDeformation hτ (K x) (K y) η R hR.formSize hR.valueSize A A₀ A₁
        (oneFormEvals E.atlas) → ∀ t : ℤ,
      (∃ h : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
        h.IsComplexFraming A₁ E.complexField.oneFormI E.complexField.valueI (E.variations c η)
          (E.values c η) (oneFormEvals E.atlas) ∧ ∀ᶠ T in atTop, SingularInstanton.TransportSign
            (fun r => A (T * (1 - 2 * r))) (E.variations c η) (E.values c η)
            (oneFormEvals E.atlas)
            (g.append (carryBorder (E.placed α β c (.inl 0) T) (E.readBack α β (.inl 0) T)
              (f (.inl 0))))
            (h.append (carryBorder (E.placed α β c (.inr 0) T) (E.readBack α β (.inr 0) T)
              (f (.inr 0)))) t) ↔ t = s * (z (.inl 0) * z (.inr 0))) := by
  subst hδ
  have h1 (s : 𝓛) : (m.bundle.withWeight (hτ.isExponent.const_mul η) (K s)).IsFredholm := by
    refine (m.ends.isOperatorClass_operators fun e => (hσ e).isInvertible s).isFredholm ?_
    exact QuaternionBundle.Ends.withWeight_mem (hK s) (hτ.isExponent.const_mul η)
      (a := fun _ => η) (c := fun e => η * _) (R := 0)
      fun k p hp => by rw [hτ.apply_map k p hp, mul_add]
  rw [← hR.coe_left, ← hR.coe_right] at hg
  refine (hD.exists_reads (h1 x) hg ⊥).elim fun T hT => ?_
  refine (Ends.exists_forall_transportSign_iff (hτ := hτ) (R := R) (ν := hR.formSize)
    (μ := hR.valueSize) (Q := oneFormEvals E.atlas) hw.isAtEnds hσ hK hT.1 hg.2.1).imp
      fun s hs y hy f b z hf hb hz => ?_
  have h5 (e : Fin 1 ⊕ Fin 1) (r : ℝ) : 2 * r + 3 + Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) e *
      (Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * (1 + 1)) = 2 * r + 4 + 1 := by
    rcases e with e | e <;> simp <;> ring
  have h4 := hs y hy hb (m := fun e => (f e).m) (n := fun e => (f e).n)
    (ψ := fun e t j => E.placed α β c e t ((f e).ψ j))
    (q := fun e t u => (f e).Q (E.readBack α β e t u)) (M₀ := fun e => (f e).M) (s' := z)
    (fun e t i => comp_readBack_mem (hf e i) t)
  simp only [h5] at h4
  refine ⟨(h4 hz).1, fun hc A A₀ A₁ hA t => ?_⟩
  have h2 := w.complexPart_comp_jetStructure
    (m.bundle.withWeight (hτ.isExponent.const_mul η) (K y))
  have h3 : w.complexPart (K y) = K y :=
    FurtherProofs.PropertyP.complexPart_eq_self w.lpStructure_comp_self hc
  rw [w.complexPart_withWeight, h3] at h2
  refine hR.exists_isComplexFraming_and_iff hw hA.realises_right h2 (h1 y) fun h hh hhQ hhm => ?_
  rw [← hR.coe_left, ← hR.coe_right]
  exact (h4 hz).2 hA hh hhQ hhm t

end FarTopology.Excision.CobordismData

end
