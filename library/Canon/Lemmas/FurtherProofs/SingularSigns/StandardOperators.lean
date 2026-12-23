/-
The standard homotopy of a cobordism of singular instanton homology over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TameDolbeault
import Canon.Lemmas.FurtherProofs.SingularSigns.DeformedOperators
import Canon.Lemmas.FurtherProofs.SingularSigns.DolbeaultOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.UnperturbedOperator

/-!
# The standard homotopy over the orbifold

The standard homotopy of a cobordism with data of singular instanton homology runs from the
linearised operator `D` to `∂̄ + ∂̄*`, along the time.  On the weighted spaces it is the same
homotopy between the two operators over the orbifold with its ends.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.isDeformation_standardHomotopy`
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm fieldForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.QuaternionBundle (Ends)
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (endTransition)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- The operator `∂̄ + ∂̄*` differs from the linearised equation with a perturbation by a term of
order zero. -/
private theorem exists_isTame_dolbeaultPart_zero
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : M → FormSpace}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : ∃ (P : Perturbation F) (R : ℝ) (A₁ : M → FormSpace) (hA : F.IsConnection A)
      (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (C : NNReal) (hC : F.imaginaryForms.IsEmbedded C),
      (∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) ∧ F.IsConnection A₁ ∧
      (∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y)) ∧
      A - A₁ ∈ W.decayingForms ∧ L = P.sliceDeriv hA hb hC 0)
    {v : ∀ k, (N k).UnitForm} {w : F.TwoForm}
    (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
    (hv : W.IsAtEnds v w) (k : ℕ) :
    ∃ K, IsTame W.formJet W.valueClass W.formSize W.valueSize k K
      (w.dolbeaultPart (((0 : Perturbation F).family Unit).operator () A) - L) := by
  obtain ⟨P, R, A₁, hA, hb, C, hC, hP, hA₁, hA₁B, hd, rfl⟩ := hL
  rw [Family.operator_eq_sliceDeriv hA hb hC rfl ((0 : Perturbation F).family_term ()).symm]
  obtain ⟨K₁, hK₁⟩ :=
    QuaternionBundle.Ends.exists_isTame_complexPart_zero hA₁ hA₁B hA hd hb hC k hw hv
  obtain ⟨K₂, hK₂⟩ := QuaternionBundle.Ends.exists_isTame_dolbeaultPart hw
    (QuaternionBundle.Ends.IsAtEnds.exists_orderSize_le hw hv) hK₁
  obtain ⟨K₃, hK₃⟩ := QuaternionBundle.Ends.exists_isTame_zero hP hA₁ hA₁B hA hd hb hC k
  exact ⟨_, sub_add_sub_cancel (w.dolbeaultPart _) _ _ ▸ hK₂.add hK₃⟩

end FurtherProofs.Orbifold

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {s : W → ℝ}

/-- The standard homotopy as a difference. -/
private theorem standardHomotopy_eq {α : MarkedConnection a.atlas univ X.curve}
    {β : MarkedConnection b.atlas univ X'.curve} {c : MarkedConnection E.atlas univ w₄}
    (u : FrameOneForm E.atlas) : E.standardHomotopy α β c s u =
      deformed.doubled (E.linearised α β c u) -
        E.scaled s (deformed.doubled (E.linearised α β c u) - E.dolbeault c u) := by
  unfold CobordismData.standardHomotopy
  dsimp only
  generalize deformed.doubled (E.linearised α β c u) = v
  generalize E.dolbeault c u = v'
  refine Prod.ext (funext₂ fun i z => ?_) (funext₂ fun i z => ?_)
  · show _ = v.1 i z - s (E.atlas.chart i z) • (v.1 i z - v'.1 i z)
    module
  · show _ = v.2 i z - s (E.atlas.chart i z) • (v.2 i z - v'.2 i z)
    module

variable [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {P : Family m.bundle Unit} {α₁ : {A // α.bundle.IsConnection A}}
  {β₁ : {A // β.bundle.IsConnection A}} {B : {B // c.bundle.IsConnection B}} {k : Fin 1 ⊕ Fin 1 → ℝ}

/-- **The standard homotopy** over the orbifold. -/
theorem IsWeighted.isDeformation_standardHomotopy (hR : IsWeighted m η R) (hη : η ∈ Icc 0 1)
    (hδ : δ = 1) (hP : IsEquation m P) (hS : ∀ e, (S e).IsRegular)
    (hc : ∀ e, (S e).IsCritical ((E.slices α β e).read (E.endForm α β α₁ β₁ e)))
    (hB : (E.bifoldEnds hα hβ).TendsTo B (E.endForm α β α₁ β₁) 1)
    (hτ : m.ends.IsClock (time left right) k) {w : m.bundle.TwoForm}
    (hw : m.IsFormOf E.complexField sliceFields w) :
    Ends.IsDeformation hτ (P.operator () (m.read (B - m.form)))
      (w.dolbeaultPart
        (((0 : Perturbation m.bundle).family Unit).operator () (m.read (B - m.form)))) η R
      hR.formSize hR.valueSize
      (fun r => E.standardHomotopy (α.withForm α₁) (β.withForm β₁) (c.withForm B)
        fun x => endTransition (time left right x + r))
      (fun u => deformed.doubled (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u))
      (E.dolbeault (c.withForm B)) (oneFormEvals E.atlas) := by
  have h1 := m.exists_operator_eq hP.metric_eq hP.isCylindrical B.2 (α := E.endForm α β α₁ β₁)
    (fun | .inl _ => α₁.2 | .inr _ => β₁.2) hc one_pos hB
  refine hR.isDeformation_of_isTame hη hδ hP hS hc hB hτ
    (exists_isTame_dolbeaultPart_zero h1 hw.isSmooth hw.isAtEnds 4) ?_ fun r u =>
      standardHomotopy_eq u
  obtain ⟨T, ρ, A₁, hA, hb, K, hK, hT, hA₁, hA₁B, hd, -⟩ := h1
  exact hR.exists_dolbeault hw (hτ.isExponent.const_mul η)
    (hR.realises_unperturbed hη (hδ ▸ zero_le_one) hτ hS hc hT hA₁ hA₁B B.2 hb hd)

end FarTopology.Excision.CobordismData
