/-
The unperturbed linearised operator of a cobordism over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinearOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrderZero
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedFormulas

/-!
# The unperturbed operator of a cobordism

The operator `-d* + 2 d⁺` of a connection over a cobordism with data of singular instanton homology
acts on weighted Sobolev spaces.  Over the orbifold with its ends it is the linearised equation of
anti-self-duality without a perturbation, with the weight.

## Main results

* `FarTopology.Excision.CobordismData.IsWeighted.realises_unperturbed`: **the operator.**
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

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

/-- **The unperturbed operator** of a connection which tends on the ends to critical connections. -/
theorem IsWeighted.realises_unperturbed (hR : IsWeighted m η R) (hη : η ∈ Icc 0 1) (hδ : 0 ≤ δ)
    {k : κ → ℝ} (hτ : m.ends.IsClock (time left right) k) (hS : ∀ e, (S e).IsRegular)
    {C : ∀ e, (N e).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hC : ∀ e, (S e).IsCritical (C e))
    {P : Perturbation m.bundle} {r : ℝ} {A₁ : Bifold E.atlas → FormSpace}
    (hP : ∀ e, (m.ends.toEnd e).IsSliceTermAfter P.toFun r) (hA₁ : m.bundle.IsConnection A₁)
    (hA₁C : ∀ e t y, r < ε e * t → A₁ ((m.ends.endAt e).map (t, y)) = liftForm (C e y))
    {B : FrameOneForm E.atlas} (hB : c.bundle.IsConnection B)
    (hb : ∃ K, ∀ x, ‖m.read (B - m.form) x‖ ≤ K)
    (hd : m.read (B - m.form) - A₁ ∈ m.ends.decayingForms) :
    R.Realises (fun u => deformed.doubled (linearised.operator E.metric B (fun _ => 0) u))
      (m.bundle.withWeight (hτ.isExponent.const_mul η)
        (((0 : Perturbation m.bundle).family Unit).operator () (m.read (B - m.form)))) := by
  have hA := m.isConnection_read (GaugeAnalysis.isOneForm_sub hB m.isConnection)
  obtain ⟨K, hK⟩ := m.ends.exists_isEmbedded
  have h1 : ((0 : Perturbation m.bundle).family Unit).operator () (m.read (B - m.form)) =
      (0 : Perturbation m.bundle).sliceDeriv hA hb hK 0 := Family.operator_eq_sliceDeriv hA hb hK rfl
        ((0 : Perturbation m.bundle).family_term ()).symm
  have h2 : m.bundle.IsDiracOver (time left right)
      (((0 : Perturbation m.bundle).family Unit).operator () (m.read (B - m.form))) :=
    Family.exists_operator_eq_diracOperator hK rfl (fun _ _ _ _ _ _ => by
      rw [Perturbation.family_term]; rfl) ⟨hA, hb⟩
  rw [h1] at h2 ⊢
  refine hR.realises_sliceDeriv hη hδ hτ hS hC hP hA₁ hA₁C hA hd hb hK
    (QuaternionBundle.Ends.exists_isTame_zero hP hA₁ hA₁C hA hd hb hK 4) h2
    (D₀ := fun u => deformed.doubled (linearised.operator E.metric B (fun _ => 0) u))
    (fun v hv => ?_) fun {u f v} hv hu hf => ext_valueAt fun i z => ?_
  · obtain ⟨y, hy, hy'⟩ := m.exists_operator_eq_deformation hB hv
    simp only [hy]
    refine ⟨⟨isZeroForm_neg y.2.1, isTwoForm_smul (f := fun _ => 2) (fun _ => contDiffOn_const)
      y.2.2.1, fun i z hz μ ν => (selfDual_smul 2 rfl μ ν).trans
        (congrArg ((2 : ℝ) • ·) (y.2.2.2 i z hz μ ν))⟩, fun x => ?_⟩
    refine Eq.trans ?_ ((congrFun hy' x).trans (add_zero _).symm)
    exact congrArg (fun v => m.readValue v x)
      (Prod.ext (neg_neg _) (inv_smul_smul₀ (two_ne_zero (α := ℝ)) _))
  · refine tendsto_nhds_unique ?_ (hf i z)
    exact ((continuous_id.prodMap (continuous_const_smul (2 : ℝ))).tendsto _).comp
      (tendsto_operator (g := E.metric) hv hu B i z)

end FarTopology.Excision.CobordismData
