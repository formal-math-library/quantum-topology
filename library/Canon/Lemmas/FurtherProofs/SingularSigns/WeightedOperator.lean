/-
The linearised operator of a cobordism of singular instanton homology over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BifoldOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsDirac
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedFormulas

/-!
# The linearised operator of a cobordism

The linearised operator of a cobordism with data of singular instanton homology acts on weighted
Sobolev spaces.  Over the orbifold with its ends it is the linearised equation of anti-self-duality
with the weight.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.realises_linearised`: **the operator.**
-/

open scoped Manifold ContDiff Topology NNReal Quaternion
open Set Filter MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm toForm_imaginaryPart)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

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
  {P : Family m.bundle Unit} {α₁ : {A // α.bundle.IsConnection A}}
  {β₁ : {A // β.bundle.IsConnection A}} {B : {B // c.bundle.IsConnection B}} {k : Fin 1 ⊕ Fin 1 → ℝ}

/-- The extension of the operator by continuity, with its self-dual summand doubled. -/
private theorem doubled_linearised_eq {T : Perturbation m.bundle} (hδ : δ = 1)
    (hB : (E.bifoldEnds hα hβ).TendsTo B (E.endForm α β α₁ β₁) 1)
    (hT : m.IsTermOf T.toFun (E.endTerm α β)) {u : FrameOneForm E.atlas}
    {f : FrameZeroForm E.atlas × FrameTwoForm E.atlas} {v : ℕ → FrameOneForm E.atlas}
    (hv : ∀ n, c.bundle.IsOneForm (v n)) (hvu : TendsToC1 v u)
    (hf : ∀ i z, Tendsto (fun n => valueAt (deformed.doubled
      (linearised.operator E.metric B (E.perturb α β c) (v n))) i z) atTop (𝓝 (valueAt f i z))) :
    deformed.doubled (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u) = f := by
  have h1 (i z) : Tendsto (fun n => valueAt (linearised.operator E.metric B (E.perturb α β c) (v n))
      i z) atTop (𝓝 (valueAt (f.1, (2 : ℝ)⁻¹ • f.2) i z)) := by
    have h2 := ((continuous_id.prodMap (continuous_const_smul (2 : ℝ)⁻¹)).tendsto _).comp (hf i z)
    refine h2.congr fun n => ?_
    exact Prod.ext rfl (inv_smul_smul₀ (two_ne_zero (α := ℝ)) _)
  have h2 : E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u =
      (f.1, (2 : ℝ)⁻¹ • f.2) := by
    unfold linearised
    rw [E.perturb_withForm hα hβ hB]
    refine extendForms_eq ⟨v, hv, hvu, h1⟩ fun v' ⟨φ, hφ, hφu, hv'⟩ => ext_valueAt fun i z => ?_
    have h3 := (h1 i z).sub (tendsto_operator_sub hδ hT B.2 hv hφ hvu hφu i z)
    simp only [sub_sub_cancel, sub_zero] at h3
    exact tendsto_nhds_unique (hv' i z) h3
  rw [h2]
  exact Prod.ext rfl (smul_inv_smul₀ two_ne_zero _)

section Smooth

variable {T : Perturbation m.bundle} (hδ : δ = 1) (hT : m.IsTermOf T.toFun (E.endTerm α β))
  {v : FrameOneForm E.atlas} (hv : c.bundle.IsOneForm v)
include hδ hT hv

/-- The values of the operator with its self-dual summand doubled are self-dual. -/
private theorem doubled_operator_mem :
    let f := deformed.doubled (linearised.operator E.metric B (E.perturb α β c) v)
    c.bundle.IsZeroForm f.1 ∧ c.bundle.IsTwoForm f.2 ∧
      ∀ i, ∀ z ∈ E.atlas.domain i, ∀ μ ν, selfDual E.metric f.2 i z μ ν = f.2 i z μ ν := by
  obtain ⟨h1, h2, h3⟩ := operator_mem hδ hT B.2 hv
  exact ⟨h1, isTwoForm_smul (f := fun _ => 2) (fun _ => contDiffOn_const) h2, fun i z hz μ ν =>
    (selfDual_smul 2 rfl μ ν).trans (congrArg ((2 : ℝ) • ·) (h3 i z hz μ ν))⟩

/-- They are the values of the linearised equation over the orbifold. -/
private theorem readValue_doubled_operator (x : Bifold E.atlas) :
    let f := deformed.doubled (linearised.operator E.metric B (E.perturb α β c) v)
    m.readValue (-f.1, (2 : ℝ)⁻¹ • f.2) x =
      m.bundle.deformation (m.read (B - m.form)) (m.read v) x +
        T.deriv (m.read (B - m.form)) (m.read v) x := by
  refine Eq.trans ?_ (readValue_operator hδ hT B.2 hv x)
  exact congrArg (fun γ => m.readValue (_, γ) x) (inv_smul_smul₀ (two_ne_zero (α := ℝ)) _)

end Smooth

/-- **The linearised operator** is the linearised equation over the orbifold, with the weight. -/
theorem IsWeighted.realises_linearised (hR : IsWeighted m η R) (hη : η ∈ Icc 0 1) (hδ : δ = 1)
    (hP : IsEquation m P) (hS : ∀ e, (S e).IsRegular)
    (hc : ∀ e, (S e).IsCritical ((E.slices α β e).read (E.endForm α β α₁ β₁ e)))
    (hB : (E.bifoldEnds hα hβ).TendsTo B (E.endForm α β α₁ β₁) 1)
    (hτ : m.ends.IsClock (time left right) k) :
    R.Realises (fun u => deformed.doubled
        (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u))
      (m.bundle.withWeight (hτ.isExponent.const_mul η)
        (P.operator () (m.read (B - m.form)))) := by
  have hδ0 : 0 ≤ δ := hδ ▸ zero_le_one
  have h0 (e : Fin 1 ⊕ Fin 1) :
      (E.slices α β e).bundle.IsConnection (E.endForm α β α₁ β₁ e) := by
    rcases e with i | i
    exacts [α₁.2, β₁.2]
  obtain ⟨Q, r, A₁, hA, hb, K, hK, hQ, hA₁, hA₁B, hd, hL⟩ :=
    m.exists_operator_eq hP.metric_eq hP.isCylindrical B.2 h0 hc one_pos hB
  obtain ⟨T, -, hT, -⟩ := P.exists_perturbation ()
  have h1 := m.isDiracOver_operator hτ hδ0 hP.metric_eq hP.isTermOf ⟨hA, hb⟩
  have h2 : m.IsTermOf T.toFun (E.endTerm α β) := hT ▸ hP.isTermOf
  have h3 := Family.operator_eq_sliceDeriv hA hb hK hP.metric_eq hT
  rw [h3] at h1 hL ⊢
  refine hR.realises_sliceDeriv hη hδ0 hτ hS hc hQ hA₁ hA₁B hA hd hb hK ⟨0, fun u => ⟨0, ?_, ?_⟩⟩ h1
    (fun v hv => ⟨doubled_operator_mem hδ h2 hv, readValue_doubled_operator hδ h2 hv⟩)
      (doubled_linearised_eq hδ hB h2)
  · rw [hL, sub_self, map_zero, zero_apply]
  · simp

end FarTopology.Excision.CobordismData
