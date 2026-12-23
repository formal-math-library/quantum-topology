/-
The operators which compare orientations over a cobordism of singular instanton homology.
-/
import Canon.Lemmas.TopologicalTheories.Excision.WeightedProducts
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReadBordism
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TameDeformation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedDeformation
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedEvaluations
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedStructures

/-!
# Operators which change along the time over a cobordism

The linearised operator of a cobordism with data of singular instanton homology changes along the
time to another operator, which differs from it by a term of order zero.  Over the orbifold with its
ends this is a deformation of the linearised equation.  All these operators gain one derivative,
with one bound.

## Main definition

* `FarTopology.Excision.CobordismData.scaled`: pairs of sections and two-forms times a function.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.isDeformation`: **the operators.**
-/

open scoped Manifold ContDiff
open Filter Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.QuaternionBundle (Ends)
open SingularInstanton (endTransition)

noncomputable section

/-- The values of a map which changes to another one. -/
private theorem FloerAnalysis.Orientation.Realisation.Realises.exists_homotopy {U T : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
    {D D' : U → T} {L C : W →L[ℝ] E} (h : R.Realises D L) {S : T → T} {s : E →L[ℝ] E}
    (hS : ∀ f : T0, ∃ g : T0, (g : T) = S f ∧ R.tgt g = s (R.tgt f)) {u : U0}
    (hu : ∃ v : T0, (v : T) = D' u ∧ R.tgt v = C (R.emb u)) :
    ∃ v : T0, (v : T) = D u - S (D u - D' u) ∧ R.tgt v = (L - s ∘L (L - C)) (R.emb u) := by
  obtain ⟨v, hv, hv'⟩ := hu
  obtain ⟨g, hg, hg'⟩ := hS (⟨_, h.mapsTo u⟩ - v)
  refine ⟨⟨_, h.mapsTo u⟩ - g, ?_, ?_⟩
  · rw [Submodule.coe_sub, hg, Submodule.coe_sub, hv]
  · rw [map_sub, hg', map_sub, ← h.comm, hv']
    rfl

/-- The values of the complex linear part of a map. -/
private theorem FloerAnalysis.Orientation.Realisation.Realises.exists_complexPart {U T : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
    {D : U → T} {L : W →L[ℝ] E} (h : R.Realises D L) {I : U → U} {J : T → T} {j : W →L[ℝ] W}
    {j' : E →L[ℝ] E} (hI : ∀ u : U0, ∃ v : U0, (v : U) = I u ∧ R.emb v = j (R.emb u))
    (hJ : ∀ f : T0, ∃ g : T0, (g : T) = J f ∧ R.tgt g = j' (R.tgt f)) (u : U0) :
    ∃ v : T0, (v : T) = (2 : ℝ)⁻¹ • D u - (2 : ℝ)⁻¹ • J (D (I u)) ∧
      R.tgt v = FurtherProofs.PropertyP.complexPart j j' L (R.emb u) := by
  obtain ⟨v, hv, hv'⟩ := hI u
  obtain ⟨g, hg, hg'⟩ := hJ ⟨_, h.mapsTo v⟩
  refine ⟨(2 : ℝ)⁻¹ • (⟨_, h.mapsTo u⟩ - g), ?_, ?_⟩
  · rw [← hv, ← smul_sub, Submodule.coe_smul, Submodule.coe_sub, hg]
  · rw [map_smul, map_sub, hg', ← h.comm, ← h.comm, hv']
    rfl

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {s : W → ℝ}

/-- Pairs of sections and two-forms over the charts times a function. -/
def scaled (E : CobordismData a b left right S₄ w₄ φ₄) (s : W → ℝ)
    (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) :
    FrameZeroForm E.atlas × FrameTwoForm E.atlas :=
  (fun i z => s (E.atlas.chart i z) • v.1 i z, fun i z => s (E.atlas.chart i z) • v.2 i z)

private theorem deformed_eq {α : MarkedConnection a.atlas univ X.curve}
    {β : MarkedConnection b.atlas univ X'.curve} {c : MarkedConnection E.atlas univ w₄}
    (u : FrameOneForm E.atlas) : E.deformed α β c s u =
      deformed.doubled (E.linearised α β c u) - E.scaled s
        (deformed.doubled (E.linearised α β c u) - E.deformed α β c (fun _ => 1) u) := by
  rw [GaugeAnalysis.ComplexCobordism.deformed_one]
  unfold CobordismData.deformed
  dsimp only
  generalize deformed.doubled (E.linearised α β c u) = v
  generalize E.complexField.valueI
    (deformed.doubled (E.linearised α β c (E.complexField.oneFormI u))) = v'
  refine Prod.ext (funext₂ fun i z => ?_) (funext₂ fun i z => funext₂ fun μ ν => ?_)
  · show _ = v.1 i z - s (E.atlas.chart i z) • (v.1 i z - ((2 : ℝ)⁻¹ • v.1 i z -
      (2 : ℝ)⁻¹ • v'.1 i z))
    module
  · show _ = v.2 i z μ ν - s (E.atlas.chart i z) • (v.2 i z μ ν - ((2 : ℝ)⁻¹ • v.2 i z μ ν -
      (2 : ℝ)⁻¹ • v'.2 i z μ ν))
    module

/-- The transition is constant far out on the ends. -/
private theorem exists_endTransition_eq (E : CobordismData a b left right S₄ w₄ φ₄) (q : ℝ) :
    ∃ ρ : ℝ, (∀ t < -1, ρ < |t| → ∀ y, endTransition (time left right (left (t, y)) + q) = 1) ∧
      ∀ t > 1, ρ < |t| → ∀ y, endTransition (time left right (right (t, y)) + q) = 0 := by
  refine ⟨|q| + 2, fun t ht hρ y => ?_, fun t ht hρ y => ?_⟩
  · rw [abs_of_neg (show t < 0 by linarith)] at hρ
    rw [time_left E.isEndPair.1 E.leftEnd.injOn (by linarith [abs_nonneg q]) y, endTransition]
    exact Real.smoothTransition.one_of_one_le (by linarith [le_abs_self q])
  · rw [abs_of_pos (show 0 < t by linarith)] at hρ
    rw [time_right E.isEndPair.1 E.rightEnd.injOn (by linarith [abs_nonneg q]) y, endTransition]
    exact Real.smoothTransition.zero_of_nonpos (by linarith [neg_abs_le q])

variable [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}

omit [MeasurableSpace W] [BorelSpace W] in
/-- Functions times pairs over the orbifold. -/
private theorem readPair_scaled (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas)
    (x : Bifold E.atlas) : m.readPair (E.scaled s v) x = s x • m.readPair v x := by
  obtain ⟨i, z, rfl, h⟩ := m.exists_readValue_eq_zero x
  rw [← sub_eq_zero]
  have h1 := m.readValueMap.map_sub (-(E.scaled s v).1, (2 : ℝ)⁻¹ • (E.scaled s v).2)
    (s (E.atlas.chart i z) • (-v.1, (2 : ℝ)⁻¹ • v.2))
  rw [map_smul] at h1
  refine (congrFun h1 _).symm.trans (h _ ?_ (funext₂ fun μ ν => ?_))
  · show -(s (E.atlas.chart i z) • v.1 i z) - s (E.atlas.chart i z) • -v.1 i z = 0
    module
  · show (2 : ℝ)⁻¹ • s (E.atlas.chart i z) • v.2 i z μ ν -
      s (E.atlas.chart i z) • (2 : ℝ)⁻¹ • v.2 i z μ ν = 0
    module

variable {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {w : m.bundle.TwoForm}

/-- Functions times pairs in the weighted space. -/
theorem IsWeighted.exists_scaled (hR : IsWeighted m η R) (hs : m.frame.IsBoundedCutoff s)
    {r c₁ c₂ : ℝ} (h₁ : ∀ t < -1, r < |t| → ∀ y, s (left (t, y)) = c₁)
    (h₂ : ∀ t > 1, r < |t| → ∀ y, s (right (t, y)) = c₂) (v : V) : ∃ g : V,
      (g : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = E.scaled s v ∧
        R.tgt g = lpSmul (ImaginaryForm 4) hs (R.tgt v) := by
  have h0 : (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) ∈ E.values c η :=
    hR.coe_right ▸ v.2
  have h1 := smul_mem_weightedValues (contDiffOn_comp_chart hs.contMDiff) h₁ h₂ h0
  change E.scaled s v ∈ E.values c η at h1
  rw [← hR.coe_right] at h1
  refine ⟨⟨_, h1⟩, rfl, Lp.ext ?_⟩
  filter_upwards [hR.tgt_ae_eq ⟨_, h1⟩, hR.tgt_ae_eq v, coeFn_lpSmul hs (R.tgt v)] with x h2 h3 h4
  rw [h2, h4, h3]
  refine (congrArg (fun a => Real.exp (η * time left right x) • imaginaryPart a)
    (readPair_scaled v.1 x)).trans ?_
  rw [map_smul, smul_comm]
  rfl

variable {L C : m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume}
  {A₁ : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}

/-- Operators which change along a function which is constant far out on the ends. -/
private theorem IsWeighted.exists_homotopy (hR : IsWeighted m η R)
    {D : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    {f : Bifold E.atlas → ℝ} {hf : m.frame.IsExponent f}
    (hD : R.Realises D (m.bundle.withWeight hf L)) {u : U}
    (hu : ∃ v : V, (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = A₁ u ∧
      R.tgt v = m.bundle.withWeight hf C (R.emb u)) (hs : m.frame.IsBoundedCutoff s)
    {r c₁ c₂ : ℝ} (h₁ : ∀ t < -1, r < |t| → ∀ y, s (left (t, y)) = c₁)
    (h₂ : ∀ t > 1, r < |t| → ∀ y, s (right (t, y)) = c₂) :
    ∃ v : V, (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) =
      D u - E.scaled s (D u - A₁ u) ∧
        R.tgt v = m.bundle.withWeight hf (m.bundle.switch hs L C) (R.emb u) := by
  obtain ⟨v, hv, hv'⟩ := hD.exists_homotopy (hR.exists_scaled hs h₁ h₂) hu
  exact ⟨v, hv, hv'.trans (DFunLike.congr_fun (QuaternionBundle.switch_withWeight hf hs L C) _)⟩

/-- **The gain** of operators which differ by a bounded term of order zero. -/
private theorem IsWeighted.exists_formSize_le (hR : IsWeighted m η R)
    (hL : IsGaining m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize L)
    (K : NNReal) : ∃ G : NNReal,
      ∀ L' : m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume,
        IsTame m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize 4 K (L' - L) →
          (∀ x (f : V), L' x = R.tgt f → ∃ u, R.emb u = x) ∧
            ∀ u (f : V), L' (R.emb u) = R.tgt f →
              hR.formSize u ≤ G * (‖R.emb u‖ + hR.valueSize f) := by
  obtain ⟨G, hG⟩ := hL.exists_limitSize_le 4 K
  refine ⟨G, fun L' hL' => ?_⟩
  have h1 := hG _ hL'
  simp only [add_sub_cancel] at h1
  have h2 (f : V) : R.tgt f ∈ limitSpace m.ends.valueClass (m.ends.valueSize 4) :=
    hR.range_tgt ▸ R.tgt.mem_range_self f
  refine ⟨fun x f hx => ?_, fun u f hx => ?_⟩
  · obtain ⟨h3, -⟩ := h1 x (hx ▸ h2 f)
    rwa [← hR.range_emb] at h3
  · obtain ⟨h3, h4⟩ := h1 (R.emb u) (hx ▸ h2 f)
    simp only [hx] at h4
    exact h4

variable {P : Family m.bundle Unit} {α₁ : {A // α.bundle.IsConnection A}}
  {β₁ : {A // β.bundle.IsConnection A}} {B : {B // c.bundle.IsConnection B}} {k : Fin 1 ⊕ Fin 1 → ℝ}

variable (hR : IsWeighted m η R) (hη : η ∈ Icc 0 1) (hδ : δ = 1) (hP : IsEquation m P)
  (hS : ∀ e, (S e).IsRegular)
  (hc : ∀ e, (S e).IsCritical ((E.slices α β e).read (E.endForm α β α₁ β₁ e)))
  (hB : (E.bifoldEnds hα hβ).TendsTo B (E.endForm α β α₁ β₁) 1)
  (hτ : m.ends.IsClock (time left right) k)
include hη hδ hP hS hc hB

/-- **Operators which change along the time** from the linearised operator to an operator which
differs from it by a term of order zero. -/
theorem IsWeighted.isDeformation_of_isTame
    (hC : ∃ K, IsTame m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize 4 K
      (C - P.operator () (m.read (B - m.form))))
    (hA₁ : ∀ u : U, ∃ f : V, (f : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = A₁ u ∧
      R.tgt f = m.bundle.withWeight (hτ.isExponent.const_mul η) C (R.emb u))
    {A : ℝ → FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hA : ∀ r u, A r u =
      deformed.doubled (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u) -
        E.scaled (fun x => endTransition (time left right x + r))
          (deformed.doubled (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u) -
            A₁ u)) :
    Ends.IsDeformation hτ (P.operator () (m.read (B - m.form))) C η R hR.formSize hR.valueSize A
      (fun u => deformed.doubled (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u)) A₁
      (oneFormEvals E.atlas) := by
  have h0 := hR.realises_linearised hη hδ hP hS hc hB hτ
  obtain ⟨K, hK⟩ := hC
  obtain ⟨K₀, hK₀⟩ := hτ.exists_isTame_withWeight 4
  obtain ⟨K₁, hK₁⟩ := hτ.exists_isTame_switch hK
  obtain ⟨Q, ρ, A₂, hA₂, hb, K', hK', hQ, hA₂', hA₂B, hd, h⟩ := m.exists_operator_eq hP.metric_eq
    hP.isCylindrical B.2 (α := E.endForm α β α₁ β₁) (fun | .inl _ => α₁.2 | .inr _ => β₁.2) hc
    one_pos hB
  have hg := Ends.isGaining hS hQ hc hA₂' hA₂B hA₂ hd hb hK'
  rw [← h] at hg
  obtain ⟨G, hG⟩ := hR.exists_formSize_le hg K₁
  obtain ⟨G₀, hG₀⟩ := hR.exists_formSize_le hg (K₀ + K)
  have hr (r : ℝ) : R.Realises (A r) (m.bundle.withWeight (hτ.isExponent.const_mul η)
      (m.bundle.switch (hτ.isBoundedCutoff r) (P.operator () (m.read (B - m.form))) C)) := by
    obtain ⟨ρ, h₁, h₂⟩ := E.exists_endTransition_eq r
    refine Realisation.realises_of_exists (fun u => ?_) (hG _ (hK₁ η hη r)).1
    rw [hA r u]
    exact hR.exists_homotopy h0 (hA₁ u) (hτ.isBoundedCutoff r) h₁ h₂
  exact {
    realises := hr
    realises_left := h0
    realises_right := Realisation.realises_of_exists hA₁
      (hG₀ _ (sub_add_sub_cancel _ C _ ▸ (hK₀ η hη C).add hK)).1
    exists_le := ⟨G, fun r u f hf => (hG _ (hK₁ η hη r)).2 u f
      (((hr r).comm u).trans (congrArg R.tgt (Subtype.ext hf)))⟩
    isLinearMap := fun hq => ((isLinearMap_oneFormEvals hq).mk' _ ∘ₗ U.subtype).isLinear
    exists_abs_le := fun hq e _ hd => hR.exists_abs_le_cut (by linarith) hτ.contMDiff hq e hd
    eq_zero := fun u h => Subtype.ext (eq_zero_of_oneFormEvals (hR.coe_left.subset u.2) h) }

/-- **The deformation to the complex linear part.** -/
theorem IsWeighted.isDeformation {w : m.bundle.TwoForm}
    (hw : m.IsFormOf E.complexField sliceFields w) :
    Ends.IsDeformation hτ (P.operator () (m.read (B - m.form)))
      (w.complexPart (P.operator () (m.read (B - m.form)))) η R hR.formSize hR.valueSize
      (fun r => E.deformed (α.withForm α₁) (β.withForm β₁) (c.withForm B)
        fun x => endTransition (time left right x + r))
      (fun u => deformed.doubled (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u))
      (E.deformed (α.withForm α₁) (β.withForm β₁) (c.withForm B) fun _ => 1)
      (oneFormEvals E.atlas) := by
  refine hR.isDeformation_of_isTame hη hδ hP hS hc hB hτ ?_ (fun u => ?_) fun r u =>
    deformed_eq u
  · obtain ⟨Q, ρ, A₂, hA₂, hb, K', hK', hQ, hA₂', hA₂B, hd, h⟩ := m.exists_operator_eq hP.metric_eq
      hP.isCylindrical B.2 (α := E.endForm α β α₁ β₁) (fun | .inl _ => α₁.2 | .inr _ => β₁.2) hc
      one_pos hB
    rw [h]
    exact Ends.exists_isTame_complexPart hQ hA₂' hA₂B hA₂ hd hb hK' 4 hw.isSmooth hw.isAtEnds
  · obtain ⟨v, hv, hv'⟩ := (hR.realises_linearised hη hδ hP hS hc hB hτ).exists_complexPart
      (hR.exists_oneFormI hw) (hR.exists_valueI hw) u
    refine ⟨v, hv.trans (GaugeAnalysis.ComplexCobordism.deformed_one E _ _ _ _).symm, hv'.trans ?_⟩
    exact DFunLike.congr_fun (w.complexPart_withWeight (hτ.isExponent.const_mul η) _) _

end FarTopology.Excision.CobordismData
