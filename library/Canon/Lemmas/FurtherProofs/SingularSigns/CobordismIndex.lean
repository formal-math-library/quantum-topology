/-
The index of instantons over a cobordism of singular instanton homology.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DoubledFraming
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsDirac
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedEquation
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismClock
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedEvaluations
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedExistence
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedOperator

/-!
# The index over a cobordism

The index and the regularity of an instanton over a cobordism with data of singular instanton
homology are those of the linearised problem over the orbifold with its ends.

## Main results

* `FarTopology.Excision.CobordismData.hasIndex_withForm_iff`: **the index.**
* `FarTopology.Excision.CobordismData.isRegular_withForm_iff`: **regular instantons.**
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Filter Function MeasureTheory Set InstantonWeb
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (Border IsLinearOn)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Realisation U0 T0 Q0 W E}
  {D : U → T} {L : W →L[ℝ] E}

/-- An operator which is realised after an isomorphism of the right-hand sides is realised. -/
private theorem Realises.exists_realises {e : T ≃ₗ[ℝ] T} (h : R.Realises (fun u => e (D u)) L)
    (he : T0.map (e : T →ₗ[ℝ] T) = T0) : ∃ R' : Realisation U0 T0 Q0 W E, R'.Realises D L := by
  let e' : T0 ≃ₗ[ℝ] T0 := e.ofSubmodules T0 T0 he
  have hm (u : U0) : D u ∈ T0 := by
    obtain ⟨f, hf, hfu⟩ := he.ge (h.mapsTo u)
    rwa [← e.injective hfu]
  refine ⟨{
    emb := R.emb
    tgt := R.tgt ∘ₗ e'
    emb_injective := R.emb_injective
    tgt_injective := R.tgt_injective.comp e'.injective
    denseRange_tgt := by
      refine R.denseRange_tgt.mono ?_
      rintro _ ⟨f, rfl⟩
      exact ⟨e'.symm f, congrArg R.tgt (e'.apply_symm_apply f)⟩
    exists_form := R.exists_form
    forms_separate := R.forms_separate }, ⟨?_, ?_⟩, hm, fun u => h.comm u, fun w f hw => ?_⟩
  · exact fun u v => e.injective ((h.isLinearMap.map_add u v).trans (map_add e _ _).symm)
  · exact fun c u => e.injective ((h.isLinearMap.map_smul c u).trans (map_smul e _ _).symm)
  · exact h.regular w (e' f) hw

/-- The operator `D` is linear, it has framings, all of them have the index `i`, and there are some
without vectors if and only if `p` holds. -/
private structure HasFramings (D : U → T) (U₀ : Set U) (T₀ : Set T) (Q₁ : Set (U → ℝ)) (i : ℤ)
    (p : Prop) : Prop where
  isLinearOn : IsLinearOn D U₀ T₀
  exists_isFraming : ∃ f : Border U T, f.IsFraming D U₀ T₀ Q₁ ∧ (p → f.m = 0)
  index_eq (f : Border U T) : f.IsFraming D U₀ T₀ Q₁ → i = (f.n : ℤ) - f.m
  of_isFraming (f : Border U T) : f.IsFraming D U₀ T₀ Q₁ → f.m = 0 → p

private theorem Realises.hasFramings [CompleteSpace W] [CompleteSpace E] {Q₁ : Set (U → ℝ)}
    {e : T ≃ₗ[ℝ] T} (h : R.Realises (fun u => e (D u)) L) (he : T0.map (e : T →ₗ[ℝ] T) = T0)
    (hL : L.IsFredholm) (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ q)
    (hs : ∀ u ∈ U0, (∀ q ∈ Q₁, q u = 0) → u = 0) :
    HasFramings D U0 T0 Q₁ L.toLinearMap.index (Surjective L) := by
  obtain ⟨R', h1⟩ := h.exists_realises he
  obtain ⟨f, hf, hf'⟩ := h1.exists_isFraming hL (Q₁ := Q₁) (fun q hq =>
    ⟨fun u v => (hQ₁ q hq).map_add u v, fun r u => (hQ₁ q hq).map_smul r u⟩) fun u hu =>
      Subtype.ext (hs u u.2 hu)
  exact ⟨⟨⟨U0, rfl, h1.isLinearMap⟩, T0, rfl⟩, ⟨f, hf, hf'⟩, fun f hf => h1.index_eq hL hf,
    fun f hf => h1.surjective_of_isFraming hL hf⟩

end FloerAnalysis.Orientation.Realisation

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- The linearised equation at a connection with non-degenerate limits is a Fredholm operator, and
small weights change neither its index nor whether it is onto. -/
private theorem isFredholm_and_eventually {A : M → FormSpace}
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : ∃ (P : Perturbation F) (R : ℝ) (A₁ : M → FormSpace) (hA : F.IsConnection A)
      (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (C : ℝ≥0) (hC : F.imaginaryForms.IsEmbedded C),
      (∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) ∧ F.IsConnection A₁ ∧
      (∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y)) ∧
      A - A₁ ∈ W.decayingForms ∧ L = P.sliceDeriv hA hb hC 0)
    (hN : ∀ k, (N k).term.IsRegular) (hB : ∀ k, (N k).term.IsCritical (B k)) {τ : M → ℝ} {c : κ → ℝ}
    (hτ : W.IsClock τ c) (hL : F.IsDiracOver τ L) : L.IsFredholm ∧ ∀ᶠ δ in 𝓝 (0 : ℝ),
      (F.withWeight (hτ.isExponent.const_mul δ) L).IsFredholm ∧
      (F.withWeight (hτ.isExponent.const_mul δ) L).toLinearMap.index = L.toLinearMap.index ∧
      (Surjective (F.withWeight (hτ.isExponent.const_mul δ) L) ↔ Surjective L) := by
  obtain ⟨P, R, A₁, hA, hb, C, hC, hP, hA₁, hA₁B, hd, rfl⟩ := h
  exact ⟨(exists_kernel_cokernel hN hP hB hA₁ hA₁B hA hd hb hC).1,
    eventually_withWeight hN hP hB hA₁ hA₁B hA hd hb hC hτ hL⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends

namespace FarTopology.Excision

open FloerAnalysis.Orientation.Realisation

section Evaluations

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄}

/-- Evaluations at points are linear. -/
private theorem isLinearMap_of_mem_oneFormEvals {q : FrameOneForm A → ℝ} (hq : q ∈ oneFormEvals A) :
    IsLinearMap ℝ q := by
  obtain ⟨i, z, b, -, rfl⟩ := hq
  exact ⟨fun u v => by simp [GaugeAnalysis.innerEnd_add_left, Finset.sum_add_distrib],
    fun c u => by simp [GaugeAnalysis.innerEnd_smul_left, Finset.mul_sum]⟩

variable (A) in
/-- Pairs of a section and a two-form with the two-form doubled. -/
private def doubling :
    (FrameZeroForm A × FrameTwoForm A) ≃ₗ[ℝ] FrameZeroForm A × FrameTwoForm A :=
  (LinearEquiv.refl ℝ (FrameZeroForm A)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ (FrameTwoForm A) (2 : ℝ) two_ne_zero)

end Evaluations

namespace CobordismData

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
  {P : Family m.bundle Unit} {α₁ : {A // α.bundle.IsConnection A}}
  {β₁ : {A // β.bundle.IsConnection A}} {B : {B // c.bundle.IsConnection B}}
  (hδ : δ = 1) (hP : IsEquation m P) (hS : ∀ e, (S e).IsRegular)
  (hc : ∀ e, (S e).IsCritical ((E.slices α β e).read (E.endForm α β α₁ β₁ e)))
  (hB : (E.bifoldEnds hα hβ).TendsTo B (E.endForm α β α₁ β₁) 1)
include hδ hP hS hc hB

omit hδ hS in
/-- The linearised problem without parameters is the linearised equation. -/
private theorem exists_isLinearization (hF : (P.operator () (m.read (B - m.form))).IsFredholm) :
    ∃ L, (P.problem fun _ _ => ()).IsLinearization ((), m.read (B - m.form)) L ∧ L.IsFredholm ∧
      L.toLinearMap.index = (P.operator () (m.read (B - m.form))).toLinearMap.index ∧
        (Surjective L ↔ Surjective (P.operator () (m.read (B - m.form)))) := by
  have hα₁ : ∀ e, (E.slices α β e).bundle.IsConnection (E.endForm α β α₁ β₁ e)
    | .inl _ => α₁.2
    | .inr _ => β₁.2
  obtain ⟨T, R, A₁, hA, hb, C, hC, -⟩ :=
    m.exists_operator_eq hP.metric_eq hP.isCylindrical B.2 hα₁ hc zero_lt_one hB
  obtain ⟨L, hL, h⟩ := P.exists_operator_eq () (A := m.read (B - m.form)) ⟨hA, hb⟩ hC
  obtain ⟨h1, h2⟩ := FurtherProofs.InstantonKnot.isFredholm_of_fst_comp_inr hF fun J => (h J).symm
  refine ⟨L, hL, h1, h2.trans (add_sub_cancel_right _ _), fun h3 f => ?_, fun h3 f => ?_⟩
  · obtain ⟨J, hJ⟩ := h3 (f, ())
    exact ⟨J.2, (h J.2).trans (congrArg Prod.fst hJ)⟩
  · obtain ⟨J, hJ⟩ := h3 f.1
    exact ⟨((), J), Prod.ext ((h J).symm.trans hJ) rfl⟩

/-- The operator with a weight has the framings of that over the orbifold. -/
private theorem hasFramings {k : Fin 1 ⊕ Fin 1 → ℝ} (hτ : m.ends.IsClock (time left right) k)
    {η : ℝ} (hη : η ∈ Icc 0 1) (hL : (m.bundle.withWeight (hτ.isExponent.const_mul η)
      (P.operator () (m.read (B - m.form)))).IsFredholm) :
    HasFramings (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B)) (E.variations c η)
      (E.values c η) (oneFormEvals E.atlas) (m.bundle.withWeight (hτ.isExponent.const_mul η)
        (P.operator () (m.read (B - m.form)))).toLinearMap.index
          (Surjective (m.bundle.withWeight (hτ.isExponent.const_mul η)
            (P.operator () (m.read (B - m.form))))) := by
  obtain ⟨U, V, Q, R, hR⟩ := exists_isWeighted (m := m) (areEnds_bifoldEnds hα hβ) (by linarith)
    hτ.contMDiff η
  have hV {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas} (hv : v ∈ V) (r : ℝ) :
      (v.1, r • v.2) ∈ V :=
    hR.coe_right.ge (scaled_mem_weightedValues (hR.coe_right.le hv) r)
  have h1 : V.map (doubling E.atlas : _ →ₗ[ℝ] _) = V := le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun v hv => hV hv 2) fun v hv =>
      ⟨(v.1, (2 : ℝ)⁻¹ • v.2), hV hv _, Prod.ext rfl (smul_inv_smul₀ (two_ne_zero' ℝ) v.2)⟩
  rw [← hR.coe_left, ← hR.coe_right]
  exact Realises.hasFramings (hR.realises_linearised hη hδ hP hS hc hB hτ) h1 hL
    (fun q hq => isLinearMap_of_mem_oneFormEvals hq)
    fun u hu => eq_zero_of_oneFormEvals (hR.coe_left.le hu)

/-- The linearised equation over the orbifold is a Fredholm operator.  With small weights the
operator over the cobordism has its framings. -/
private theorem eventually_hasFramings : (P.operator () (m.read (B - m.form))).IsFredholm ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ), HasFramings (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B))
      (E.variations c η) (E.values c η) (oneFormEvals E.atlas)
        (P.operator () (m.read (B - m.form))).toLinearMap.index
          (Surjective (P.operator () (m.read (B - m.form)))) := by
  have hα₁ : ∀ e, (E.slices α β e).bundle.IsConnection (E.endForm α β α₁ β₁ e)
    | .inl _ => α₁.2
    | .inr _ => β₁.2
  have hτ := isClock_time m hδ.ge
  have h0 := m.exists_operator_eq hP.metric_eq hP.isCylindrical B.2 hα₁ hc zero_lt_one hB
  have hD := m.isDiracOver_operator hτ (zero_le_one.trans hδ.ge) hP.metric_eq hP.isTermOf
    (a := m.read (B - m.form)) (let ⟨_, _, _, hA, hb, _⟩ := h0; ⟨hA, hb⟩)
  obtain ⟨hF, hw⟩ := QuaternionBundle.Ends.isFredholm_and_eventually h0 hS hc hτ hD
  refine ⟨hF, ?_⟩
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT one_pos] with η ⟨h1, h2, h3⟩ hη
  have h4 := hasFramings hδ hP hS hc hB hτ (Ioo_subset_Icc_self hη) h1
  rwa [h2, h3] at h4

/-- **The index** over the cobordism and over the orbifold. -/
theorem hasIndex_withForm_iff {d : ℤ} :
    E.HasIndex (α.withForm α₁) (β.withForm β₁) (c.withForm B) d ↔
      (P.problem fun _ _ => ()).HasDimension ((), m.read (B - m.form)) d := by
  obtain ⟨hF, h⟩ := eventually_hasFramings hδ hP hS hc hB
  obtain ⟨L, hL, hLF, hLi, -⟩ := exists_isLinearization hP hc hB hF
  refine Iff.trans ⟨fun h1 => ?_, fun h1 => h.mono fun η h2 => ?_⟩
    (show (P.operator () (m.read (B - m.form))).toLinearMap.index = d ↔ _ from
      ⟨fun h => ⟨L, hL, hLF, hLi.trans h⟩, fun ⟨L', hL', _, h⟩ => hLi.symm.trans (hL.eq hL' ▸ h)⟩)
  · obtain ⟨η, ⟨-, f, rfl, hf⟩, h2⟩ := (Filter.Eventually.and h1 h).exists
    exact h2.index_eq f hf
  · obtain ⟨f, hf, -⟩ := h2.exists_isFraming
    exact ⟨h2.isLinearOn, f, (h2.index_eq f hf).symm.trans h1, hf⟩

/-- **Regular connections** over the cobordism and over the orbifold. -/
theorem isRegular_withForm_iff {L}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), m.read (B - m.form)) L) :
    E.IsRegular (α.withForm α₁) (β.withForm β₁) (c.withForm B) ↔ Surjective L := by
  obtain ⟨hF, h⟩ := eventually_hasFramings hδ hP hS hc hB
  obtain ⟨L', hL', -, -, hLs⟩ := exists_isLinearization hP hc hB hF
  rw [hL.eq hL', hLs]
  refine ⟨fun h1 => ?_, fun h1 => h.mono fun η h2 => ?_⟩
  · obtain ⟨η, ⟨-, f, hm, hf⟩, h2⟩ := (Filter.Eventually.and h1 h).exists
    exact h2.of_isFraming f hf hm
  · obtain ⟨f, hf, hm⟩ := h2.exists_isFraming
    exact ⟨h2.isLinearOn, f, hm h1, hf⟩

end CobordismData

end FarTopology.Excision
