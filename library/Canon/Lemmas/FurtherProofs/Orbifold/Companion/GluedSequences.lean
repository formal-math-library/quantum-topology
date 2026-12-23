/-
Connections without concentration on bundles which are changed in smaller and smaller holes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RelativeSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FamilyFillings
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegluedConnections

/-!
# Sequences of bundles which are changed in small holes

The bundles of a sequence arise from one bundle over a four-orbifold with cylindrical ends: they are
changed in smaller and smaller holes.  If they carry solutions whose energy does not concentrate,
then almost all of them are isomorphic to each other.

## Main result

* `FurtherProofs.Orbifold.Family.exists_forall_areIsomorphicAlong`: **the isomorphisms**.
-/

open scoped Manifold Quaternion Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {Z : Λ → (M → FormSpace) → Φ} {l₀ : Λ}
  {ι : Type*}

/-- **Solutions for parameters which converge**: the self-dual curvature for the limit of the
metrics. -/
private theorem exists_eLpNorm_le {l : Filter ι} {a : ι → Λ} (ha : Tendsto a l (𝓝 l₀))
    {B : ι → M → FormSpace} (hB : ∀ n, F.IsConnection (B n)) {x : M} (hx : F.IsCalmAt l B x)
    {V : Set M} (hV : V ∈ 𝓝 x)
    (h0 : ∀ᶠ n in l, ∀ y ∈ V, (P.problem Z).equation (a n, B n) y = 0) :
    ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ i, eLpNorm
      ((F.stretch (P.metric l₀)).selfDualCurvature ((P.metric l₀).components (B n)) i) (5 / 2)
        ((T.stretch (P.metric l₀)).volume.restrict V) ≤ L := by
  have hp : (5 / 2 : ℝ≥0∞) ∈ errorExponents := by simp [errorExponents]
  obtain ⟨R, -, hR, -⟩ := (P.rebase l₀).exists_perturbation l₀
  obtain ⟨L, V₁, hV₁, hL⟩ := R.exists_eLpNorm_selfDualCurvature_le (one_le_and_ne_top hp).1 x
  obtain ⟨V₂, hV₂, h2⟩ := Family.exists_tendsto_eLpNorm_equation hR ha hB
    ⟨V, hV, MetricFrame.isSmallOn_of_forall (fun δ hδ => h0.mono fun n hn y hy =>
      (norm_eq_zero.2 (hn y hy)).trans_le hδ.le) one_pos⟩
    ((isCalmAt_stretch_iff hB P.isCompact_core fun _ => P.metric_eq_one l₀).2 hx)
  refine ⟨1 + L, V₁ ∩ V₂, inter_mem hV₁ hV₂, ?_⟩
  filter_upwards [(h2 _ hp).eventually_le_const one_pos] with n hn i
  refine (hL _ inter_subset_left _ ((F.isConnection_components _).2 (hB n)) i).trans ?_
  push_cast
  exact add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
    hn) le_rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {l : Ultrafilter ι} {T' : ι → MetricFrame I M 4} {F' : ∀ n, QuaternionBundle (T' n)}
  {z : ι → Λ × (M → FormSpace)} {C Q S : Set M}

/-- **Bundles which are changed in smaller and smaller holes** are isomorphic to each other if they
carry solutions whose energy does not concentrate. -/
theorem Family.exists_forall_areIsomorphicAlong (W : F.Ends N ε) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    (hC : IsClosed C) (hPC : P.IsWithin C) (hS : S.Finite) (hSC : Disjoint S C) (hQ : IsOpen Q)
    (hSQ : S ⊆ Q) (hF : ∀ n, (F' n).IsRelative F C)
    (hQF : ∀ B ∈ 𝓝ˢ S, ∀ᶠ n in l, (F' n).IsReglued F Q B)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, (F' n).IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < r →
      (((hF n).carryFamily hC hPC).problem Z).equation (z n) x = 0)
    (hE : ∀ x, AreCalmAt F' l (fun n => (z n).2) x) :
    ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, F.AreIsomorphicAlong C (F' m) (F' n) := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  have hτ := W.isEndSystem.contMDiff.continuous
  obtain ⟨D, hD, hSD, hDQ⟩ := exists_compact_between hS.isCompact (hQ.inter hC.isOpen_compl)
    fun x hx => ⟨hSQ hx, disjoint_left.1 hSC hx⟩
  obtain ⟨K, hK, hSK, hKD⟩ := exists_compact_between hS.isCompact isOpen_interior hSD
  have hDC {x : M} (hx : x ∈ interior D) : x ∉ C := (hDQ (interior_subset hx)).2
  have hCK : C ⊆ Kᶜ := fun x hx h => hDC (hKD h) hx
  -- the pairs of connections
  obtain ⟨y, hy, h1⟩ := exists_forall_and_eventually (l := (l : Filter ι))
    (r := fun n y => (F' n).IsPair F C K D (z n).2 y.1 y.2.1 y.2.2)
    ⟨(1, 0, 0), isConnection_zero, isConnection_zero⟩
    ((hQF _ (isOpen_interior.mem_nhdsSet.2 hSK)).mono fun n hn => hn.exists_isPair (hF n) hCK
      hK.isClosed hKD hD.isClosed (hDQ.trans inter_subset_left) (hz n))
  have h2 (r : ℝ) : ∀ᶠ n in (l : Filter ι), ∀ x ∈ Kᶜ, W.time x < r →
      (P.problem Z).equation ((z n).1, (y n).2.1) x = 0 := by
    filter_upwards [h1, h0 r] with n hn h0 x hx hxr
    rw [← norm_eq_zero, ← (hF n).norm_equation_eq hC hPC (Z := Z) (z n).1 hK.isClosed.isOpen_compl
      hCK (f := 1) (fun y _ => ⟨isSmooth_one.isSmoothAt y, norm_one⟩) (hy n).1 (hz n)
      (fun y hy => by rw [gaugeTransform_one, hn.eqOn hy]) hx (by
        rw [gaugeTransform_one]; exact hn.curvature_eq hx), norm_eq_zero]
    exact h0 x hxr
  have h3 (r : ℝ) : ∀ᶠ n in (l : Filter ι), ∀ x ∈ interior D, W.time x < r →
      (P.problem Z).equation ((z n).1, (y n).2.2) x = 0 := by
    filter_upwards [h1, h0 r] with n hn h0 x hx hxr
    rw [← norm_eq_zero, ← (hF n).norm_equation_eq_of_notMem hC hPC (Z := Z) (z n).1 (hDC hx)
      ((hy n).2.1.isSmoothAt x) ((hz n).1.isSmoothAt x) (hn.hasSameCurvature hx), norm_eq_zero]
    exact h0 x hxr
  have hv (n : ι) := (hF n).isIdentification_frame.volume_eq
  have h4 {x : M} (hx : x ∈ Kᶜ) : F.IsCalmAt l (fun n => (y n).2.1) x :=
    (areCalmAt_iff hv (hK.isClosed.isOpen_compl.mem_nhds hx) (h1.mono fun n hn y hy =>
      HasSameCurvature.energyDensity_eq ⟨.refl ℝ ℍ[ℝ], hn.curvature_eq hy⟩)).1 (hE x)
  have h5 {x : M} (hx : x ∈ interior D) : F.IsCalmAt l (fun n => (y n).2.2) x :=
    (areCalmAt_iff hv (isOpen_interior.mem_nhds hx) (h1.mono fun n hn y hy =>
      (hn.hasSameCurvature hy).energyDensity_eq)).1 (hE x)
  have hlt (x : M) : {y | W.time y < W.time x + 1} ∈ 𝓝 x :=
    (isOpen_lt hτ continuous_const).mem_nhds (lt_add_one (W.time x))
  have hWD {x : M} (hx : x ∈ interior D) : W.time x ≤ 0 := le_of_not_gt fun h => hDC hx (hWC x h)
  have hG {B : ι → M → FormSpace} (hB : ∀ n, F.IsConnection (B n)) {x : M} :=
    isCalmAt_stretch_iff (l := (l : Filter ι)) (x := x) hB P.isCompact_core
      fun _ => P.metric_eq_one l₀
  obtain ⟨s, hs, h6⟩ := (F.stretch (P.metric l₀)).exists_gauge_of_pair (l := l) (O := Kᶜ)
    (O' := interior D) (Y := {x | W.time x < 2}) hK.isClosed.isOpen_compl isOpen_interior
    (compl_subset_iff_union.1 (by rwa [compl_compl])) (isOpen_lt hτ continuous_const)
    ((W.isEndSystem.isCompact_le 2).of_isClosed_subset isClosed_closure
      (closure_lt_subset_le hτ continuous_const)) (fun x hx => (hWD hx).trans_lt two_pos)
    (fun g hg => by
      obtain ⟨g', h1, h2⟩ := W.exists_extension one_pos one_lt_two (O := Kᶜ) (g := g)
        (fun x hx => hCK (hWC x hx)) fun x hx hx' => hg x ⟨hx, hx'⟩
      exact ⟨g', h1, fun x hx => h2 x ((hWD hx.2).trans zero_le_one)⟩)
    (A := fun n => (P.metric l₀).components (y n).2.1)
    (A' := fun n => (P.metric l₀).components (y n).2.2) (v := fun n => (y n).1)
    (fun n => (F.isConnection_components _).2 (hy n).1)
    (fun n => (F.isConnection_components _).2 (hy n).2)
    (h1.mono fun n hn x hx => ⟨(hn.apply_eq hx).1, by
      rw [F.gaugeTransform_components, ← (P.metric l₀).componentMap_apply,
        ← (P.metric l₀).componentMap_apply, (hn.apply_eq hx).2]⟩)
    (fun x hx => (hG fun n => (hy n).1).2 (h4 hx.1)) (fun x hx => (hG fun n => (hy n).2).2 (h5 hx))
    (fun x hx => exists_eLpNorm_le hl (fun n => (hy n).1) (h4 hx.1)
      (inter_mem (hK.isClosed.isOpen_compl.mem_nhds hx.1) (hlt x))
        ((h2 _).mono fun n hn y hy => hn y hy.1 hy.2))
    (fun x hx => exists_eLpNorm_le hl (fun n => (hy n).2) (h5 hx)
      (inter_mem (isOpen_interior.mem_nhds hx) (hlt x))
        ((h3 _).mono fun n hn y hy => hn y hy.1 hy.2))
  refine ⟨_, inter_mem hs h1, fun m hm n hn => ?_⟩
  obtain ⟨g, g', hg, hg', hgg⟩ := h6 m hm.1 n hn.1
  obtain ⟨U, b, b', hm⟩ := hm.2.exists_isGlued
  obtain ⟨U', c, c', hn⟩ := hn.2.exists_isGlued
  exact hm.areIsomorphicAlong hn hg hg' hgg hCK

end FurtherProofs.Orbifold
