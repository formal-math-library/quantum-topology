/-
Products of forms on the halves can be integrated over the solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.BasicWedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NeckFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProductIntegrand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldComap

/-!
# Integrands on long necks

On each half of longer and longer necks a gauge invariant class of connections contains all
connections near the solutions.  Then, in the end, the solutions of small dimension on the whole
are on both halves in these classes, with all connections near them.  So the product of forms which
can be integrated on the halves can be integrated on the whole.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isExtDeriv_comap_leftSection`: derivatives of forms on the
  left half.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_isNeighbourhood`: solutions are in
  the classes on the halves.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_isIntegrand`: products of forms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace halfCut halfCut_eq_zero)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

/-- A larger class of connections. -/
theorem QuaternionBundle.IsNeighbourhood.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T}
    {𝒟 𝒟' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F.IsNeighbourhood 𝒟 A) (h' : ∀ B, F.IsConnection B → B ∈ 𝒟 → B ∈ 𝒟') :
    F.IsNeighbourhood 𝒟' A := by
  obtain ⟨K, hK, m, δ, hδ, h⟩ := h
  exact ⟨K, hK, m, δ, hδ, fun B hB hBA => h' B hB (h B hB hBA)⟩

/-- **Gauge transformations are continuous**, with all derivatives on compact sets. -/
theorem QuaternionBundle.exists_orderSize_gaugeTransform_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {u : M → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) {K : Set M} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ A B, F.IsConnection A → F.IsConnection B → ∀ x ∈ K,
      F.forms.orderSize m (F.gaugeTransform u A - F.gaugeTransform u B) x ≤
        C * F.forms.orderSize m (A - B) x := by
  obtain ⟨C, hC⟩ := MetricBundle.exists_orderSize_field_le (F := F.forms) (F' := F.forms)
    (Y := PropertyP.twistForm fun y => (u y)⁻¹)
    (fun a ha => isSmooth_twistForm (inv_mem_gaugeGroup hu) ha) hK m
  refine ⟨C, fun A B hA hB x hx => ?_⟩
  have h1 : F.gaugeTransform u A - F.gaugeTransform u B =
      fun x => PropertyP.twistForm (fun y => (u y)⁻¹) x ((A - B) x) := by
    have h2 := gaugeTransform_add (F := F) u B (A - B)
    rw [add_sub_cancel] at h2
    rw [h2, add_sub_cancel_left]
    refine funext fun x => PiLp.ext fun i => ?_
    show _ = (u x)⁻¹ * (A - B) x i * ((u x)⁻¹)⁻¹
    rw [inv_inv]
    rfl
  rw [h1]
  exact hC _ (hA.sub hB).1 x hx

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'}

section Form

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {r : ℝ} (X : LongNeck T' s T'' s' T r) {k : ℕ}
  {Ω : SectionForm L FormSpace k}

/-- Forms on the left half see only its image. -/
theorem seesOnly_comap_leftSection {K : Set L} (h : Ω.SeesOnly K) :
    (Ω.comap (X.leftSection FormSpace)).SeesOnly (X.left '' K) := fun _ _ _ _ hA ha =>
  h (fun x hx => congrArg (halfCut (s x - r) • ·) (hA (mem_image_of_mem _ hx))) fun i x hx =>
    congrArg (halfCut (s x - r) • ·) (ha i (mem_image_of_mem _ hx))

/-- **Derivatives of forms on the left half.** -/
theorem isExtDeriv_comap_leftSection [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
    {F : QuaternionBundle T} (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hr : 2 ≤ r) {𝒟 : Set (L → FormSpace)} {Ω' : SectionForm L FormSpace (k + 1)}
    (hΩ : F'.forms.IsExtDeriv 𝒟 Ω Ω') : F.forms.IsExtDeriv {A | X.leftSection FormSpace A ∈ 𝒟}
      (Ω.comap (X.leftSection FormSpace)) (Ω'.comap (X.leftSection FormSpace)) := by
  have hs := X.isNeckTime_left.contMDiff.continuous
  have h1 : tsupport (fun x => halfCut (s x - r)) ⊆ X.left.source := by
    refine (closure_minimal (t := {x | s x ≤ r + 3 / 2}) (fun x hx => ?_)
      (isClosed_le hs continuous_const)).trans fun x hx => ?_
    · by_contra h1
      have h2 : r + 3 / 2 < s x := not_le.1 h1
      exact hx (halfCut_eq_zero (by linarith))
    · rw [X.isNeckHalf_left.source_eq]
      exact (show s x ≤ r + 3 / 2 from hx).trans_lt (by linarith)
  refine hΩ.comap fun hU hB hB' => ?_
  have h2 := isSmoothFamily_cutSection hX.forms X.isNeckTime_left.contMDiff_halfCut h1 hU hB
  exact ⟨h2.1, hB', h2.2⟩

/-- **Forms on the left half** can be integrated on the whole. -/
theorem isIntegrand_comap_leftSection [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
    {F : QuaternionBundle T} (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : L → ℝ} {Φ : κ → F'.End J}
    (hτ : IsEndSystem τ fun k => (Φ k).toEnd) {b : ℝ} (hb : 0 < b) (hr : 2 ≤ r)
    (hbr : ∀ x, τ x ≤ b + 1 → s x ≤ r) {𝒟 : Set (L → FormSpace)}
    {Ω' : SectionForm L FormSpace (k + 1)} (hΩ : F'.IsIntegrand 𝒟 Ω Ω') {K : Set L}
    (hK : IsCompact K) (hKb : ∀ x ∈ K, τ x < b) (hΩK : Ω.SeesOnly K) (hΩK' : Ω'.SeesOnly K)
    {S : Set (M → FormSpace)}
    (hS : ∀ A ∈ S, F.IsNeighbourhood {A | X.leftSection FormSpace A ∈ 𝒟} A) :
    F.IsIntegrand S (Ω.comap (X.leftSection FormSpace)) (Ω'.comap (X.leftSection FormSpace)) := by
  obtain ⟨𝒟₀, h1, h2, h3, h4⟩ := hΩ.exists_isExtDeriv
  have hc {A : M → FormSpace} (hA : F.IsConnection A) :
      F'.IsConnection (X.leftSection FormSpace A) :=
    X.isNeckHalf_left.isConnection_toHalf hX X.isNeckTime_left hr hA
  have hm {A : M → FormSpace} (hA : F.IsConnection A ∧ X.leftSection FormSpace A ∈ 𝒟) :
      X.leftSection FormSpace A ∈ 𝒟₀ := (h4 _ hA.2).mem (hc hA.1)
  have hb {m : ℕ} {Ω : SectionForm L FormSpace m} (hΩ : F'.IsBasic 𝒟₀ Ω) (hΩK : Ω.SeesOnly K) :
      F.IsBasic {A | F.IsConnection A ∧ X.leftSection FormSpace A ∈ 𝒟}
        (Ω.comap (X.leftSection FormSpace)) :=
    (X.isBasic_comap_leftSection hX hτ hb hr hbr hΩ hΩK hKb).mono fun A hA =>
      ⟨_, hm hA, hc hA.1, fun x hx =>
        (X.leftSection_apply A (by linarith [hbr x (by linarith)])).symm⟩
  refine ⟨⟨{A | F.IsConnection A ∧ X.leftSection FormSpace A ∈ 𝒟},
    (X.isExtDeriv_comap_leftSection hX hr h1).mono fun A => hm, hb h2 hΩK, hb h3 hΩK',
      fun A hA => (hS A hA).mono fun _ => .intro⟩, X.left '' K, hK.image_of_continuousOn
        (X.left.continuousOn.mono fun x hx => ?_), X.seesOnly_comap_leftSection hΩK,
          X.seesOnly_comap_leftSection hΩK'⟩
  rw [X.isNeckHalf_left.source_eq]
  exact (hbr x (by linarith [hKb x hx])).trans_lt (by linarith)

end Form

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁]
  [BorelSpace E₁] [I₁.Boundaryless] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Solutions which converge on the left half** are there in the end in a gauge invariant class
which contains all connections near the limit. -/
private theorem eventually_isNeighbourhood_leftSection {l : Ultrafilter ι} {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F'.Ends N ε} {P' : Perturbation F'}
    {P : ∀ i, Perturbation (F i)} {d : ℤ} (hr : Tendsto r l atTop) (h2 : ∀ i, 2 ≤ r i)
    (hP : ∀ i, (X i).IsHalfTerm (P i) P') {A : ∀ i, M i → FormSpace}
    (hA : ∀ i, (F i).IsSolution (P i).toFun (A i)) {B : L → FormSpace}
    (hAB : ∀ c δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F'.gaugeGroup, ∀ x, W.time x ≤ c →
      ‖F'.gaugeTransform g (A i ∘ (X i).left) x - B x‖ ≤ δ)
    (hW : W.IsRegularUpTo P' d) (hd : d ≤ 7) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {y : ∀ k, (N k).CriticalClass}
    (hB : ((), B) ∈ P'.problem.solutions (W.ofDimension P'.problem y d)) {𝒟 : Set (L → FormSpace)}
    (h𝒟 : ∀ A ∈ 𝒟, ∀ u ∈ F'.gaugeGroup, F'.gaugeTransform u A ∈ 𝒟)
    (h𝒟' : ∀ A ∈ W.solutions P', F'.IsNeighbourhood 𝒟 A) :
    ∀ᶠ i in l, (F i).IsNeighbourhood {A | (X i).leftSection FormSpace A ∈ 𝒟} (A i) := by
  obtain ⟨C, hC'⟩ := hW.exists_isSliceBound hd hE₁ hE' hL
  obtain ⟨g, hg, hgB, hgy⟩ := hC' y B hB
  obtain ⟨χ, hχ⟩ := W.isEndSystem.exists_isSlowCutoff
  obtain ⟨i₀⟩ := l.neBot.nonempty
  have hA0 (i : ι) := Perturbation.isSolution_iff.1 (hA i)
  have hlt {K : Set L} (hK : IsCompact K) : ∀ᶠ i in l, ∀ x ∈ K, s x < r i := by
    simpa using eventually_lt_of_isCompact hr (X i₀).isNeckTime_left.contMDiff.continuous hK one_pos
  have hc (i : ι) : F'.IsConnection ((X i).leftSection FormSpace (A i)) :=
    (hP i).isConnection_leftSection (h2 i) (hA0 i).1
  obtain ⟨u, hu, hlim⟩ := hgB.exists_isSmoothLimit_of_norm_sub_le hE₁ hχ W.isEndSystem.isExhaustion
    (Perturbation.isSolution_of_problem hgy.1) hr hc
    (fun K hK => (hlt hK).mono fun i hi x hx =>
      ((hP i).equation_leftSection (h2 i) (hA0 i).1 (hi x hx)).trans (congrFun (hA0 i).2 _))
    fun K hK δ hδ => by
      obtain ⟨R, hR⟩ := hK.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
      filter_upwards [hAB R δ hδ, hlt hK] with i ⟨u, hu, h⟩ h2
      refine ⟨u * g, F'.gaugeGroup.mul_mem hu hg, fun x hx => ?_⟩
      have h3 : (X i).leftSection FormSpace (A i) x = (A i ∘ (X i).left) x :=
        (X i).leftSection_apply (A i) (by linarith [h2 x hx])
      rw [gaugeTransform_mul hu hg, norm_gaugeTransform_sub_gaugeTransform (hg.2 x),
        gaugeTransform_apply_congr u h3]
      exact h x (hR (mem_image_of_mem _ hx))
  obtain ⟨K, hK, m, δ, hδ, h𝒟K⟩ := h𝒟' _ ⟨y, hgy.1, hgy.2.1⟩
  filter_upwards [hlim K hK m (δ / 2) (ENNReal.half_pos hδ.ne'), hlt hK] with i h3 h4
  obtain ⟨D, hD⟩ := exists_orderSize_gaugeTransform_sub_le (hu i) hK m
  have hsource (x : L) (hx : x ∈ K) : x ∈ (X i).left.source := by
    rw [(X i).isNeckHalf_left.source_eq]
    exact (h4 x hx).trans (by linarith [h2 i])
  refine ⟨(X i).left '' K, hK.image_of_continuousOn ((X i).left.continuousOn.mono hsource), m,
    δ / 2 / D, ENNReal.div_pos (ENNReal.half_pos hδ.ne').ne' ENNReal.coe_ne_top,
    fun A' hA' h5 => ?_⟩
  have hc' : F'.IsConnection ((X i).leftSection FormSpace A') :=
    (hP i).isConnection_leftSection (h2 i) hA'
  have h6 : F'.gaugeTransform (u i) ((X i).leftSection FormSpace A') ∈ 𝒟 := by
    refine h𝒟K _ (hc'.gaugeTransform (hu i)) fun x hx => ?_
    have h7 := MetricBundle.orderSize_add_le m
      ((hc'.gaugeTransform (hu i)).sub ((hc i).gaugeTransform (hu i))).1
      (((hc i).gaugeTransform (hu i)).sub hgy.1.isField.1).1 x
    simp only [Pi.sub_apply, sub_add_sub_cancel] at h7
    refine h7.trans ((add_le_add ((hD _ _ hc' (hc i) x hx).trans ?_) (h3 x hx)).trans_eq
      (ENNReal.add_halves δ))
    rw [← map_sub, show F'.forms.orderSize m ((X i).leftSection FormSpace (A' - A i)) x = _ from
      (X i).isNeckHalf_left.orderSize_toHalf (hP i).isIdentification.forms (X i).isNeckTime_left
        (by linarith [h2 i]) m (hA'.sub (hA0 i).1).1 (by linarith [h4 x hx])]
    exact (mul_le_mul_right (h5 _ (mem_image_of_mem _ hx)) _).trans ENNReal.mul_div_le
  have h9 := h𝒟 _ h6 _ (inv_mem_gaugeGroup (hu i))
  rwa [← gaugeTransform_mul (hu i) (inv_mem_gaugeGroup (hu i)),
    show (u i * fun x => (u i x)⁻¹) = 1 from funext fun x =>
      mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup (hu i) x), gaugeTransform_one] at h9

namespace IsStretching

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless]
  [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R] {F'' : QuaternionBundle T''}
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {η κ κ' : Type*} [Finite η] [Finite κ]
  [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
  {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)} {l : Filter ι} [l.IsCountablyGenerated]
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass} {d : ℕ} (hd : d ≤ 7)
  (hP' : W'.IsRegularUpTo P' d) (hP'' : W''.IsRegularUpTo P'' d) {𝒟' : Set (L → FormSpace)}
  {𝒟'' : Set (R → FormSpace)}
  (h𝒟' : ∀ A ∈ 𝒟', ∀ u ∈ F'.gaugeGroup, F'.gaugeTransform u A ∈ 𝒟')
  (h𝒟'' : ∀ A ∈ 𝒟'', ∀ u ∈ F''.gaugeGroup, F''.gaugeTransform u A ∈ 𝒟'')
  (hS' : ∀ A ∈ W'.solutions P', F'.IsNeighbourhood 𝒟' A)
  (hS'' : ∀ A ∈ W''.solutions P'', F''.IsNeighbourhood 𝒟'' A)
include h hL hR hE hE₁ hE₂ hE' hd hP' hP'' h𝒟' h𝒟'' hS' hS''

/-- **Solutions of small dimension on long necks** are on both halves in gauge invariant classes
which contain all connections near the solutions there. -/
theorem eventually_isNeighbourhood : ∀ᶠ i in l, ∀ A, ((), A) ∈ (P i).problem.solutions
    ((W i).ofDimension (P i).problem (Sum.rec x y) d) →
      (F i).IsNeighbourhood {A | (X i).leftSection FormSpace A ∈ 𝒟' ∧
        (X i).swap.leftSection FormSpace A ∈ 𝒟''} A := by
  by_contra hB
  obtain ⟨i, hi, hB⟩ := exists_seq_of_frequently fun n : ℕ =>
    (not_eventually.1 hB).and_eventually (h.tendsto.eventually_ge_atTop 2)
  have h0 (n : ℕ) : ∃ A, ((), A) ∈ (P (i n)).problem.solutions
      ((W (i n)).ofDimension (P (i n)).problem (Sum.rec x y) d) ∧
        ¬ (F (i n)).IsNeighbourhood {A | (X (i n)).leftSection FormSpace A ∈ 𝒟' ∧
          (X (i n)).swap.leftSection FormSpace A ∈ 𝒟''} A := by
    simpa using (hB n).1
  choose A hA hA' using h0
  have h0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have hd' : (d : ℤ) ≤ 7 := mod_cast hd
  obtain ⟨⟨y', d', hd₁, B, hBs, hAB⟩, y'', d'', hd₂, B', hBs', hAB'⟩ :=
    (h.comp hi).exists_limits hL hR hE hE₁ hE₂ hE' (fun n => one_lt_two.trans_le (hB n).2)
      (hP'.mono h0) (hP''.mono h0) hd hA
  have h1 := eventually_isNeighbourhood_leftSection (X := fun n => X (i n)) (h.tendsto.comp hi)
    (fun n => (hB n).2) (fun n => (h.isGluedProblem (i n)).left.isHalfTerm)
    (fun n => Perturbation.isSolution_of_problem (hA n).1) hAB (hP'.mono hd₁) (hd₁.trans hd') hE₁
    hE' hL hBs h𝒟' hS'
  have h2 := eventually_isNeighbourhood_leftSection (X := fun n => (X (i n)).swap)
    (h.tendsto.comp hi) (fun n => (hB n).2)
    (fun n => (h.isGluedProblem (i n)).right.isHalfTerm)
    (fun n => Perturbation.isSolution_of_problem (hA n).1) hAB' (hP''.mono hd₂) (hd₂.trans hd') hE₂
    hE' hR hBs' h𝒟'' hS''
  obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
  exact hA' n (h1.inter h2)

/-- **Products of forms on the halves** can be integrated over the solutions of small dimension on
long necks. -/
theorem eventually_isIntegrand {k j : ℕ} {Ω' : SectionForm L FormSpace k}
    {Ψ' : SectionForm L FormSpace (k + 1)} {Ω'' : SectionForm R FormSpace j}
    {Ψ'' : SectionForm R FormSpace (j + 1)} (hΩ' : F'.IsIntegrand 𝒟' Ω' Ψ')
    (hΩ'' : F''.IsIntegrand 𝒟'' Ω'' Ψ'') :
    ∀ᶠ i in l, (F i).IsIntegrand {A | ((), A) ∈ (P i).problem.solutions
      ((W i).ofDimension (P i).problem (Sum.rec x y) d)} ((X i).wedge Ω' Ω'')
        ((Ψ'.comap ((X i).leftSection FormSpace)).succWedge
          (Ω''.comap ((X i).swap.leftSection FormSpace)) + (-1 : ℝ) ^ k • (X i).wedge Ω' Ψ'') := by
  obtain ⟨K', hK', hs', hsΨ'⟩ := hΩ'.exists_isCompact
  obtain ⟨K'', hK'', hs'', hsΨ''⟩ := hΩ''.exists_isCompact
  obtain ⟨b', hb'⟩ := hK'.bddAbove_image W'.isEndSystem.contMDiff.continuous.continuousOn
  obtain ⟨b'', hb''⟩ := hK''.bddAbove_image W''.isEndSystem.contMDiff.continuous.continuousOn
  obtain ⟨b, hb⟩ := exists_gt (max (max b' b'') 0)
  simp only [max_lt_iff] at hb
  filter_upwards [h.eventually_isNeighbourhood hL hR hE hE₁ hE₂ hE' (x := x) (y := y) hd hP' hP''
    h𝒟' h𝒟'' hS' hS'', h.tendsto.eventually_ge_atTop (max b 2)] with i h1 h2
  have hr : 2 ≤ r i := (le_max_right _ _).trans h2
  have hbr : b ≤ r i := (le_max_left _ _).trans h2
  have hX := h.joinsEnds i
  exact ((X i).isIntegrand_comap_leftSection hX.isIdentification_left (Φ := W'.toEnd) W'.isEndSystem
    hb.2 hr (fun x hx => (hX.isEndTime_left.lt_of_lt (by linarith) (by linarith)).le) hΩ' hK'
      (fun x hx => (hb' (mem_image_of_mem _ hx)).trans_lt hb.1.1) hs' hsΨ'
        fun A hA => (h1 A hA).mono fun _ _ => And.left).wedge
    ((X i).swap.isIntegrand_comap_leftSection hX.isIdentification_right (Φ := W''.toEnd)
      W''.isEndSystem hb.2 hr (fun x hx => (hX.isEndTime_right.lt_of_lt (by linarith)
        (by linarith)).le) hΩ'' hK'' (fun x hx => (hb'' (mem_image_of_mem _ hx)).trans_lt hb.1.2)
          hs'' hsΨ'' fun A hA => (h1 A hA).mono fun _ _ => And.right)

end IsStretching

end LongNeck

end FurtherProofs.InstantonKnot
