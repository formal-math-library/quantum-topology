/-
Products of basic forms on the halves of a long neck are basic.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StopTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.WedgeForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BasicForm

/-!
# Products of basic forms on the halves

A gauge transformation of a manifold with a long neck is, on a compact set in the left half, one of
the left half.  So basic forms on the connections on the halves give basic forms on the connections
on the whole.

## Main results

* `FurtherProofs.InstantonKnot.exists_mem_gaugeGroup_eq`: gauge transformations of a compact part
  are continued over the ends.
* `FurtherProofs.InstantonKnot.LongNeck.isBasic_comap_leftSection`: forms on the left half.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isBasic_wedge`: products of forms on the halves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*}

/-- **Gauge transformations of a compact part** are continued over the ends. -/
theorem exists_mem_gaugeGroup_eq {τ : L → ℝ} {Φ : κ → F'.End J}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) {c : ℝ} (hc : 0 < c) {w : L → ℍ[ℝ]}
    (hw : ∀ x, τ x ≤ c + 1 → F'.IsSmoothAt w x ∧ ‖w x‖ = 1) :
    ∃ u ∈ F'.gaugeGroup, ∀ x, τ x < c → u x = w x := by
  have hτ := h.contMDiff.continuous
  have hsq (k : κ) (s : ℝ) : (Φ k).toEnd.sign * ((Φ k).toEnd.sign * s) = s := by
    rw [← mul_assoc, (Φ k).toEnd.sign_mul_self, one_mul]
  have hwk {k : κ} {s : ℝ} (hs : s ∈ Ioc 0 (c + 1)) (y : (Φ k).toEnd.Slice) :
      (Φ k).bundle.toMetricBundle.cylinder.IsSmoothAt (w ∘ (Φ k).toEnd.map)
        ((Φ k).toEnd.sign * s, y) ∧ ‖w ((Φ k).toEnd.map ((Φ k).toEnd.sign * s, y))‖ = 1 := by
    have h1 : ((Φ k).toEnd.sign * s, y) ∈ (Φ k).toEnd.map.source :=
      ((Φ k).toEnd.mem_source_map _).2 (by rw [hsq]; exact hs.1)
    have h2 := hw ((Φ k).toEnd.map ((Φ k).toEnd.sign * s, y)) (by
      rw [h.apply_map k _ h1, hsq]
      exact hs.2)
    exact ⟨((Φ k).isIdentification.isSmoothAt_comp_iff h1).2 h2.1, h2.2⟩
  have hst {t : ℝ} (ht : 0 < t) : stopTime c 1 t ∈ Ioc 0 (c + 1) := by
    rcases le_or_gt t c with h1 | h1
    · rw [stopTime_of_le one_pos h1]
      exact ⟨ht, by linarith⟩
    · obtain ⟨h2, h3⟩ := stopTime_mem one_pos h1.le
      exact ⟨hc.trans_le h2, h3⟩
  set f : ∀ k, ℝ × (Φ k).toEnd.Slice → ℍ[ℝ] := fun k p =>
    w ((Φ k).toEnd.map ((Φ k).toEnd.sign * stopTime c 1 ((Φ k).toEnd.sign * p.1), p.2))
  obtain ⟨u₀, hu₀⟩ := h.exists_map_eq_apply f
  set u : L → ℍ[ℝ] := fun x => if τ x < c then w x else u₀ x
  have hu (k : κ) (p) (hp : p ∈ (Φ k).toEnd.map.source) : u ((Φ k).toEnd.map p) = f k p := by
    show (if τ _ < c then w _ else u₀ _) = _
    split_ifs with h1
    · rw [h.apply_map k p hp] at h1
      show _ = w ((Φ k).toEnd.map
        ((Φ k).toEnd.sign * stopTime c 1 ((Φ k).toEnd.sign * p.1), p.2))
      rw [stopTime_of_le one_pos h1.le, hsq]
    · exact hu₀ k p hp
  have hu' (x : L) : F'.IsSmoothAt u x ∧ ‖u x‖ = 1 := by
    rcases lt_or_ge (τ x) c with hx | hx
    · have h1 := hw x (by linarith)
      refine ⟨h1.1.congr_of_eventuallyEq ?_, (congrArg _ (if_pos hx)).trans h1.2⟩
      filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds hx] with y hy using if_pos hy
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (hc.trans_le hx)
      have h1 := hwk (hst (((Φ k).toEnd.mem_source_map p).1 hp)) p.2
      have h2 : (Φ k).bundle.toMetricBundle.cylinder.IsSmoothAt (f k) p :=
        MetricBundle.IsSmoothAt.comp_time (F := (Φ k).bundle.toMetricBundle)
          (f := w ∘ (Φ k).toEnd.map)
          (ρ := fun t => (Φ k).toEnd.sign * stopTime c 1 ((Φ k).toEnd.sign * t)) h1.1
          (contDiff_const.mul ((contDiff_stopTime c 1).comp (contDiff_const.mul contDiff_id)))
      refine ⟨((Φ k).isIdentification.isSmoothAt_comp_iff hp).1
        (h2.congr_of_eventuallyEq ?_), (congrArg _ (hu k p hp)).trans h1.2⟩
      filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hu k q hq
  exact ⟨u, ⟨MetricBundle.isSmooth_iff.2 fun x => (hu' x).1, fun x => (hu' x).2⟩,
    fun x hx => if_pos hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {j : OpenPartialHomeomorph L M} {A : M → FormSpace} {A' : L → FormSpace} {x : L} {u : M → ℍ[ℝ]}
  {v : L → ℍ[ℝ]}

/-- Transforms are carried along identifications. -/
private theorem gaugeTransform_comp (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hx : x ∈ j.source) (hu : F.IsSmoothAt u (j x)) (h : v =ᶠ[𝓝 x] u ∘ j) (hA : A (j x) = A' x) :
    F.gaugeTransform u A (j x) = F'.gaugeTransform v A' x := PiLp.ext fun i => by
  have h1 := hj.deriv_comp hx hu.isDiffAt i
  rw [gaugeTransform_apply, gaugeTransform_apply, MetricBundle.deriv_congr_of_eventuallyEq h, h1,
    h.self_of_nhds, hA]
  rfl

/-- Covariant derivatives are carried along identifications. -/
private theorem covForm_comp (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hx : x ∈ j.source) (hu : F.IsSmoothAt u (j x)) (h : v =ᶠ[𝓝 x] u ∘ j) (hA : A (j x) = A' x) :
    F.covForm A u (j x) = F'.covForm A' v x := PiLp.ext fun i => by
  have h1 := hj.deriv_comp hx hu.isDiffAt i
  rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq h, h1,
    h.self_of_nhds, hA]
  rfl

namespace LongNeck

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] {k m : ℕ} {Ω : SectionForm L FormSpace k}
  {𝒟 : Set (L → FormSpace)} {K : Set L} {b : ℝ}

/-- **Basic forms on the left half** are basic on the whole. -/
theorem isBasic_comap_leftSection (X : LongNeck T' s T'' s' T r)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {τ : L → ℝ} {Φ : κ → F'.End J}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) (hb : 0 < b) (hr : 2 ≤ r)
    (hbr : ∀ x, τ x ≤ b + 1 → s x ≤ r) (hΩ : F'.IsBasic 𝒟 Ω) (hΩK : Ω.SeesOnly K)
    (hK : ∀ x ∈ K, τ x < b) :
    F.IsBasic {A | ∃ A' ∈ 𝒟, F'.IsConnection A' ∧ ∀ x, τ x < b → A (X.left x) = A' x}
      (Ω.comap (X.leftSection FormSpace)) where
  apply_gaugeTransform {A u a} := by
    rintro ⟨A', hA', hA'c, hAA'⟩ hA hu ha
    have hτ := h.contMDiff.continuous
    have hsr (x : L) (hx : x ∈ K) : s x ≤ r + 1 := by linarith [hbr x (by linarith [hK x hx])]
    have hsource (x : L) (hx : τ x ≤ b + 1) : x ∈ X.left.source := by
      rw [X.isNeckHalf_left.source_eq]
      exact (hbr x hx).trans_lt (by linarith)
    obtain ⟨v, hv, hvu⟩ := exists_mem_gaugeGroup_eq h hb (w := u ∘ X.left) fun x hx =>
      ⟨(hX.isSmoothAt_comp_iff (hsource x hx)).2 (hu.1.isSmoothAt _), hu.2 _⟩
    have h1 := hΩ.apply_gaugeTransform hA' hA'c hv fun i =>
      X.isNeckHalf_left.isConnection_toHalf hX X.isNeckTime_left hr (ha i)
    refine Eq.trans ?_ (h1.trans (hΩK (fun x hx => ?_) fun i x hx => rfl))
    · refine hΩK (fun x hx => ?_) fun i x hx => ?_
      · refine (X.leftSection_apply _ (hsr x hx)).trans (gaugeTransform_comp hX
          (hsource x (by linarith [hK x hx])) (hu.1.isSmoothAt _) ?_ (hAA' x (hK x hx)))
        filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds (hK x hx)] with y hy using hvu y hy
      · refine (X.leftSection_apply _ (hsr x hx)).trans (PiLp.ext fun m => ?_)
        have h2 : PropertyP.toHalf X.left s r (a i) x = a i (X.left x) :=
          PropertyP.toHalf_eq (hsr x hx)
        show (u (X.left x))⁻¹ * a i (X.left x) m * u (X.left x) = (v x)⁻¹ * _ * v x
        rw [h2, hvu x (hK x hx)]
        rfl
    · exact ((X.leftSection_apply A (hsr x hx)).trans (hAA' x (hK x hx))).symm
  apply_eq_zero {A ξ a i} := by
    rintro ⟨A', hA', hA'c, hAA'⟩ hA hξ hξ' hai
    have hs := X.isNeckTime_left.contMDiff.continuous
    have hsr (x : L) (hx : x ∈ K) : s x ≤ r := hbr x (by linarith [hK x hx])
    classical
    refine (hΩK (A' := A') (a' := update (fun m => X.leftSection FormSpace (a m)) i
      (F'.covForm A' (PropertyP.toHalf X.left s r ξ))) (fun x hx => ?_) fun m x hx => ?_).trans
        (hΩ.apply_eq_zero hA' hA'c (X.isNeckHalf_left.isSmooth_toHalf hX X.isNeckTime_left hr hξ)
          (fun x => ?_) (update_self ..))
    · exact (X.leftSection_apply A (by linarith [hsr x hx])).trans (hAA' x (hK x hx))
    · obtain rfl | hm := eq_or_ne m i
      · rw [update_self]
        refine (X.leftSection_apply _ (by linarith [hsr x hx])).trans ?_
        rw [hai]
        refine covForm_comp hX ?_ (hξ.isSmoothAt _) (X.isNeckTime_left.toHalf_eventuallyEq
          (by linarith [hsr x hx])) (hAA' x (hK x hx))
        rw [X.isNeckHalf_left.source_eq]
        exact (hsr x hx).trans_lt (by linarith)
      · rw [update_of_ne hm]
    · show (_ • ξ (X.left x)).re = 0
      rw [Quaternion.re_smul, hξ', smul_zero]

variable [FiniteDimensional ℝ E₂] {F'' : QuaternionBundle T''} {η κ' : Type*}
  {N₀ : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim N₀ N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim N₀ N') (Sum.elim (fun _ => -1) ε')} {Ω' : SectionForm R FormSpace m}
  {𝒟' : Set (R → FormSpace)} {K' : Set R}

/-- **Products of basic forms** on the halves are basic. -/
theorem JoinsEnds.isBasic_wedge {X : LongNeck T' s T'' s' T r} (hX : X.JoinsEnds F W' W'')
    (hb : 0 < b) (hr : 2 ≤ r) (hbr : b ≤ r) (hΩ : F'.IsBasic 𝒟 Ω) (hΩ' : F''.IsBasic 𝒟' Ω')
    (hΩK : Ω.SeesOnly K) (hΩK' : Ω'.SeesOnly K') (hK : ∀ x ∈ K, W'.time x < b)
    (hK' : ∀ x ∈ K', W''.time x < b) :
    F.IsBasic {A | (∃ A' ∈ 𝒟, F'.IsConnection A' ∧ ∀ x, W'.time x < b → A (X.left x) = A' x) ∧
      ∃ A' ∈ 𝒟', F''.IsConnection A' ∧ ∀ x, W''.time x < b → A (X.right x) = A' x}
        (X.wedge Ω Ω') :=
  ((X.isBasic_comap_leftSection hX.isIdentification_left (Φ := W'.toEnd) W'.isEndSystem hb hr
    (fun x hx => (hX.isEndTime_left.lt_of_lt (by linarith) (by linarith)).le) hΩ hΩK hK).mono
      fun _ h => h.1).wedge
    ((X.swap.isBasic_comap_leftSection hX.isIdentification_right (Φ := W''.toEnd) W''.isEndSystem hb
      hr (fun x hx => (hX.isEndTime_right.lt_of_lt (by linarith) (by linarith)).le) hΩ' hΩK'
        hK').mono fun _ h => h.2)

end LongNeck

end FurtherProofs.InstantonKnot
