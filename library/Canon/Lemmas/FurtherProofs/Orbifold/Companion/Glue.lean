/-
Bundles over an orbifold which are changed in a small set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SectionGluing

/-!
# Bundles which are changed in a small set

Let a section of norm one be given where two open sets meet which cover an orbifold, and let the
second set lie in a compact one.  It glues two copies of a bundle to another bundle, which is the
old one off the compact set.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsGlued F' F O O' v U b b'`: the bundle `F'` is glued
  from `F` over `O` and `F` over `O'` by the section `v`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isGluing`,
  `FurtherProofs.Orbifold.QuaternionBundle.isGlued_glue`: the parts of the bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isGlued`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot.Official (conjugation)
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {O O' : Set M}
  {v w : M → ℍ[ℝ]} {x : M}

/-- The bundle `F'` is glued from `F` over `O` and `F` over `O'` by the section `v`.  The
isomorphism over `O` is the identity, and that over `O'` is `U`. -/
structure IsGlued {T' : MetricFrame I M 4} (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (O O' : Set M) (v : M → ℍ[ℝ]) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b b' : M → FormSpace) : Prop where
  isOpen : IsOpen O
  isOpen' : IsOpen O'
  union_eq : O ∪ O' = univ
  isBundleMap : F'.IsBundleMap F (.ofSet O isOpen) (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) b
  isBundleMap' : F'.IsBundleMap F (.ofSet O' isOpen') U (fun _ => 1) b'
  apply_eq {x : M} (q : ℍ[ℝ]) : x ∈ O → x ∈ O' → U x q = (v x)⁻¹ * q * v x

/-- Transforms of multiples of a connection. -/
private theorem gaugeTransform_smul (v : M → ℍ[ℝ]) {A B : M → FormSpace} {r : ℝ}
    (h : A x = r • B x) : F.gaugeTransform v A x =
      r • F.gaugeTransform v B x + (1 - r) • F.gaugeTransform v 0 x := by
  ext i : 1
  show (v x)⁻¹ * A x i * v x + (v x)⁻¹ * F.deriv i v x = r • ((v x)⁻¹ * B x i * v x +
    (v x)⁻¹ * F.deriv i v x) + (1 - r) • ((v x)⁻¹ * (0 : ℍ[ℝ]) * v x + (v x)⁻¹ * F.deriv i v x)
  rw [h, PiLp.smul_apply, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul, zero_add]
  module

/-- Two sections which are inverse to each other near a point. -/
private theorem gaugeTransform_smul_gaugeTransform (hv : F.IsSmoothAt v x) (hw : F.IsSmoothAt w x)
    (h0 : w x ≠ 0) (h : ∀ᶠ y in 𝓝 x, w y * v y = 1) {A : M → FormSpace} {r : ℝ}
    (hA : A x = r • F.gaugeTransform w 0 x) :
    F.gaugeTransform v A x = (1 - r) • F.gaugeTransform v 0 x := by
  have h1 : F.gaugeTransform (w * v) 0 x = 0 := by
    rw [gaugeTransform_congr (show w * v =ᶠ[𝓝 x] 1 from h), gaugeTransform_one]
    rfl
  rw [gaugeTransform_smul v hA, ← gaugeTransform_mul_apply hw.isDiffAt hv.isDiffAt h0, h1,
    smul_zero, zero_add]

/-- **The glued bundle** is the old one off a compact set `D` if it is not changed there. -/
theorem isGlued_glue [T2Space M] {u : Bool → M → ℍ[ℝ]} {c : Bool → M → FormSpace}
    (hs : ∀ a : Bool, IsOpen (bif a then O else O'))
    (hcov : ∀ x, ∃ a : Bool, x ∈ bif a then O else O')
    (h : F.onCover.IsGluing (fun a => proj ⁻¹' bif a then O else O') (fun a => u a ∘ proj)
      fun a => c a ∘ proj) (hu : ∀ x, u true x = 1) (huv : ∀ x ∈ O ∩ O', u false x = (v x)⁻¹)
    {C D : Set M} (hD : IsCompact D) (hDC : Disjoint D C) (hc : ∀ x ∉ D, c true x = 0)
    (hO'D : O' ⊆ D) :
    (F.glue h hs hcov).IsRelative F C ∧ ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b' : M → FormSpace),
      (F.glue h hs hcov).IsGlued F O O' v U (fun x => -c true x) b' := by
  have hu' (x : M) : ‖u false x‖ = 1 := by
    obtain ⟨y, rfl⟩ : ∃ y : Cover I M, proj y = x := ⟨lift x, proj_lift x⟩
    exact h.norm_eq_one false y
  have h1 : (F.glue h hs hcov).IsBundleMap F (.ofSet O (hs true)) (fun _ => .refl ℝ ℍ[ℝ])
      (fun _ => 1) fun x => -c true x :=
    isBundleMap_glue hs hcov h true (U := fun _ => .refl ℝ ℍ[ℝ]) fun x p => by
      rw [hu, star_one, one_mul, mul_one]
      rfl
  have h2 := isBundleMap_glue hs hcov h false (U := fun x => conjugation (u false x) (hu' x))
    fun _ _ => rfl
  refine ⟨⟨MetricFrame.isIdentification_refine hs hcov, ⟨D, hD.isClosed, hD, hDC, ?_⟩,
    fun x => ?_⟩, _, _, hs true, hs false, eq_univ_of_forall fun x => ?_, h1, h2,
      fun {x} q hx hx' => ?_⟩
  · refine ((h1.restrOpen hD.isClosed.isOpen_compl).isIdentification fun x hx =>
      ⟨rfl, rfl, neg_eq_zero.2 (hc x hx.2)⟩).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    exact (inter_eq_right.2 fun x hx => (hcov x).elim fun a ha => by
      cases a
      · exact absurd (hO'D ha) hx
      · exact ha).symm
  · obtain ⟨a, ha⟩ := hcov x
    cases a
    · exact ⟨O', hs false, _, _, ha, h2⟩
    · exact ⟨O, hs true, _, _, ha, h1⟩
  · obtain ⟨a, ha⟩ := hcov x
    cases a
    exacts [.inr ha, .inl ha]
  · show u false x * q * star (u false x) = _
    rw [← inv_eq_of_mul_eq_one_right (unit_mul_star (hu' x)).1, huv x ⟨hx, hx'⟩, inv_inv]

variable [I.Boundaryless]

/-- **The parts of a bundle** which the section `v` glues.  Over `O` the fibres stay the same, and
the connection is changed by a multiple of the transform of the old one. -/
theorem exists_isGluing (hO : IsOpen O) (hO' : IsOpen O')
    (hv : ∀ x ∈ O ∩ O', F.IsSmoothAt v x ∧ ‖v x‖ = 1) {f : M → ℝ} (hf : IsSmoothFunction I f)
    (hf0 : ∀ᶠ x in 𝓝ˢ O'ᶜ, f x = 0) (hf1 : ∀ᶠ x in 𝓝ˢ Oᶜ, f x = 1) :
    ∃ (u : Bool → M → ℍ[ℝ]) (c : Bool → M → FormSpace),
      F.onCover.IsGluing (fun a => proj ⁻¹' bif a then O else O') (fun a => u a ∘ proj)
        (fun a => c a ∘ proj) ∧ (∀ x, u true x = 1) ∧ (∀ x ∈ O ∩ O', u false x = (v x)⁻¹) ∧
      c true = (O ∩ O').indicator fun x => f x • F.gaugeTransform (fun y => (v y)⁻¹) 0 x := by
  classical
  let s (a : Bool) : Set M := bif a then O else O'
  let u (a : Bool) (x : M) : ℍ[ℝ] := bif a then 1 else if x ∈ O ∩ O' then (v x)⁻¹ else 1
  let c (a : Bool) (x : M) : FormSpace := if x ∈ O ∩ O' then
    bif a then f x • F.gaugeTransform (fun y => (v y)⁻¹) 0 x else
      (1 - f x) • F.gaugeTransform v 0 x else 0
  have hu (a : Bool) (x : M) : ‖u a x‖ = 1 := by
    cases a
    · show ‖if x ∈ O ∩ O' then (v x)⁻¹ else 1‖ = 1
      split_ifs with h
      · rw [norm_inv, (hv x h).2, inv_one]
      · exact norm_one
    · exact norm_one
  have hP : IsOpen (O ∩ O') := hO.inter hO'
  have h0 {x : M} (hx : x ∈ O ∩ O') : v x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv x hx).2])
  have hstar {x : M} (hx : x ∈ O ∩ O') : star (v x)⁻¹ = v x := by
    rw [inv_eq_of_mul_eq_one_right (unit_mul_star (hv x hx).2).1, star_star]
  have hi {x : M} (hx : x ∈ O ∩ O') : F.IsSmoothAt (fun y => (v y)⁻¹) x :=
    isSmoothAt_inv (hv x hx).1 (h0 hx)
  -- the ratios
  have hr1 {x : M} (hx : x ∈ O ∩ O') : (fun y => u true y * star (u false y)) =ᶠ[𝓝 x] v := by
    filter_upwards [hP.mem_nhds hx] with y hy
    show 1 * star (if y ∈ O ∩ O' then (v y)⁻¹ else 1) = v y
    rw [if_pos hy, hstar hy, one_mul]
  have hr2 {x : M} (hx : x ∈ O ∩ O') :
      (fun y => u false y * star (u true y)) =ᶠ[𝓝 x] fun y => (v y)⁻¹ := by
    filter_upwards [hP.mem_nhds hx] with y hy
    show (if y ∈ O ∩ O' then (v y)⁻¹ else 1) * star 1 = (v y)⁻¹
    rw [if_pos hy, star_one, mul_one]
  have hr3 (a : Bool) : (fun y => u a y * star (u a y)) = 1 :=
    funext fun y => (unit_mul_star (hu a y)).1
  have hr (a b : Bool) {x : M} (ha : x ∈ s a) (hb : x ∈ s b) :
      F.IsSmoothAt (fun y => u a y * star (u b y)) x := by
    match a, b with
    | true, true | false, false => exact hr3 _ ▸ isSmooth_one.isSmoothAt x
    | true, false => exact (hv x ⟨ha, hb⟩).1.congr_of_eventuallyEq (hr1 ⟨ha, hb⟩)
    | false, true => exact (hi ⟨hb, ha⟩).congr_of_eventuallyEq (hr2 ⟨hb, ha⟩)
  have hm (a : Bool) : @Measurable (Cover I M) ℍ[ℝ] (borel _) (borel _) (u a ∘ proj) := by
    borelize (Cover I M)
    borelize ℍ[ℝ]
    cases a
    swap
    · exact measurable_const
    refine (T.cover.stronglyMeasurable_of_forall fun k => ?_).measurable
    let S : Set (Cover I M) := T.cover.source k ∩ proj ⁻¹' (O ∩ O')
    have h1 : Measurable (S.piecewise (F.cover.read k ((fun y => (v y)⁻¹) ∘ proj)) fun _ => 1) :=
      ContinuousOn.measurable_piecewise (fun y hy => ((InstantonKnot.MetricBundle.isSmoothAt_iff
        hy.1).1 (MetricBundle.isSmoothAt_proj.1 (hi hy.2))).continuousAt.continuousWithinAt)
        continuousOn_const
        ((T.cover.isOpen_source k).inter (hP.preimage continuous_proj)).measurableSet
    refine ⟨_, F.cover.stronglyMeasurable_turn_symm k h1.stronglyMeasurable, fun y hy => ?_⟩
    by_cases h : proj y ∈ O ∩ O'
    · rw [piecewise_eq_of_mem _ _ _ (show y ∈ S from ⟨hy, h⟩)]
      exact ((F.cover.turn k y).symm_apply_apply _).trans (if_pos h).symm
    · rw [piecewise_eq_of_notMem _ _ _ fun h' : y ∈ S => h h'.2]
      exact (congrArg (F.cover.turn k y).symm (F.onCover.turn_one k y).symm).trans
        (((F.cover.turn k y).symm_apply_apply 1).trans (if_neg h).symm)
  -- the connections
  have hc (a : Bool) {x : M} (hx : x ∈ O ∩ O') :
      F.forms.IsSmoothAt (c a) x ∧ ∀ i, (c a x i).re = 0 := by
    have h1 {φ : M → ℝ} (hφ : IsSmoothFunction I φ) {w : M → ℍ[ℝ]}
        (hw : ∀ y ∈ O ∩ O', F.IsSmoothAt w y ∧ ‖w y‖ = 1)
        (h2 : ∀ y ∈ O ∩ O', c a y = φ y • F.gaugeTransform w 0 y) :
        F.forms.IsSmoothAt (c a) x ∧ ∀ i, (c a x i).re = 0 := by
      have h3 := isConnection_zero.isSmoothAt_gaugeTransform (eventually_of_mem (hP.mem_nhds hx) hw)
      refine ⟨(h3.1.smul (hφ.isSmoothFunctionAt x)).congr_of_eventuallyEq
        (eventually_of_mem (hP.mem_nhds hx) h2), fun i => ?_⟩
      rw [h2 x hx, PiLp.smul_apply, Quaternion.re_smul, h3.2 i, smul_zero]
    cases a
    · exact h1 (φ := fun y => 1 - f y) ((contMDiff_const (c := (1 : ℝ))).sub hf) hv
        fun y hy => if_pos hy
    · exact h1 hf (fun y hy => ⟨hi hy, by rw [norm_inv, (hv y hy).2, inv_one]⟩)
        fun y hy => if_pos hy
  have hc0 (a : Bool) {x : M} (ha : x ∈ s a) (hx : x ∉ O ∩ O') : c a =ᶠ[𝓝 x] 0 := by
    cases a
    · filter_upwards [eventually_nhdsSet_iff_forall.1 hf1 x fun h => hx ⟨h, ha⟩] with y hy
      show (if y ∈ O ∩ O' then (1 - f y) • F.gaugeTransform v 0 y else 0) = 0
      rw [hy, sub_self, zero_smul, ite_self]
    · filter_upwards [eventually_nhdsSet_iff_forall.1 hf0 x fun h => hx ⟨ha, h⟩] with y hy
      show (if y ∈ O ∩ O' then f y • F.gaugeTransform (fun y => (v y)⁻¹) 0 y else 0) = 0
      rw [hy, zero_smul, ite_self]
  refine ⟨u, c, ?_, fun _ => rfl, fun _ hx => if_pos hx, funext fun x => (indicator_apply (O ∩ O')
    (fun x => f x • F.gaugeTransform (fun y => (v y)⁻¹) 0 x) x).symm⟩
  exact
  { norm_eq_one := fun a x => hu a (proj x)
    measurable := hm
    re_eq_zero := fun a x i => by
      by_cases hx : proj x ∈ O ∩ O'
      · exact (hc a hx).2 i
      · exact congrArg (fun z : FormSpace => (z i).re) (if_neg hx)
    isSmoothAt := fun {a x} ha => (MetricBundle.isSmoothAt_proj (F := F.forms) (f := c a)).1 <| by
      by_cases hx : proj x ∈ O ∩ O'
      · exact (hc a hx).1
      · exact (MetricBundle.isSmooth_zero.isSmoothAt _).congr_of_eventuallyEq (hc0 a ha hx)
    isSmoothAt_ratio := fun {a b x} ha hb => (MetricBundle.isSmoothAt_proj (F := F.toMetricBundle)
      (f := fun y => u a y * star (u b y))).1 (hr a b ha hb)
    gaugeTransform_eq := fun {a b x} ha hb => by
      show F.onCover.gaugeTransform ((fun y => u a y * star (u b y)) ∘ proj) (c a ∘ proj) x =
        c b (proj x)
      rw [← gaugeTransform_proj (hr _ _ ha hb).isDiffAt]
      match a, b with
      | true, true | false, false =>
        rw [gaugeTransform_congr (.of_eq (hr3 _)), gaugeTransform_one]
      | true, false =>
        have hx : proj x ∈ O ∩ O' := ⟨ha, hb⟩
        rw [gaugeTransform_congr (hr1 hx), gaugeTransform_smul_gaugeTransform (hv _ hx).1 (hi hx)
          (inv_ne_zero (h0 hx)) (eventually_of_mem (hP.mem_nhds hx) fun y hy =>
            inv_mul_cancel₀ (h0 hy)) (if_pos hx)]
        exact (if_pos hx).symm
      | false, true =>
        have hx : proj x ∈ O ∩ O' := ⟨hb, ha⟩
        rw [gaugeTransform_congr (hr2 hx), gaugeTransform_smul_gaugeTransform (hi hx) (hv _ hx).1
          (h0 hx) (eventually_of_mem (hP.mem_nhds hx) fun y hy => mul_inv_cancel₀ (h0 hy))
            (if_pos hx), sub_sub_cancel]
        exact (if_pos hx).symm }

/-- **Bundles which are changed in a small set.** -/
theorem exists_isGlued [T2Space M] (F : QuaternionBundle T) (hO : IsOpen O) (hO' : IsOpen O')
    (hOO' : O ∪ O' = univ) (hv : ∀ x ∈ O ∩ O', F.IsSmoothAt v x ∧ ‖v x‖ = 1) {C D : Set M}
    (hD : IsCompact D) (hDC : Disjoint D C) (hO'D : O' ⊆ D) :
    ∃ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b b' : M → FormSpace), F'.IsRelative F C ∧ F'.IsGlued F O O' v U b b' ∧
        ∀ x ∉ D, b x = 0 := by
  obtain ⟨f, hf, hf0, hf1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO'.isClosed_compl
    hO.isClosed_compl (disjoint_compl_left_iff_subset.2 (compl_subset_iff_union.2 hOO'))
  obtain ⟨u, c, h, hu, huv, hc⟩ := exists_isGluing hO hO' hv hf hf0 hf1
  have hc' (x : M) (hx : x ∉ D) : c true x = 0 := by
    rw [hc]
    exact indicator_of_notMem (fun h => hx (hO'D h.2)) _
  obtain ⟨h1, U, b', h2⟩ := isGlued_glue (fun a => by cases a <;> assumption)
    (fun x => (hOO'.ge (mem_univ x)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) h hu huv hD hDC
      hc' hO'D
  exact ⟨_, _, U, _, b', h1, h2, fun x hx => neg_eq_zero.2 (hc' x hx)⟩

end FurtherProofs.Orbifold.QuaternionBundle

end
