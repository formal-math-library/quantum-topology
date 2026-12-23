/-
The actions of curves that tend to the same cylinder.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitAction
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CurveEnds

/-!
# Actions at the ends of curves

Two curves that tend to translates of one cylinder, at two punctures or at infinity, become equal
with all derivatives on half annuli, in affine coordinates and with their covectors scaled.  So the
actions of their half circles have the same limit.

## Main results

* `KnotContact.Gluing.HasCylinderAt.tendsto_halfAction`: the actions at a puncture.
* `KnotContact.Gluing.HasCylinderAtTop.tendsto_halfAction`: the actions at infinity.
-/

open Set Filter Topology Metric Bornology
open scoped ContDiff

namespace KnotContact.Gluing

open Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R R₁ R₂ : ℝ} {V : Cylinders ι} {i : ι}
  {T T' S S' : Target} {f f' : ℂ → Phase} {A : ℝ}

/-- Near an end a curve tends to the same translate of a cylinder as another one, which is dilated
by `d`.  Then the actions of their half circles have the same limit. -/
theorem tendsto_halfAction_of_ring (hV : IsSetting 𝒯 L R V) (hT' : T' ∈ 𝒯) (hS : S ∈ 𝒯)
    (hS' : S' ∈ 𝒯) {x x' s s' : ℝ} {l : Filter ℝ} [l.IsCountablyGenerated] (hl : ∀ᶠ r in l, 0 < r)
    (hdl : ∀ d : ℝ, 0 < d → Tendsto (fun r => d * r) l l) (hs : 0 < s) (hs' : 0 < s')
    (hf : ∀ᶠ r in l, IsBoundedCurve S L R₁ upperHalf (halfRing x r) f)
    (hf' : ∀ᶠ r in l, IsBoundedCurve S' L R₂ upperHalf (halfRing x' r) f')
    (hlim : ∀ ε > 0, ∀ᶠ r in l, ∀ z ∈ halfRing x r ∩ upperHalf,
      relDist (f z) (scaleFibre s (V.map i (z - x))) ≤ ε)
    (hlim' : ∀ ε > 0, ∀ᶠ r in l, ∀ z ∈ halfRing x' r ∩ upperHalf,
      relDist (f' z) (scaleFibre s' (V.map i (z - x'))) ≤ ε)
    (hA : Tendsto (T'.halfAction f' x') l (𝓝 A))
    (hw : ∀ᶠ r in l, ∀ z ∈ halfRing x r ∩ upperHalf, T.weight (f z) = T'.weight (f z)) :
    Tendsto (T.halfAction f x) l (𝓝 A) := by
  obtain ⟨κ, hκ0, hκ⟩ := hV.exists_exponent i
  obtain ⟨T₀, -, hc, -⟩ := hV.isBoundedCurve i
  -- the dilation
  obtain ⟨d, hd, hsd⟩ : ∃ d : ℝ, 0 < d ∧ s' * d ^ κ = s :=
    ⟨(s / s') ^ κ⁻¹, by positivity, by
      rw [Real.rpow_inv_rpow (by positivity) hκ0, mul_div_cancel₀ _ hs'.ne']⟩
  have hring : halfRing 0 1 ∩ upperHalf ⊆ {0}ᶜ ∩ upperHalf :=
    let ⟨_, _, h1, h2⟩ := exists_isCompact_halfRing
    h1.trans h2
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hl)
  set r : ℕ → ℝ := fun n => ns (n + N)
  have hr (n : ℕ) : 0 < r n := hN _ (Nat.le_add_left N n)
  have hrl : Tendsto r atTop l := hns.comp (tendsto_add_atTop_nat N)
  have hrl' := (hdl d hd).comp hrl
  obtain ⟨-, h1, h2⟩ := hV.isFamily.tendstoSmoothlyOn_ring hV.isLagrangianCone hS hr hs
    hc.contDiffOn hc.mapsTo hκ (hrl.eventually hf) fun ε hε => hrl.eventually (hlim ε hε)
  obtain ⟨-, h1', h2'⟩ := hV.isFamily.tendstoSmoothlyOn_ring hV.isLagrangianCone hS'
    (fun n => mul_pos hd (hr n)) hs' hc.contDiffOn hc.mapsTo hκ (hrl'.eventually hf')
    fun ε hε => hrl'.eventually (hlim' ε hε)
  have hc' (n : ℕ) : 0 < (s * r n ^ κ)⁻¹ :=
    inv_pos.2 (mul_pos hs (Real.rpow_pos_of_pos (hr n) κ))
  have heq (n : ℕ) : (s' * (d * r n) ^ κ)⁻¹ = (s * r n ^ κ)⁻¹ := by
    rw [Real.mul_rpow hd.le (hr n).le, ← mul_assoc, hsd]
  simp only [heq] at h1' h2'
  obtain ⟨T₁, hT₁, φ, hφ, hlimT⟩ := hV.isFamily.exists_limit
    (fun n => T'.scale (s * r n ^ κ)⁻¹⁻¹)
    fun n => hV.isFamily.scale_mem T' hT' _ (inv_pos.2 (hc' n))
  have key {u : ℕ → ℂ → Phase} (h1 : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n)
      (halfRing 0 1 ∩ upperHalf) ∧ MapsTo (u n) (halfRing 0 1 ∩ upperHalf) punctured)
      (h2 : TendstoSmoothlyOn upperHalf (halfRing 0 1) u (V.map i)) :
      Tendsto (fun n => (T'.scale (s * r (φ n) ^ κ)⁻¹⁻¹).halfAction (u (φ n)) 0 1) atTop
        (𝓝 (T₁.halfAction (V.map i) 0 1)) :=
    (h2.comp hφ.tendsto_atTop).tendsto_halfAction (hc.contDiffOn.mono hring)
      (hc.mapsTo.mono_left hring) (hφ.tendsto_atTop.eventually h1) (isOpen_halfRing 0 1) hlimT
      (hV.isFamily.contDiffOn_weight T₁ hT₁) (fun n => hV.isFamily.contDiffOn_weight _
        (hV.isFamily.scale_mem T' hT' _ (inv_pos.2 (hc' (φ n)))))
      (x := fun _ => 0) (r := fun _ => 1) tendsto_const_nhds tendsto_const_nhds one_pos
      fun z _ hz => by
        rw [halfRing, mem_ofPred_eq, hz]
        norm_num
  have h3 := ((key h1 h2).sub (key h1' h2')).add
    (hA.comp (hrl'.comp hφ.tendsto_atTop))
  rw [sub_self, zero_add] at h3
  refine ⟨fun n => φ n + N, h3.congr' ?_⟩
  filter_upwards [(hrl.comp hφ.tendsto_atTop).eventually hw] with n hn
  have h4 {w : ℂ → Phase} {y t : ℝ} (ht : 0 < t) : (T'.scale (s * r (φ n) ^ κ)⁻¹⁻¹).halfAction
      (fun z => scaleFibre (s * r (φ n) ^ κ)⁻¹ (w (y + t * z))) 0 1 = T'.halfAction w y t := by
    rw [Target.halfAction_scale (hc' (φ n)) one_pos 0, Target.halfAction_comp_affine ht one_pos,
      mul_zero, add_zero, mul_one]
  rw [h4 (hr _), h4 (mul_pos hd (hr _)), Function.comp_apply, Function.comp_apply,
    Function.comp_apply, sub_add_cancel]
  refine (Target.halfAction_congr fun t ht => hn _ ⟨?_, halfCircle_mem (hr _).le ht x⟩).symm
  have h5 := hr (φ n)
  simp only [halfRing, mem_ofPred_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h5.le, Complex.norm_exp_ofReal_mul_I, mul_one, Function.comp_apply]
  exact ⟨by linarith, by linarith⟩

theorem tendsto_const_mul_nhdsGT {d : ℝ} (hd : 0 < d) :
    Tendsto (fun r => d * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_const_mul d).tendsto' 0 0 (mul_zero d)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hd hr

/-- **The action at a puncture** is that of every curve which tends to the same cylinder, if the
weights of the targets agree there. -/
theorem HasCylinderAt.tendsto_halfAction {a a' : ℝ} (hf : HasCylinderAt 𝒯 L R₁ V i a f)
    (hV : IsSetting 𝒯 L R V) (hf' : HasCylinderAt 𝒯 L R₂ V i a' f') (hT' : T' ∈ 𝒯)
    (hA : Tendsto (T'.halfAction f' a') (𝓝[>] 0) (𝓝 A))
    (hw : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ), T.weight (f z) = T'.weight (f z)) :
    Tendsto (T.halfAction f a) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨S, hS, ρ, hρ, hc, s, hs, hlim⟩ := hf
  obtain ⟨S', hS', ρ', hρ', hc', s', hs', hlim'⟩ := hf'
  have hball {b ρ : ℝ} (hρ : 0 < ρ) :
      ∀ᶠ r in 𝓝[>] 0, halfRing b r ⊆ ball (b : ℂ) ρ \ {(b : ℂ)} := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with r hr z hz
    refine ⟨mem_ball_iff_norm.2 (hz.2.trans (by linarith [hr.2])), fun h => ?_⟩
    have h1 := hz.1
    rw [mem_singleton_iff.1 h, sub_self, norm_zero] at h1
    linarith [hr.1]
  exact tendsto_halfAction_of_ring hV hT' hS hS' self_mem_nhdsWithin
    (fun d hd => tendsto_const_mul_nhdsGT hd) hs hs'
    ((hball hρ).mono fun r hr => hc.mono (isOpen_halfRing _ _) hr)
    ((hball hρ').mono fun r hr => hc'.mono (isOpen_halfRing _ _) hr)
    (fun ε hε => eventually_halfRing (hlim.eventually_le_const hε))
    (fun ε hε => eventually_halfRing (hlim'.eventually_le_const hε)) hA (eventually_halfRing hw)

/-- **The action at infinity** is that of every curve which tends to the same cylinder, if the
weights of the targets agree there. -/
theorem HasCylinderAtTop.tendsto_halfAction (hf : HasCylinderAtTop 𝒯 L R₁ V i f)
    (hV : IsSetting 𝒯 L R V) (hf' : HasCylinderAtTop 𝒯 L R₂ V i f') (hT' : T' ∈ 𝒯)
    (hA : Tendsto (T'.halfAction f' 0) atTop (𝓝 A))
    (hw : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, T.weight (f z) = T'.weight (f z)) :
    Tendsto (T.halfAction f 0) atTop (𝓝 A) := by
  obtain ⟨S, hS, ρ, hρ, hc, s, hs, hlim⟩ := hf
  obtain ⟨S', hS', ρ', hρ', hc', s', hs', hlim'⟩ := hf'
  have hball (ρ : ℝ) : ∀ᶠ r in atTop, halfRing 0 r ⊆ (closedBall (0 : ℂ) ρ)ᶜ := by
    filter_upwards [eventually_ge_atTop (2 * ρ)] with r hr z hz h
    have h1 := hz.1
    rw [Complex.ofReal_zero, sub_zero] at h1
    linarith [mem_closedBall_zero_iff.1 h]
  exact tendsto_halfAction_of_ring hV hT' hS hS' (eventually_gt_atTop 0)
    (fun d hd => tendsto_id.const_mul_atTop hd) hs hs'
    ((hball ρ).mono fun r hr => hc.mono (isOpen_halfRing _ _) hr)
    ((hball ρ').mono fun r hr => hc'.mono (isOpen_halfRing _ _) hr)
    (fun ε hε => eventually_halfRing_top (by simpa using hlim.eventually_le_const hε))
    (fun ε hε => eventually_halfRing_top (by simpa using hlim'.eventually_le_const hε)) hA
    (eventually_halfRing_top hw)

end KnotContact.Gluing
