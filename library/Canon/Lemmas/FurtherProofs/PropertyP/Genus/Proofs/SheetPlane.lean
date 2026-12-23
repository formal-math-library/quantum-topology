/-
The coverings with a plug as maps to the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointLists
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PlugTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.SheetSlab

/-!
# Coverings with a plug as maps to the plane

The quotient of the two coordinates of a covering with a plug is a map to the plane, which is made
large next to the end at the time `1`.  Its fibres at early times consist of the surfaces of the
sheets.  The fibres at late times consist of one surface and an odd torus next to the end.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface.sheetPlane`: the map to the plane.
* `FurtherProofs.PropertyP.BandedSurface.IsEndBump`: a bump which is supported next to the end,
  and the odd torus there.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.exists_isEndBump`
* `FurtherProofs.PropertyP.BandedSurface.IsEndBump.isPlaneMap`
-/

open scoped Manifold ContDiff ComplexConjugate Quaternion Topology
open Complex Filter Set Metric Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Parts

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {c c' : X → ℂ} {V W W' : Set X}
  {D D' : Set ℂ} {z : ℂ}

/-- One of two parts in which the fibres over a set are contained. -/
theorem IsPlaneMap.of_disjoint (hc : IsPlaneMap c V D) (hW : IsOpen W) (hW' : IsOpen W')
    (hg : ∀ (g : G), ∀ x ∈ W, g • x ∈ W) (hWV : W ⊆ V) (hd : Disjoint W W') (hD : D' ⊆ D)
    (h : ∀ x ∈ V, c x ∈ D' → x ∈ W ∪ W') : IsPlaneMap c W D' where
  isOpen := hW
  smul_mem g _ hx := hg g _ hx
  apply_smul g _ hx := hc.apply_smul g (hWV hx)
  contMDiffOn := hc.contMDiffOn.mono hWV
  isCompact {C} hC hCD := by
    have h1 : {x | x ∈ W ∧ c x ∈ C} = {x | x ∈ V ∧ c x ∈ C} \ W' := Set.ext fun x =>
      ⟨fun hx => ⟨⟨hWV hx.1, hx.2⟩, disjoint_left.1 hd hx.1⟩,
        fun hx => ⟨(h x hx.1.1 (hCD hx.1.2)).resolve_right hx.2, hx.1.2⟩⟩
    rw [h1]
    exact (hc.isCompact hC (hCD.trans hD)).diff hW'

theorem Place.IsPoint.congr {p : Place X} (hp : p.IsPoint c V z) (hV : IsOpen V)
    (h : EqOn c c' V) : p.IsPoint c' V z := by
  have h1 : p.zeros = {x | x ∈ V ∧ c' x = z} :=
    hp.zeros_eq.trans (Set.ext fun x => and_congr_right fun hx => by rw [h hx])
  obtain ⟨Q, L, h2, h3, h4, h5⟩ := hp.exists_eq
  refine ⟨h1, Q, L, h2, h3, h4, fun x hx => ?_⟩
  filter_upwards [h5 x hx, hV.mem_nhds (h1.subset hx).1] with y h6 h7
  rw [h6, h h7]

end Parts

namespace BandedSurface

variable (B : BandedSurface) {U : ℂ → ℂ} (hV : IsPlaneFun U) (hU : IsPlug U) (k : ℕ) [NeZero k]
  (β : ContDiffBump (0 : ℂ))

/-- The conjugate of the quotient of the two coordinates. -/
def ratio (x : B.piece hV k) : ℂ := conj ((B.base hV k x).proj.1 / (B.base hV k x).root)

/-- The map to the plane, which is made large where the root is small. -/
def sheetPlane (x : B.piece hU.isPlaneFun k) : ℂ := B.ratio hU.isPlaneFun k x *
  (‖(B.base hU.isPlaneFun k x).root‖ * Real.exp (2 * β (B.base hU.isPlaneFun k x).root) : ℝ)

variable {B hV hU k β}

variable (hV) in
theorem hole_of_notMem (ζ : ℂ) {s : B} (hs : s ∉ range B.band) : B.hole hV (ζ, s) = 1 :=
  bandExtend_of_notMem (fun p : ℂ × ℝ => Canon.Band.phase p.2 * U (p.2 + planeTime p.1 * I)) ζ hs

/-- The root has the norm one where the function on the plane is one. -/
theorem norm_root_eq_one {x : B.piece hV k} (hx : ∀ r : ℝ, U (r + B.time hV k x * I) = 1) :
    ‖(B.base hV k x).root‖ = 1 := by
  set b := B.base hV k x
  refine RootSpace.norm_root b ?_
  by_cases h : b.proj.2 ∈ range B.band
  · obtain ⟨q, hq⟩ := h
    rw [← Prod.mk.eta (p := b.proj), ← hq, hole_band, norm_mul, Circle.norm_coe, one_mul]
    exact (congrArg norm (hx q.2)).trans norm_one
  · exact (congrArg norm (hole_of_notMem hV b.proj.1 h)).trans norm_one

theorem norm_root_of_le {x : B.piece hV k} (hx : 3 ≤ |B.time hV k x|) :
    ‖(B.base hV k x).root‖ = 1 :=
  norm_root_eq_one fun r => hV.eq_one _ (hx.trans ((abs_im_le_norm _).trans_eq' (by simp)))

theorem norm_sheetPlane (x : B.piece hU.isPlaneFun k) : ‖B.sheetPlane hU k β x‖ =
    ‖(B.base hU.isPlaneFun k x).proj.1‖ * Real.exp (2 * β (B.base hU.isPlaneFun k x).root) := by
  have h := norm_pos_iff.2 (RootSpace.root_ne_zero (B.base hU.isPlaneFun k x))
  rw [sheetPlane, ratio, norm_mul, RCLike.norm_conj, norm_div, norm_real,
    Real.norm_of_nonneg (by positivity), ← mul_assoc, div_mul_cancel₀ _ h.ne']

theorem norm_proj_le (x : B.piece hU.isPlaneFun k) :
    ‖(B.base hU.isPlaneFun k x).proj.1‖ ≤ ‖B.sheetPlane hU k β x‖ := by
  rw [norm_sheetPlane]
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg two_pos.le β.nonneg))

theorem contMDiff_sheetPlane : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (B.sheetPlane hU k β) := fun x => by
  set b := B.base hU.isPlaneFun k x
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (fun x => ((B.base hU.isPlaneFun k x).proj.1,
      (B.base hU.isPlaneFun k x).root)) x :=
    ((contMDiff_fst.comp (RootSpace.contMDiff_proj.comp contMDiff_base)).prodMk_space
      ((RootSpace.contMDiff_root (B.contMDiff_bandExtend_plane hU.isPlaneFun)).comp
        contMDiff_base)) x
  have h0 : b.root ≠ 0 := RootSpace.root_ne_zero _
  have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => conj (p.1 / p.2) *
      (‖p.2‖ * Real.exp (2 * β p.2) : ℝ)) (b.proj.1, b.root) := by
    have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.2‖) (b.proj.1, b.root) := contDiffAt_snd.norm ℝ h0
    exact (conjCLE.contDiff.contDiffAt.comp _ (contDiffAt_fst.mul (contDiffAt_snd.inv h0))).mul
      (ofRealCLM.contDiff.contDiffAt.comp _ (h3.mul
        (contDiffAt_const.mul (β.contDiffAt.comp _ contDiffAt_snd)).exp))
  exact h2.contMDiffAt.comp x h1

theorem sheetPlane_smul (g : Fin 2 → ℤˣ) (x : B.piece hU.isPlaneFun k) :
    B.sheetPlane hU k β (g • x) = B.sheetPlane hU k β x := by
  simp only [sheetPlane, ratio, base_smul]

/-- Over negative numbers the coordinate of the plane is a negative multiple of the root. -/
theorem eq_neg_of_sheetPlane_eq {x : B.piece hU.isPlaneFun k} {r : ℝ} (hr : 0 ≤ r)
    (h : B.sheetPlane hU k β x = (-r : ℝ)) : (B.base hU.isPlaneFun k x).root *
      ‖(B.base hU.isPlaneFun k x).proj.1‖ =
        -‖(B.base hU.isPlaneFun k x).root‖ * (B.base hU.isPlaneFun k x).proj.1 := by
  set b := B.base hU.isPlaneFun k x with hb
  have h0 : b.root ≠ 0 := RootSpace.root_ne_zero _
  set t : ℝ := ‖b.root‖ * Real.exp (2 * β b.root) with ht
  have ht0 : 0 < t := mul_pos (norm_pos_iff.2 h0) (Real.exp_pos _)
  have h1 : b.proj.1 = -(r / t : ℝ) * b.root := by
    have h2 : conj (b.proj.1 / b.root) * t = (-r : ℝ) := h
    have h3 := congrArg conj h2
    rw [map_mul, conj_conj, conj_ofReal, conj_ofReal, ← eq_div_iff (ofReal_ne_zero.2 ht0.ne'),
      div_eq_iff h0] at h3
    rw [h3]
    push_cast
    ring
  have h2 : ‖b.proj.1‖ = r / t * ‖b.root‖ := by
    rw [h1, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2, h1]
  push_cast
  ring

variable (hU) in
/-- The map to the plane is made large in the neighbourhood of an end which the cut-off `β` gives,
and its fibres over negative numbers are there contained in a tube `j` around an odd torus. -/
structure IsEndBump (β : ContDiffBump (0 : ℂ))
    (j : torusPiece 0 isLocalFrameOn_planeFrame → B.piece hU.isPlaneFun k) : Prop where
  isPart : Piece.IsPart j
  rOut_lt : β.rOut < 1
  time_of_mem {x : B.piece hU.isPlaneFun k} : x ∈ range j →
    1 / 2 < B.time hU.isPlaneFun k x ∧ B.time hU.isPlaneFun k x < 4
  time_of_lt {x : B.piece hU.isPlaneFun k} : -(1 / 2) ≤ B.time hU.isPlaneFun k x →
    ‖(B.base hU.isPlaneFun k x).root‖ < β.rOut →
      1 / 2 < B.time hU.isPlaneFun k x ∧ B.time hU.isPlaneFun k x < 4
  mem_range {x : B.piece hU.isPlaneFun k} {r : ℝ} : -(1 / 2) ≤ B.time hU.isPlaneFun k x →
    β.rIn < ‖(B.base hU.isPlaneFun k x).root‖ → ‖(B.base hU.isPlaneFun k x).root‖ < β.rOut →
      0 ≤ r → B.sheetPlane hU k β x = (-r : ℝ) → x ∈ range j

variable (B hU k) in
theorem exists_isEndBump : ∃ β j, B.IsEndBump hU (k := k) β j := by
  obtain ⟨j, δ, hδ, hδ1, hj, h1, h2⟩ := B.exists_isPart_endTorus hU k
  refine ⟨⟨3 / 4 * δ, 5 / 4 * δ, by positivity, by linarith⟩, j, hj, ?_, fun hx => h1 _ hx,
    fun hx hr => (h2 _ hx (hr.trans (by show 5 / 4 * δ < _; linarith))).1,
    fun {x r} hx hr hr' hr0 h => ?_⟩
  · show 5 / 4 * δ < 1
    linarith
  · have hr1 : 3 / 4 * δ < ‖(B.base hU.isPlaneFun k x).root‖ := hr
    have hr2 : ‖(B.base hU.isPlaneFun k x).root‖ < 5 / 4 * δ := hr'
    refine (h2 x hx (by linarith)).2 ‖(B.base hU.isPlaneFun k x).root‖
      ⟨by linarith, by linarith⟩ (eq_neg_of_sheetPlane_eq hr0 h)

namespace IsEndBump

variable {j : torusPiece 0 isLocalFrameOn_planeFrame → B.piece hU.isPlaneFun k}
  (h : B.IsEndBump hU β j) {x : B.piece hU.isPlaneFun k}

/-- Away from the end the norm of the map to the plane is that of the coordinate. -/
theorem norm_eq (hx : β.rOut ≤ ‖(B.base hU.isPlaneFun k x).root‖) :
    ‖B.sheetPlane hU k β x‖ = ‖(B.base hU.isPlaneFun k x).proj.1‖ := by
  rw [norm_sheetPlane, β.zero_of_le_dist (by rwa [dist_zero_right]), mul_zero, Real.exp_zero,
    mul_one]

include h

theorem rOut_le (hx : -(1 / 2) ≤ B.time hU.isPlaneFun k x)
    (hx' : B.time hU.isPlaneFun k x ≤ 1 / 2 ∨ 4 ≤ B.time hU.isPlaneFun k x) :
    β.rOut ≤ ‖(B.base hU.isPlaneFun k x).root‖ := by
  by_contra! h1
  obtain ⟨h2, h3⟩ := h.time_of_lt hx h1
  rcases hx' with h4 | h4 <;> linarith

theorem sheetPlane_eq (hx : 3 ≤ |B.time hU.isPlaneFun k x|) :
    B.sheetPlane hU k β x = B.ratio hU.isPlaneFun k x := by
  have h1 := norm_root_of_le hx
  rw [sheetPlane, h1, β.zero_of_le_dist (by
    rw [dist_zero_right, h1]
    exact h.rOut_lt.le), mul_zero, Real.exp_zero, mul_one, ofReal_one, mul_one]

theorem rOut_le_of_norm (hx : -(1 / 2) ≤ B.time hU.isPlaneFun k x)
    (hx' : ‖B.sheetPlane hU k β x‖ ^ 2 ≤ 17 / 16) :
    β.rOut ≤ ‖(B.base hU.isPlaneFun k x).root‖ := by
  refine h.rOut_le hx (.inl ?_)
  have h1 : ‖(B.base hU.isPlaneFun k x).proj.1‖ ≤ ‖B.sheetPlane hU k β x‖ := norm_proj_le x
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hx'
  show 8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1) ≤ 1 / 2
  linarith

/-- Next to the end the map to the plane is large. -/
theorem exp_lt_norm (hx : -(1 / 2) ≤ B.time hU.isPlaneFun k x)
    (hr : ‖(B.base hU.isPlaneFun k x).root‖ ≤ β.rIn) :
    Real.exp 1 < ‖B.sheetPlane hU k β x‖ := by
  have h1 : 1 / 2 < 8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1) :=
    (h.time_of_lt hx (hr.trans_lt β.rIn_lt_rOut)).1
  have h2 : 1 < ‖(B.base hU.isPlaneFun k x).proj.1‖ := by
    nlinarith [norm_nonneg (B.base hU.isPlaneFun k x).proj.1]
  rw [norm_sheetPlane, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hr), mul_one]
  have h3 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
  nlinarith [Real.exp_pos 2]

/-- **The map to the plane is proper.** -/
theorem isPlaneMap : IsPlaneMap (B.sheetPlane hU k β) {x | -(1 / 2) < B.time hU.isPlaneFun k x}
    {z | 15 / 16 < ‖z‖ ^ 2 ∧ ‖z‖ < Real.exp 1} where
  isOpen := isOpen_lt continuous_const (B.contMDiff_time _).continuous
  smul_mem g x hx := by rwa [mem_ofPred, B.time_smul]
  apply_smul g x _ := sheetPlane_smul g x
  contMDiffOn := contMDiff_sheetPlane.contMDiffOn
  isCompact {C} hC hCD := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨a, ha, ha'⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨b, hb, hb'⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
    set r := min (‖a‖ ^ 2) 1
    have hr : 15 / 16 < r := lt_min (hCD ha).1 (by norm_num)
    let A : Set (ℂ × B) := {q | (r ≤ ‖q.1‖ ^ 2 ∧ ‖q.1‖ ≤ ‖b‖) ∧
      β.rIn ^ k ≤ ‖B.hole hU.isPlaneFun q‖}
    have hb1 : ‖b‖ < Real.exp 1 := (hCD hb).2
    have hA : IsCompact A := by
      refine ((isCompact_closedBall (0 : ℂ) ‖b‖).prod (isCompact_univ (X := B))).of_isClosed_subset
        (((isClosed_le continuous_const (continuous_fst.norm.pow 2)).inter
          (isClosed_le continuous_fst.norm continuous_const)).inter
            (isClosed_le continuous_const (B.hole hU.isPlaneFun).continuous.norm)) fun q hq => ?_
      exact ⟨mem_closedBall_zero_iff.2 hq.1.2, mem_univ _⟩
    have h1 : IsCompact (RootSpace.proj ⁻¹' A : Set (RootSpace k (B.hole hU.isPlaneFun))) :=
      RootSpace.isCompact_preimage_proj (NeZero.ne k) hA fun q hq => norm_pos_iff.1
        ((pow_pos β.rIn_pos k).trans_le hq.2)
    have h2 : IsCompact (B.base hU.isPlaneFun k ⁻¹' (RootSpace.proj ⁻¹' A)) :=
      IsLabelling.isCompact_preimage_base h1 fun p hp => by
        refine ⟨?_, hp.1.2.trans_lt hb1⟩
        have h3 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
        have h4 : 15 / 16 < ‖p.proj.1‖ ^ 2 := hr.trans_le hp.1.1
        nlinarith [norm_nonneg p.proj.1]
    have h3 : {x | x ∈ {x | -(1 / 2) < B.time hU.isPlaneFun k x} ∧ B.sheetPlane hU k β x ∈ C} =
        B.base hU.isPlaneFun k ⁻¹' (RootSpace.proj ⁻¹' A) ∩ B.sheetPlane hU k β ⁻¹' C := by
      ext x
      refine and_congr_left fun hx => ⟨fun hxt => ?_, fun hxA => ?_⟩
      · have h3 := (hCD hx).2
        have h4 : β.rIn < ‖(B.base hU.isPlaneFun k x).root‖ := by
          by_contra! h4
          exact (h.exp_lt_norm (le_of_lt hxt) h4).not_gt h3
        have h5 : ‖B.sheetPlane hU k β x‖ ≤ ‖b‖ := hb' hx
        have h6 : ‖a‖ ≤ ‖B.sheetPlane hU k β x‖ := ha' hx
        refine ⟨⟨?_, (norm_proj_le x).trans h5⟩, ?_⟩
        · rcases lt_or_ge ‖(B.base hU.isPlaneFun k x).root‖ β.rOut with h8 | h8
          · have h9 : 1 / 2 < 8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1) :=
              (h.time_of_lt (le_of_lt hxt) h8).1
            exact (min_le_right _ _).trans (by linarith)
          · rw [norm_eq h8] at h6
            exact (min_le_left _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h6 2)
        · have h8 := congrArg norm (B.base hU.isPlaneFun k x).root_pow
          rw [norm_pow] at h8
          rw [← h8]
          exact pow_le_pow_left₀ β.rIn_pos.le h4.le k
      · have h3 : 15 / 16 < ‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 := hr.trans_le hxA.1.1
        show -(1 / 2) < 8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1)
        linarith
    rw [h3]
    exact h2.inter_right (hC.isClosed.preimage contMDiff_sheetPlane.continuous)

end IsEndBump

end BandedSurface

end FurtherProofs.PropertyP
