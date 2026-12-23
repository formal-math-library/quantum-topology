/-
The slices of a covering of a surface with a plug near time zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckWords
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Trade

/-!
# The slab near time zero

Near time zero the covering of the product of the plane and a banded surface with a plug is a slab
whose slices consist of copies of the surface.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface.slab`: the slab.
* `FurtherProofs.PropertyP.BandedSurface.IsSheets`: the copies of the neck of genus two.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.isCompact_preimage_plane`: parts without zeros are
  compact.
* `FurtherProofs.PropertyP.BandedSurface.isHomotopic_prod`: the angle of the covering.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The part of the space of roots over a compact set without zeros is compact. -/
theorem RootSpace.isCompact_preimage_proj {W : Type*} [TopologicalSpace W] [T2Space W] {k : ℕ}
    {F : C(W, ℂ)} (hk : k ≠ 0) {C : Set W} (hC : IsCompact C) (hF : ∀ w ∈ C, F w ≠ 0) :
    IsCompact (proj ⁻¹' C : Set (RootSpace k F)) := by
  obtain ⟨M, hM⟩ := (hC.image F.continuous.norm).bddAbove
  have h1 : ∀ z : ℂ, ‖z‖ ^ k ≤ M → ‖z‖ ≤ max 1 M := fun z hz => by
    rcases le_total ‖z‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ h hk).trans hz).trans (le_max_right _ _)
  have h2 : IsCompact ((C ×ˢ Metric.closedBall (0 : ℂ) (max 1 M)) ∩ {p | F p.1 = p.2 ^ k}) :=
    (hC.prod (isCompact_closedBall _ _)).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  convert (isInducing_val.isCompact_preimage_iff ?_).2 h2 using 1
  · ext p
    refine ⟨fun hp => ⟨⟨hp, ?_⟩, p.root_pow.symm⟩, fun hp => hp.1.1⟩
    rw [mem_closedBall_zero_iff]
    refine h1 _ ?_
    rw [← norm_pow, p.root_pow]
    exact hM (mem_image_of_mem _ hp)
  · rintro ⟨w, z⟩ ⟨⟨hw, -⟩, h⟩
    have hz : z ≠ 0 := fun h0 => hF w hw (by simpa [h0, hk] using h)
    exact ⟨.mk w z hz h, rfl⟩

namespace BandedSurface

variable (B : BandedSurface) {U : ℂ → ℂ} (hU : IsPlug U) (k : ℕ) [NeZero k]

/-- The map across the band vanishes at the times `1` and `-1` only. -/
theorem hole_ne_zero {ζ : ℂ} (h : |planeTime ζ| ≠ 1) (s : B) : B.hole hU.isPlaneFun (ζ, s) ≠ 0 := by
  show bandExtend B.band (fun p : ℂ × ℝ => Canon.Band.phase p.2 *
    U (p.2 + planeTime p.1 * Complex.I)) (ζ, s) ≠ 0
  by_cases hs : s ∈ range B.band
  · obtain ⟨q, rfl⟩ := hs
    rw [bandExtend_apply B.isAnnularBand]
    refine mul_ne_zero (Circle.coe_ne_zero _) fun h0 => h ?_
    rcases (hU.eq_zero_iff _).1 h0 with h1 | h1 <;> simpa using congrArg (fun z => |z.im|) h1
  · rw [bandExtend_of_notMem _ _ hs]
    exact one_ne_zero

variable {k}

/-- The part over a compact set of the plane without zeros is compact. -/
theorem isCompact_preimage_plane {C : Set ℂ} (hC : IsCompact C)
    (h : ∀ ζ ∈ C, (Real.exp (-1) < ‖ζ‖ ∧ ‖ζ‖ < Real.exp 1) ∧ |planeTime ζ| ≠ 1) :
    IsCompact {x | (B.base hU.isPlaneFun k x).proj.1 ∈ C} := by
  have h1 : IsCompact (RootSpace.proj ⁻¹' (C ×ˢ univ) : Set (RootSpace k (B.hole hU.isPlaneFun))) :=
    RootSpace.isCompact_preimage_proj (NeZero.ne k) (hC.prod isCompact_univ)
      fun p hp => B.hole_ne_zero hU (h _ hp.1).2 p.2
  have h2 : {x | (B.base hU.isPlaneFun k x).proj.1 ∈ C} =
      B.base hU.isPlaneFun k ⁻¹' (RootSpace.proj ⁻¹' (C ×ˢ univ)) :=
    Set.ext fun x => (and_iff_left (mem_univ _)).symm
  rw [h2]
  exact IsLabelling.isCompact_preimage_base h1 fun p hp => (h _ hp.1).1

theorem contMDiff_time {V : ℂ → ℂ} (hV : IsPlaneFun V) :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (B.time hV k) :=
  contDiff_planeTime.contMDiff.comp
    ((contMDiff_fst.comp RootSpace.contMDiff_proj).comp IsLabelling.contMDiff_base)

theorem time_smul {V : ℂ → ℂ} (hV : IsPlaneFun V) (g : Fin 2 → ℤˣ) (x : B.piece hV k) :
    B.time hV k (g • x) = B.time hV k x := by
  rw [time, time, show B.base hV k (g • x) = B.base hV k x from IsLabelling.base_smul g x]

variable (k) in
/-- The slices near time zero. -/
def slab : Slab (B.piece hU.isPlaneFun k) where
  region := {x | B.time hU.isPlaneFun k x + 1 / 2 ∈ Ioo 0 1}
  time x := B.time hU.isPlaneFun k x + 1 / 2
  isOpen_region := isOpen_Ioo.preimage ((B.contMDiff_time _).continuous.add continuous_const)
  smul_mem g x hx := by rwa [mem_ofPred, B.time_smul]
  time_smul g x _ := by rw [B.time_smul]
  contMDiffOn_time := ((contDiff_id.add contDiff_const).contMDiff.comp
    (B.contMDiff_time hU.isPlaneFun)).contMDiffOn
  isCompact {a b} ha hb := by
    have h1 : IsCompact {ζ : ℂ | planeTime ζ + 1 / 2 ∈ Icc a b} := by
      refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
        (isClosed_Icc.preimage (contDiff_planeTime.continuous.add continuous_const)) fun ζ hζ => ?_
      rw [mem_closedBall_zero_iff]
      have h1 : planeTime ζ + 1 / 2 ≤ b := hζ.2
      rw [planeTime] at h1
      nlinarith [norm_nonneg ζ]
    convert B.isCompact_preimage_plane hU h1 fun ζ hζ => ?_ using 1
    · ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩, hx⟩⟩
    · have h2 : 2 ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos h2
      obtain ⟨h4, h5⟩ : a ≤ planeTime ζ + 1 / 2 ∧ planeTime ζ + 1 / 2 ≤ b := hζ
      refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
      · rw [planeTime] at h4
        nlinarith [norm_nonneg ζ]
      · rw [planeTime] at h5
        nlinarith [norm_nonneg ζ]
      · rcases (abs_eq zero_le_one).1 h with h | h <;> linarith

/-- The parts `c i` of the covering are its sheets near time zero. -/
structure IsSheets (c : Fin k → B.neck.piece → B.piece hU.isPlaneFun k) : Prop where
  isPart (i : Fin k) : Piece.IsPart (c i)
  disjoint : Pairwise (Disjoint on fun i => range (c i))
  iUnion_range : ⋃ i, range (c i) = {x | |B.time hU.isPlaneFun k x| < 1 / 2}
  time_eq (i : Fin k) (y : B.neck.piece) :
    B.time hU.isPlaneFun k (c i y) = Real.log ‖B.neck.plane y‖ / 2
  exists_angle (i : Fin k) : ∃ φ : B.neck.piece → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ ∧
    (∀ (g : Fin 2 → ℤˣ) y, φ (g • y) = φ y) ∧ ∀ y, ∃ r : ℝ, 0 < r ∧
      (B.base hU.isPlaneFun k (c i y)).proj.1 / (B.base hU.isPlaneFun k (c i y)).root =
        r * (B.neck.plane y * Complex.exp (φ y * Complex.I))

variable (k) in
theorem exists_isSheets : ∃ c : Fin k → B.neck.piece → B.piece hU.isPlaneFun k,
    B.IsSheets hU c := by
  obtain ⟨c, φ, h1, h2, h3, h4⟩ := B.exists_sheets hU k
  exact ⟨c, h1, h2, h3, fun i y => ((h4 i).2.2 y).1, fun i => ⟨φ i, (h4 i).1, (h4 i).2.1, fun y =>
    ((h4 i).2.2 y).2⟩⟩

variable {B hU} {c : Fin k → B.neck.piece → B.piece hU.isPlaneFun k} (hc : B.IsSheets hU c)
  {Y : TwistedSpace} {κ : B.piece hU.isPlaneFun k → Y.toPiece} (hκ : Piece.IsPart κ)

include hc hκ

theorem region_map_slab : ((B.slab hU k).map hκ).region = ⋃ i, range (κ ∘ c i) := by
  have h1 : (B.slab hU k).region = ⋃ i, range (c i) := by
    rw [hc.iUnion_range]
    ext x
    show B.time hU.isPlaneFun k x + 1 / 2 ∈ Ioo (0 : ℝ) 1 ↔ _
    rw [mem_ofPred, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  show κ '' (B.slab hU k).region = _
  rw [h1, image_iUnion]
  simp only [range_comp]

/-- Functions on one sheet, constant on the others. -/
theorem contMDiffOn_extend {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : B.neck.piece → F} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ f) (a : F) (i : Fin k) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, F) ∞ (extend (κ ∘ c i) f fun _ => a)
      ((B.slab hU k).map hκ).region := by
  rw [region_map_slab hc hκ]
  intro x hx
  obtain ⟨j, y, rfl⟩ := mem_iUnion.1 hx
  have hi := hκ.comp (hc.isPart i)
  have hj := hκ.comp (hc.isPart j)
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hij : i = j
  · subst hij
    have h1 : extend (κ ∘ c i) f (fun _ => a) ∘ (κ ∘ c i) = f := funext fun x =>
      hi.injective.extend_apply _ _ x
    refine (hi.isLocalDiffeomorph y).contMDiffAt_comp_iff.1 ?_
    rw [h1]
    exact hf y
  · have h0 : ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ (fun _ : Y.toPiece => a) ((κ ∘ c j) y) := contMDiffAt_const
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hj.isOpenEmbedding.isOpen_range.mem_nhds ⟨y, rfl⟩] with z hz
    refine extend_apply' _ _ _ fun ⟨w, hw⟩ => ?_
    obtain ⟨y', rfl⟩ := hz
    exact disjoint_left.1 (hc.disjoint hij) ⟨w, rfl⟩ ⟨y', (hκ.injective hw).symm⟩

/-- The angle in one sheet, as a map of the slab to the circle. -/
theorem exists_isNeckAngle (i : Fin k) : ∃ E : ((B.slab hU k).map hκ).angles,
    B.neck.IsNeckAngle ((B.slab hU k).map hκ) (κ ∘ c i) E.1 := by
  have hi := hκ.comp (hc.isPart i)
  have h1 := B.neck.isAngle_slab
  have hr := region_map_slab hc hκ
  have hmem : ∀ y, (κ ∘ c i) y ∈ ((B.slab hU k).map hκ).region := fun y =>
    hr.ge (mem_iUnion.2 ⟨i, y, rfl⟩)
  let E : Y.toPiece → ℂ := extend (κ ∘ c i) (fun y => B.neck.plane y / ‖B.neck.plane y‖) fun _ => 1
  have hE : ∀ y, E ((κ ∘ c i) y) = B.neck.plane y / ‖B.neck.plane y‖ := fun y =>
    hi.injective.extend_apply _ _ y
  have hE' : ∀ y, y ∉ range (κ ∘ c i) → E y = 1 := fun y hy => extend_apply' _ _ _ hy
  refine ⟨⟨E, contMDiffOn_extend hc hκ (contMDiffOn_univ.1 h1.contMDiffOn) 1 i, fun y hy => ?_,
    fun g y hy => ?_⟩, hi, hmem, fun y => ?_, hE, fun _ h => hE' _ h⟩
  · by_cases h : y ∈ range (κ ∘ c i)
    · obtain ⟨y, rfl⟩ := h
      rw [hE]
      exact h1.norm_eq_one y trivial
    · rw [hE' y h, norm_one]
  · by_cases h : y ∈ range (κ ∘ c i)
    · obtain ⟨y, rfl⟩ := h
      rw [← hi.map_smul, hE, hE]
      exact h1.apply_smul g y trivial
    · rw [hE' y h, hE']
      rintro ⟨w, hw⟩
      exact h ⟨g⁻¹ • w, by rw [hi.map_smul, hw, inv_smul_smul]⟩
  · show extend κ (B.slab hU k).time 0 (κ (c i y)) = (Real.log ‖B.neck.plane y‖ + 1) / 2
    rw [hκ.injective.extend_apply]
    show B.time hU.isPlaneFun k (c i y) + 1 / 2 = _
    rw [hc.time_eq, add_div]

/-- The angle of the covering is that of all sheets together. -/
theorem isHomotopic_prod {E : Fin k → ((B.slab hU k).map hκ).angles}
    (hE : ∀ i, B.neck.IsNeckAngle ((B.slab hU k).map hκ) (κ ∘ c i) (E i).1)
    {F : ((B.slab hU k).map hκ).angles} (hF : ∀ y ∈ (B.slab hU k).region, ∃ r : ℝ, 0 < r ∧
      (B.base hU.isPlaneFun k y).proj.1 / (B.base hU.isPlaneFun k y).root = r * F.1 (κ y)) :
    ((B.slab hU k).map hκ).IsHomotopic F (∏ i, E i) := by
  have hr := region_map_slab hc hκ
  choose φ hφ hφg hφE using hc.exists_angle
  let ψ : Fin k → Y.toPiece → ℝ := fun i => extend (κ ∘ c i) (fun y => -φ i y) fun _ => 0
  have hi : ∀ i, Piece.IsPart (κ ∘ c i) := fun i => hκ.comp (hc.isPart i)
  have hd : ∀ i j y, i ≠ j → (κ ∘ c j) y ∉ range (κ ∘ c i) := fun i j y hij ⟨w, hw⟩ =>
    disjoint_left.1 (hc.disjoint hij) ⟨w, rfl⟩ ⟨y, (hκ.injective hw).symm⟩
  have hψ0 : ∀ i j y, i ≠ j → ψ i ((κ ∘ c j) y) = 0 := fun i j y hij =>
    extend_apply' _ _ _ (hd i j y hij)
  have hψ : ∀ j y, ∑ i, ψ i ((κ ∘ c j) y) = -φ j y := fun j y =>
    (Finset.sum_eq_single j (fun i _ hij => hψ0 i j y hij) (by simp)).trans
      ((hi j).injective.extend_apply _ _ y)
  refine ⟨fun x => ∑ i, ψ i x, ?_, fun g x hx => ?_, fun x hx => ?_⟩
  · exact contMDiffOn_finsetSum fun i _ => contMDiffOn_extend hc hκ
      (f := fun y => -φ i y) (hφ i).neg 0 i
  · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 (hr.le hx)
    rw [← (hi j).map_smul]
    exact (hψ j (g • y)).trans ((congrArg _ (hφg j g y)).trans (hψ j y).symm)
  · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 (hr.le hx)
    have h1 : (∏ i, E i).1 ((κ ∘ c j) y) = B.neck.plane y / ‖B.neck.plane y‖ := by
      rw [Submonoid.coe_finsetProd, Finset.prod_apply, Finset.prod_eq_single j
        (fun i _ hij => (hE i).eq_one hx (hd i j y hij)) (by simp), (hE j).apply_eq]
    have h2 : c j y ∈ (B.slab hU k).region := by
      obtain ⟨z, hz, h⟩ := hx
      rwa [← hκ.injective h]
    obtain ⟨r, hr0, hr1⟩ := hF _ h2
    obtain ⟨r', hr0', hr1'⟩ := hφE j y
    have h3 : ‖F.1 ((κ ∘ c j) y)‖ = 1 := F.2.norm_eq_one _ hx
    have h4 : (r : ℂ) * F.1 ((κ ∘ c j) y) =
        r' * (B.neck.plane y * Complex.exp (φ j y * Complex.I)) := hr1.symm.trans hr1'
    have h5 : r = r' * ‖B.neck.plane y‖ := by
      have h6 := congrArg norm h4
      rwa [norm_mul, norm_mul, norm_mul, h3, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hr0'.le, mul_one,
        mul_one] at h6
    have h6 : (‖B.neck.plane y‖ : ℂ) ≠ 0 := by
      simpa using SurfaceNeck.plane_ne_zero y
    have h7 : (r' : ℂ) ≠ 0 := by exact_mod_cast hr0'.ne'
    show _ = _ * Complex.exp ((∑ i, ψ i ((κ ∘ c j) y) : ℝ) * Complex.I)
    rw [h1, hψ, div_eq_iff h6, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    rw [h5, Complex.ofReal_mul, mul_assoc] at h4
    have h8 := mul_left_cancel₀ h7 h4
    rw [mul_right_comm, mul_comm (F.1 _), h8, mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _),
      mul_one]

end BandedSurface

end FurtherProofs.PropertyP
