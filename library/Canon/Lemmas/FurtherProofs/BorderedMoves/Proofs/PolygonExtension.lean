/-
Extending an embedding of the radii of a polygon surface to a homeomorphism.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonDisc
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BandStrips
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.SurfaceType
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.DiscExtension

/-!
# Extension from the radii

Near the marked disc and the cores of the surface of a pointed matched circle let an injective map
to a closed surface of no larger genus be given.  What is left of the surface is a disc, so the map
extends to a homeomorphism.

## Main results

* `FurtherProofs.exists_discChart_compl_radii`: the disc.
* `FurtherProofs.exists_homeomorph_of_radii`: the extension.
-/

open Set Topology Metric Function BorderedFloer BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FurtherProofs

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The surface of a pointed matched circle has charts in the plane. -/
theorem hasPlaneCharts_surface : Canon.HasPlaneCharts Z.Surface := fun x => by
  obtain ⟨c, hc⟩ := Z.exists_chart x
  exact ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
    hc, trivial⟩

/-- A corner point off the edges of its piece is off the radii. -/
theorem mk_cornerPoint_notMem_radii {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 2))
    {w : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)}
    (hw : max |(w.2.1 : ℝ)| (w.2.2 : ℝ) < 1) :
    (Surface.mk (cornerPoint a w) : Z.Surface) ∉ Z.radii (1 / 2) := by
  rw [max_lt_iff] at hw
  have h : (Surface.mk (cornerPoint a w) : Z.Surface) =
      Z.planePoint (((1 - (w.2.2 : ℝ) / 2 : ℝ) : ℂ) * sidePoint w.1 (a * w.2.1)) :=
    (Z.planePoint_of_le (mem_closedBall_zero_iff.1 (cornerPoint a w).2)).symm
  rw [h]
  refine Z.mul_sidePoint_notMem_radii (by norm_num) ⟨by linarith, by linarith [w.2.2.2.1]⟩ ?_
  rw [abs_mul, abs_of_pos ha.1]
  nlinarith [ha.1, ha.2, hw.1, abs_nonneg (w.2.1 : ℝ)]

/-- A corner point on an edge of its piece is on the radii, for pieces that fill the sides. -/
theorem mk_cornerPoint_mem_radii {w : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)}
    (hw : 1 ≤ max |(w.2.1 : ℝ)| (w.2.2 : ℝ)) :
    (Surface.mk (cornerPoint (1 / 2) w) : Z.Surface) ∈ Z.radii (1 / 2) := by
  have hr : 1 - (w.2.2 : ℝ) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [w.2.2.2.2], by linarith [w.2.2.2.1]⟩
  have h : (Surface.mk (cornerPoint (1 / 2) w) : Z.Surface) =
      Z.planePoint (((1 - (w.2.2 : ℝ) / 2 : ℝ) : ℂ) * sidePoint w.1 (1 / 2 * w.2.1)) :=
    (Z.planePoint_of_le (mem_closedBall_zero_iff.1 (cornerPoint (1 / 2) w).2)).symm
  rw [h]
  rcases le_max_iff.1 hw with h1 | h1
  · refine Or.inr ?_
    rcases le_abs.1 h1 with h1 | h1
    · refine ⟨w.1, _, hr, ?_⟩
      rw [Z.polar_eq_mul_sidePoint hr, le_antisymm w.2.1.2.2 h1, mul_one]
    · refine ⟨(finRotate (4 * k)).symm w.1, _, hr, ?_⟩
      have h2 := sidePoint_finRotate ((finRotate (4 * k)).symm w.1) (1 / 2 * -1)
      rw [Equiv.apply_symm_apply] at h2
      rw [Z.polar_eq_mul_sidePoint hr, le_antisymm (by linarith : (w.2.1 : ℝ) ≤ -1) w.2.1.2.1, h2]
      norm_num
  · refine Or.inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_))
    rw [norm_mul, norm_sidePoint_eq, mul_one, Complex.norm_of_nonneg hr.1]
    linarith

/-- The pieces that fill the sides cover what is outside the open marked disc. -/
theorem exists_cornerPoint (hk : 0 < k) {x : Z.Surface} (hx : x ∉ Z.planePoint '' ball 0 (1 / 2)) :
    ∃ w : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1),
      Surface.mk (cornerPoint (1 / 2) w) = x := by
  rw [← mem_compl_iff, ← markedComplement_eq] at hx
  obtain ⟨r, t, hr, rfl⟩ := hx
  obtain ⟨q, u, hu, he⟩ := exists_sidePoint_eq_exp hk t
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  rw [Z.polar_eq_planePoint hr', he]
  refine (range_cornerPoint (Z := Z) (a := 1 / 2) (by norm_num)).ge ?_
  rcases le_or_gt u (1 / 2) with h | h
  · exact ⟨q, u, r, abs_le.2 ⟨by linarith [hu.1], h⟩, hr, (Z.polar_eq_mul_sidePoint hr' q u).symm⟩
  · refine ⟨finRotate _ q, u - 1, r, abs_le.2 ⟨by linarith, by linarith [hu.2]⟩, hr, ?_⟩
    rw [Z.polar_eq_mul_sidePoint hr', sidePoint_finRotate, sub_add_cancel]

/-- A compact subset of the open part of a closed disc lies in a round disc of a chart. -/
theorem exists_discChart_of_closedBall {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : Canon.HasPlaneCharts S) {B : Set S} (Φ : B ≃ₜ closedBall (0 : ℂ) 1) {K : Set S}
    (hK : IsCompact K) (hKB : ∀ x ∈ K, ∃ h : x ∈ B, ‖(Φ ⟨x, h⟩ : ℂ)‖ < 1) :
    ∃ e : ℂ → S, IsOpenEmbedding e ∧ K ⊆ e '' ball 0 1 ∧
      ∀ x ∈ range e, ∃ h : x ∈ B, ‖(Φ ⟨x, h⟩ : ℂ)‖ < 1 := by
  let u : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall
  have hu : ∀ z, u z ∈ ball (0 : ℂ) 1 := fun z =>
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  have huc : Continuous u := (OpenPartialHomeomorph.isOpenEmbedding _
    OpenPartialHomeomorph.univUnitBall_source).continuous
  let d : ℂ → S := fun z => Φ.symm ⟨u z, ball_subset_closedBall (hu z)⟩
  have hd : Continuous d :=
    continuous_subtype_val.comp (Φ.symm.continuous.comp (huc.subtype_mk _))
  have hdi : Injective d := fun z w h => by
    have h1 : u z = u w := congrArg Subtype.val (Φ.symm.injective (Subtype.ext h))
    exact OpenPartialHomeomorph.univUnitBall.injOn (mem_univ z) (mem_univ w) h1
  have hde : IsOpenEmbedding d := .of_continuous_injective_isOpenMap hd hdi fun V hV =>
    Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane hS hV hd.continuousOn hdi.injOn
  have hdr : ∀ x, x ∈ range d ↔ ∃ h : x ∈ B, ‖(Φ ⟨x, h⟩ : ℂ)‖ < 1 := fun x => by
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(Φ.symm _).2, ?_⟩
      have h := congrArg (fun v : closedBall (0 : ℂ) 1 => ‖(v : ℂ)‖)
        (Φ.apply_symm_apply ⟨u z, ball_subset_closedBall (hu z)⟩)
      exact h.trans_lt (mem_ball_zero_iff.1 (hu z))
    · rintro ⟨h, hx⟩
      have h1 : (Φ ⟨x, h⟩ : ℂ) ∈ (OpenPartialHomeomorph.univUnitBall (E := ℂ)).target :=
        mem_ball_zero_iff.2 hx
      refine ⟨OpenPartialHomeomorph.univUnitBall.symm (Φ ⟨x, h⟩), ?_⟩
      have h2 : u (OpenPartialHomeomorph.univUnitBall.symm (Φ ⟨x, h⟩ : ℂ)) = Φ ⟨x, h⟩ :=
        OpenPartialHomeomorph.univUnitBall.right_inv h1
      simp [d, h2]
  obtain ⟨R, hR, hKR⟩ := ((hde.isInducing.isCompact_preimage_iff fun x hx =>
    (hdr x).2 (hKB x hx)).2 hK).isBounded.subset_ball_lt 0 0
  refine ⟨fun z => d (R * z), hde.comp (Homeomorph.mulLeft₀ (R : ℂ)
    (by exact_mod_cast hR.ne')).isOpenEmbedding, fun x hx => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := (hdr x).2 (hKB x hx)
    have hz := mem_ball_zero_iff.1 (hKR hx)
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    refine ⟨z / R, ?_, congrArg d (mul_div_cancel₀ z hR')⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hR.le, div_lt_one hR]
    exact hz
  · rintro _ ⟨z, rfl⟩
    exact (hdr _).1 (mem_range_self _)

/-- Without points the surface outside the open marked disc is a disc about the vertex. -/
theorem exists_homeomorph_markedComplement (Z : PointedMatchedCircle 0) :
    ∃ Φ : Surface.markedComplement Z ≃ₜ closedBall (0 : ℂ) 1,
      ∀ (z : closedBall (0 : ℂ) 1) (x : Surface.markedComplement Z),
        (x : Z.Surface) = Surface.mk z → ‖(Φ x : ℂ)‖ = 2 - 2 * ‖(z : ℂ)‖ := by
  let g : ℂ → ℂ := fun z => ((2 / max ‖z‖ (1 / 2) - 2 : ℝ) : ℂ) * z
  have hg : Continuous g := by
    have h : ∀ z : ℂ, max ‖z‖ (1 / 2) ≠ 0 := fun z =>
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne'
    fun_prop (disch := exact h _)
  have hgn : ∀ z : ℂ, ‖z‖ ∈ Icc (1 / 2 : ℝ) 1 → ‖g z‖ = 2 - 2 * ‖z‖ := fun z hz => by
    have h0 : 0 < ‖z‖ := by linarith [hz.1]
    rw [norm_mul, Complex.norm_of_nonneg, max_eq_left hz.1]
    · field_simp
    · rw [max_eq_left hz.1, sub_nonneg, le_div_iff₀ h0]
      linarith [hz.2]
  have hg1 : ∀ z : ℂ, ‖z‖ = 1 → g z = 0 := fun z hz =>
    norm_eq_zero.1 ((hgn z ⟨by linarith, hz.le⟩).trans (by rw [hz]; norm_num))
  let f : Z.Surface → ℂ := Quot.lift (fun z => g z) fun x y h => by
    rcases h with ⟨p, -⟩ | ⟨hx, -, hy, -⟩
    · exact p.elim0
    · exact (hg1 x hx).trans (hg1 y hy).symm
  have hf : Continuous f := continuous_quot_lift _ (hg.comp continuous_subtype_val)
  have hrep : ∀ x ∈ Surface.markedComplement Z, ∃ z : closedBall (0 : ℂ) 1,
      ‖(z : ℂ)‖ ∈ Icc (1 / 2 : ℝ) 1 ∧ x = Surface.mk z := fun x hx => by
    rw [markedComplement_eq] at hx
    induction x using Quot.ind with
    | mk z =>
      have hz := mem_closedBall_zero_iff.1 z.2
      refine ⟨z, ⟨not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, Z.planePoint_of_le hz⟩, hz⟩, rfl⟩
  have hfn : ∀ x ∈ Surface.markedComplement Z, f x ∈ closedBall (0 : ℂ) 1 := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hrep x hx
    rw [mem_closedBall_zero_iff]
    exact (hgn z hz).trans_le (by linarith [hz.1])
  let F : Surface.markedComplement Z → closedBall (0 : ℂ) 1 := fun x => ⟨f x, hfn x x.2⟩
  have hF : Continuous F := (hf.comp continuous_subtype_val).subtype_mk _
  have hFi : Injective F := fun ⟨x, hx⟩ ⟨y, hy⟩ h => Subtype.ext (by
    obtain ⟨z, hz, rfl⟩ := hrep x hx
    obtain ⟨w, hw, rfl⟩ := hrep y hy
    have h1 : g z = g w := congrArg Subtype.val h
    have h2 : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by linarith [congrArg norm h1, hgn z hz, hgn w hw]
    rcases hz.2.eq_or_lt with h3 | h3
    · exact Surface.mk_eq_mk_iff.2 (Or.inr (Or.inr ⟨h3, by simp, h2 ▸ h3, by simp⟩))
    · refine congrArg Surface.mk (Subtype.ext ?_)
      simp only [g, ← h2] at h1
      refine mul_left_cancel₀ ?_ h1
      rw [max_eq_left hz.1, Complex.ofReal_ne_zero, sub_ne_zero]
      have h0 : 0 < ‖(z : ℂ)‖ := by linarith [hz.1]
      exact ((lt_div_iff₀ h0).2 (by linarith)).ne')
  have hFs : Surjective F := fun ⟨v, hv⟩ => by
    have hv1 := mem_closedBall_zero_iff.1 hv
    obtain ⟨z, hz, hzv⟩ : ∃ z : ℂ, ‖z‖ ∈ Icc (1 / 2 : ℝ) 1 ∧ g z = v := by
      rcases eq_or_ne v 0 with rfl | h0
      · exact ⟨1, by norm_num, hg1 1 norm_one⟩
      have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
      have hr : 0 < 1 - ‖v‖ / 2 := by linarith
      have hz : ‖((1 - ‖v‖ / 2) / ‖v‖ : ℝ) * v‖ = 1 - ‖v‖ / 2 := by
        rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hr.le hn.le), div_mul_cancel₀ _ hn.ne']
      refine ⟨((1 - ‖v‖ / 2) / ‖v‖ : ℝ) * v, by rw [hz]; constructor <;> linarith, ?_⟩
      have h1 : (2 / (1 - ‖v‖ / 2) - 2) * ((1 - ‖v‖ / 2) / ‖v‖) = 1 := by
        rw [sub_mul, div_mul_div_cancel₀ hr.ne', ← mul_div_assoc, ← sub_div,
          div_eq_one_iff_eq hn.ne']
        ring
      simp only [g]
      rw [hz, max_eq_left (by linarith), ← mul_assoc, ← Complex.ofReal_mul, h1,
        Complex.ofReal_one, one_mul]
    refine ⟨⟨Surface.mk ⟨z, mem_closedBall_zero_iff.2 hz.2⟩, ?_⟩, Subtype.ext hzv⟩
    rw [markedComplement_eq]
    rintro ⟨w, hw, h⟩
    rw [mem_ball_zero_iff] at hw
    rw [← Z.planePoint_of_le hz.2] at h
    rw [Z.eq_of_planePoint_eq (by linarith) hz.2 h] at hw
    linarith [hz.1]
  have : CompactSpace (Surface.markedComplement Z) := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    rw [markedComplement_eq]
    have h := Z.isOpenEmbedding_discEmb.isOpenMap _
      ((isOpen_ball : IsOpen (ball (0 : ℂ) (1 / 2))).preimage continuous_subtype_val)
    refine IsOpen.isClosed_compl ?_
    convert h using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, ball_subset_ball (by norm_num) hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  refine ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩), fun z x hx => ?_⟩
  have h1 : (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖ := by
    have h2 : (x : Z.Surface) ∉ Z.planePoint '' ball 0 (1 / 2) := by
      rw [← mem_compl_iff, ← markedComplement_eq]
      exact x.2
    rw [hx] at h2
    exact not_lt.1 fun h => h2 ⟨z, mem_ball_zero_iff.2 h,
      Z.planePoint_of_le (mem_closedBall_zero_iff.1 z.2)⟩
  show ‖f x‖ = _
  rw [hx]
  exact hgn z ⟨h1, mem_closedBall_zero_iff.1 z.2⟩

/-- **The disc off the radii.**  Outside a neighbourhood of the radii the surface lies in a disc off
the radii. -/
theorem exists_discChart_compl_radii {O : Set Z.Surface} (hO : IsOpen O)
    (hr : Z.radii (1 / 2) ⊆ O) : ∃ e : ℂ → Z.Surface, IsOpenEmbedding e ∧ (e '' ball 0 1)ᶜ ⊆ O ∧
      Disjoint (range e) (Z.radii (1 / 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨Φ, hΦ⟩ := exists_homeomorph_markedComplement Z
    have hrad : ∀ z : closedBall (0 : ℂ) 1,
        (Surface.mk z : Z.Surface) ∈ Z.radii (1 / 2) ↔ ‖(z : ℂ)‖ ≤ 1 / 2 := fun z => by
      have hz := mem_closedBall_zero_iff.1 z.2
      constructor
      · rintro (⟨w, hw, h⟩ | ⟨p, -⟩)
        · rw [mem_closedBall_zero_iff] at hw
          rwa [← Z.eq_of_planePoint_eq (by linarith) hz (h.trans (Z.planePoint_of_le hz).symm)]
        · exact p.elim0
      · exact fun h => Or.inl ⟨z, mem_closedBall_zero_iff.2 h, Z.planePoint_of_le hz⟩
    have hmem : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 < ‖(z : ℂ)‖ →
        (Surface.mk z : Z.Surface) ∈ Surface.markedComplement Z := fun z hz => by
      rw [markedComplement_eq]
      rintro ⟨w, hw, h⟩
      exact not_le.2 hz ((hrad z).1 (h ▸ Or.inl (mem_image_of_mem _ (ball_subset_closedBall hw))))
    obtain ⟨e, he, hKe, hrange⟩ := exists_discChart_of_closedBall (hasPlaneCharts_surface Z) Φ
      (K := Oᶜ) hO.isClosed_compl.isCompact fun x hx => by
        induction x using Quot.ind with
        | mk z =>
          have hz : 1 / 2 < ‖(z : ℂ)‖ := not_le.1 fun h => hx (hr ((hrad z).2 h))
          refine ⟨hmem z hz, ?_⟩
          rw [hΦ z _ rfl]
          linarith
    refine ⟨e, he, compl_subset_comm.1 hKe, disjoint_left.2 fun x hx hxr => ?_⟩
    obtain ⟨h, h1⟩ := hrange x hx
    induction x using Quot.ind with
    | mk z =>
      rw [hΦ z _ rfl] at h1
      linarith [(hrad z).1 hxr]
  let W := Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)
  let m : W → ℝ := fun w => max |(w.2.1 : ℝ)| (w.2.2 : ℝ)
  have hm : Continuous m := by fun_prop
  let q : W → Z.Surface := fun w => Surface.mk (cornerPoint (1 / 2) w)
  have hq : Continuous q := Surface.continuous_mk.comp (continuous_cornerPoint _)
  have hA : IsCompact (q ⁻¹' Oᶜ) := (hO.isClosed_compl.preimage hq).isCompact
  obtain ⟨a, ha, hma⟩ : ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∀ w ∈ q ⁻¹' Oᶜ, m w < 2 * a := by
    rcases (q ⁻¹' Oᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 4, by norm_num, by simp [h]⟩
    · obtain ⟨w, hw, hmax⟩ := hA.exists_isMaxOn h hm.continuousOn
      have h1 : m w < 1 := by
        by_contra h1
        exact hw (hr (mk_cornerPoint_mem_radii Z (not_lt.1 h1)))
      have h0 : 0 ≤ m w := (abs_nonneg _).trans (le_max_left _ _)
      obtain ⟨a, ha, ha'⟩ := exists_between (show m w / 2 < 1 / 2 by linarith)
      exact ⟨a, ⟨by linarith, ha'⟩, fun v hv => (hmax hv).trans_lt (by linarith)⟩
  obtain ⟨Φ, hΦ⟩ := Z.exists_homeomorph_bandComplement hk ha
  have hK : ∀ x ∈ Oᶜ, ∃ h : x ∈ bandComplement Z a, ‖(Φ ⟨x, h⟩ : ℂ)‖ < 1 := fun x hx => by
    have hxd : x ∉ Z.planePoint '' ball 0 (1 / 2) := fun h =>
      hx (hr (Or.inl (image_mono ball_subset_closedBall h)))
    obtain ⟨w, rfl⟩ := exists_cornerPoint Z hk hxd
    have h1 := max_lt_iff.1 (hma w hx)
    have h2 : |(w.2.1 : ℝ) / (2 * a)| < 1 := by
      rw [abs_div, abs_of_pos (by linarith [ha.1] : 0 < 2 * a), div_lt_one (by linarith [ha.1])]
      exact h1.1
    let w' : W := (w.1, ⟨_, abs_le.1 h2.le⟩, w.2.2)
    have he : cornerPoint a w' = cornerPoint (1 / 2) w := Subtype.ext (by
      simp only [cornerPoint, w']
      congr 2
      field_simp [ha.1.ne'])
    have hmem : (Surface.mk (cornerPoint (1 / 2) w) : Z.Surface) ∈ bandComplement Z a :=
      (range_cornerPoint ha.1).le ⟨w', congrArg Surface.mk he⟩
    refine ⟨hmem, ?_⟩
    rw [hΦ w' _ (congrArg Surface.mk he.symm), max_lt_iff]
    exact ⟨h2, h1.2.trans (by linarith [ha.2])⟩
  obtain ⟨e, he, hKe, hrange⟩ := exists_discChart_of_closedBall (hasPlaneCharts_surface Z) Φ
    (K := Oᶜ) hO.isClosed_compl.isCompact hK
  refine ⟨e, he, compl_subset_comm.1 hKe, disjoint_left.2 fun x hx => ?_⟩
  obtain ⟨h, h1⟩ := hrange x hx
  obtain ⟨w, rfl⟩ := (range_cornerPoint ha.1).ge h
  rw [hΦ w _ rfl] at h1
  exact mk_cornerPoint_notMem_radii Z ⟨ha.1, ha.2.le⟩ h1

/-- **Extension from the radii.**  An injective map near the radii to a closed surface of no larger
genus agrees near them with a homeomorphism. -/
theorem exists_homeomorph_of_radii {C : Type} [TopologicalSpace C] {g : ℕ}
    (hC : _root_.Surface.IsOfType C g 0 0) (hg : g ≤ k) {O : Set Z.Surface} (hO : IsOpen O)
    (hr : Z.radii (1 / 2) ⊆ O) {f : Z.Surface → C} (hf : ContinuousOn f O) (hi : InjOn f O) :
    ∃ ψ : Z.Surface ≃ₜ C, ∀ᶠ x in 𝓝ˢ (Z.radii (1 / 2)), ψ x = f x := by
  obtain ⟨e, he, heO, hed⟩ := exists_discChart_compl_radii Z hO hr
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_extension Z.isOfType_surface hC hg he hO heO hf hi
  refine ⟨ψ, Filter.mem_of_superset ((((isCompact_closedBall (0 : ℂ) 1).image
    he.continuous).isClosed.isOpen_compl).mem_nhdsSet.2 fun x hx hxe => ?_) fun x hx => hψ ?_⟩
  · exact disjoint_right.1 hed hx (image_subset_range _ _ hxe)
  · exact fun h => hx (image_mono ball_subset_closedBall h)

end FurtherProofs

end
