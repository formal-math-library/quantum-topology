/-
Essential curves on the sphere with four punctures.
-/
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Lemmas.Topology.CircleMissesPoint
import Canon.Surface.CurveGraph

/-!
# Essential curves on the sphere with four punctures

The plane without three points is a sphere with four punctures.  An essential simple closed curve on
it has two of the three points inside, and two such curves with at most one common point are
isotopic (`FurtherTheorems.CurveGraphDiameter.isotopicB_of_encard_inter_le_one`).  So curves of two
different classes have at least two common points.

An example are the circles of radius `5` about `0` and about `6` on the plane without the points
`0`, `3` and `6`: they are not isotopic and have two common points.

* `FurtherTheorems.CurveGraphDiameter.fourPunctured`: this plane.
* `FurtherTheorems.CurveGraphDiameter.fiveCircle c`: these circles.
-/

open Jordan Metric Set Surface Topology

namespace FurtherTheorems.CurveGraphDiameter

variable {U : Set ℂ} {C D : Set U}

/-- A simple closed curve on an open part of the plane is a Jordan curve. -/
theorem isJordanCurve_image (hC : IsSimpleClosedCurve C) :
    IsJordanCurve (Subtype.val '' C : Set ℂ) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨fun z => γ z, continuous_subtype_val.comp hγ.continuous,
    Subtype.val_injective.comp hγ.injective, range_comp _ _⟩

/-- An essential curve has at least two punctures inside and at least one outside. -/
theorem two_le_encard_inside (hC : IsEssentialCurve C) :
    2 ≤ (Uᶜ ∩ inside (Subtype.val '' C)).encard ∧ ¬ Uᶜ ⊆ inside (Subtype.val '' C) := by
  obtain ⟨Φ, hΦ⟩ := (isJordanCurve_image hC.1).exists_homeomorph_image_eq_sphere
  have hin : Φ '' inside (Subtype.val '' C) = ball 0 1 := by
    rw [← inside_image, hΦ, inside_sphere one_pos]
  have hS : sphere (0 : ℂ) 1 ⊆ Φ '' U := by
    rw [← hΦ]
    exact image_mono (Subtype.coe_image_subset U C)
  have hC' := hC.image (Φ.image U)
  rw [show Φ.image U '' C = {x : ↥(Φ '' U) | (x : ℂ) ∈ sphere 0 1} by
    rw [← hΦ]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, hz, Subtype.ext hx⟩] at hC'
  have hc : (Φ '' U)ᶜ = Φ '' Uᶜ := (image_compl_eq Φ.bijective).symm
  constructor
  · rw [← Φ.injective.encard_image, image_inter Φ.injective, hin, ← hc]
    by_contra! hlt
    rcases encard_le_one_iff_eq.1 (ENat.lt_add_one_iff (by simp) |>.1 hlt) with h | ⟨v, hv⟩
    · refine hC'.2.1 ((PuncturedPlane.exists_isEmbedding_closedBall_iff one_pos hS).2 ?_)
      rw [← ball_union_sphere]
      exact union_subset (fun z hz => by_contra fun hzU => (h ▸ ⟨hzU, hz⟩ : z ∈ (∅ : Set ℂ))) hS
    · exact hC'.2.2 (PuncturedPlane.exists_isClosedEmbedding_of_inter_ball_eq hS hv)
  · intro h
    refine hC'.2.2 (PuncturedPlane.exists_isClosedEmbedding_of_subset_ball one_pos ?_)
    rw [hc, ← hin]
    exact image_mono h

/-- Curves that are isotopic in the plane by an isotopy supported in `U` are isotopic in `U`. -/
theorem isotopicB_of_isotopicIn (h : IsotopicIn U (Subtype.val '' C) (Subtype.val '' D)) :
    IsotopicB C D := by
  obtain ⟨K, hK, h0, h1, A, -, hAU, hfix⟩ := h
  have hmem : ∀ t (x : U), K t x ∈ U := fun t x => by_contra fun hx => hx <| by
    rw [(K t).injective (hfix t _ fun h => hx (hAU h))]
    exact x.2
  have hc : Continuous fun p : unitInterval × C => K p.1 p.2 :=
    hK.comp (continuous_fst.prodMk (by fun_prop))
  refine ⟨fun p => ⟨K p.1 p.2, hmem _ _⟩, hc.subtype_mk _, fun t => ?_, fun x => ?_, ?_⟩
  · exact ((K t).isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).codRestrict
      _ _
  · exact Subtype.ext (DFunLike.congr_fun h0 _)
  · refine Subtype.val_injective.image_injective ?_
    rw [← h1, ← range_comp, image_image, image_eq_range]
    rfl

/-- A Jordan curve `J` in the closed inside of a second one `K` is isotopic to it in every open set
that contains `K` and the region between the curves; a third curve around both makes the steps. -/
theorem exists_isotopicIn_of_subset_cell {J K E : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsJordanCurve K) (hE : IsOpen E) (hKE : K ⊆ E) (h : J ⊆ cell K)
    (hb : cell K \ inside J ⊆ E) :
    ∃ L ⊆ E, IsJordanCurve L ∧ IsotopicIn E L J ∧ IsotopicIn E L K := by
  obtain ⟨Φ, hΦ⟩ := hK.exists_homeomorph_image_eq_sphere
  have hin : Φ '' inside K = ball 0 1 := by rw [← inside_image, hΦ, inside_sphere one_pos]
  have hcell : Φ '' cell K = closedBall 0 1 := by rw [cell, image_union, hin, hΦ, ball_union_sphere]
  obtain ⟨δ, hδ, -, hδE⟩ := exists_annulus_subset (E := Φ '' E) (Φ.isOpen_image.2 hE) one_pos le_rfl
    (by rw [closedBall_sdiff_ball, ← hΦ]; exact image_mono hKE)
  have hL : IsJordanCurve (Φ.symm '' sphere 0 (1 + δ)) :=
    (isJordanCurve_sphere (by positivity)).image Φ.symm
  have hLin : inside (Φ.symm '' sphere 0 (1 + δ)) = Φ ⁻¹' ball 0 (1 + δ) := by
    rw [inside_image, inside_sphere (by positivity), Φ.symm.image_eq_preimage_symm]
    rfl
  have hLcell : cell (Φ.symm '' sphere 0 (1 + δ)) = Φ ⁻¹' closedBall 0 (1 + δ) := by
    rw [cell_image, cell, inside_sphere (by positivity), ball_union_sphere,
      Φ.symm.image_eq_preimage_symm]
    rfl
  have hKL : cell K ⊆ inside (Φ.symm '' sphere 0 (1 + δ)) := by
    rw [hLin, ← image_subset_iff, hcell]
    exact closedBall_subset_ball (by linarith)
  have h1 : cell (Φ.symm '' sphere 0 (1 + δ)) \ inside K ⊆ E := fun z ⟨hz, hzK⟩ => by
    rw [← Φ.injective.mem_set_image, hin] at hzK
    rw [hLcell] at hz
    exact Φ.injective.mem_set_image.1 (hδE ⟨hz, fun h => hzK (ball_subset_ball (by linarith) h)⟩)
  refine ⟨_, ?_, hL, isotopicIn_of_subset_inside hJ hL (h.trans hKL) hE fun z hz => ?_,
    isotopicIn_of_subset_inside hK hL ((subset_cell K).trans hKL) hE h1⟩
  · exact fun z hz => h1 ⟨subset_cell _ hz, fun h =>
      inside_subset_compl (hKL (inside_subset_cell K h)) hz⟩
  · by_cases hzK : z ∈ cell K
    · exact hb ⟨hzK, hz.2⟩
    · exact h1 ⟨hz.1, fun h => hzK (inside_subset_cell K h)⟩

/-- The inside of a Jordan curve in the closed inside of a second one lies in the inside of that. -/
theorem inside_subset_inside {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (h : J ⊆ cell K) : inside J ⊆ inside K := by
  obtain ⟨R, hR⟩ := (hK.isCompact.union hJ.isCompact).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
  have hout : outside K ⊆ outside J := subset_outside_of_isPreconnected
    (isPreconnected_outside hK.isCompact) (disjoint_left.2 fun z hz hzJ => (h hzJ).elim
      (fun h => (disjoint_inside_outside K).le_bot ⟨h, hz⟩) fun h => outside_subset_compl hz h)
    (compl_closedBall_subset_outside (subset_union_left.trans hR) ha)
    (compl_closedBall_subset_outside (subset_union_right.trans hR) ha)
  refine hK.subset_inside_of_isOpen hJ.isOpen_inside fun z hz => ?_
  by_contra hzK
  rw [cell, mem_union, not_or] at hzK
  exact (disjoint_inside_outside J).le_bot
    ⟨hz, hout ((mem_inside_or_mem_outside hzK.2).resolve_left hzK.1)⟩

/-- An essential curve on the plane less three points has two of them inside. -/
theorem encard_inside (hU : Uᶜ.encard = 3) (hC : IsEssentialCurve C) :
    (Uᶜ ∩ inside (Subtype.val '' C)).encard = 2 := by
  obtain ⟨h2, hnot⟩ := two_le_encard_inside hC
  have hlt : (Uᶜ ∩ inside (Subtype.val '' C)).encard < 3 := hU ▸ Finite.encard_lt_encard
    ((finite_of_encard_eq_coe (k := 3) hU).subset inter_subset_left)
    ⟨inter_subset_left, fun h => hnot fun z hz => (h hz).2⟩
  exact le_antisymm (ENat.lt_add_one_iff (by simp) |>.1 hlt) h2

/-- A curve less the points of a second one, with which it shares at most one point, is
connected. -/
theorem isConnected_sdiff {J K : Set ℂ} (hJ : IsSimpleClosedCurve J) (h : (J ∩ K).encard ≤ 1) :
    IsConnected (J \ K) := by
  rw [← sdiff_self_inter]
  rcases encard_le_one_iff_eq.1 h with h | ⟨x, h⟩
  · rw [h, sdiff_empty]
    exact hJ.isConnected
  · rw [h]
    exact hJ.isConnected_diff_singleton (h.symm.subset rfl).1

/-- Two essential curves with at most one common point on the plane less three points are isotopic:
both have the same two of these points inside. -/
theorem isotopicB_of_encard_inter_le_one (hU : Uᶜ.encard = 3) (hC : IsEssentialCurve C)
    (hD : IsEssentialCurve D) (h : (C ∩ D).encard ≤ 1) : IsotopicB C D := by
  have hfin : Uᶜ.Finite := finite_of_encard_eq_coe (k := 3) hU
  have hUo : IsOpen U := isClosed_compl_iff.1 hfin.isClosed
  -- one curve in the closed inside of the other
  have key {C D : Set U} (hC : IsEssentialCurve C) (hD : IsEssentialCurve D)
      (h : (Subtype.val '' C : Set ℂ) \ Subtype.val '' D ⊆ inside (Subtype.val '' D)) :
      IsotopicB C D := by
    have hJ := isJordanCurve_image hC.1
    have hK := isJordanCurve_image hD.1
    have hKU : Subtype.val '' D ⊆ U := Subtype.coe_image_subset U D
    have hJK : Subtype.val '' C ⊆ cell (Subtype.val '' D) := fun z hz =>
      (em (z ∈ Subtype.val '' D)).elim (subset_cell _ ·) fun hzK =>
        inside_subset_cell _ (h ⟨hz, hzK⟩)
    have heq := (hfin.subset inter_subset_left).eq_of_subset_of_encard_le
      (inter_subset_inter_right Uᶜ (inside_subset_inside hJ hK hJK))
      (by rw [encard_inside hU hC, encard_inside hU hD])
    obtain ⟨L, hLU, -, h1, h2⟩ := exists_isotopicIn_of_subset_cell hJ hK hUo hKU hJK
      fun z ⟨hz, hzJ⟩ => hz.elim (fun hz => by_contra fun hzU => hzJ (heq.symm.subset ⟨hzU, hz⟩).2)
        fun hz => hKU hz
    rw [← inter_eq_right.2 hLU, ← Subtype.image_preimage_coe] at h1 h2
    exact (isotopicB_of_isotopicIn h1).symm.trans (isotopicB_of_isotopicIn h2)
  have hle : ((Subtype.val '' C : Set ℂ) ∩ Subtype.val '' D).encard ≤ 1 := by
    rwa [← image_inter Subtype.val_injective, Subtype.val_injective.encard_image]
  have hJs := hC.1.image (IsEmbedding.subtypeVal (p := (· ∈ U)))
  have hKs := hD.1.image (IsEmbedding.subtypeVal (p := (· ∈ U)))
  rcases subset_inside_or_subset_outside (isConnected_sdiff hJs hle).isPreconnected
    disjoint_sdiff_left with h1 | h1
  · exact key hC hD h1
  have hle' := inter_comm _ _ ▸ hle
  rcases subset_inside_or_subset_outside (isConnected_sdiff hKs hle').isPreconnected
    disjoint_sdiff_left with h2 | h2
  · exact (key hD hC h2).symm
  -- otherwise the insides are disjoint, and there are four punctures
  have hJ := isJordanCurve_image hC.1
  have hK := isJordanCurve_image hD.1
  have hd : Disjoint (inside (Subtype.val '' C)) (Subtype.val '' D) := disjoint_left.2
    fun z hz hzK => (disjoint_inside_outside _).le_bot ⟨hz, h2 ⟨hzK, inside_subset_compl hz⟩⟩
  rcases subset_inside_or_subset_outside hJ.isConnected_inside.isPreconnected hd with h3 | h3
  · obtain ⟨z, hz⟩ := (isConnected_sdiff hJs hle).nonempty
    have hzc : z ∈ cell (Subtype.val '' D) := by
      rw [hK.cell_eq_closure]
      exact closure_mono h3 (hJ.cell_eq_closure.subset (subset_cell _ hz.1))
    exact (hzc.elim (fun h => (disjoint_inside_outside _).le_bot ⟨h, h1 hz⟩) hz.2).elim
  · have h4 := encard_le_encard (union_subset (inter_subset_left (s := Uᶜ)
      (t := inside (Subtype.val '' C))) (inter_subset_left (t := inside (Subtype.val '' D))))
    rw [encard_union_eq (((disjoint_inside_outside _).symm.mono_left h3).mono inter_subset_right
      inter_subset_right), encard_inside hU hC, encard_inside hU hD, hU] at h4
    norm_num at h4

/-- Curves of two different classes on the plane less three points have at least two common
points. -/
theorem two_le_encard_inter (hU : Uᶜ.encard = 3) {a b : EssentialCurveClass U} (hab : a ≠ b)
    (hC : C ∈ a) (hD : D ∈ b) : 2 ≤ (C ∩ D).encard := by
  obtain ⟨hC, rfl⟩ := hC
  obtain ⟨hD, rfl⟩ := hD
  by_contra! hlt
  exact hab (Subtype.ext (Quot.sound (isotopicB_of_encard_inter_le_one hU hC hD
    (ENat.lt_add_one_iff (by simp) |>.1 hlt))))

/-- The plane without the points `0`, `3` and `6`. -/
def fourPunctured : Set ℂ := {0, 3, 6}ᶜ

/-- The circle of radius `5` about `c` on the plane without the points `0`, `3` and `6`. -/
def fiveCircle (c : ℂ) : Set fourPunctured := {x | (x : ℂ) ∈ sphere c 5}

/-- The plane without these points is a sphere with four punctures. -/
theorem encard_compl_fourPunctured : fourPuncturedᶜ.encard = 3 := by
  rw [fourPunctured, compl_compl, encard_insert_of_notMem (by norm_num),
    encard_pair (by norm_num)]
  norm_num

/-- A point is missing exactly when it is `0`, `3` or `6`. -/
theorem mem_compl_fourPunctured {z : ℂ} : z ∈ fourPuncturedᶜ ↔ z = 0 ∨ z = 3 ∨ z = 6 := by
  simp [fourPunctured]

/-- The circles of radius `5` about `0` and about `6` avoid the three points. -/
theorem sphere_subset_fourPunctured {c : ℂ} (hc : c = 0 ∨ c = 6) : sphere c 5 ⊆ fourPunctured := by
  intro z hz
  by_contra h
  rw [mem_sphere_iff_norm] at hz
  rcases mem_compl_fourPunctured.1 h with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num at hz

/-- The circles of radius `5` about `0` and about `6` are essential: each goes around two of the
three points. -/
theorem isEssentialCurve_fiveCircle {c : ℂ} (hc : c = 0 ∨ c = 6) :
    IsEssentialCurve (fiveCircle c) := by
  have hfin : fourPuncturedᶜ.Finite := finite_of_encard_eq_coe (k := 3) encard_compl_fourPunctured
  have hS := sphere_subset_fourPunctured hc
  have hcU : c ∈ fourPuncturedᶜ := mem_compl_fourPunctured.2 (by tauto)
  refine ⟨PuncturedPlane.exists_isEmbedding_circle (by norm_num) hS, fun h => hcU
    ((PuncturedPlane.exists_isEmbedding_closedBall_iff (by norm_num) hS).1 h
      (mem_closedBall_self (by norm_num))), fun h => ?_⟩
  rcases (PuncturedPlane.exists_isClosedEmbedding_iff hfin (by norm_num) hS).1 h with ⟨v, hv⟩ | h
  · have h1 : c = v := hv.subset ⟨hcU, mem_ball_self (by norm_num)⟩
    have h2 : 3 = v := hv.subset ⟨mem_compl_fourPunctured.2 (by simp), by
      rw [mem_ball_iff_norm]
      rcases hc with rfl | rfl <;> norm_num⟩
    rcases hc with rfl | rfl <;> norm_num [← h1] at h2
  · have h1 := h ((mem_compl_fourPunctured (z := 6 - c)).2 (by
      rcases hc with rfl | rfl <;> norm_num))
    rw [mem_ball_iff_norm] at h1
    rcases hc with rfl | rfl <;> norm_num at h1

/-- The two circles have two common points, `3 + 4 i` and `3 - 4 i`. -/
theorem encard_fiveCircle_inter : (fiveCircle 0 ∩ fiveCircle 6).encard = 2 := by
  have hmem (c z : ℂ) : z ∈ sphere c 5 ↔ (z - c).re ^ 2 + (z - c).im ^ 2 = 25 := by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]
    norm_num
  have himg : Subtype.val '' (fiveCircle 0 ∩ fiveCircle 6) = {(⟨3, 4⟩ : ℂ), ⟨3, -4⟩} := by
    ext z
    constructor
    · rintro ⟨x, ⟨h0, h6⟩, rfl⟩
      have h0 := (hmem 0 x).1 h0
      have h6 := (hmem 6 x).1 h6
      norm_num at h0 h6
      have hre : (x : ℂ).re = 3 := by linarith
      have him : ((x : ℂ).im - 4) * ((x : ℂ).im + 4) = 0 := by
        rw [hre] at h0
        linarith
      rcases mul_eq_zero.1 him with h | h
      · exact Or.inl (Complex.ext hre (by linarith))
      · exact Or.inr (Complex.ext hre (by simp; linarith))
    · intro hz
      have hU : z ∈ fourPunctured := fun h => by
        simp [Complex.ext_iff] at h
        rcases hz with rfl | rfl <;> simp at h
      refine ⟨⟨z, hU⟩, ⟨(hmem 0 z).2 ?_, (hmem 6 z).2 ?_⟩, rfl⟩ <;>
        rcases hz with rfl | rfl <;> norm_num
  rw [← Subtype.val_injective.encard_image, himg, encard_pair (by norm_num)]

/-- The two circles are not isotopic: one goes around `0` and the other does not. -/
theorem not_isotopicB_fiveCircle : ¬ IsotopicB (fiveCircle 0) (fiveCircle 6) := by
  intro h
  have h0 (x : fourPunctured) : (x : ℂ) ∈ ({0}ᶜ : Set ℂ) := fun hx =>
    x.2 (by simp [mem_singleton_iff.1 hx])
  let r : C(fourPunctured, Circle) :=
    ⟨fun x => dir x, continuousOn_dir.comp_continuous continuous_subtype_val h0⟩
  have hS (z : Circle) : (5 : ℝ) * (z : ℂ) ∈ sphere (0 : ℂ) 5 := by simp [Circle.norm_coe]
  let γ : C(Circle, fourPunctured) :=
    ⟨fun z => ⟨(5 : ℝ) * z, sphere_subset_fourPunctured (Or.inl rfl) (hS z)⟩, by fun_prop⟩
  obtain ⟨δ, hδ, hh⟩ := h.exists_homotopic γ hS
  have hne (z : Circle) : r (δ z) ≠ -1 := fun hz => by
    have h1 := norm_mul_dir (z := (δ z : ℂ)) (h0 (δ z))
    rw [show dir (δ z) = -1 from hz] at h1
    have h2 := congrArg Complex.re h1
    have h3 := (Complex.re_le_norm (6 - (δ z : ℂ))).trans_eq
      ((norm_sub_rev _ _).trans (mem_sphere_iff_norm.1 (hδ z)))
    norm_num at h2 h3
    linarith [norm_nonneg (δ z : ℂ)]
  have hnull := Circle.nullhomotopic_of_forall_ne (r.comp δ) (-1) hne
  have hid : r.comp γ = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => dir_ofReal_mul (by norm_num) z
  obtain ⟨y, hy⟩ := hnull
  exact Circle.not_nullhomotopic_id
    ⟨y, hid ▸ ((ContinuousMap.Homotopic.refl r).comp hh).trans hy⟩

/-- The two circles have different classes. -/
theorem mk_fiveCircle_ne :
    EssentialCurveClass.mk _ (isEssentialCurve_fiveCircle (Or.inl rfl)) ≠
      EssentialCurveClass.mk _ (isEssentialCurve_fiveCircle (Or.inr rfl)) := fun h =>
  not_isotopicB_fiveCircle ((IsotopicB.equivalence.comap
    (Subtype.val : {C : Set fourPunctured // IsMulticurve C} → _)).eqvGen_iff.1
      (Quot.eqvGen_exact (congrArg Subtype.val h)))

end FurtherTheorems.CurveGraphDiameter
