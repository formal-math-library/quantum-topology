/-
Tubes from points of a curve in a plane where nothing changes.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.PlaneLinks

/-!
# Tubes from points where nothing changes

Tubes from marked points of curves in a plane commute with the maps of regions which grow or shrink
at other places, and up to sign with each other.

## Main definition

* `FurtherProofs.SingularCube.bandCore`: the part of a column in which a band changes.

## Main results

* `FurtherProofs.SingularCube.PlaneTubes.map_tube`
* `FurtherProofs.SingularCube.PlaneTubes.exists_tube_comm`
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- A function without zeros off the imaginary axis has one sign on each side of it. -/
private theorem mul_pos_of_re {g : ℂ → ℝ} (hg : Continuous g) (h0 : ∀ z : ℂ, z.re ≠ 0 → g z ≠ 0)
    {a c : ℂ} (h : 0 < a.re * c.re) : 0 < g a * g c := by
  have hS : IsPreconnected {z : ℂ | 0 < a.re * z.re} :=
    (convex_halfSpace_gt (a.re • Complex.reLm).isLinear 0).isPreconnected
  have ha : 0 < a.re * a.re := mul_self_pos.2 (left_ne_zero_of_mul h.ne')
  have hga := h0 a (left_ne_zero_of_mul ha.ne')
  refine lt_of_not_ge fun h1 => ?_
  obtain ⟨z, hz, hz'⟩ : (0 : ℝ) ∈ g '' {z : ℂ | 0 < a.re * z.re} := by
    rcases hga.lt_or_gt with h2 | h2
    · exact hS.intermediate_value ha h hg.continuousOn ⟨h2.le, nonneg_of_mul_nonpos_right h1 h2⟩
    · exact hS.intermediate_value h ha hg.continuousOn ⟨nonpos_of_mul_nonpos_right h1 h2, h2.le⟩
  exact h0 z (right_ne_zero_of_mul hz.ne') hz'

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ K : Set Y} {κ : ℂ × ℝ → Y}

section Column

variable {V S : Set ℂ} {l : ℂ × ℝ → Y}

/-- A column stands on an open part of the plane. -/
theorem IsColumn.exists_continuous (h : IsColumn U K κ V S l) (hκ : IsChartOff U κ) :
    ∃ e : ℂ → ℂ, Continuous e ∧ Injective e ∧ IsOpen (range e) ∧ range e = V ∧
      e '' {z | z.re = 0} = S ∧ ∀ z, l (z, 0) = κ (e z, 0) := by
  obtain ⟨e, heV, heS, he⟩ := h.exists_eq
  have h1 := (hκ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    hκ.injective).isInducing.continuous_iff (f := fun z => (e z, (0 : ℝ)))
  have hlc := h.isLocalDiffeomorph.contMDiff.continuous
  have h2 : Continuous e := continuous_fst.comp (h1.2 (by
    have h3 : κ ∘ (fun z => (e z, (0 : ℝ))) = fun z => l (z, 0) := funext fun z => (he z).symm
    rw [h3]
    fun_prop))
  refine ⟨e, h2, fun z w hzw => ?_, ?_, heV, heS, he⟩
  · exact congrArg Prod.fst (h.injective ((he z).trans ((congrArg (fun z => κ (z, 0)) hzw).trans
      (he w).symm)))
  · have h3 : range e = (fun z => κ (z, 0)) ⁻¹' range l := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨_, he w⟩
      · rintro ⟨p, hp⟩
        have h4 : (p.1, 0) = p := Prod.ext rfl (h.eq_zero hp).symm
        have h5 := he p.1
        rw [h4, hp] at h5
        exact ⟨p.1, (congrArg Prod.fst (hκ.injective h5)).symm⟩
    rw [h3]
    exact h.isLocalDiffeomorph.isOpen_range.preimage
      (hκ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))

/-- Between two functions in order, which vanish at the same points under a column, no function
vanishes at other points there. -/
theorem IsColumn.add_mul_eq_zero_iff (h : IsColumn U K κ V S l) (hκ : IsChartOff U κ)
    {f f' : ℂ → ℝ} {L L' : Set Y} (hf : IsChange κ f f' L L') (hff' : f ≤ f' ∨ f' ≤ f)
    (hS : f ⁻¹' {0} ∩ V = S) (hS' : f' ⁻¹' {0} ∩ V = S) {z : ℂ} (hz : z ∈ V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : f z + s * (f' z - f z) = 0 ↔ z ∈ S := by
  obtain ⟨e, hec, hei, heo, rfl, rfl, -⟩ := h.exists_continuous hκ
  have hmem (c : ℂ) : e c ∈ e '' {z | z.re = 0} ↔ c.re = 0 := hei.mem_set_image
  have h0 (c : ℂ) : f (e c) = 0 ↔ c.re = 0 := by
    rw [← hmem, ← hS]
    simp
  have h0' (c : ℂ) : f' (e c) = 0 ↔ c.re = 0 := by
    rw [← hmem, ← hS']
    simp
  -- at a point of the line the functions have the same derivative
  obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ f (e 0) w := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (hf.fderiv_ne_zero ((h0 0).2 rfl))
    rcases (show fderiv ℝ f (e 0) w ≠ 0 from hw).lt_or_gt with h2 | h2
    · exact ⟨-w, by simpa using h2⟩
    · exact ⟨w, h2⟩
  have hw' : 0 < fderiv ℝ f' (e 0) w := by
    rwa [← hf.fderiv_eq hff' (((h0 0).2 rfl).trans ((h0' 0).2 rfl).symm)]
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ a, 0 < t⁻¹ * f (e a) ∧ 0 < t⁻¹ * f' (e a) := by
    have h1 := ((hf.contDiff.differentiable (by simp) (e 0)).hasFDerivAt.hasLineDerivAt
      w).tendsto_slope_zero
    have h2 := ((hf.contDiff'.differentiable (by simp) (e 0)).hasFDerivAt.hasLineDerivAt
      w).tendsto_slope_zero
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, e 0 + t • w ∈ range e :=
      (by fun_prop : Continuous fun t : ℝ => e 0 + t • w).continuousAt.eventually_mem
        (heo.mem_nhds (by simp))
    filter_upwards [h1.eventually_const_lt hw, h2.eventually_const_lt hw',
      h3.filter_mono nhdsWithin_le_nhds] with t h4 h5 h6
    obtain ⟨a, ha⟩ := h6
    rw [← ha, (h0 0).2 rfl, sub_zero] at h4
    rw [← ha, (h0' 0).2 rfl, sub_zero] at h5
    exact ⟨a, h4, h5⟩
  obtain ⟨t, ht, a, ha, ha'⟩ :=
    (eventually_mem_nhdsWithin.and (hev.filter_mono (nhdsGT_le_nhdsNE 0))).exists
  obtain ⟨u, hu, b, hb, hb'⟩ :=
    (eventually_mem_nhdsWithin.and (hev.filter_mono (nhdsLT_le_nhdsNE 0))).exists
  have hfa : 0 < f (e a) := (mul_pos_iff_of_pos_left (inv_pos.2 ht)).1 ha
  have hfa' : 0 < f' (e a) := (mul_pos_iff_of_pos_left (inv_pos.2 ht)).1 ha'
  have hfb : f (e b) < 0 := (neg_iff_neg_of_mul_pos hb).1 (inv_lt_zero.2 hu)
  have hfb' : f' (e b) < 0 := (neg_iff_neg_of_mul_pos hb').1 (inv_lt_zero.2 hu)
  have hside {g : ℂ → ℝ} (hg : Continuous g) (hg0 : ∀ c, g (e c) = 0 ↔ c.re = 0) {a c : ℂ}
      (h : 0 < a.re * c.re) : 0 < g (e a) * g (e c) :=
    mul_pos_of_re (hg.comp hec) (fun z => (hg0 z).not.2) h
  have hfc := hf.contDiff.continuous
  have hfc' := hf.contDiff'.continuous
  obtain ⟨c, rfl⟩ := hz
  rw [hmem]
  refine ⟨fun h1 => by_contra fun hc => ?_, fun h1 => by rw [(h0 c).2 h1, (h0' c).2 h1]; simp⟩
  have hpos : 0 < f (e c) * f' (e c) := by
    have hare : a.re ≠ 0 := (h0 a).not.1 hfa.ne'
    have hbre : b.re ≠ 0 := (h0 b).not.1 hfb.ne
    rcases (mul_ne_zero hare hc).lt_or_gt with h2 | h2
    · have h3 : a.re * b.re < 0 := lt_of_le_of_ne (not_lt.1 fun h3 =>
        (hside hfc h0 h3).not_gt (mul_neg_of_pos_of_neg hfa hfb)) (mul_ne_zero hare hbre)
      have h4 : 0 < b.re * c.re := by
        have h5 := mul_pos_of_neg_of_neg h2 h3
        rw [mul_mul_mul_comm, mul_pos_iff_of_pos_left (mul_self_pos.2 hare)] at h5
        rwa [mul_comm]
      exact mul_pos_of_neg_of_neg ((neg_iff_neg_of_mul_pos (hside hfc h0 h4)).1 hfb)
        ((neg_iff_neg_of_mul_pos (hside hfc' h0' h4)).1 hfb')
    · exact mul_pos ((mul_pos_iff_of_pos_left hfa).1 (hside hfc h0 h2))
        ((mul_pos_iff_of_pos_left hfa').1 (hside hfc' h0' h2))
  have h2 := convex_Ioi (0 : ℝ) (mul_self_pos.2 ((h0 c).not.2 hc)) hpos (sub_nonneg.2 hs.2) hs.1
    (sub_add_cancel _ _)
  refine (mem_Ioi.1 h2).ne' ?_
  simp only [smul_eq_mul]
  linear_combination f (e c) * h1

/-- The part of a column in which a band changes. -/
def bandCore : Set ℂ := Icc 0 1 ×ℂ Icc (-3) 3

/-- A band changes in a compact part of its column. -/
theorem bandEquation_eq_zero_iff {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : z ∉ bandCore) :
    bandEquation c z = 0 ↔ z.re = 0 ∨ z.re = 1 := by
  have h1 : 0 < 1 + z.im ^ 2 := by positivity
  have h2 : 0 ≤ 2 * c * (Real.smoothTransition (2 - (2 * z.re - 1) ^ 2 * (1 + z.im ^ 2)) *
      Real.smoothTransition (9 - z.im ^ 2)) := mul_nonneg (by positivity)
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  rw [bandCore, Complex.mem_reProdIm, not_and_or] at hz
  rcases hz with hz | hz
  · have h3 : 0 < z.re * (z.re - 1) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz <;> nlinarith
    refine iff_of_false (fun h => ?_) fun h => h3.ne' (mul_eq_zero.2 (h.imp_right sub_eq_zero.2))
    rw [bandEquation] at h
    nlinarith [mul_pos h3 h1]
  · have h3 : 9 - z.im ^ 2 ≤ 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz <;> nlinarith
    rw [bandEquation, Real.smoothTransition.zero_of_nonpos h3]
    simp [h1.ne', sub_eq_zero]

/-- The strands of a link in the band of a column. -/
theorem IsColumn.columnBand_mem_iff (h : IsColumn U K κ V S l) (hκ : IsChartOff U κ) {Z : Set ℂ}
    (hZ : Z ∩ V = S) {p : ℂ × ℝ} :
    columnBand l p ∈ planeLink κ K Z ↔ (p.1.re = 0 ∨ p.1.re = 1) ∧ p.2 = 0 := by
  obtain ⟨e, -, hei, -, heV, heS, he⟩ := h.exists_continuous hκ
  have h0 (h1 : p.1.re + p.2 = 0) : columnBand l p = κ (e p.1, 0) := by rw [columnBand, h1, he]
  constructor
  · rintro (h1 | ⟨w, hw, hw'⟩)
    · have h2 : p.1.re = 1 ∧ p.1.re + p.2 = 1 := (h.mem_iff _).1 h1
      exact ⟨.inr h2.1, by linarith⟩
    · have h1 : p.1.re + p.2 = 0 := h.eq_zero hw'.symm
      obtain rfl : w = e p.1 := congrArg Prod.fst (hκ.injective (hw'.trans (h0 h1)))
      have h2 : p.1.re = 0 := hei.mem_set_image.1 (heS ▸ hZ.subset ⟨hw, heV ▸ mem_range_self p.1⟩)
      exact ⟨.inl h2, by linarith⟩
  · rintro ⟨h1 | h1, h2⟩
    · rw [h0 (by linarith)]
      exact .inr ⟨e p.1, (hZ.superset (heS ▸ mem_image_of_mem e h1)).1, rfl⟩
    · exact .inl ((h.mem_iff _).2 ⟨h1, by linarith⟩)

/-- The surface of a tube stands still off a compact set. -/
theorem IsColumn.mem_tubeSurface_iff (h : IsColumn U K κ V S l) (hκ : IsChartOff U κ) {Z : Set ℂ}
    (hZ : Z ∩ V = S) {y : Y} (hy : y ∉ columnBand l '' (bandCore ×ˢ {0})) (t : ℝ) :
    (t, y) ∈ tubeSurface (columnBand l) (planeLink κ K Z) ↔ y ∈ planeLink κ K Z := by
  by_cases hb : y ∈ columnBand l '' (bandRegion ×ˢ {0})
  · obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ := hb
    obtain rfl : r = 0 := hr
    rw [h.columnBand_mem_iff hκ hZ, and_iff_left rfl, ← bandEquation_eq_zero_iff
      (Real.smoothTransition.nonneg (4 - t ^ 2)) fun hz' => hy ⟨(z, 0), ⟨hz', rfl⟩, rfl⟩]
    constructor
    · rintro (h1 | ⟨w, -, hw, hw'⟩)
      · exact (h1.2 ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩).elim
      · obtain rfl : w = z := congrArg Prod.fst (h.injective hw)
        exact hw'
    · exact fun h1 => .inr ⟨z, hz, rfl, h1⟩
  · exact ⟨fun h1 => h1.elim And.left fun ⟨z, hz, hzy, _⟩ => (hb ⟨(z, 0), ⟨hz, rfl⟩, hzy⟩).elim,
      fun h1 => .inl ⟨h1, hb⟩⟩

end Column

variable [T2Space Y] {T : LinkGroups U L₀} {o : ℂ → ℝ}

namespace PlaneTubes

variable {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*} {V S : X → Set ℂ}
  (𝒯 : PlaneTubes T part K κ V S) {Z Z' : Set ℂ} {x : X}

include 𝒯

omit [T2Space Y] in
/-- The places of the tubes meet the plane under the columns. -/
theorem mem_of_mem_place {z : ℂ} (h : κ (z, 0) ∈ 𝒯.place x) : z ∈ V x := by
  obtain ⟨-, w, -, hw⟩ := 𝒯.mem_place h le_rfl
  obtain ⟨e, heV, -, he⟩ := (𝒯.isColumn x).exists_eq
  exact heV ▸ ⟨w, congrArg Prod.fst (𝒯.isChartOff.injective ((he w).symm.trans hw))⟩

omit [T2Space Y] in
/-- Sets which contain the same points of the plane under a column agree at its place. -/
theorem mem_iff_of_mem_place {Q : ℂ → Prop} (hQ : ∀ z, κ (z, 0) ∈ 𝒯.place x → (Q z ↔ z ∈ S x))
    {D : Set Y} (hD : ∀ q, κ q ∈ D ↔ Q q.1 ∧ q.2 = 0) (hD' : ∀ y ∉ range κ, y ∈ D ↔ y ∈ K) {y : Y}
    (hy : y ∈ 𝒯.place x) : y ∈ D ↔ y ∈ planeLink κ K (S x) := by
  by_cases h : y ∈ range κ
  · obtain ⟨⟨z, r⟩, rfl⟩ := h
    rw [hD, mem_planeLink_iff 𝒯.isChartOff.injective 𝒯.disjoint]
    refine and_congr_left fun h => ?_
    obtain rfl : r = 0 := h
    exact hQ z hy
  · rw [hD' y h, mem_planeLink_iff_of_notMem h]

omit [T2Space Y] in
/-- The link over a curve with a marked point, at the place of the tube. -/
theorem mem_planeLink_iff_of_mem_place (hx : Z ∩ V x = S x) {y : Y} (hy : y ∈ 𝒯.place x) :
    y ∈ planeLink κ K Z ↔ y ∈ planeLink κ K (S x) :=
  𝒯.mem_iff_of_mem_place (Q := (· ∈ Z))
    (fun _ hz => hx ▸ (and_iff_left (𝒯.mem_of_mem_place hz)).symm)
    (fun _ => mem_planeLink_iff 𝒯.isChartOff.injective 𝒯.disjoint)
    (fun _ => mem_planeLink_iff_of_notMem) hy

/-- **Growing regions commute with a tube** if nothing changes at its place. -/
theorem map_tube_of_mem_place (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f f' : ℂ → ℝ}
    (hf : IsPicture o f) (hf' : IsPicture o f') (hff' : f ≤ f' ∨ f' ≤ f)
    {m : T.Group (planeLink κ K (f ⁻¹' {0})) →+ T.Group (planeLink κ K (f' ⁻¹' {0}))}
    (hm : T.IsGrowth κ _ _ m) (hx : ∀ z, κ (z, 0) ∈ 𝒯.place x → ∀ s ∈ Icc (0 : ℝ) 1,
      f z + s * (f' z - f z) = 0 ↔ z ∈ S x) (a) : m (𝒯.tube x _ a) = 𝒯.tube x _ (m a) := by
  have hκ := 𝒯.isChartOff
  obtain ⟨n, hn, s, hs⟩ := hm.exists_isMap_planeLink hκ 𝒯.isLink 𝒯.disjoint ho hf hf' hff'
  have h1 := (𝒯.isTubeAction x).map_apply hn (fun t _ y hy => 𝒯.mem_iff_of_mem_place
    (fun z hz => hx z hz _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
    (fun q => mem_changeSurface_iff hκ.injective)
    (fun y hy => (mem_changeSurface_iff_of_notMem hy).trans (mem_planeLink_iff_of_notMem hy)) hy) a
  rw [hs, h1, hs, Units.smul_def, Units.smul_def, map_zsmul]

/-- **Growing regions commute with the tubes** from points where nothing changes. -/
theorem map_tube (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) (h : AreInOrder o Z Z Z')
    {m : T.Group (planeLink κ K Z) →+ T.Group (planeLink κ K Z')} (hm : T.IsGrowth κ _ _ m)
    (hx : Z ∩ V x = S x) (hx' : Z' ∩ V x = S x) (a) : m (𝒯.tube x _ a) = 𝒯.tube x _ (m a) := by
  obtain ⟨f₀, f, f', -, hf, hf', -, rfl, rfl, hff'⟩ := h
  have hle : f ≤ f' ∨ f' ≤ f := hff'.imp And.right And.left
  exact 𝒯.map_tube_of_mem_place ho hf hf' hle hm (fun z hz s hs =>
    (𝒯.isColumn x).add_mul_eq_zero_iff 𝒯.isChartOff
      (isChange_planeLink 𝒯.isChartOff.injective 𝒯.disjoint hf hf') hle hx hx'
      (𝒯.mem_of_mem_place hz) hs) a

/-- **Tubes at different places** commute up to sign. -/
theorem exists_tube_comm [IsManifold (𝓡 3) ∞ Y] [SigmaCompactSpace Y]
    (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f : ℂ → ℝ} (hf : IsPicture o f) (hZ : f ⁻¹' {0} = Z)
    {y : X} (hx : Z ∩ V x = S x) (hy : Z ∩ V y = S y) : ∃ s : ℤˣ, ∀ a : T.Group (planeLink κ K Z),
      𝒯.tube x _ (𝒯.tube y _ a) = s • 𝒯.tube y _ (𝒯.tube x _ a) := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨1, fun a => (one_smul _ _).symm⟩
  subst hZ
  have hκ := 𝒯.isChartOff
  have hex {x : X} (hx : f ⁻¹' {0} ∩ V x = S x) := (𝒯.isTubeAction x).exists_isMap
    (𝒯.isLink_planeLink ho hf) fun _ => 𝒯.mem_planeLink_iff_of_mem_place hx
  obtain ⟨m, hm, u, hu⟩ := hex hx
  obtain ⟨n, hn, v, hv⟩ := hex hy
  have hr (x : X) : columnBand (𝒯.column x) '' (bandCore ×ˢ {0}) ⊆ range (𝒯.column x) := by
    rintro _ ⟨p, -, rfl⟩
    exact mem_range_self _
  have hc (x : X) : IsClosed (columnBand (𝒯.column x) '' (bandCore ×ˢ {0})) := by
    have h1 := (𝒯.isColumn x).isLocalDiffeomorph.contMDiff.continuous
    have h2 : Continuous (columnBand (𝒯.column x)) := h1.comp (by fun_prop)
    exact (((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_singleton).image h2).isClosed
  have hU (x : X) : Disjoint (columnBand (𝒯.column x) '' (bandCore ×ˢ {0})) (closure U) :=
    ((𝒯.isColumn x).disjoint.closure_right
      (𝒯.isColumn x).isLocalDiffeomorph.isOpen_range).mono_left (hr x)
  obtain ⟨s, hs⟩ := T.exists_comm (hc x) (hc y) ((𝒯.disjoint_column hxy).mono (hr x) (hr y)) (hU x)
    (hU y) hm hn hm hn (fun t _ p => ⟨fun hp => ⟨(𝒯.isColumn x).mem_tubeSurface_iff hκ hx hp t,
      (𝒯.isColumn x).mem_tubeSurface_iff hκ hx hp t⟩, fun _ => Iff.rfl⟩)
    fun t _ p => ⟨fun hp => ⟨(𝒯.isColumn y).mem_tubeSurface_iff hκ hy hp t,
      (𝒯.isColumn y).mem_tubeSurface_iff hκ hy hp t⟩, fun _ => Iff.rfl⟩
  refine ⟨s, fun a => ?_⟩
  have h1 : n (u • m a) = u • n (m a) := by rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  have h2 : m (v • n a) = v • m (n a) := by rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  rw [hu, hv, hv, hu, h1, h2, hs]
  simp only [smul_smul]
  rw [mul_comm s, mul_assoc, mul_assoc, Int.units_mul_self, mul_one, mul_comm v]

end PlaneTubes

end FurtherProofs.SingularCube
