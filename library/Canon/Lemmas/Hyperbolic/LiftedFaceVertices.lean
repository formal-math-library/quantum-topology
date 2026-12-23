/-
The ideal vertices of the developed faces of a pleated surface.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Hyperbolic.ShearBendIndependence
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding

/-!
# The ideal vertices of a lifted face

A homeomorphism of the ideal triangle onto itself permutes the three missing corners: near a
corner the triangle is connected and leaves every compact set, so its image stays near one
corner.  For a pleated surface `(f, ρ)` and a face with three different edges, a lift `J` of the
face to the universal cover has the closure of a component of the complement of the lifted edges
as its image, so `f ∘ J` is a homeomorphism onto an ideal triangle of `ℍ³` and has three
different ideal vertices at the corners.

## Main statements

* `Surface.exists_perm_tendsto_corner`: homeomorphisms of the ideal triangle permute the corners.
* `Hyperbolic.exists_injective_hasIdealVertex`: a developed lifted face has three different ideal
  vertices.
* `Hyperbolic.exists_smul_eq_lift`: two lifts of one face differ by the isometry of a covering
  transformation.
-/

open Topology Filter Set Matrix

open scoped OnePoint

noncomputable section

namespace Surface

/-- The points of the ideal triangle near the corner `i`. -/
def nearCorner (i : Fin 3) (ε : ℝ) : Set idealTriangle :=
  {y | 1 - ε < (y : Fin 3 → ℝ) i}

/-- The filter of the missing corner `i` of the ideal triangle. -/
abbrev cornerFilter (i : Fin 3) : Filter idealTriangle :=
  comap Subtype.val (𝓝 (Pi.single i (1 : ℝ)))

/-- The points near a corner are near it in the filter of the corner. -/
theorem nearCorner_mem (i : Fin 3) {ε : ℝ} (hε : 0 < ε) : nearCorner i ε ∈ cornerFilter i := by
  refine mem_comap.mpr ⟨{x | 1 - ε < x i}, ?_, Subset.rfl⟩
  refine (isOpen_lt continuous_const (continuous_apply i)).mem_nhds ?_
  simpa using hε

/-- The sets of the points near a corner generate the filter of the corner. -/
theorem exists_nearCorner_subset {i : Fin 3} {U : Set idealTriangle} (hU : U ∈ cornerFilter i) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧ nearCorner i ε ⊆ U := by
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min (1 / 2) (r / 2), by positivity, min_le_left _ _, fun y hy => hsub (hball ?_)⟩
  have hy' : 1 - (y : Fin 3 → ℝ) i < r / 2 := by
    have h : 1 - min (1 / 2) (r / 2) < (y : Fin 3 → ℝ) i := hy
    linarith [min_le_right (1 / 2) (r / 2)]
  have hs := idealTriangle_sum_three y.2
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro j
  have h0 := idealTriangle_nonneg y.2 0
  have h1 := idealTriangle_nonneg y.2 1
  have h2 := idealTriangle_nonneg y.2 2
  rw [Real.dist_eq, abs_lt]
  fin_cases i <;> fin_cases j <;> simp at hy' ⊢ <;> constructor <;> linarith

/-- Every corner is a limit of the ideal triangle. -/
instance cornerFilter_neBot (i : Fin 3) : (cornerFilter i).NeBot := by
  refine forall_mem_nonempty_iff_neBot.mp fun U hU => ?_
  obtain ⟨ε, hε, hε2, hsub⟩ := exists_nearCorner_subset hU
  refine ⟨⟨fun j => if j = i then 1 - ε / 2 else ε / 4,
    mem_idealTriangle_iff.mpr ⟨fun j => ?_, ?_, fun j => ?_⟩⟩, hsub ?_⟩
  · split_ifs <;> linarith
  · fin_cases i <;> simp <;> ring
  · split_ifs <;> linarith
  · show 1 - ε < if i = i then 1 - ε / 2 else ε / 4
    rw [if_pos rfl]
    linarith

/-- No point is near two corners. -/
theorem eq_of_mem_nearCorner {i j : Fin 3} {δ ε : ℝ} {z : idealTriangle} (hi : z ∈ nearCorner i δ)
    (hj : z ∈ nearCorner j ε) (hδ : δ ≤ 1 / 2) (hε : ε ≤ 1 / 2) : i = j := by
  by_contra hne
  have h1 : 1 - δ < (z : Fin 3 → ℝ) i := hi
  have h2 : 1 - ε < (z : Fin 3 → ℝ) j := hj
  have hs := idealTriangle_sum_three z.2
  have n0 := idealTriangle_nonneg z.2 0
  have n1 := idealTriangle_nonneg z.2 1
  have n2 := idealTriangle_nonneg z.2 2
  fin_cases i <;> fin_cases j <;> first | exact hne rfl | (simp at h1 h2; linarith)

/-- The points near a corner form a connected set. -/
theorem isPreconnected_nearCorner (i : Fin 3) (ε : ℝ) : IsPreconnected (nearCorner i ε) := by
  have h : Convex ℝ (idealTriangle ∩ {x : Fin 3 → ℝ | 1 - ε < x i}) :=
    convex_idealTriangle.inter
      (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).isLinear _)
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
  have e : Subtype.val '' nearCorner i ε = idealTriangle ∩ {x : Fin 3 → ℝ | 1 - ε < x i} := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  rw [e]
  exact h.isPreconnected

/-- The points away from all the corners form a compact set. -/
theorem isCompact_awayFromCorners {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {y : idealTriangle | ∀ j, (y : Fin 3 → ℝ) j ≤ 1 - δ} := by
  rw [Subtype.isCompact_iff]
  have e : Subtype.val '' {y : idealTriangle | ∀ j, (y : Fin 3 → ℝ) j ≤ 1 - δ} =
      stdSimplex ℝ (Fin 3) ∩ {x | ∀ j, x j ≤ 1 - δ} := by
    ext x
    refine ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ ⟨y.2.1, hy⟩, fun hx => ⟨⟨x, hx.1, fun j h => ?_⟩, hx.2, rfl⟩⟩
    have := hx.2 j
    linarith
  rw [e]
  refine (isCompact_stdSimplex ℝ (Fin 3)).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const

/-- The image of a neighbourhood of a corner under a homeomorphism of the ideal triangle is near
one corner. -/
theorem exists_nearCorner_image_subset (ψ : idealTriangle ≃ₜ idealTriangle) (i : Fin 3) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ ε, 0 < ε ∧ ∃ j, ψ '' nearCorner i ε ⊆ nearCorner j δ := by
  let K : Set idealTriangle := {y | ∀ j, (y : Fin 3 → ℝ) j ≤ 1 - δ}
  have hK : IsCompact (ψ.symm '' K) :=
    (isCompact_awayFromCorners hδ).image ψ.symm.continuous
  have hc : Continuous fun y : idealTriangle => (y : Fin 3 → ℝ) i :=
    (continuous_apply i).comp continuous_subtype_val
  obtain ⟨ε, hε, hmiss⟩ : ∃ ε, 0 < ε ∧ Disjoint (nearCorner i ε) (ψ.symm '' K) := by
    rcases (ψ.symm '' K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, h ▸ disjoint_empty _⟩
    · obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn h hc.continuousOn
      refine ⟨1 - (m : Fin 3 → ℝ) i, sub_pos.mpr (idealTriangle_lt_one m.2 i),
        disjoint_left.mpr fun y hy hy' => ?_⟩
      have h1 : (y : Fin 3 → ℝ) i ≤ (m : Fin 3 → ℝ) i := hmax hy'
      have h2 : 1 - (1 - (m : Fin 3 → ℝ) i) < (y : Fin 3 → ℝ) i := hy
      linarith
  have hcov : ψ '' nearCorner i ε ⊆ ⋃ j, nearCorner j δ := by
    rintro _ ⟨y, hy, rfl⟩
    by_contra hn
    refine disjoint_left.mp hmiss hy ⟨ψ y, fun j => le_of_not_gt fun hj => hn ?_, ψ.symm_apply_apply y⟩
    exact mem_iUnion.mpr ⟨j, hj⟩
  have hne : (nearCorner i ε).Nonempty :=
    (cornerFilter_neBot i).nonempty_of_mem (nearCorner_mem i hε)
  obtain ⟨_, y, hy, rfl⟩ := hne.image ψ
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov ⟨y, hy, rfl⟩)
  refine ⟨ε, hε, j, ?_⟩
  have hopen : ∀ l, IsOpen (nearCorner l δ) := fun l =>
    isOpen_lt continuous_const ((continuous_apply l).comp continuous_subtype_val)
  refine ((isPreconnected_nearCorner i ε).image ψ ψ.continuous.continuousOn).subset_left_of_subset_union
    (hopen j) (isOpen_biUnion fun l (_ : l ≠ j) => hopen l) ?_ ?_ ⟨ψ y, ⟨y, hy, rfl⟩, hj⟩
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp hz'
    exact hl (eq_of_mem_nearCorner hzl hz hδ2 hδ2)
  · intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp (hcov hz)
    by_cases e : l = j
    · exact Or.inl (e ▸ hl)
    · exact Or.inr (mem_iUnion₂.mpr ⟨l, e, hl⟩)

/-- A homeomorphism of the ideal triangle tends to a corner at every corner, to different
corners at different corners. -/
theorem exists_perm_tendsto_corner (ψ : idealTriangle ≃ₜ idealTriangle) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧
      ∀ i, Tendsto ψ (cornerFilter i) (cornerFilter (σ i)) := by
  have key : ∀ (φ : idealTriangle ≃ₜ idealTriangle) (i : Fin 3),
      ∃ j, Tendsto φ (cornerFilter i) (cornerFilter j) := by
    intro φ i
    obtain ⟨ε₀, hε₀, j, hj⟩ := exists_nearCorner_image_subset φ i
      (δ := 1 / 2) (by norm_num) le_rfl
    refine ⟨j, fun U hU => ?_⟩
    obtain ⟨δ, hδ, hδ2, hsub⟩ := exists_nearCorner_subset hU
    obtain ⟨ε, hε, j', hj'⟩ := exists_nearCorner_image_subset φ i hδ hδ2
    have hmem : nearCorner i ε ∩ nearCorner i ε₀ ∈ cornerFilter i :=
      inter_mem (nearCorner_mem i hε) (nearCorner_mem i hε₀)
    obtain ⟨y, hy, hy₀⟩ := (cornerFilter_neBot i).nonempty_of_mem hmem
    have hjj : j' = j :=
      eq_of_mem_nearCorner (hj' ⟨y, hy, rfl⟩) (hj ⟨y, hy₀, rfl⟩) hδ2 le_rfl
    subst hjj
    exact mem_map.mpr (mem_of_superset (nearCorner_mem i hε) fun z hz =>
      show φ z ∈ U from hsub (hj' (mem_image_of_mem φ hz)))
  choose σ hσ using key ψ
  choose τ hτ using key ψ.symm
  refine ⟨σ, fun a b hab => ?_, hσ⟩
  have back : ∀ i, τ (σ i) = i := by
    intro i
    have h := (hτ (σ i)).comp (hσ i)
    rw [show (ψ.symm : idealTriangle → idealTriangle) ∘ ψ = id from
      funext ψ.symm_apply_apply] at h
    have h3 : nearCorner (τ (σ i)) (1 / 2) ∩ nearCorner i (1 / 2) ∈ cornerFilter i :=
      inter_mem (h (nearCorner_mem _ (by norm_num))) (nearCorner_mem i (by norm_num))
    obtain ⟨z, hz1, hz2⟩ := (cornerFilter_neBot i).nonempty_of_mem h3
    exact eq_of_mem_nearCorner hz1 hz2 le_rfl le_rfl
  rw [← back a, hab, back b]

end Surface

namespace Hyperbolic

open Surface UpperHalfSpace Pleated Teichmuller

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- A lift of a face with three different edges through a covering of a Hausdorff space is the
closure of the component of the complement of the lifted edges through an interior point. -/
theorem range_isFaceLift [T2Space S] (T : IdealTriangulation S F E) {p : C(X, S)}
    (hp : IsCoveringMap p) {φ : F} (hinj : Function.Injective (T.side φ)) {J : idealTriangle → X}
    (hJ : IsFaceLift T p φ J) {y₀ : idealTriangle} (hy₀ : ∀ i, 0 < (y₀ : Fin 3 → ℝ) i) :
    IsEmbedding J ∧ J y₀ ∈ (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ ∧
      closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ (J y₀)) = range J := by
  have := hp.t2Space
  have hemb : IsEmbedding (T.faceMap φ) := (T.isEmbedding_faceMap_iff φ).mpr hinj
  have hJemb : IsEmbedding J := by
    refine IsEmbedding.of_comp hJ.1 p.continuous ?_
    rw [show (p : X → S) ∘ J = T.faceMap φ from funext hJ.2]
    exact hemb
  let Φ := hemb.toHomeomorph
  let A : Set X := p ⁻¹' range (T.faceMap φ)
  have hA : IsClosed A := (T.isClosedMap_faceMap φ).isClosed_range.preimage p.continuous
  let L : A → X := fun x => J (Φ.symm ⟨p x.1, x.2⟩)
  have hL : Continuous L := hJ.1.comp (Φ.symm.continuous.comp
    ((p.continuous.comp continuous_subtype_val).subtype_mk _))
  have hLy : ∀ y (h : J y ∈ A), L ⟨J y, h⟩ = J y := by
    intro y h
    show J (Φ.symm _) = J y
    congr 1
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hJ.2 y)
  have hrange : range J = Subtype.val '' {x : A | L x = x.1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h : J y ∈ A := ⟨y, (hJ.2 y).symm⟩
      exact ⟨⟨J y, h⟩, hLy y h, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha⟩
  have hclosed : IsClosed (range J) := by
    rw [hrange]
    exact hA.isClosedMap_subtype_val _ (isClosed_eq hL continuous_subtype_val)
  let P : Set idealTriangle := {y | ∀ i, 0 < (y : Fin 3 → ℝ) i}
  let W : Set X := (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ
  have hmapsTo : MapsTo J P W := fun y hy h => by
    have h' : p (J y) ∈ ⋃ e, T.edgeSet e := h
    rw [hJ.2] at h'
    obtain ⟨e, he⟩ := mem_iUnion.mp h'
    exact T.faceMap_notMem_edgeSet_of_pos hy e he
  have hPconn : IsPreconnected P := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
    have e : Subtype.val '' P =
        idealTriangle ∩ ⋂ i, {x : Fin 3 → ℝ | 0 < x i} := by
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_image]
      exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rw [e]
    exact (Surface.convex_idealTriangle.inter (convex_iInter fun i => convex_halfSpace_gt
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).isLinear _)).isPreconnected
  have hsub : J '' P ⊆ connectedComponentIn W (J y₀) :=
    (hPconn.image J hJ.1.continuousOn).subset_connectedComponentIn ⟨y₀, hy₀, rfl⟩
      hmapsTo.image_subset
  have hfaceopen : IsOpen (T.faceMap φ '' P) := by
    have e : T.faceMap φ '' P = ((⋃ g : {g : F // g ≠ φ}, T.faceSet g.1) ∪
        T.faceMap φ '' Pᶜ)ᶜ := by
      ext s
      constructor
      · rintro ⟨y, hy, rfl⟩ (h | h)
        · obtain ⟨g, z, hz⟩ := mem_iUnion.mp h
          exact g.2 (T.eq_of_faceMap_eq_of_pos hy hz.symm).1.symm
        · obtain ⟨z, hz, hzy⟩ := h
          exact hz ((T.eq_of_faceMap_eq_of_pos hy hzy.symm).2 ▸ hy)
      · intro hs
        obtain ⟨g, z, rfl⟩ := T.exists_faceMap_eq s
        by_cases hg : g = φ
        · subst hg
          by_cases hz : z ∈ P
          · exact ⟨z, hz, rfl⟩
          · exact absurd (Or.inr ⟨z, hz, rfl⟩) hs
        · exact (hs (Or.inl (mem_iUnion.mpr
            ⟨(⟨g, hg⟩ : {g : F // g ≠ φ}), z, rfl⟩))).elim
    rw [e]
    have := T.finite_faces
    exact ((isClosed_iUnion_of_finite fun g : {g : F // g ≠ φ} =>
      (T.isClosedMap_faceMap g.1).isClosed_range).union
      (T.isClosedMap_faceMap φ _ IdealTriangulation.isOpen_setOf_forall_pos.isClosed_compl)).isOpen_compl
  have hopen : IsOpen (J '' P) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨U, hU, hyU, hUinj⟩ := hp.isLocalHomeomorph.isLocallyInjective (J y)
    have hjy : J y ∈ A := ⟨y, (hJ.2 y).symm⟩
    have hev : ∀ᶠ x : A in 𝓝 ⟨J y, hjy⟩, L x ∈ U :=
      hL.continuousAt.eventually_mem (by rw [hLy y hjy]; exact hU.mem_nhds hyU)
    rw [nhds_subtype, eventually_comap] at hev
    filter_upwards [hev, hU.mem_nhds hyU,
      (hfaceopen.preimage p.continuous).mem_nhds
        (show p (J y) ∈ T.faceMap φ '' P from ⟨y, hy, (hJ.2 y).symm⟩)] with x hx hxU hxP
    obtain ⟨z, hz, hzx⟩ := hxP
    have hxA : x ∈ A := ⟨z, hzx⟩
    have hLx : L ⟨x, hxA⟩ = J z := by
      show J (Φ.symm _) = J z
      congr 1
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext hzx.symm
    refine ⟨z, hz, hUinj (hLx ▸ hx ⟨x, hxA⟩ rfl) hxU ?_⟩
    rw [hJ.2, hzx]
  have hmemW : J y₀ ∈ W := hmapsTo hy₀
  have hCeq : connectedComponentIn W (J y₀) ⊆ J '' P := by
    have hcl : connectedComponentIn W (J y₀) ⊆ J '' P ∪ (range J)ᶜ := by
      intro x hx
      by_cases hxr : x ∈ range J
      · obtain ⟨y, rfl⟩ := hxr
        refine Or.inl ⟨y, ?_, rfl⟩
        by_contra hy
        obtain ⟨i, hi⟩ := not_forall.mp hy
        have h0 : (y : Fin 3 → ℝ) i = 0 :=
          le_antisymm (not_lt.mp hi) (idealTriangle_nonneg y.2 i)
        refine connectedComponentIn_subset W (J y₀) hx ?_
        show p (J y) ∈ ⋃ e, T.edgeSet e
        rw [hJ.2]
        exact mem_iUnion.mpr ⟨T.side φ (i + 1), T.faceMap_mem_edgeSet (k := i + 1)
          (by rwa [show i + 1 + 2 = i by fin_cases i <;> rfl])⟩
      · exact Or.inr hxr
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
      hclosed.isOpen_compl (disjoint_left.mpr fun x hx hx' => hx' (image_subset_range J P hx)) hcl
      ⟨J y₀, mem_connectedComponentIn hmemW, ⟨y₀, hy₀, rfl⟩⟩
  refine ⟨hJemb, hmemW, subset_antisymm ?_ ?_⟩
  · exact hclosed.closure_subset_iff.mpr (hCeq.trans (image_subset_range J P))
  · have hd : Dense P := IdealTriangulation.dense_setOf_forall_pos
    calc range J = J '' closure P := by rw [hd.closure_eq, image_univ]
      _ ⊆ closure (J '' P) := image_closure_subset_closure_image hJ.1
      _ ⊆ _ := closure_mono hsub

/-- **An embedded ideal triangle has three different ideal vertices.** -/
theorem exists_injective_hasIdealVertex_of_isEmbedding {ψ : idealTriangle → UpperHalfSpace}
    (hψ : IsEmbedding ψ) (h : IsIdealTriangle (range ψ)) :
    ∃ w : Fin 3 → OnePoint ℂ, Function.Injective w ∧ ∀ i, HasIdealVertex ψ i (w i) := by
  obtain ⟨g, hg⟩ := h
  let μ : UpperHalfSpace → UpperHalfSpace := fun q => g⁻¹ • q
  have hμ : IsEmbedding μ := (isometry_smul UpperHalfSpace g⁻¹).isEmbedding
  have hrange : range (fun y => μ (ψ y)) = range triangleChart := by
    rw [range_comp' μ, hg, range_triangleChart, image_image]
    simp only [μ, inv_smul_smul, image_id']
    rfl
  let χ : idealTriangle ≃ₜ idealTriangle := (hμ.comp hψ).toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans isEmbedding_triangleChart.toHomeomorph.symm)
  obtain ⟨σ, hσ, hlim⟩ := exists_perm_tendsto_corner χ
  have hχ : ∀ y, g • triangleChart (χ y) = ψ y := by
    intro y
    have h1 : triangleChart (χ y) = μ (ψ y) :=
      congrArg Subtype.val (isEmbedding_triangleChart.toHomeomorph.apply_symm_apply
        (Homeomorph.setCongr hrange ((hμ.comp hψ).toHomeomorph y)))
    rw [h1]
    exact smul_inv_smul g _
  refine ⟨fun i => SpecialLinearGroup.toGL g •
    ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] (σ i), fun a b hab => hσ ?_, fun i => ?_⟩
  · have h1 : Function.Injective ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp
    exact h1 (MulAction.injective _ hab)
  · have h1 := ((hasIdealVertex_triangleChart (σ i)).smul g).comp (hlim i)
    exact h1.congr hχ

/-- **A developed lifted face has three different ideal vertices.** -/
theorem exists_injective_hasIdealVertex [T2Space S] {T : IdealTriangulation S F E} {p : C(X, S)}
    {x₀' : X} {x₀ : S} {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {f : X → UpperHalfSpace} (h : IsPleatedSurface T p x₀' ρ f) {φ : F}
    (hinj : Function.Injective (T.side φ)) {J : idealTriangle → X} (hJ : IsFaceLift T p φ J) :
    ∃ w : Fin 3 → OnePoint ℂ, Function.Injective w ∧
      ∀ i, HasIdealVertex (fun y => f (J y)) i (w i) := by
  obtain ⟨hcov, -, -, -, hface, -⟩ := h
  obtain ⟨hJemb, hW, hcl⟩ := range_isFaceLift T hcov hinj hJ
    (y₀ := ⟨_, barycentre_mem_idealTriangle⟩) (fun i => by norm_num)
  obtain ⟨hfemb, htri⟩ := hface _ hW
  rw [hcl] at hfemb htri
  exact exists_injective_hasIdealVertex_of_isEmbedding (hfemb.comp hJemb.toHomeomorph.isEmbedding)
    (range_comp' f J ▸ htri)

/-- **Two lifts of one face differ by a covering transformation.**  For the class `c` of the
covering transformation that carries `J y₀` to `K y₀`, the isometry `ρ c` moves `f ∘ J` to
`f ∘ K`. -/
theorem exists_smul_eq_lift {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X} {x₀ : S}
    {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ} {f : X → UpperHalfSpace}
    (h : IsPleatedSurface T p x₀' ρ f) (h₀ : p x₀' = x₀) {φ : F} {J K : idealTriangle → X}
    (hJ : IsFaceLift T p φ J) (hK : IsFaceLift T p φ K) (y₀ : idealTriangle)
    (a : Path x₀' (J y₀)) (b : Path x₀' (K y₀)) (hy : p (J y₀) = p (K y₀)) (y : idealTriangle) :
    f (K y) = ρ (deckClass p h₀ a b hy) • f (J y) := by
  obtain ⟨-, -, -, -, -, h₀', heq⟩ := h
  have := simplyConnectedSpace_idealTriangle
  have hJK : ∀ z, p (J z) = p (K z) := fun z => (hJ.2 z).trans (hK.2 z).symm
  let c : Path y₀ y := PathConnectedSpace.somePath _ _
  have h1 := heq (J y) (K y) (a.trans (c.map hJ.1)) (b.trans (c.map hK.1)) (hJK y)
  rwa [deckClass_trans_of_map_eq p h₀' a b (c.map hJ.1) (c.map hK.1) (hJK y₀)
    (fun t => hJK (c t)) (hJK y)] at h1

/-- Along two sides with a common edge, a lift of the first face determines a lift of the
second that agrees with it at the glued points. -/
theorem exists_adjacent_lift (T : IdealTriangulation S F E) {p : C(X, S)} (hp : IsCoveringMap p)
    {φ φ' : F} {k k' : Fin 3} (hne : (φ, k) ≠ (φ', k')) (hs : T.side φ k = T.side φ' k')
    {J : idealTriangle → X} (hJ : IsFaceLift T p φ J) :
    ∃ J' : idealTriangle → X, IsFaceLift T p φ' J' ∧
      ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
        T.faceMap φ y = T.faceMap φ' y' → J y = J' y' := by
  obtain ⟨J₀, J', hJ₀, hJ', he, hagree⟩ := exists_isFaceLift_pair_of T hp hne hs
    ⟨1 / 2, by norm_num, by norm_num⟩ (e := J (sidePoint k ⟨1 / 2, by norm_num, by norm_num⟩))
    (hJ.2 _)
  have : PreconnectedSpace idealTriangle :=
    Subtype.preconnectedSpace Surface.convex_idealTriangle.isPreconnected
  have e : J₀ = J := hp.eq_of_comp_eq hJ₀.1 hJ.1
    (funext fun y => (hJ₀.2 y).trans (hJ.2 y).symm) _ he
  exact ⟨J', hJ', e ▸ hagree⟩

end Hyperbolic

end
