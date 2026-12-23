import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.TreeCompare
import Canon.Lemmas.SharedLemmasB.Proofs.GraphClaspers
import Canon.Lemmas.Links.Proofs.Clasper.DiskLeafCharts
import Canon.Lemmas.Links.Proofs.Clasper.Interior

/-!
# Graph claspers

`Clasper.GraphClasper` describes a graph clasper for a set `γ` in an oriented 3-manifold, possibly
with boundary, by its surface, cut into leaves, disk-leaves, nodes and edges, for which some atlas of
star charts exists.  `Canon.GraphClasper` describes it by charts of a neighbourhood of the surface,
in which it has a standard form.  A `Published.Links.Clasper.Matching` of two such descriptions says
that they are descriptions of one clasper: the pieces correspond with their kinds, incidences and
crossings with `γ`, and the framed link of the first clasper is carried onto that of the second one
by a diffeomorphism with compact support that fixes `γ` and the outside of a neighbourhood of the
clasper.

Every clasper of either kind is matched with one of the other kind.  The properties and the degree
that are defined twice, once on the components of the surface and once on chains of edges, agree for
matched claspers.

## Main results

* `Published.Links.Clasper.exists_matching`: every clasper given by its surface is given by charts,
  and conversely.
* `Published.Links.Clasper.Matching.isTree_iff`, `isAdmissible_iff`, `isStrict_iff`,
  `isAllowable_iff`: matched claspers have the same properties.
* `Published.Links.Clasper.Matching.aDegree_eq`: matched claspers have the same `A`-degree.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Published.Links.Clasper

open _root_.Clasper
open Canon.Clasper (Constituent hairpin framingPlane)
open Canon.UnknotTube (V)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {γ : Set M}

/-- A matching of a graph clasper `G`, given by its surface, with a graph clasper `P`, given by
charts of a neighbourhood.  In some atlas of star charts of `G`:

* the constituents and the edges of `G` correspond to those of `P`, with their kinds, and an end of
  an edge lies at corresponding places of corresponding constituents;
* `γ` crosses corresponding disk-leaves in the same number of points, and misses all other pieces;
* an orientation-preserving diffeomorphism of the manifold with compact support, which is the
  identity on `γ` and outside the neighbourhood of `G` covered by the star charts, carries the framed
  link of `G`, given by solid tori around its components, onto the framed link of `P`. -/
structure Matching (G : GraphClasper o γ) (P : Canon.GraphClasper o.toOther) where
  ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool
  twist : Fin G.numEdges → Bool
  chart : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M
  isAtlas : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist chart
  constituent : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes ≃ Fin P.numConstituents
  kind_constituent : ∀ c, P.kind (constituent c) = kindOf c
  edge : Fin G.numEdges ≃ Fin P.numEdges
  place : ∀ x, ∃ j, P.endEquiv ⟨constituent (endConstituent x), j⟩ = (edge (ends x).1, (ends x).2) ∧
    endSlotOf _ j = endSlot x
  isFor : P.IsFor γ
  card_crossings : ∀ d A, P.DiskLeafMeets γ (constituent (.inr (.inl d))) A →
    A.card = (G.diskLeaf d ∩ γ).ncard
  tube : Fin G.numEdges × Bool → Circle × ℂ → M
  tube_apply : ∀ x t w, ‖w‖ ≤ 1 → tube (ends x) (Circle.exp t, w) =
    chart (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))
  diffeo : M ≃ₘ⟮I, I⟯ M
  preserves_diffeo : o.Preserves o diffeo
  diffeo_apply_of_mem : ∀ x ∈ γ, diffeo x = x
  diffeo_apply_of_notMem : ∀ x ∉ ⋃ c, chart c '' chartDomain c, diffeo x = x
  exists_isCompact : ∃ K, IsCompact K ∧ ∀ x ∉ K, diffeo x = x
  isFramedLink_tube : Canon.IsFramedLinkTubes o.toOther tube
  coreCircle_tube : ∀ i, Canon.coreCircle (diffeo ∘ tube i) =
    P.halfEdgeImage (edge i.1, i.2) hairpin
  framing_tube : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0,
    diffeo (tube i (z, (t : ℂ))) ∈ P.halfEdgeImage (edge i.1, i.2) framingPlane

namespace Matching

variable {G : GraphClasper o γ} {P : Canon.GraphClasper o.toOther} (m : Matching G P)

/-- Adjacent constituents are incident to a common edge. -/
theorem adjacent_iff (v w : Fin P.numConstituents) : P.Adjacent v w ↔
    ∃ x y, endConstituent x = m.constituent.symm v ∧ endConstituent y = m.constituent.symm w ∧
      (m.ends x).1 = (m.ends y).1 := by
  choose j hj hjs using m.place
  have key : ∀ v (i : Fin (P.kind v).numEnds), ∃ x, endConstituent x = m.constituent.symm v ∧
      (P.endEquiv ⟨v, i⟩).1 = m.edge (m.ends x).1 := by
    intro v i
    set a := P.endEquiv ⟨v, i⟩ with ha
    set x := m.ends.symm (m.edge.symm a.1, a.2) with hx
    have h := hj x
    simp only [hx, Equiv.apply_symm_apply, Prod.mk.eta] at h
    have h' := P.endEquiv.injective (h.trans ha)
    refine ⟨x, ?_, by simp [hx]⟩
    rw [Equiv.eq_symm_apply]
    exact congrArg Sigma.fst h'
  constructor
  · rintro ⟨i, i', hi⟩
    obtain ⟨x, hx, hxe⟩ := key v i
    obtain ⟨y, hy, hye⟩ := key w i'
    exact ⟨x, y, hx, hy, m.edge.injective (hxe.symm.trans (hi.trans hye))⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    obtain rfl := (Equiv.eq_symm_apply _).1 hx
    obtain rfl := (Equiv.eq_symm_apply _).1 hy
    exact ⟨j x, j y, by rw [hj, hj, hxy]⟩

theorem kind_eq (v : Fin P.numConstituents) : P.kind v = kindOf (m.constituent.symm v) := by
  rw [← m.kind_constituent, Equiv.apply_symm_apply]

theorem kind_eq_leaf_iff (v : Fin P.numConstituents) :
    P.kind v = .leaf ↔ ∃ l, m.constituent.symm v = Sum.inl l := by
  rw [m.kind_eq]
  rcases m.constituent.symm v with l | d | u <;> simp [kindOf]

theorem kind_eq_diskLeaf_iff (v : Fin P.numConstituents) :
    P.kind v = .diskLeaf ↔ ∃ d, m.constituent.symm v = Sum.inr (Sum.inl d) := by
  rw [m.kind_eq]
  rcases m.constituent.symm v with l | d | u <;> simp [kindOf]

variable [T2Space M]

include m

/-- `Canon.GraphClasper.IsTree` agrees with `Clasper.GraphClasper.IsTree`: matched graph claspers
are tree claspers together. -/
theorem isTree_iff : P.IsTree ↔ G.IsTree :=
  (G.isTree_iff_other P m.isAtlas (fun v w _ => m.adjacent_iff v w)
    (by simpa using Fintype.card_congr m.edge)).symm

/-- `Canon.GraphClasper.IsAdmissible` agrees with `Clasper.GraphClasper.IsAdmissible`: matched graph
claspers are admissible together. -/
theorem isAdmissible_iff : P.IsAdmissible ↔ G.IsAdmissible :=
  (G.isAdmissible_iff_other P m.isAtlas m.kind_eq_diskLeaf_iff fun v w _ => m.adjacent_iff v w).symm

/-- `Canon.GraphClasper.IsStrict` agrees with `Clasper.GraphClasper.IsStrict`: matched graph
claspers are strict together. -/
theorem isStrict_iff : P.IsStrict ↔ G.IsStrict :=
  (G.isStrict_iff_other P m.isAtlas m.kind_eq_leaf_iff m.kind_eq_diskLeaf_iff
    fun v w _ => m.adjacent_iff v w).symm

/-- `Canon.GraphClasper.IsAllowable` agrees with `Clasper.GraphClasper.IsAllowable`: matched graph
claspers are allowable together. -/
theorem isAllowable_iff : P.IsAllowable ↔ G.IsAllowable :=
  (SharedLemmasB.isAllowable_iff_other G P m.isAtlas m.kind_eq fun v w _ => m.adjacent_iff v w).symm

/-- `Canon.GraphClasper.aDegree` agrees with `Clasper.GraphClasper.aDegree`: matched graph claspers
have the same `A`-degree. -/
theorem aDegree_eq : P.aDegree = G.aDegree :=
  (G.aDegree_eq_other P m.isAtlas m.kind_eq_leaf_iff fun v w _ => m.adjacent_iff v w).symm

end Matching

/-- Graph claspers match if they do so in the interior. -/
theorem Matching.of_comap [T2Space M] {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold (𝓡 3) ∞ X] [Nonempty X] {oX : Manifold.Orientation (𝓡 3) X} {ι : X → M}
    (h : IsInteriorMap oX o ι) {G : GraphClasper o γ} {P : Canon.GraphClasper o.toOther}
    (m : Matching (h.comapSurface G) (h.comapCharts P)) : Nonempty (Matching G P) := by
  obtain ⟨K, hK, hDK⟩ := m.exists_isCompact
  obtain ⟨Φ, hΦo, hΦ, hΦK⟩ := h.exists_extend m.diffeo m.preserves_diffeo hK hDK
  have hinj := h.isOpenEmbedding.injective
  obtain ⟨i1, i2, i3, i4⟩ := subset_interior G
  have hpre : ∀ {S : Set M}, S ⊆ I.interior M → ι '' (ι ⁻¹' S) = S := fun hS =>
    image_preimage_eq_of_subset (h.range_eq ▸ hS)
  refine ⟨{
    ends := m.ends
    twist := m.twist
    chart := fun c => ι ∘ m.chart c
    isAtlas := ?_
    constituent := m.constituent
    kind_constituent := m.kind_constituent
    edge := m.edge
    place := m.place
    isFor := (h.isFor_comapCharts P).1 m.isFor
    card_crossings := fun d A hA => ?_
    tube := fun i => ι ∘ m.tube i
    tube_apply := fun x t w hw => congrArg ι (m.tube_apply x t w hw)
    diffeo := Φ
    preserves_diffeo := hΦo
    diffeo_apply_of_mem := fun y hy => ?_
    diffeo_apply_of_notMem := fun y hy => ?_
    exists_isCompact := ⟨ι '' K, hK.image h.isOpenEmbedding.continuous, hΦK⟩
    isFramedLink_tube := ?_
    coreCircle_tube := fun i => ?_
    framing_tube := fun i z => ?_ }⟩
  · have := m.isAtlas.map (o' := o) (γ' := γ) h.isLocalDiffeomorph.contMDiff hinj h.preserves
      (fun x => h.range_eq ▸ mem_range_self x) fun _ => Iff.rfl
    simpa only [hpre (i1 _), hpre (i2 _), hpre (i3 _), hpre (i4 _)] using this
  · rw [m.card_crossings d A ((h.diskLeafMeets_comapCharts P _ (m.kind_constituent _) A).2 hA),
      ← preimage_inter, ← ncard_image_of_injective _ hinj, hpre (inter_subset_left.trans (i2 d))]
  · by_cases hx : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hx
      rw [hΦ, m.diffeo_apply_of_mem x hy]
    · exact hΦK y fun hm => hx (image_subset_range _ _ hm)
  · by_cases hx : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hx
      refine (hΦ x).trans (congrArg ι (m.diffeo_apply_of_notMem x fun hm => hy ?_))
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨c, p, hp, rfl⟩
    · exact hΦK y fun hm => hx (image_subset_range _ _ hm)
  · exact {
      tube := fun i => (m.isFramedLink_tube.tube i).comp_of_subset (subset_univ _) hinj.injOn
        (fun p _ => h.isLocalDiffeomorph p) fun p _ => h.preservesOrientationAt p
      disjoint := fun i j hij => by
        show Disjoint (range (ι ∘ m.tube i)) (range (ι ∘ m.tube j))
        simp only [range_comp]
        exact (disjoint_image_iff hinj).2 (m.isFramedLink_tube.disjoint hij)
      finite := inferInstance }
  · rw [← h.image_halfEdgeImage_comapCharts P _ Canon.Clasper.hairpin_subset_leafRegion,
      ← m.coreCircle_tube i, Canon.coreCircle, Canon.coreCircle, ← range_comp]
    exact congrArg range (funext fun z => hΦ _)
  · filter_upwards [m.framing_tube i z] with t ht
    rw [← h.image_halfEdgeImage_comapCharts P _ Canon.Clasper.framingPlane_subset_leafRegion]
    exact ⟨_, ht, (hΦ _).symm⟩

section Boundaryless

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- The standard solid tori of an atlas of star charts, as a framed link of solid tori on the
circle. -/
theorem exists_tubes [T2Space M] {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ τ : Fin ne × Bool → Circle × ℂ → M, Canon.IsFramedLinkTubes o.toOther τ ∧
      ∀ x t w, ‖w‖ ≤ 1 → τ (ends x) (Circle.exp t, w) =
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  obtain ⟨c, ι, L, T, hT, hTo⟩ := h.exists_tube isDiscCompression_discCompress
  have hτ : ∀ y p, T.circleTube (ι.symm y) p =
      tubeCircleForm (fun y => placeTube χ discCompress (ends.symm y)) y p := fun y p => by
    show T (ι.symm y) (_, p.2) = placeTube χ discCompress (ends.symm y) (_, p.2)
    rw [hT, ι.apply_symm_apply]
  have hl := T.isFramedLinkTubes_circleTube (o := o) hTo
  refine ⟨fun y => T.circleTube (ι.symm y), ⟨fun y => hl.tube _,
    fun y y' hy => hl.disjoint (ι.symm.injective.ne hy), inferInstance⟩, fun x t w hw => ?_⟩
  refine (hτ _ _).trans ?_
  show placeTube χ discCompress (ends.symm (ends x)) (Complex.arg (Circle.exp t : ℂ), w) = _
  rw [Equiv.symm_apply_apply, placeTube_of_norm_le_one χ isDiscCompression_discCompress x _ hw,
    StarModel.stdTube_arg_exp]

/-- The number of points in which a set crosses a disk-leaf, read in its star chart. -/
theorem ncard_diskLeaf_inter {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {d : Fin nd} {F : Finset ℂ}
    (hF : ∀ ζ ∈ F, ‖ζ‖ < 1 / 2)
    (hγ : ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    (diskLeaf d ∩ γ).ncard = F.card := by
  have hdom : stdDisc ⊆ diskLeafDomain := fun p hp =>
    Or.inl ⟨by rw [hp.1]; simp, lt_of_le_of_lt hp.2.1 (by norm_num)⟩
  have hdisc : ∀ ζ : ℂ, ‖ζ‖ < 1 / 2 → ((0 : ℝ), ζ) ∈ stdDisc := fun ζ hζ =>
    ⟨rfl, by linarith, fun k => (Complex.re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
      linarith)⟩
  have himg : diskLeaf d ∩ γ = (fun ζ : ℂ => χ (Sum.inr (Sum.inl d)) (0, ζ)) '' F := by
    rw [h.2.2.2.1 d]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hpγ⟩
      exact ⟨p.2, (hγ p (hdom hp)).1 hpγ, by rw [← hp.1]⟩
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨mem_image_of_mem _ (hdisc ζ (hF ζ hζ)), (hγ _ (hdom (hdisc ζ (hF ζ hζ)))).2 hζ⟩
  rw [himg, InjOn.ncard_image, Set.ncard_coe_finset]
  intro ζ hζ ζ' hζ' he
  have hnot : ∀ {η : ℂ}, ‖η‖ < 1 / 2 → ∀ (j : Fin 3), ∀ q ∈ stdOverlap,
      ((0 : ℝ), η) = slotRot j q → q.2.re < 13 / 5 := fun hη j q _ e => by
    have := congrArg (fun z : ℝ × ℂ => ‖z.2‖) e
    simp only [slotRot, norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul] at this
    linarith [Complex.re_le_norm q.2]
  exact congrArg Prod.snd (h.eq_of_re_lt (hdom (hdisc ζ (hF ζ hζ))) (hdom (hdisc ζ' (hF ζ' hζ')))
    (hnot (hF ζ hζ)) (hnot (hF ζ' hζ')) he).2

/-- `Clasper.GraphClasper` agrees with `Canon.GraphClasper`, from surfaces to charts: every graph
clasper given by its surface is matched with one given by charts of a neighbourhood. -/
theorem exists_matching_of_surface_boundaryless [T2Space M] (G : GraphClasper o γ) :
    ∃ P : Canon.GraphClasper o.toOther, Nonempty (Matching G P) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  obtain ⟨τ, hl, hτ⟩ := exists_tubes h
  obtain ⟨Φ, h1, h2, h3, ⟨K, hK, -, hΦK⟩, h4⟩ :=
    h.exists_isCarriedLink_toOtherClasper ModelBridge.forthModel hl hτ
  refine ⟨h.toOtherClasper ModelBridge.forthModel, ⟨{
    ends := ends
    twist := twist
    chart := χ
    isAtlas := h
    constituent := (constituentEquiv _ _ _).symm
    kind_constituent := fun c => ?_
    edge := Equiv.refl _
    place := fun x => ?_
    isFor := h.toOtherClasper_isFor _
    card_crossings := fun d A hA => ?_
    tube := τ
    tube_apply := hτ
    diffeo := Φ
    preserves_diffeo := (o.preserves_toOther_iff o Φ).1 h1
    diffeo_apply_of_mem := h3
    diffeo_apply_of_notMem := h2
    exists_isCompact := ⟨K, hK, hΦK⟩
    isFramedLink_tube := h4.link
    coreCircle_tube := h4.core
    framing_tube := h4.plane }⟩⟩
  · exact congrArg kindOf (Equiv.apply_symm_apply _ c)
  · obtain ⟨⟨v, j⟩, rfl⟩ := (placeEquiv _ _ _).surjective x
    suffices H : ∀ w, w = v → ∃ i : Fin ((h.toOtherClasper ModelBridge.forthModel).kind w).numEnds,
        (h.toOtherClasper ModelBridge.forthModel).endEquiv ⟨w, i⟩ =
          ends (placeEquiv _ _ _ ⟨v, j⟩) ∧ endSlotOf _ i = endSlot (placeEquiv _ _ _ ⟨v, j⟩) from
      H _ ((congrArg _ (endConstituent_endPlace _ j)).trans (Equiv.symm_apply_apply _ v))
    rintro _ rfl
    exact ⟨j, rfl, (endSlot_endPlace _ j).symm⟩
  · obtain ⟨F, B, hBF, hB, hF, hγ⟩ := h.exists_diskLeafMeets_toOtherClasper ModelBridge.forthModel
      ((constituentEquiv _ _ _).symm (.inr (.inl d))) d (Equiv.apply_symm_apply _ _)
    rw [eq_of_diskLeafMeets _ hA hB, hBF, ncard_diskLeaf_inter h hF hγ]

/-- In the chart of a disk-leaf the vertical lines near the axis are kept. -/
theorem backModel_bodyMap_eq_iff {p : ℝ × ℂ} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 4)) :
    (ModelBridge.backModel.bodyMap .diskLeaf p 0 = a ∧
      ModelBridge.backModel.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = a := by
  have e0 : ModelBridge.backModel.bodyMap .diskLeaf p 0 = ModelBridge.axisRun p.2.re p.2.re := rfl
  have ha1 : |a| ≤ 1 := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have r0 : ModelBridge.axisRun a a = a := by
    rw [ModelBridge.axisRun_bounds.1 (by linarith [ha.2]), ModelBridge.settle_eq_self ha1]
  have i0 : ModelBridge.axisRun p.2.re p.2.re = a ↔ p.2.re = a :=
    ⟨fun h => (ModelBridge.strictMono_of_exists_hasDerivAt
      ModelBridge.exists_hasDerivAt_endRun).injective (h.trans r0.symm), fun h => by rw [h, r0]⟩
  rw [e0, i0, Complex.ext_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine and_congr_right fun h0 => ?_
  have e1 : ModelBridge.backModel.bodyMap .diskLeaf p 1 =
      ModelBridge.settle (p.2.im / ModelBridge.breadth) := by
    show ModelBridge.settle (p.2.im / ModelBridge.breadth + ModelBridge.slotStep p.2.re * _) = _
    rw [h0, ModelBridge.slotStep_eq_zero (by linarith [ha.2]), zero_mul, add_zero]
  rw [e1]
  have hs : ModelBridge.settle 0 = 0 := ModelBridge.settle_eq_self (by norm_num)
  constructor
  · intro h
    have := ModelBridge.strictMono_settle.injective (h.trans hs.symm)
    simpa [ModelBridge.breadth] using this
  · intro h
    rw [h, zero_div, hs]

/-- The star charts of a clasper for a set meet the set only at disk-leaves, on the part that goes to
the chart of the disk-leaf. -/
theorem starChart_mem_iff (m : StarModel) {P : Canon.GraphClasper o.toOther} (hP : P.IsFor γ)
    {nl nd nn : ℕ} (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
    (hf : ∀ c, P.kind (f c) = kindOf c) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) :
    m.starChart P f c p ∈ γ ↔ P.kind (f c) = .diskLeaf ∧ p ∈ m.body (P.kind (f c)) ∧
      P.constituentChart (f c) (m.bodyMap (P.kind (f c)) p) ∈ γ := by
  rw [← StarModel.starDomain_eq P f hf] at hp
  constructor
  · intro hm
    rcases m.mem_body_or_box hp with hb | ⟨j, q, hq, rfl⟩
    · rw [StarModel.starChart, m.chart_of_mem hb] at hm
      refine ⟨by_contra fun hk => disjoint_left.1 ((hP.2 _).2 hk) ?_ hm, hb, hm⟩
      exact mem_image_of_mem _ (m.mapsTo_bodyMap _ hb)
    · rw [StarModel.starChart, m.chart_slotRot _ j hq] at hm
      exact (disjoint_left.1 (hP.1 _) (mem_image_of_mem _ (m.mapsTo_endMap _ _ hq)) hm).elim
  · rintro ⟨-, hb, hm⟩
    rwa [StarModel.starChart, m.chart_of_mem hb]

/-- `Canon.GraphClasper` agrees with `Clasper.GraphClasper`, from charts to surfaces: every graph
clasper for `γ` given by charts is matched with one given by its surface. -/
theorem exists_matching_of_charts_boundaryless [T2Space M] (P : Canon.GraphClasper o.toOther)
    (hP : P.IsFor γ) :
    ∃ G : GraphClasper o γ, Nonempty (Matching G P) := by
  classical
  obtain ⟨g, h, hfor, hQ⟩ := exists_gathered P hP
  obtain ⟨ψ, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  obtain ⟨nl, nd, nn, f, hf⟩ := exists_kindEquiv (rechart P h).kind
  obtain ⟨τ, D, hD, hDout, hDsupp, hτ, -, hcar⟩ :=
    ModelBridge.backModel.exists_carriedLink hψ f hf
  have hcross : ∀ d, ∃ (A : Finset (ℝ × ℝ)) (F : Finset ℂ),
      P.DiskLeafMeets γ (f (.inr (.inl d))) A ∧ F.card = A.card ∧ (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
        ∀ p ∈ diskLeafDomain,
          ModelBridge.backModel.starChart (rechart P h) f (.inr (.inl d)) p ∈ γ ↔ p.2 ∈ F := by
    intro d
    have hk : (rechart P h).kind (f (.inr (.inl d))) = .diskLeaf := hf _
    obtain ⟨A, Q, hA, hQγ, hcard, hQa⟩ := hQ _ hk
    refine ⟨A, Q.image fun a => (a.1 : ℂ), hA, ?_, ?_, fun p hp => ?_⟩
    · rw [Finset.card_image_of_injOn, hcard]
      exact fun a ha b hb hab => Prod.ext (Complex.ofReal_injective hab)
        ((hQa a ha).2.trans (hQa b hb).2.symm)
    · intro ζ hζ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hζ
      obtain ⟨⟨h0, h1⟩, -⟩ := hQa a ha
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · have hb : ∀ b : V, (b 0, b 1) ∈ Q ↔ ∃ a ∈ Q, b 0 = a.1 ∧ b 1 = 0 := fun b =>
        ⟨fun hb => ⟨_, hb, rfl, (hQa _ hb).2⟩, fun ⟨a, ha, h0, h1⟩ => by
          rwa [h0, h1, ← (hQa a ha).2]⟩
      rw [starChart_mem_iff _ hfor f hf _ hp, hk, Finset.mem_image]
      constructor
      · rintro ⟨-, hpb, hm⟩
        obtain ⟨a, ha, he⟩ := (hb _).1 ((hQγ.2 _ (ModelBridge.backModel.mapsTo_bodyMap _ hpb)).1 hm)
        exact ⟨a, ha, ((backModel_bodyMap_eq_iff (hQa a ha).1).1 he).symm⟩
      · rintro ⟨a, ha, he⟩
        have hpb : p ∈ ModelBridge.backModel.body .diskLeaf := by
          refine ⟨hp, fun j hj => ?_⟩
          obtain rfl := hj.resolve_left (by decide)
          rw [ModelBridge.slotRotInv_zero', ← he, Complex.ofReal_re]
          linarith [(hQa a ha).1.2]
        exact ⟨rfl, hpb, (hQγ.2 _ (ModelBridge.backModel.mapsTo_bodyMap _ hpb)).2
          ((hb _).2 ⟨a, ha, (backModel_bodyMap_eq_iff (hQa a ha).1).2 he.symm⟩)⟩
  have hatlas : IsAtlas o γ (ModelBridge.backModel.clasper (rechart P h) f hf).leaf
      (ModelBridge.backModel.clasper (rechart P h) f hf).diskLeaf
      (ModelBridge.backModel.clasper (rechart P h) f hf).node
      (ModelBridge.backModel.clasper (rechart P h) f hf).edge
      (StarModel.starEnds (rechart P h) f hf) (ModelBridge.backModel.edgeTwist (rechart P h))
      (ModelBridge.backModel.starChart (rechart P h) f) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ :=
      ModelBridge.backModel.isAtlas_starChart (rechart P h) f hf
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun l p hp hm => ?_, fun v p hp hm => ?_, fun d => ?_⟩
    · exact Constituent.noConfusion
        ((hf _).symm.trans ((starChart_mem_iff _ hfor f hf (.inl l) hp).1 hm).1)
    · exact Constituent.noConfusion
        ((hf _).symm.trans ((starChart_mem_iff _ hfor f hf (.inr (.inr v)) hp).1 hm).1)
    · obtain ⟨-, F, -, -, hF, hFγ⟩ := hcross d
      exact ⟨F, hF, hFγ⟩
  have hcar' := isCarriedLink_of_rechart P h D.continuous hcar
  refine ⟨⟨nl, nd, nn, P.numEdges, _, _, _, _, _, _, _, hatlas⟩, ⟨{
    ends := _
    twist := _
    chart := _
    isAtlas := hatlas
    constituent := f
    kind_constituent := hf
    edge := Equiv.refl _
    place := fun x => ?_
    isFor := hP
    card_crossings := fun d B hB => ?_
    tube := τ
    tube_apply := hτ
    diffeo := D
    preserves_diffeo := (o.preserves_toOther_iff o D).1 hD
    diffeo_apply_of_mem := fun x hx => hDsupp x fun c p hp he =>
      hatlas.notMem_of_mem_supportRegion hp (he ▸ hx)
    diffeo_apply_of_notMem := fun x hx => hDsupp x fun c p hp he =>
      hx (mem_iUnion.2 ⟨c, p, hp.1.1.1, he⟩)
    exists_isCompact := ⟨_, (rechart P h).isCompact_region, hDout⟩
    isFramedLink_tube := hcar'.link
    coreCircle_tube := hcar'.core
    framing_tube := hcar'.plane }⟩⟩
  · obtain ⟨h1, h2⟩ := StarModel.endAt_spec (rechart P h) f hf x
    show ∃ j, P.endEquiv ⟨f (endConstituent x), j⟩ =
      P.endEquiv (StarModel.endAt (rechart P h) f hf x) ∧ endSlotOf _ j = endSlot x
    generalize StarModel.endAt (rechart P h) f hf x = y at h1 h2
    obtain ⟨v, j⟩ := y
    subst h1
    exact ⟨j, rfl, h2⟩
  · obtain ⟨A, F, hA, hcard, hF, hFγ⟩ := hcross d
    rw [eq_of_diskLeafMeets _ hB hA, ← hcard, ← ncard_diskLeaf_inter hatlas hF hFγ]

end Boundaryless

/-- Graph claspers in a manifold without interior points have no pieces, and match. -/
theorem Matching.of_interior_eq_empty (hI : I.interior M = ∅) (G : GraphClasper o γ)
    (P : Canon.GraphClasper o.toOther) : Nonempty (Matching G P) := by
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  have h1 : IsEmpty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) := ⟨fun c => by
    have h0 : |((0 : ℝ), (1 : ℂ)).1| < 1 ∧ ‖((0 : ℝ), (1 : ℂ)).2‖ < 3 := by norm_num
    have hc : ((0 : ℝ), (1 : ℂ)) ∈ chartDomain c := by
      rcases c with l | d | v
      exacts [⟨.inl h0, by norm_num⟩, .inl h0, .inl h0]
    exact hI.subset (hχ.2.1 c _ hc).1⟩
  have h2 : IsEmpty (Fin P.numConstituents) := ⟨fun v => by
    have hv : ∀ k : Constituent, EuclideanSpace.single 0 1 ∈ k.domain := by
      rintro (_ | _ | _)
      exacts [trivial, .inl (by simp), trivial]
    exact hI.subset ((P.constituentChart_isPositiveEmbeddingOn v).isInteriorPoint
      (Constituent.isOpen_chartDomain _) (hv _))⟩
  have h3 : IsEmpty (Fin G.numEdges × Bool) :=
    ⟨fun y => isEmptyElim (endConstituent (ends.symm y))⟩
  have h4 : IsEmpty (Fin P.numEdges × Bool) := ⟨fun y => isEmptyElim (P.endEquiv.symm y).1⟩
  have h5 : IsEmpty (Fin G.numEdges) := ⟨fun e => isEmptyElim (e, true)⟩
  have h6 : IsEmpty (Fin P.numEdges) := ⟨fun e => isEmptyElim (e, true)⟩
  exact ⟨{
    ends := ends
    twist := twist
    chart := χ
    isAtlas := hχ
    constituent := Equiv.equivOfIsEmpty _ _
    kind_constituent := fun c => isEmptyElim c
    edge := Equiv.equivOfIsEmpty _ _
    place := fun x => isEmptyElim (endConstituent x)
    isFor := ⟨fun e => isEmptyElim e, fun v => isEmptyElim v⟩
    card_crossings := fun d => isEmptyElim (Sum.inr (Sum.inl d) : _ ⊕ _ ⊕ _)
    tube := fun i => isEmptyElim i
    tube_apply := fun x => isEmptyElim (endConstituent x)
    diffeo := Diffeomorph.refl I M ∞
    preserves_diffeo := o.preservesAt_id
    diffeo_apply_of_mem := fun _ _ => rfl
    diffeo_apply_of_notMem := fun _ _ => rfl
    exists_isCompact := ⟨∅, isCompact_empty, fun _ _ => rfl⟩
    isFramedLink_tube := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, inferInstance⟩
    coreCircle_tube := fun i => isEmptyElim i
    framing_tube := fun i => isEmptyElim i }⟩

/-- `Clasper.GraphClasper` agrees with `Canon.GraphClasper`, from surfaces to charts: every graph
clasper given by its surface is matched with one given by charts of a neighbourhood. -/
theorem exists_matching_of_surface [T2Space M] (G : GraphClasper o γ) :
    ∃ P : Canon.GraphClasper o.toOther, Nonempty (Matching G P) := by
  obtain ⟨X, _, _, _, _, oX, ι, h⟩ := exists_isInteriorMap o
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨{
      numConstituents := 0
      numEdges := 0
      kind := fun v => v.elim0
      endEquiv := Equiv.equivOfIsEmpty _ _
      constituentChart := fun v => v.elim0
      edgeChart := fun e => e.elim0
      constituentChart_isPositiveEmbeddingOn := fun v => v.elim0
      edgeChart_isPositiveEmbeddingOn := fun e => e.elim0
      constituents_disjoint := fun v => v.elim0
      edges_disjoint := fun e => e.elim0
      joined := fun x => x.1.elim0
      inter_subset := fun v => v.elim0 }, Matching.of_interior_eq_empty (h.range_eq.symm.trans (range_eq_empty ι)) G _⟩
  · obtain ⟨P, ⟨m⟩⟩ := exists_matching_of_surface_boundaryless (h.comapSurface G)
    exact ⟨_, Matching.of_comap h ((h.comapCharts_map P).symm ▸ m)⟩

/-- `Canon.GraphClasper` agrees with `Clasper.GraphClasper`, from charts to surfaces: every graph
clasper for `γ` given by charts is matched with one given by its surface. -/
theorem exists_matching_of_charts [T2Space M] (P : Canon.GraphClasper o.toOther) (hP : P.IsFor γ) :
    ∃ G : GraphClasper o γ, Nonempty (Matching G P) := by
  obtain ⟨X, _, _, _, _, oX, ι, h⟩ := exists_isInteriorMap o
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨GraphClasper.empty o γ, Matching.of_interior_eq_empty (h.range_eq.symm.trans (range_eq_empty ι)) _ P⟩
  · obtain ⟨G, ⟨m⟩⟩ :=
      exists_matching_of_charts_boundaryless (h.comapCharts P) ((h.isFor_comapCharts P).2 hP)
    exact ⟨_, Matching.of_comap h ((h.comapSurface_map G).symm ▸ m)⟩

/-- `Clasper.GraphClasper` agrees with `Canon.GraphClasper`: every graph clasper for `γ` given by its
surface is matched with one given by charts, and the graph claspers given by charts that arise in
this way are those for `γ`. -/
theorem exists_matching [T2Space M] (o : Manifold.Orientation I M) (γ : Set M) :
    (∀ G : GraphClasper o γ, ∃ P : Canon.GraphClasper o.toOther, Nonempty (Matching G P)) ∧
      ∀ P : Canon.GraphClasper o.toOther,
        (∃ G : GraphClasper o γ, Nonempty (Matching G P)) ↔ P.IsFor γ :=
  ⟨exists_matching_of_surface, fun P => ⟨fun ⟨_, ⟨m⟩⟩ => m.isFor, exists_matching_of_charts P⟩⟩

end Published.Links.Clasper
