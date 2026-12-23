import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Evenly covered neighbourhoods of finite fibres

A map that is a local homeomorphism at the points over `y₀` and proper near `y₀` has a finite
fibre over `y₀` and evenly covers a neighbourhood of it: the part over the neighbourhood is the
disjoint union of open pieces, one around each point of the fibre and each mapped bijectively to
the neighbourhood.  So a weighted count of the points of a fibre is locally constant, as soon as
the weight is.

## Main results

* `HigherFusion.exists_even_cover`
* `HigherFusion.eventually_fibreSum_eq`, `HigherFusion.fibreSum_eq_of_isPreconnected`
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

variable {X Y A : Type*}

/-- The points of `U` over `y`. -/
def fibreIn (G : X → Y) (U : Set X) (y : Y) : Set X :=
  {x | x ∈ U ∧ G x = y}

/-- The weighted count of the points of `U` over `y`. -/
def fibreSum [AddCommMonoid A] (G : X → Y) (U : Set X) (w : X → A) (y : Y) : A :=
  ∑ᶠ x ∈ fibreIn G U y, w x

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The hypotheses for an even cover near `y`: a local homeomorphism at the points over `y`, and
a compact part of `U` that holds all points over a neighbourhood of `y`. -/
structure EvenlyCoverable (G : X → Y) (U : Set X) (y : Y) : Prop where
  isLocalHomeomorph : ∀ x ∈ U, G x = y →
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ EqOn G e e.source
  proper : ∃ K W, IsCompact K ∧ K ⊆ U ∧ W ∈ 𝓝 y ∧ U ∩ G ⁻¹' W ⊆ K

variable [T2Space X] [T2Space Y] {G : X → Y} {U : Set X} {y₀ : Y}

/-- An evenly covered neighbourhood, with the pieces over it. -/
theorem exists_even_cover (hU : IsOpen U) (hG : ContinuousOn G U)
    (h : EvenlyCoverable G U y₀) :
    (fibreIn G U y₀).Finite ∧ ∀ V : X → Set X, (∀ x ∈ fibreIn G U y₀, V x ∈ 𝓝 x) →
      ∃ (N : X → Set X) (W : Set Y), IsOpen W ∧ y₀ ∈ W ∧
        U ∩ G ⁻¹' W = ⋃ x ∈ fibreIn G U y₀, N x ∧
        (fibreIn G U y₀).PairwiseDisjoint N ∧
        ∀ x ∈ fibreIn G U y₀, IsOpen (N x) ∧ x ∈ N x ∧ N x ⊆ V x ∧ BijOn G (N x) W := by
  classical
  obtain ⟨K, W₀, hK, hKU, hW₀, hsub⟩ := h.proper
  set F := fibreIn G U y₀ with hF
  have hFK : F ⊆ K := fun x hx => hsub ⟨hx.1, by rw [mem_preimage, hx.2]; exact mem_of_mem_nhds hW₀⟩
  have hFcl : IsClosed F := by
    have : F = K ∩ G ⁻¹' {y₀} := Subset.antisymm (fun x hx => ⟨hFK hx, hx.2⟩)
      fun x hx => ⟨hKU hx.1, hx.2⟩
    rw [this]
    exact (hG.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hpieces : ∀ x, ∃ S : Set X, x ∈ F → IsOpen S ∧ x ∈ S ∧ InjOn G S ∧
      ∀ T ⊆ S, IsOpen T → IsOpen (G '' T) := fun x => by
    by_cases hx : x ∈ F
    · obtain ⟨e, he, heq⟩ := h.isLocalHomeomorph x hx.1 hx.2
      refine ⟨e.source, fun _ => ⟨e.open_source, he, e.injOn.congr heq.symm, fun T hT hTo => ?_⟩⟩
      rw [(heq.mono hT).image_eq]
      exact e.isOpen_image_of_subset_source hTo hT
    · exact ⟨∅, fun h => absurd h hx⟩
  choose S hS using hpieces
  have hfin : F.Finite := by
    refine (hK.of_isClosed_subset hFcl hFK).finite (isDiscrete_iff_forall_mem_exists_isOpen.2 ?_)
    refine fun x hx => ⟨S x, (hS x hx).1, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
    · exact (hS x hx).2.2.1 hz.1 (hS x hx).2.1 (hz.2.2.trans hx.2.symm)
    · rintro rfl
      exact ⟨(hS z hx).2.1, hx⟩
  refine ⟨hfin, fun V hV => ?_⟩
  obtain ⟨D, hD, hDdisj⟩ := hfin.t2_separation
  let O : X → Set X := fun x => S x ∩ U ∩ D x ∩ interior (V x)
  have hOopen : ∀ x ∈ F, IsOpen (O x) := fun x hx =>
    (((hS x hx).1.inter hU).inter (hD x).2).inter isOpen_interior
  have hxO : ∀ x ∈ F, x ∈ O x := fun x hx =>
    ⟨⟨⟨(hS x hx).2.1, hx.1⟩, (hD x).1⟩, mem_interior_iff_mem_nhds.2 (hV x hx)⟩
  have hOimage : ∀ x ∈ F, IsOpen (G '' O x) := fun x hx =>
    (hS x hx).2.2.2 _ (fun _ h => h.1.1.1) (hOopen x hx)
  have hrest : IsClosed (G '' (K \ ⋃ x ∈ F, O x)) :=
    ((hK.diff (isOpen_biUnion hOopen)).image_of_continuousOn
      (hG.mono (sdiff_subset.trans hKU))).isClosed
  have hyrest : y₀ ∉ G '' (K \ ⋃ x ∈ F, O x) := by
    rintro ⟨x, ⟨hxK, hx⟩, hGx⟩
    exact hx (mem_biUnion (x := x) ⟨hKU hxK, hGx⟩ (hxO x ⟨hKU hxK, hGx⟩))
  let W : Set Y := interior W₀ ∩ (G '' (K \ ⋃ x ∈ F, O x))ᶜ ∩ ⋂ x ∈ F, G '' O x
  have hW : IsOpen W :=
    (isOpen_interior.inter hrest.isOpen_compl).inter (hfin.isOpen_biInter hOimage)
  have hyW : y₀ ∈ W := ⟨⟨mem_interior_iff_mem_nhds.2 hW₀, hyrest⟩, mem_iInter₂.2 fun x hx =>
    ⟨x, hxO x hx, hx.2⟩⟩
  refine ⟨fun x => O x ∩ G ⁻¹' W, W, hW, hyW, ?_, ?_, fun x hx => ?_⟩
  · ext z
    simp only [mem_iUnion₂, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨hzU, hzW⟩ => ?_, fun ⟨x, hx, hz, hzW⟩ => ⟨hz.1.1.2, hzW⟩⟩
    have hzK : z ∈ K := hsub ⟨hzU, interior_subset (s := W₀) hzW.1.1⟩
    by_contra hcon
    refine hzW.1.2 ⟨z, ⟨hzK, fun hz => ?_⟩, rfl⟩
    obtain ⟨x, hx, hzO⟩ := mem_iUnion₂.1 hz
    exact hcon ⟨x, hx, hzO, hzW⟩
  · exact fun x hx x' hx' hne => (hDdisj hx hx' hne).mono (fun _ h => h.1.1.2) fun _ h => h.1.1.2
  · refine ⟨(hG.mono fun _ h => h.1.1.2).isOpen_inter_preimage (hOopen x hx) hW,
      ⟨hxO x hx, by rw [mem_preimage, hx.2]; exact hyW⟩, fun z hz => interior_subset hz.1.2,
      fun z hz => hz.2, fun z hz z' hz' hzz' => ?_, fun y hy => ?_⟩
    · exact (hS x hx).2.2.1 hz.1.1.1.1 hz'.1.1.1.1 hzz'
    · obtain ⟨z, hz, hzy⟩ := mem_iInter₂.1 hy.2 x hx
      exact ⟨z, ⟨hz, by rw [mem_preimage, hzy]; exact hy⟩, hzy⟩

/-- Near an evenly covered value the weighted count of the points over it does not change. -/
theorem eventually_fibreSum_eq [AddCommMonoid A] (hU : IsOpen U) (hG : ContinuousOn G U)
    (h : EvenlyCoverable G U y₀) {w : X → A}
    (hw : ∀ x ∈ fibreIn G U y₀, w =ᶠ[𝓝 x] fun _ => w x) :
    ∀ᶠ y in 𝓝 y₀, fibreSum G U w y = fibreSum G U w y₀ := by
  obtain ⟨hfin, hN⟩ := exists_even_cover hU hG h
  obtain ⟨N, W, hW, hyW, hcov, hdisj, hpiece⟩ := hN (fun x => {z | w z = w x}) hw
  refine mem_of_superset (hW.mem_nhds hyW) fun y hy => ?_
  choose! z hz hzy using fun x hx => (hpiece x hx).2.2.2.surjOn hy
  refine (finsum_mem_eq_of_bijOn z ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun u hu => ?_⟩
    fun x hx => ((hpiece x hx).2.2.1 (hz x hx)).symm).symm
  · exact ⟨((Set.ext_iff.1 hcov (z x)).2 (mem_biUnion hx (hz x hx))).1, hzy x hx⟩
  · by_contra hne
    exact Set.disjoint_left.1 (hdisj hx hx' hne) (hz x hx) (hxx' ▸ hz x' hx')
  · obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 ((Set.ext_iff.1 hcov u).1
      ⟨hu.1, by rw [mem_preimage, hu.2]; exact hy⟩)
    exact ⟨x, hx, (hpiece x hx).2.2.2.injOn (hz x hx) hux ((hzy x hx).trans hu.2.symm)⟩

/-- The weighted count of the points over a value is constant along a preconnected set of evenly
covered values. -/
theorem fibreSum_eq_of_isPreconnected [AddCommMonoid A] (hU : IsOpen U) (hG : ContinuousOn G U)
    {S : Set Y} (hS : IsPreconnected S) (h : ∀ y ∈ S, EvenlyCoverable G U y) {w : X → A}
    (hw : ∀ x ∈ U, G x ∈ S → w =ᶠ[𝓝 x] fun _ => w x) {y y' : Y} (hy : y ∈ S) (hy' : y' ∈ S) :
    fibreSum G U w y = fibreSum G U w y' := by
  refine hS.induction₂ (fun a b => fibreSum G U w a = fibreSum G U w b) (fun a ha => ?_)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hy hy'
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds
    ((eventually_fibreSum_eq hU hG (h a ha) fun x hx => hw x hx.1 ?_).mono fun _ hb => hb.symm)
  rw [hx.2]
  exact ha

end HigherFusion
