/-
Laws of the correspondences of points of bordered fields.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.CorrespondingPoints

/-!
# Laws of corresponding points

Corresponding points compose along the maps of the naturality, associativity and compatibility
squares of disjoint unions, reversals and cuts.

## Main results

* `ChernSimons.UniversalData.IsImage.trans`, `ChernSimons.UniversalData.IsImage.neg`
* `ChernSimons.UniversalData.IsJoin.map`, `ChernSimons.UniversalData.IsJoin.assoc`
* `ChernSimons.UniversalData.IsGlued.map`, `ChernSimons.UniversalData.IsGlued.join`
-/

open Bundle MulOpposite Manifold Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Maps of surfaces under equal maps of bundles are equal. -/
theorem BorderedField.base_congr {W' W : BorderedField I G} {φ φ' : W'.carrier → W.carrier}
    {ψ ψ' : W'.bundle.E → W.bundle.E} (h : ∀ q, W.bundle.proj (ψ q) = φ (W'.bundle.proj q))
    (h' : ∀ q, W.bundle.proj (ψ' q) = φ' (W'.bundle.proj q)) (he : ψ = ψ') (x : W'.carrier) :
    φ x = φ' x := by
  obtain ⟨q, rfl⟩ := W'.bundle.surjective_proj x
  rw [← h, ← h', he]

namespace UniversalData

variable [FiniteDimensional ℝ E] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {W₁ W₂ W₃ W'' W' W : BorderedField I G}

/-- A point corresponds to itself under a map with the identity as bundle map. -/
theorem isImage_self {h : W.Hom W} (hid : h.map = id) (a : D.Point W) : D.IsImage h a a := by
  refine ⟨by rw [hid]; rfl, (pushChain_eq_self _ (fun x => ?_) 2 _).symm,
    pushChain_congr _ _ (fun x => (congrFun hid _).symm) 1 _⟩
  exact BorderedField.base_congr (φ' := id) (ψ' := id) h.proj_map (fun _ => rfl) hid x

/-- Corresponding points under two maps correspond under their composite. -/
theorem IsImage.trans {g : W'.Hom W} {h : W''.Hom W'} {k : W''.Hom W}
    (hk : k.map = g.map ∘ h.map) {a'' : D.Point W''} {a' : D.Point W'} {a : D.Point W}
    (hh : D.IsImage h a'' a') (hg : D.IsImage g a' a) : D.IsImage k a'' a := by
  refine ⟨by rw [hh.1, hg.1, hk]; rfl, ?_, ?_⟩
  · rw [hg.2.1, hh.2.1, pushChain_pushChain]
    exact pushChain_congr _ _ (BorderedField.base_congr (φ := g.base ∘ h.base)
      (fun q => by rw [comp_apply, comp_apply, g.proj_map, h.proj_map]) k.proj_map hk.symm) 2 _
  · rw [hg.2.2, ← pushChain_pushChain W'.contMDiff_boundarySection g.mem_connectionMaps.1,
      hh.2.2, pushChain_pushChain]
    exact pushChain_congr _ _ (fun x => (congrFun hk _).symm) 1 _

/-- Corresponding points under a map correspond under the map of the reversed fields. -/
theorem IsImage.neg {h : W'.Hom W} {a' : D.Point W'} {a : D.Point W} (hi : D.IsImage h a' a) :
    D.IsImage h.reverse (Point.neg D a') (Point.neg D a) := by
  refine ⟨hi.1, ?_, ?_⟩
  · show -a.2.surface.chain = pushChain h.contMDiff_base 2 (-a'.2.surface.chain)
    rw [map_neg, hi.2.1]
  · show pushChain W.contMDiff_boundarySection 1 (-a.2.boundary.chain) =
      pushChain (h.mem_connectionMaps.1.comp W'.contMDiff_boundarySection) 1
        (-a'.2.boundary.chain)
    rw [map_neg, map_neg, hi.2.2]

variable {h₁ : W₁.Hom W} {h₂ : W₂.Hom W} {a₁ : D.Point W₁} {a₂ : D.Point W₂} {a : D.Point W}

/-- A join is symmetric. -/
theorem IsJoin.symm (hj : D.IsJoin h₁ h₂ a₁ a₂ a) : D.IsJoin h₂ h₁ a₂ a₁ a :=
  ⟨hj.2.1, hj.1, hj.2.2.1.trans (add_comm _ _), hj.2.2.2.trans (add_comm _ _)⟩

/-- A join of reversed points. -/
theorem IsJoin.neg (hj : D.IsJoin h₁ h₂ a₁ a₂ a) :
    D.IsJoin h₁.reverse h₂.reverse (Point.neg D a₁) (Point.neg D a₂) (Point.neg D a) := by
  refine ⟨hj.1, hj.2.1, ?_, ?_⟩
  · show -a.2.surface.chain = pushChain h₁.contMDiff_base 2 (-a₁.2.surface.chain) +
      pushChain h₂.contMDiff_base 2 (-a₂.2.surface.chain)
    rw [map_neg, map_neg, hj.2.2.1, neg_add]
  · show pushChain W.contMDiff_boundarySection 1 (-a.2.boundary.chain) =
      pushChain (h₁.mem_connectionMaps.1.comp W₁.contMDiff_boundarySection) 1
          (-a₁.2.boundary.chain) +
        pushChain (h₂.mem_connectionMaps.1.comp W₂.contMDiff_boundarySection) 1
          (-a₂.2.boundary.chain)
    rw [map_neg, map_neg, map_neg, hj.2.2.2, neg_add]

/-- A join with a part without points is an image of the other part. -/
theorem IsJoin.isImage [IsEmpty W₂.carrier] (hj : D.IsJoin h₁ h₂ a₁ a₂ a) {g : W₁.Hom W}
    (hg : g.map = h₁.map) : D.IsImage g a₁ a := by
  have : IsEmpty W₂.circles.carrier := Function.isEmpty W₂.incl
  refine ⟨by rw [hg, hj.1], ?_, ?_⟩
  · rw [hj.2.2.1, smoothChain_eq_zero a₂.2.surface.chain, map_zero, add_zero]
    exact pushChain_congr _ _ (BorderedField.base_congr h₁.proj_map g.proj_map hg.symm) 2 _
  · rw [hj.2.2.2, smoothChain_eq_zero a₂.2.boundary.chain, map_zero, add_zero]
    exact pushChain_congr _ _ (fun x => (congrFun hg _).symm) 1 _

/-- Joins are natural in maps of the parts and of the union. -/
theorem IsJoin.map {W₁' W₂' : BorderedField I G} {h₁' : W₁'.Hom W'} {h₂' : W₂'.Hom W'}
    {g : W'.Hom W} {g₁ : W₁'.Hom W₁} {g₂ : W₂'.Hom W₂}
    (e₁ : g.map ∘ h₁'.map = h₁.map ∘ g₁.map) (e₂ : g.map ∘ h₂'.map = h₂.map ∘ g₂.map)
    {a₁' : D.Point W₁'} {a₂' : D.Point W₂'} {a' : D.Point W'}
    (hj : D.IsJoin h₁' h₂' a₁' a₂' a') (hg : D.IsImage g a' a) (hg₁ : D.IsImage g₁ a₁' a₁)
    (hg₂ : D.IsImage g₂ a₂' a₂) (f₁ : a₁.1.1 = a.1.1 ∘ h₁.map) (f₂ : a₂.1.1 = a.1.1 ∘ h₂.map) :
    D.IsJoin h₁ h₂ a₁ a₂ a := by
  refine ⟨f₁, f₂, ?_, ?_⟩
  · rw [hg.2.1, hj.2.2.1, hg₁.2.1, hg₂.2.1, map_add]
    simp only [pushChain_pushChain]
    exact congrArg₂ (· + ·)
      (pushChain_congr _ _ (BorderedField.base_congr (φ := g.base ∘ h₁'.base)
        (φ' := h₁.base ∘ g₁.base)
        (fun q => by rw [comp_apply, comp_apply, g.proj_map, h₁'.proj_map])
        (fun q => by rw [comp_apply, comp_apply, h₁.proj_map, g₁.proj_map]) e₁) 2 _)
      (pushChain_congr _ _ (BorderedField.base_congr (φ := g.base ∘ h₂'.base)
        (φ' := h₂.base ∘ g₂.base)
        (fun q => by rw [comp_apply, comp_apply, g.proj_map, h₂'.proj_map])
        (fun q => by rw [comp_apply, comp_apply, h₂.proj_map, g₂.proj_map]) e₂) 2 _)
  · rw [hg.2.2, ← pushChain_pushChain W'.contMDiff_boundarySection g.mem_connectionMaps.1,
      hj.2.2.2, map_add,
      ← pushChain_pushChain W₁.contMDiff_boundarySection h₁.mem_connectionMaps.1, hg₁.2.2,
      ← pushChain_pushChain W₂.contMDiff_boundarySection h₂.mem_connectionMaps.1, hg₂.2.2]
    simp only [pushChain_pushChain]
    exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => congrFun e₁ _) 1 _)
      (pushChain_congr _ _ (fun x => congrFun e₂ _) 1 _)

/-- Joins are associative. -/
theorem IsJoin.assoc {W₁₂ W₂₃ : BorderedField I G} {i₁ : W₁.Hom W₁₂} {i₂ : W₂.Hom W₁₂}
    {j₂ : W₂.Hom W₂₃} {j₃ : W₃.Hom W₂₃} {h₁₂ : W₁₂.Hom W} {h₃ : W₃.Hom W} {h₂₃ : W₂₃.Hom W}
    (e₁ : h₁.map = h₁₂.map ∘ i₁.map) (e₂ : h₂₃.map ∘ j₂.map = h₁₂.map ∘ i₂.map)
    (e₃ : h₂₃.map ∘ j₃.map = h₃.map) {a₁₂ : D.Point W₁₂} {a₂₃ : D.Point W₂₃} {a₃ : D.Point W₃}
    (hl : D.IsJoin h₁₂ h₃ a₁₂ a₃ a) (hi : D.IsJoin i₁ i₂ a₁ a₂ a₁₂)
    (hj : D.IsJoin j₂ j₃ a₂ a₃ a₂₃) (f₁ : a₁.1.1 = a.1.1 ∘ h₁.map)
    (f₂₃ : a₂₃.1.1 = a.1.1 ∘ h₂₃.map) : D.IsJoin h₁ h₂₃ a₁ a₂₃ a := by
  refine ⟨f₁, f₂₃, ?_, ?_⟩
  · rw [hl.2.2.1, hi.2.2.1, hj.2.2.1, map_add, map_add]
    simp only [pushChain_pushChain]
    rw [add_assoc]
    exact congrArg₂ (· + ·)
      (pushChain_congr _ _ (BorderedField.base_congr (φ := h₁₂.base ∘ i₁.base)
        (fun q => by rw [comp_apply, comp_apply, h₁₂.proj_map, i₁.proj_map]) h₁.proj_map e₁.symm)
        2 _)
      (congrArg₂ (· + ·)
        (pushChain_congr _ _ (BorderedField.base_congr (φ := h₁₂.base ∘ i₂.base)
          (φ' := h₂₃.base ∘ j₂.base)
          (fun q => by rw [comp_apply, comp_apply, h₁₂.proj_map, i₂.proj_map])
          (fun q => by rw [comp_apply, comp_apply, h₂₃.proj_map, j₂.proj_map]) e₂.symm) 2 _)
        (pushChain_congr _ _ (BorderedField.base_congr (φ' := h₂₃.base ∘ j₃.base) h₃.proj_map
          (fun q => by rw [comp_apply, comp_apply, h₂₃.proj_map, j₃.proj_map]) e₃.symm) 2 _))
  · rw [hl.2.2.2, ← pushChain_pushChain W₁₂.contMDiff_boundarySection h₁₂.mem_connectionMaps.1,
      hi.2.2.2, ← pushChain_pushChain W₂₃.contMDiff_boundarySection h₂₃.mem_connectionMaps.1,
      hj.2.2.2, map_add, map_add]
    simp only [pushChain_pushChain]
    rw [add_assoc]
    exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => (congrFun e₁ _).symm) 1 _)
      (congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => (congrFun e₂ _).symm) 1 _)
        (pushChain_congr _ _ (fun x => (congrFun e₃ _).symm) 1 _))

variable {C : W.Cut} {ac : D.Point C.cut}

/-- Corresponding points of a cut are corresponding points of the reversed cut. -/
theorem IsGlued.neg (hG : D.IsGlued C ac a) :
    D.IsGlued C.reverse (Point.neg D ac) (Point.neg D a) := by
  refine ⟨hG.1, ?_, ?_⟩
  · show -a.2.surface.chain = pushChain C.isCutAlong.2.2.2.2.2.1.1 2 (-ac.2.surface.chain)
    rw [map_neg, hG.2.1]
  · show pushChain W.contMDiff_boundarySection 1 (-a.2.boundary.chain) =
      pushChain (C.glueMap_mem.1.comp C.cut.contMDiff_boundarySection) 1 (-ac.2.boundary.chain)
    rw [map_neg, map_neg, hG.2.2]

/-- Corresponding points of cuts are natural. -/
theorem IsGlued.map {C' : W'.Cut} {g : W'.Hom W} {gc : C'.cut.Hom C.cut}
    (e : C.glueMap ∘ gc.map = g.map ∘ C'.glueMap) {ac' : D.Point C'.cut} {a' : D.Point W'}
    (hG : D.IsGlued C' ac' a') (hg : D.IsImage g a' a) (hgc : D.IsImage gc ac' ac)
    (f : ac.1.1 = a.1.1 ∘ C.glueMap) : D.IsGlued C ac a := by
  refine ⟨f, ?_, ?_⟩
  · rw [hg.2.1, hG.2.1, hgc.2.1]
    simp only [pushChain_pushChain]
    exact pushChain_congr _ _ (BorderedField.base_congr (φ := g.base ∘ C'.glue)
      (φ' := C.glue ∘ gc.base)
      (fun q => by rw [comp_apply, comp_apply, g.proj_map, C'.proj_glueMap])
      (fun q => by rw [comp_apply, comp_apply, C.proj_glueMap, gc.proj_map]) e.symm) 2 _
  · rw [hg.2.2, ← pushChain_pushChain W'.contMDiff_boundarySection g.mem_connectionMaps.1, hG.2.2,
      ← pushChain_pushChain C.cut.contMDiff_boundarySection C.glueMap_mem.1, hgc.2.2]
    simp only [pushChain_pushChain]
    exact pushChain_congr _ _ (fun x => (congrFun e _).symm) 1 _

/-- Corresponding points of cuts of the parts join to those of a cut of a union. -/
theorem IsGlued.join {C₁ : W₁.Cut} {C₂ : W₂.Cut} {k₁ : C₁.cut.Hom C.cut} {k₂ : C₂.cut.Hom C.cut}
    (e₁ : C.glueMap ∘ k₁.map = h₁.map ∘ C₁.glueMap)
    (e₂ : C.glueMap ∘ k₂.map = h₂.map ∘ C₂.glueMap) {c₁ : D.Point C₁.cut} {c₂ : D.Point C₂.cut}
    (hG₁ : D.IsGlued C₁ c₁ a₁) (hG₂ : D.IsGlued C₂ c₂ a₂) (hj : D.IsJoin h₁ h₂ a₁ a₂ a)
    (hk : D.IsJoin k₁ k₂ c₁ c₂ ac) (f : ac.1.1 = a.1.1 ∘ C.glueMap) : D.IsGlued C ac a := by
  refine ⟨f, ?_, ?_⟩
  · rw [hj.2.2.1, hG₁.2.1, hG₂.2.1, hk.2.2.1, map_add]
    simp only [pushChain_pushChain]
    exact congrArg₂ (· + ·)
      (pushChain_congr _ _ (BorderedField.base_congr (φ := h₁.base ∘ C₁.glue)
        (φ' := C.glue ∘ k₁.base)
        (fun q => by rw [comp_apply, comp_apply, h₁.proj_map, C₁.proj_glueMap])
        (fun q => by rw [comp_apply, comp_apply, C.proj_glueMap, k₁.proj_map]) e₁.symm) 2 _)
      (pushChain_congr _ _ (BorderedField.base_congr (φ := h₂.base ∘ C₂.glue)
        (φ' := C.glue ∘ k₂.base)
        (fun q => by rw [comp_apply, comp_apply, h₂.proj_map, C₂.proj_glueMap])
        (fun q => by rw [comp_apply, comp_apply, C.proj_glueMap, k₂.proj_map]) e₂.symm) 2 _)
  · rw [hj.2.2.2, ← pushChain_pushChain W₁.contMDiff_boundarySection h₁.mem_connectionMaps.1,
      hG₁.2.2, ← pushChain_pushChain W₂.contMDiff_boundarySection h₂.mem_connectionMaps.1,
      hG₂.2.2, ← pushChain_pushChain C.cut.contMDiff_boundarySection C.glueMap_mem.1, hk.2.2.2,
      map_add]
    simp only [pushChain_pushChain]
    exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => (congrFun e₁ _).symm) 1 _)
      (pushChain_congr _ _ (fun x => (congrFun e₂ _).symm) 1 _)

end UniversalData

end ChernSimons
