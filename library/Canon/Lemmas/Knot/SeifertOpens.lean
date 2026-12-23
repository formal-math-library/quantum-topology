/-
Seifert surfaces in an open subset of a 3-manifold.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Surface.DiscType

/-!
# Seifert surfaces in an open subset

An open subset `U` of a 3-manifold `M` is a 3-manifold, and a knot of `M` that lies in `U` is a
knot of `U` (`Knot.Link.restrict`).  A Seifert surface of the knot in `M` that lies in `U` is a
Seifert surface of the knot in `U`: the flattening charts restrict to `U`.

* `Manifold.subtypeRestr_mem_maximalAtlas`: the restriction to an open subset of a chart of the
  maximal atlas lies in the maximal atlas of the open subset.
* `Manifold.image_subtypeRestr_eq`: if the chart `φ` flattens `F` onto the part of its target in
  `P`, the restricted chart flattens the trace of `F` on `U` onto the part of its target in `P`.
* `Knot.IsSurfaceAt.restrict`, `Knot.IsSurfaceWithEdgeAt.restrict`: flattening charts restrict to
  open subsets.
* `Knot.Link.carrier_restrict`: the image of the restricted link.
* `Knot.IsSeifertSurface.restrict`: Seifert surfaces restrict to open subsets containing them.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The restriction to an open subset `U` of a chart in the maximal atlas of `M` for a structure
groupoid closed under restriction is a chart in the maximal atlas of `U`. -/
theorem subtypeRestr_mem_maximalAtlas {G : StructureGroupoid H} [ClosedUnderRestriction G]
    {e : OpenPartialHomeomorph M H} (he : e ∈ G.maximalAtlas M) {U : Opens M} (hU : Nonempty U) :
    e.subtypeRestr hU ∈ G.maximalAtlas U := by
  intro e' he'
  obtain ⟨x, rfl⟩ := Opens.chart_eq hU he'
  have hx := he (chartAt H (x : M)) (chart_mem_atlas H (x : M))
  exact ⟨G.mem_of_eqOnSource (closedUnderRestriction' hx.1 (e.isOpen_inter_preimage_symm U.2))
      (e.subtypeRestr_symm_trans_subtypeRestr hU (chartAt H (x : M))),
    G.mem_of_eqOnSource
      (closedUnderRestriction' hx.2 ((chartAt H (x : M)).isOpen_inter_preimage_symm U.2))
      ((chartAt H (x : M)).subtypeRestr_symm_trans_subtypeRestr hU e)⟩

/-- If a chart `φ` of `M` maps the part of `F` in its source onto the part of its target in `P`,
then its restriction to an open subset `U` maps the part of `F ∩ U` in its source onto the part
of its target in `P`. -/
theorem image_subtypeRestr_eq {E : Type*} [TopologicalSpace E] (φ : OpenPartialHomeomorph M E)
    {U : Opens M} (hU : Nonempty U) {F : Set M} {P : Set E}
    (h : φ '' (φ.source ∩ F) = φ.target ∩ P) :
    φ.subtypeRestr hU '' ((φ.subtypeRestr hU).source ∩ Subtype.val ⁻¹' F) =
      (φ.subtypeRestr hU).target ∩ P := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    refine ⟨(φ.subtypeRestr hU).map_source hx, ?_⟩
    rw [φ.subtypeRestr_source] at hx
    have h1 : φ (x : M) ∈ φ.target ∩ P := h ▸ mem_image_of_mem _ ⟨hx, hxF⟩
    exact h1.2
  · rintro y ⟨hy, hyP⟩
    have hx : (φ.subtypeRestr hU).symm y ∈ (φ.subtypeRestr hU).source :=
      (φ.subtypeRestr hU).map_target hy
    have hxy : φ.subtypeRestr hU ((φ.subtypeRestr hU).symm y) = y :=
      (φ.subtypeRestr hU).right_inv hy
    refine ⟨(φ.subtypeRestr hU).symm y, ⟨hx, ?_⟩, hxy⟩
    rw [φ.subtypeRestr_source] at hx
    have h1 : y ∈ φ '' (φ.source ∩ F) := h ▸ ⟨φ.subtypeRestr_target_subset hU hy, hyP⟩
    obtain ⟨x', ⟨hx', hx'F⟩, hx'y⟩ := h1
    have h2 : φ (((φ.subtypeRestr hU).symm y : U) : M) = y := hxy
    have h3 : (((φ.subtypeRestr hU).symm y : U) : M) = x' :=
      φ.injOn hx hx' (h2.trans hx'y.symm)
    show (((φ.subtypeRestr hU).symm y : U) : M) ∈ F
    rw [h3]
    exact hx'F

end Manifold

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The trace on an open subset `U` of a set that lies in `U` is homeomorphic to the set. -/
def preimageValHomeomorph {X : Type*} [TopologicalSpace X] {s t : Set X} (h : t ⊆ s) :
    ↥(Subtype.val ⁻¹' t : Set s) ≃ₜ ↥t where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- A smooth surface near a point of an open subset `U` is a smooth surface near that point in
the manifold `U`. -/
theorem IsSurfaceAt.restrict {F : Set M} {U : Opens M} {p : U} (h : IsSurfaceAt F (p : M)) :
    IsSurfaceAt (Subtype.val ⁻¹' F : Set U) p := by
  obtain ⟨φ, hφ, hp, hF⟩ := h
  refine ⟨φ.subtypeRestr ⟨p⟩, Manifold.subtypeRestr_mem_maximalAtlas hφ ⟨p⟩, ?_,
    Manifold.image_subtypeRestr_eq φ ⟨p⟩ hF⟩
  rw [φ.subtypeRestr_source]
  exact hp

/-- A smooth surface with edge near a point of an open subset `U` is a smooth surface with edge
near that point in the manifold `U`. -/
theorem IsSurfaceWithEdgeAt.restrict {F C : Set M} {U : Opens M} {p : U}
    (h : IsSurfaceWithEdgeAt F C (p : M)) :
    IsSurfaceWithEdgeAt (Subtype.val ⁻¹' F : Set U) (Subtype.val ⁻¹' C) p := by
  obtain ⟨φ, hφ, hp, hF, hC⟩ := h
  refine ⟨φ.subtypeRestr ⟨p⟩, Manifold.subtypeRestr_mem_maximalAtlas hφ ⟨p⟩, ?_,
    Manifold.image_subtypeRestr_eq φ ⟨p⟩ hF, Manifold.image_subtypeRestr_eq φ ⟨p⟩ hC⟩
  rw [φ.subtypeRestr_source]
  exact hp

/-- The image of a link restricted to an open subset is the trace of its image. -/
theorem Link.carrier_restrict {n : ℕ} (L : Link (𝓡 3) M n) (U : Opens M)
    (h : ∀ i t, L i t ∈ U) : (L.restrict U h).carrier = Subtype.val ⁻¹' L.carrier := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range, mem_preimage]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, t, rfl⟩
  · rintro ⟨i, t, ht⟩
    exact ⟨i, t, Subtype.ext ht⟩

/-- A Seifert surface of a knot of `M` that lies in the open subset `U` is a Seifert surface of
the knot in the manifold `U`. -/
theorem IsSeifertSurface.restrict {K : Link (𝓡 3) M 1} {F : Set M} (h : IsSeifertSurface K F)
    (U : Opens M) (hK : ∀ i t, K i t ∈ U) (hF : F ⊆ U) :
    IsSeifertSurface (K.restrict U hK) (Subtype.val ⁻¹' F) := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := h
  refine ⟨⟨g, hg.of_homeomorph (preimageValHomeomorph hF).symm⟩, ?_, ?_⟩
  · rintro p ⟨hpF, hpK⟩
    rw [Link.carrier_restrict] at hpK
    exact (h1 p ⟨hpF, hpK⟩).restrict
  · intro p hp
    rw [Link.carrier_restrict] at hp ⊢
    exact (h2 p hp).restrict

end Knot
