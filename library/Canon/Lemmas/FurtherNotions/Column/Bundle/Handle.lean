/-
Theorem 3.10 (b) for a handle over a disc of the base of an `I`-bundle.
-/
import Canon.Lemmas.FurtherNotions.Column.Bundle.Plane
import Canon.Lemmas.FurtherNotions.Column.Handle

/-!
# A 2-handle over a disc of the base of an `I`-bundle adds the slides

Let `p : W → F` be a smooth `I`-bundle over a surface, and let `D` be a smooth embedding of the
plane in `F`.  A smooth trivialisation of the bundle over the image of `D` gives a column in `W`,
whose regions are described by the projection `p` and the heights of the trivialisation.  This file
proves Theorem 3.10 (b) of Przytycki for the handle over the closed unit disc at the heights
`[3/4, 1]`.

## Main results

* `FurtherNotions.Column.isColumn_symm`: the column of a trivialisation.
* `FurtherNotions.Column.exists_isTwoHandleAttachment_linearEquiv`: Theorem 3.10 (b) for a disc of the
  base, in the words of its statement.
-/

open Set Bundle Manifold Function Skein
open scoped Manifold ContDiff

namespace FurtherNotions.Column

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : W → F}
  {D : EuclideanSpace ℝ (Fin 2) → F} {e : Trivialization unitInterval p}

omit [ChartedSpace H W] [ChartedSpace H' F] in
/-- The part of the column over a set of the plane, at given heights. -/
theorem image_symm_eq (hDe : range D ⊆ e.baseSet) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (T : Set unitInterval) :
    (fun q : EuclideanSpace ℝ (Fin 2) × unitInterval =>
      e.toOpenPartialHomeomorph.symm (D q.1, q.2)) '' (S ×ˢ T) =
      {x | p x ∈ D '' S ∧ (e x).2 ∈ T} := by
  ext x
  constructor
  · rintro ⟨⟨v, t⟩, hq, rfl⟩
    have hv := hDe (mem_range_self v)
    refine ⟨?_, ?_⟩
    · rw [e.proj_symm_apply' hv]
      exact mem_image_of_mem D hq.1
    · rw [e.apply_symm_apply' hv]
      exact hq.2
  · rintro ⟨⟨v, hv, hvx⟩, ht⟩
    refine ⟨(v, (e x).2), ⟨hv, ht⟩, ?_⟩
    show e.toOpenPartialHomeomorph.symm (D v, (e x).2) = x
    rw [hvx]
    exact e.symm_apply_mk_proj (e.mem_source.2 (hvx ▸ hDe (mem_range_self v)))

/-- **The column of a trivialisation.**  A smooth trivialisation of an `I`-bundle over the image of
a smooth embedding of the plane in the base gives a column in the total space. -/
theorem isColumn_symm [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hDe : range D ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source)
    (hes : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target) :
    IsColumn I fun q => e.toOpenPartialHomeomorph.symm (D q.1, q.2) := by
  have hDinj : Injective D := hD.isEmbedding.injective
  have hinv : ∀ q : EuclideanSpace ℝ (Fin 2) × unitInterval,
      e (e.toOpenPartialHomeomorph.symm (D q.1, q.2)) = (D q.1, q.2) := fun q =>
    e.apply_symm_apply' (hDe (mem_range_self q.1))
  have hinj : Injective fun q : EuclideanSpace ℝ (Fin 2) × unitInterval =>
      e.toOpenPartialHomeomorph.symm (D q.1, q.2) := fun q q' h => by
    have h1 := (hinv q).symm.trans ((congrArg e h).trans (hinv q'))
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (hDinj h1.1) h1.2
  have hrange : range (fun q : EuclideanSpace ℝ (Fin 2) × unitInterval =>
      e.toOpenPartialHomeomorph.symm (D q.1, q.2)) = e.source ∩ p ⁻¹' range D := by
    have h1 := image_symm_eq hDe univ univ
    rw [univ_prod_univ, image_univ, image_univ] at h1
    rw [h1]
    ext x
    exact ⟨fun hx => ⟨e.mem_source.2 (hDe hx.1), hx.1⟩, fun hx => ⟨hx.2, mem_univ _⟩⟩
  have hopen : IsOpen (e.source ∩ p ⁻¹' range D) := by
    have h1 : ContinuousOn p e.source := e.continuousOn_proj
    exact h1.isOpen_inter_preimage e.open_source
      (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range
  refine ⟨hinj, hrange ▸ hopen, ?_, fun x hx => ?_⟩
  · exact hes.comp_contMDiff ((hD.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) fun q =>
      e.mem_target.2 (hDe (mem_range_self q.1))
  · have hx' := hrange ▸ hx
    have h1 : ContMDiffAt I (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞
        (fun x => (invFun D (e x).1, (e x).2)) x := by
      have h2 := he.contMDiffAt (e.open_source.mem_nhds hx'.1)
      have h3 : (e x).1 ∈ range D := by
        rw [e.coe_fst hx'.1]
        exact hx'.2
      exact ((CocorePush.contMDiffAt_invFun_of_isSmoothEmbedding hJ hD _ h3).comp x
        (contMDiffAt_fst.comp x h2)).prodMk (contMDiffAt_snd.comp x h2)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx'] with y hy
    obtain ⟨q, rfl⟩ := hrange.symm ▸ hy
    rw [leftInverse_invFun hinj q]
    show q = (invFun D (e (e.toOpenPartialHomeomorph.symm (D q.1, q.2))).1, _)
    rw [hinv q, leftInverse_invFun hDinj]

/-- **Theorem 3.10 (b) of Przytycki, for a disc in the base of an `I`-bundle.**  Let `W` be an
oriented three-manifold which is an `I`-bundle over a surface `F`, let `D` be a smooth embedding of
the plane in `F`, and measure the heights over its image with a smooth trivialisation `e`.  Let `N₁`
be the part of `W` over the complement of the open unit disc, and `h` the part over the closed unit
disc at the heights `[3/4, 1]`.  Attaching the handle `h` to `N₁` along the circle over the boundary
of the disc at the height `7/8` gives a region homeomorphic to `W`.  Framed points of `N₁` over the
boundary of the disc below the height `5/8` are framed points of this region, and the quotient of
the relative skein module of `N₁` by the submodule generated by the differences of the classes of
two links which differ by the slide of an arc over the handle is isomorphic to the relative skein
module of the region, by the map which sends the class of every relative framed link of `N₁` to its
class in the region. -/
theorem exists_isTwoHandleAttachment_linearEquiv [T2Space W] [IsManifold I ∞ W] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hDe : range D ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source)
    (hes : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    let N₁ : Set W := {x | p x ∉ D '' Metric.ball 0 1}
    let h : Set W := {x | p x ∈ D '' Metric.closedBall 0 1 ∧ 3 / 4 ≤ ((e x).2 : ℝ)}
    let γ : Set W := {x | p x ∈ D '' Metric.sphere 0 1 ∧ ((e x).2 : ℝ) = 7 / 8}
    ∃ M' : Set W, IsTwoHandleAttachment I N₁ h γ M' ∧ Nonempty (M' ≃ₜ W) ∧
      ∀ (k : ℕ) (ξ : Fin k → ℝ → W), IsFramedPoints I N₁ ξ →
        (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
          p (ξ i t) ∈ D '' Metric.sphere 0 1 ∧ ((e (ξ i t)).2 : ℝ) < 5 / 8) →
        IsFramedPoints I M' ξ ∧
        let 𝓛 : Set (Set W) := {K | IsDirectedRelLink I N₁ ξ K}
        let 𝓛' : Set (Set W) := {K | IsDirectedRelLink I M' ξ K}
        ∃ f : (FamilySkeinModule o N₁ ξ R A 𝓛 ⧸
              Submodule.span R {x | ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, IsArcSlide o N₁ h γ ξ L L' ∧
                x = FamilySkeinModule.mk o N₁ ξ R A 𝓛 L - FamilySkeinModule.mk o N₁ ξ R A 𝓛 L'})
            ≃ₗ[R] FamilySkeinModule o M' ξ R A 𝓛',
          ∀ L ∈ 𝓛, f (Submodule.Quotient.mk (FamilySkeinModule.mk o N₁ ξ R A 𝓛 L)) =
            FamilySkeinModule.mk o M' ξ R A 𝓛' L := by
  intro N₁ h γ
  have hΦ := isColumn_symm hJ hD hDe he hes
  set Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W := fun q =>
    e.toOpenPartialHomeomorph.symm (D q.1, q.2)
  have hN : outer Φ = N₁ := by
    rw [outer, image_symm_eq hDe]
    ext x
    exact not_congr (and_iff_left (mem_univ _))
  have hh : handle Φ = h := image_symm_eq hDe _ _
  have hγ : attachingCircle Φ = γ := image_symm_eq hDe _ _
  have hlow : ∀ x, p x ∈ D '' Metric.sphere 0 1 ∧ ((e x).2 : ℝ) < 5 / 8 → x ∈ lowCircle Φ :=
    fun x hx => (image_symm_eq hDe _ _).superset hx
  rw [← hN, ← hh, ← hγ]
  exact ⟨dented Φ, hΦ.isTwoHandleAttachment, hΦ.nonempty_homeomorph, fun k ξ hξ hc =>
    ⟨hΦ.isFramedPoints_dented hξ fun i t ht => hlow _ (hc i t ht),
      hΦ.exists_linearEquiv o hξ (fun i t ht => hlow _ (hc i t ht)) R A⟩⟩

end FurtherNotions.Column
