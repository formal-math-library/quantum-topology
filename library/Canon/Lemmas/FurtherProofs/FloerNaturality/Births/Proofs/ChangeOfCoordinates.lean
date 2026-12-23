/-
Change of coordinates: circles with dual circles on surfaces of one genus are diffeomorphic.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingSurface
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ImageArc

/-!
# Change of coordinates

Two circles that do not separate are carried to one another by a diffeomorphism of the based
surfaces when the surfaces after surgery are diffeomorphic, and the diffeomorphism can be chosen
to carry one given dual circle to another.

Route: twists carry the first circle to the second. Two dual circles of one circle are made straight
near it; then they are arcs of the capped surface that agree near their ends, and one is moved to
the other away from the ends.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_image_curve`: the circles alone;
* `FurtherProofs.FloerNaturality.Cut.exists_induces_dual`: circles with dual circles.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'}

/-- A connected open set of a surface is connected without a point. -/
theorem BasedSurface.isPreconnected_sdiff_singleton {U : Set F} (hU : IsOpen U)
    (hc : IsPreconnected U) (x : F) : IsPreconnected (U \ {x}) :=
  isPreconnected_diff_singleton (E := EuclideanSpace ℝ (Fin 2)) (by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    norm_num) hU hc x

/-- A based surface has a genus. -/
theorem BasedSurface.exists_isSurfaceOfType (F : BasedSurface) : ∃ g, IsSurfaceOfType g 0 F := by
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface F.surface
  exact ⟨g, (StandardSurface.isSurfaceOfType g).of_homeomorph e.toHomeomorph.symm⟩

/-- If the surfaces after surgery are diffeomorphic, so are those before it. -/
theorem Cut.nonempty_diffeo (K : Cut F) (K' : Cut F') (k₀ : Diffeo K.base K'.base) :
    Nonempty (Diffeo F F') := by
  obtain ⟨g, hg⟩ := F.exists_isSurfaceOfType
  obtain ⟨g', hg'⟩ := F'.exists_isSurfaceOfType
  obtain ⟨h1, h2⟩ := K.cap.isSurfaceOfType_surface hg K.isConnected
  obtain ⟨h1', h2'⟩ := K'.cap.isSurfaceOfType_surface hg' K'.isConnected
  have h3 := (h2.of_homeomorph k₀.toDiffeomorph.toHomeomorph).unique h2'
  obtain rfl : g = g' := by omega
  exact BasedSurface.nonempty_diffeo hg hg'

/-- **Two circles that do not separate** are carried to one another if the surfaces after surgery
are diffeomorphic. -/
theorem Cut.exists_image_curve (K : Cut F) (K' : Cut F') (k₀ : Diffeo K.base K'.base) :
    ∃ g : Diffeo F F', g '' K.curve.range = K'.curve.range := by
  obtain ⟨f⟩ := K.nonempty_diffeo K' k₀
  set γ := K.curve.mapDiffeomorph f.toDiffeomorph with hγ
  have hr : γ.range = f '' K.curve.range := K.curve.range_mapDiffeomorph f.toDiffeomorph
  have hf : F'.point ∉ γ.range := by
    rw [hr]
    rintro ⟨x, hx, h⟩
    exact K.notMem (f.toDiffeomorph.injective (h.trans f.map_point.symm) ▸ hx)
  have hc : ∀ {δ : SimpleClosedCurve (𝓡 2) F'}, IsPreconnected δ.rangeᶜ →
      IsPreconnected ((univ \ {F'.point}) \ δ.range) := fun {δ} h => by
    rw [sdiff_sdiff_comm, ← compl_eq_univ_sdiff]
    exact BasedSurface.isPreconnected_sdiff_singleton δ.isCompact_range.isClosed.isOpen_compl h _
  have hγc : IsPreconnected γ.rangeᶜ := by
    rw [hr, ← image_compl_eq (f := f) f.toDiffeomorph.bijective]
    exact K.isConnected.isPreconnected.image _ f.toDiffeomorph.continuous.continuousOn
  obtain ⟨T, hT, hTU, hTγ⟩ := isTwistEquivalentIn_of_isPreconnected_diff F'.surface.orientation
    (isOpen_univ.sdiff isClosed_singleton)
    (BasedSurface.isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ F'.point)
    (fun x hx => ⟨trivial, fun h => hf (mem_singleton_iff.1 h ▸ hx)⟩)
    (fun x hx => ⟨trivial, fun h => K'.notMem (mem_singleton_iff.1 h ▸ hx)⟩)
    (hc hγc) (hc K'.isConnected.isPreconnected)
  obtain ⟨S, hS, hl, hr'⟩ := hT.exists_inverse
  let t : Diffeo F' F' := ⟨⟨⟨T, S, hl, hr'⟩, hT.contMDiff, hS.contMDiff⟩,
    hT.preservesOrientation _, hTU fun h => h.2 rfl⟩
  refine ⟨f.trans t, ?_⟩
  rw [← hTγ, hr, image_image]
  rfl

/-- The image of a dual circle under a diffeomorphism that carries the circle along. -/
theorem Cut.Dual.exists_image_of_image_curve (e : K.Dual) {g : Diffeo F F'}
    (hg : g '' K.curve.range = K'.curve.range) :
    ∃ e' : K'.Dual, g '' e.curve.range = e'.curve.range := by
  have hr := e.curve.range_mapDiffeomorph g.toDiffeomorph
  refine ⟨⟨e.curve.mapDiffeomorph g.toDiffeomorph, ?_, ?_, ?_⟩, hr.symm⟩
  · rw [hr]
    rintro ⟨x, hx, h⟩
    exact e.notMem (g.toDiffeomorph.injective (h.trans g.map_point.symm) ▸ hx)
  · exact (e.isTransverse.mapDiffeomorph g.toDiffeomorph).of_range_eq
      (hg.symm.trans (K.curve.range_mapDiffeomorph g.toDiffeomorph).symm) rfl
  · obtain ⟨x, hx⟩ := e.crossing
    refine ⟨g x, ?_⟩
    rw [← image_singleton, ← hx, hr, image_inter (f := g) g.toDiffeomorph.injective]
    exact congrArg (· ∩ _) hg.symm

/-- Straight dual circles cross the circle in one point. -/
theorem Cut.Dual.IsStraight.inter_eq {e : K.Dual} (he : e.IsStraight) :
    K.curve.range ∩ e.curve.range = {K.curve 0} :=
  let ⟨_, hε, h⟩ := he
  e.inter_eq (K.cap.band_core 0 ▸ h 0 (by simpa using hε))

/-- A diffeomorphism that fixes the circle and carries the arc of a straight dual circle to that of
another carries the dual circles along. -/
theorem Cut.Dual.image_curve_of_image_arc {e e' : K.Dual} (he : e.IsStraight) (he' : e'.IsStraight)
    {g : Diffeo F F} {h : Diffeo K.base K.base} (hK : K.Induces K g h)
    (hg : ∀ x ∈ K.curve.range, g x = x) (hh : h '' e.arc = e'.arc) :
    g '' e.curve.range = e'.curve.range := by
  have key : ∀ {e e' : K.Dual}, e.IsStraight → e'.IsStraight → ∀ {g : Diffeo F F}
      {h : Diffeo K.base K.base}, K.Induces K g h → (∀ x ∈ K.curve.range, g x = x) →
      h '' e.arc = e'.arc → ∀ x ∈ e.curve.range, g x ∈ e'.curve.range := by
    intro e e' he he' g h hK hg hh x hx
    by_cases hxK : x ∈ K.curve.range
    · have h1 : x ∈ K.curve.range ∩ e.curve.range := ⟨hxK, hx⟩
      rw [he.inter_eq, ← he'.inter_eq] at h1
      exact (hg x hxK).symm ▸ h1.2
    · have hgx : g x ∉ K.curve.range := fun h1 => hxK (by
        rwa [← g.toDiffeomorph.injective (hg _ h1)])
      have h1 : K.cap.toFun (g x) ∈ e'.arc := by
        rw [← hK.apply_toFun x hxK, ← hh]
        exact mem_image_of_mem h (.inr ⟨x, ⟨hx, hxK⟩, rfl⟩)
      rcases h1 with h1 | ⟨y, ⟨hy, hyK⟩, h1⟩
      · exact (K.cap.mapsTo_toFun hgx h1).elim
      · exact K.cap.leftInvOn.injOn hyK hgx h1 ▸ hy
  refine Subset.antisymm (image_subset_iff.2 (key he he' hK hg hh)) fun y hy => ?_
  refine ⟨g.symm y, key he' he hK.symm (fun x hx => ?_) ?_ y hy,
    g.toDiffeomorph.apply_symm_apply y⟩
  · conv_lhs => rw [← hg x hx]
    exact g.toDiffeomorph.symm_apply_apply x
  · rw [← hh, image_image]
    exact (image_congr fun x _ => h.toDiffeomorph.symm_apply_apply x).trans (image_id' _)

/-- **Change of coordinates.** Two circles with dual circles are carried to one another if the
surfaces after surgery are diffeomorphic. -/
theorem Cut.exists_induces_dual (e : K.Dual) (e' : K'.Dual) (k₀ : Diffeo K.base K'.base) :
    ∃ (g : Diffeo F F') (k : Diffeo K.base K'.base), K.Induces K' g k ∧
      g '' e.curve.range = e'.curve.range := by
  obtain ⟨g₀, hg₀⟩ := K.exists_image_curve K' k₀
  obtain ⟨f, h₁, -, -, hK₁⟩ := Cut.exists_induces g₀ hg₀ isOpen_univ (subset_univ _)
  obtain ⟨e₁, he₁⟩ := e.exists_image_of_image_curve hK₁.image_curve
  obtain ⟨g₂, h₂, e₂, hK₂, -, -, he₂, hs₂⟩ := e₁.exists_isStraight
  obtain ⟨g₃, h₃, e₃, hK₃, -, -, he₃, hs₃⟩ := e'.exists_isStraight
  obtain ⟨h₄, hh₄, ha₄, -⟩ := Cut.Dual.exists_image_arc hs₂ hs₃
  obtain ⟨g₄, hK₄, hg₄⟩ := K'.exists_induces_of_eventually_eq h₄ hh₄
  have he₄ := Cut.Dual.image_curve_of_image_arc hs₂ hs₃ hK₄
    (fun x hx => (hg₄ x hx).self_of_nhds) ha₄
  refine ⟨_, _, ((hK₁.trans hK₂).trans hK₄).trans hK₃.symm, ?_⟩
  have h3 : g₃.symm '' e₃.curve.range = e'.curve.range := by
    rw [← he₃, image_image]
    exact (image_congr fun x _ => g₃.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
  rw [← h3, ← he₄, ← he₂, ← he₁, image_image, image_image, image_image]
  rfl

end FurtherProofs.FloerNaturality

end
