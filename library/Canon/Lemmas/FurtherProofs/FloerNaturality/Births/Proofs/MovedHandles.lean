/-
Change of coordinates with a given map of the capped surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ArcTube
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates

/-!
# Moved handles

Two surfaces are cut along circles with dual circles. A diffeomorphism of the capped surfaces is
induced, up to an isotopy, by one that carries the dual circles along. The isotopy takes place in
any connected open set that contains the arcs of both dual circles.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_induces_isotopic`.
-/

noncomputable section

open Set Filter Function Metric Module Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'}

/-- The image of a disc in a connected open set is moved back by an isotopy in the set. -/
theorem BasedSurface.exists_isIsotopicToIdIn_disc {U : Set F} (hU : IsOpen U)
    (hUc : IsPreconnected U) (m : Diffeo F F) {T : EuclideanSpace ℝ (Fin 2) → F}
    (hT : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T) (hinj : Injective T) (hTU : range T ⊆ U)
    (hmU : range (m ∘ T) ⊆ U) (R : ℝ) :
    ∃ f, IsIsotopicToIdIn (𝓡 2) U f ∧ ∀ v ∈ closedBall 0 R, f (m (T v)) = T v := by
  have hm : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (m ∘ T) := fun v =>
    (hT v).comp _ _ (m.toDiffeomorph.isLocalDiffeomorph _)
  obtain ⟨g₁, hg₁, h0⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU hUc
    (hmU (mem_range_self 0)) (hTU (mem_range_self 0))
  obtain ⟨Φ, hΦ⟩ := hg₁.exists_diffeomorph
  have hd₁ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (g₁ ∘ m ∘ T) 0 :=
    (hm 0).comp _ _ (hΦ ▸ Φ.isLocalDiffeomorph _)
  obtain ⟨p⟩ : Nonempty (Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) := ⟨(finBasis ℝ _).orientation⟩
  have hTd := (hT 0).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  have key : ∀ o : ManifoldOrientation (𝓡 2) F, IsOrientationPreserving o o m →
      PreservesOrientationAt (.ofVectorSpace p) o T 0 →
        PreservesOrientationAt (.ofVectorSpace p) o (g₁ ∘ m ∘ T) 0 := fun o h1 h2 =>
    PreservesOrientationAt.comp (o' := o) (hg₁.isCompactlyIsotopicToId.isOrientationPreserving _)
      (PreservesOrientationAt.comp (o' := o) (h1 _) h2
        (m.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) hTd)
      (hg₁.contMDiff.mdifferentiableAt (by simp)) ((hm 0).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨o, ho, ho'⟩ : ∃ o : ManifoldOrientation (𝓡 2) F,
      PreservesOrientationAt (.ofVectorSpace p) o T 0 ∧
        PreservesOrientationAt (.ofVectorSpace p) o (g₁ ∘ m ∘ T) 0 := by
    rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p)
      (o' := F.surface.orientation) (bijective_differential (hT 0) (by simp)) with h | h
    · exact ⟨_, h, key _ m.isOrientationPreserving h⟩
    · exact ⟨_, h, key _ (fun x => preservesOrientationAt_neg_neg_iff.2
        (m.isOrientationPreserving x)) h⟩
  obtain ⟨g₂, hg₂, hgerm⟩ := exists_isIsotopicToIdIn_germ hd₁ (hT 0) ho' ho h0 hU
    (hg₁.mapsTo (hmU (mem_range_self 0)))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hgerm
  set δ := ε / (|R| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨L, hL, hLe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
      rw [show (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
        δ • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hδ _) R
  have hH := isIsotopicToIdIn_extendById_of_supported hm (m.toDiffeomorph.injective.comp hinj) hmU hL
  obtain ⟨G, hG, hGl, -⟩ := (isIsotopicToIdIn_extendById_of_supported hT hinj hTU hL).exists_inverse
  refine ⟨G ∘ (g₂ ∘ g₁) ∘ extendById (m ∘ T) L, hG.comp ((hg₂.comp hg₁).comp hH), fun u hu => ?_⟩
  have hsmall : L u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [hLe u hu, mem_ball_zero_iff]
    show ‖δ • u‖ < ε
    rw [norm_smul, Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have := mem_closedBall_zero_iff.1 hu
    exact mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (this.trans (le_abs_self R)) zero_lt_one) hε
  have h1 : g₂ (g₁ (m (T (L u)))) = T (L u) := hb _ hsmall
  have h2 : extendById (m ∘ T) L (m (T u)) = m (T (L u)) :=
    extendById_apply (m.toDiffeomorph.injective.comp hinj) L u
  rw [comp_apply, comp_apply, h2, comp_apply, h1,
    show T (L u) = extendById T L (T u) by rw [extendById_apply hinj], hGl]

namespace Cut

/-- The new points are carried to the new points. -/
theorem Induces.mapsTo_centres {g : Diffeo F F'} {h : Diffeo K.base K'.base}
    (hK : K.Induces K' g h) : MapsTo h K.cap.centres K'.cap.centres := fun z hz => by
  by_contra hz'
  obtain ⟨y, hy⟩ : ∃ y, g y = K'.cap.invFun (h z) := g.toDiffeomorph.surjective _
  have hyK : y ∉ K.curve.range := fun h' => K'.cap.mapsTo_invFun hz'
    (hy ▸ hK.image_curve ▸ mem_image_of_mem g h')
  have h1 := hK.apply_toFun y hyK
  rw [hy, K'.cap.rightInvOn hz'] at h1
  exact K.cap.mapsTo_toFun hyK (h.toDiffeomorph.injective h1 ▸ hz)

/-- The arcs of dual circles are carried along. -/
theorem Induces.image_arc {g : Diffeo F F'} {h : Diffeo K.base K'.base} (hK : K.Induces K' g h)
    {e : K.Dual} {e' : K'.Dual} (he : g '' e.curve.range = e'.curve.range) :
    h '' e.arc = e'.arc := by
  have key : ∀ {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
      {h : Diffeo K.base K'.base}, K.Induces K' g h → ∀ {e : K.Dual} {e' : K'.Dual},
      g '' e.curve.range = e'.curve.range → MapsTo h e.arc e'.arc := by
    rintro F F' K K' g h hK e e' he _ (hz | ⟨x, hx, rfl⟩)
    · exact .inl (hK.mapsTo_centres hz)
    · refine .inr ⟨g x, ⟨he ▸ mem_image_of_mem g hx.1, fun h' => hx.2 ?_⟩,
        (hK.apply_toFun x hx.2).symm⟩
      rw [← hK.image_curve] at h'
      obtain ⟨y, hy, hyx⟩ := h'
      exact g.toDiffeomorph.injective hyx ▸ hy
  refine Subset.antisymm (key hK he).image_subset fun y hy => ?_
  have he' : g.symm '' e'.curve.range = e.curve.range := by
    rw [← he, image_image]
    exact (image_congr fun x _ => g.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
  exact ⟨h.symm y, key hK.symm he' hy, h.toDiffeomorph.apply_symm_apply y⟩

/-- The arc of a dual circle lies in a disc of a plane embedded in any neighbourhood of it. -/
theorem Dual.exists_plane (e : K.Dual) {O : Set K.base} (hO : IsOpen O) (heO : e.arc ⊆ O) :
    ∃ T : EuclideanSpace ℝ (Fin 2) → K.base, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T ∧ Injective T ∧
      range T ⊆ O ∧ e.arc ⊆ T '' closedBall 0 1 := by
  obtain ⟨g, h, e', hK, -, -, he', hs⟩ := e.exists_isStraight
  have harc := hK.image_arc he'
  obtain ⟨T, hT, hTi, hTO, hTe, -⟩ := exists_tube hs
    (h.toDiffeomorph.toHomeomorph.isOpenMap _ hO) (harc ▸ image_mono heO)
  refine ⟨h.symm ∘ T, fun v => (hT v).comp _ _ (h.symm.toDiffeomorph.isLocalDiffeomorph _),
    h.symm.toDiffeomorph.injective.comp hTi, ?_, fun x hx => ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨y, hy, hyv⟩ := hTO ⟨v, rfl⟩
    exact mem_of_eq_of_mem ((congrArg h.symm hyv.symm).trans
      (h.toDiffeomorph.symm_apply_apply y)) hy
  · have h1 : h x ∈ e'.arc := harc ▸ mem_image_of_mem h hx
    rw [← hTe] at h1
    obtain ⟨v, ⟨hv, hv'⟩, hvx⟩ := h1
    refine ⟨v, ?_, (congrArg h.symm hvx).trans (h.toDiffeomorph.symm_apply_apply x)⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two, hv']
    have := abs_le.2 hv
    rw [norm_zero, Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0)]

/-- **Change of coordinates with a given map.** Two circles with dual circles are carried to one
another by a diffeomorphism that induces the given one of the capped surfaces, up to an isotopy in
a connected open set that contains both arcs. -/
theorem exists_induces_isotopic (e : K.Dual) (e' : K'.Dual) (k₀ : Diffeo K.base K'.base)
    {O : Set K'.base} (hO : IsOpen O) (hOc : IsPreconnected O) (he : k₀ '' e.arc ⊆ O)
    (he' : e'.arc ⊆ O) :
    ∃ (g : Diffeo F F') (f : Diffeo K'.base K'.base), K.Induces K' g (k₀.trans f) ∧
      g '' e.curve.range = e'.curve.range ∧
        IsIsotopicToIdIn (𝓡 2) (O \ {K'.base.point}) f := by
  obtain ⟨g₁, k₁, hK₁, hg₁⟩ := Cut.exists_induces_dual e e' k₀
  have harc := hK₁.image_arc hg₁
  set m : Diffeo K'.base K'.base := k₁.symm.trans k₀ with hm
  have hOw : IsOpen (O \ {K'.base.point}) := hO.sdiff isClosed_singleton
  have hmO : ∀ x ∈ e'.arc, m x ∈ O := fun x hx => by
    rw [← harc] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact he ⟨y, hy, (congrArg k₀ (k₁.toDiffeomorph.symm_apply_apply y)).symm⟩
  obtain ⟨T, hT, hTi, hTO, hTe⟩ := e'.exists_plane
    (O := (O \ {K'.base.point}) ∩ m ⁻¹' (O \ {K'.base.point}))
    (hOw.inter (hOw.preimage m.toDiffeomorph.continuous)) fun x hx =>
      ⟨⟨he' hx, fun h => e'.point_notMem_arc (mem_singleton_iff.1 h ▸ hx)⟩, hmO x hx, fun h =>
        e'.point_notMem_arc (m.toDiffeomorph.injective
          ((mem_singleton_iff.1 h).trans m.map_point.symm) ▸ hx)⟩
  obtain ⟨f, hf, hfT⟩ := BasedSurface.exists_isIsotopicToIdIn_disc hOw
    (BasedSurface.isPreconnected_sdiff_singleton hO hOc _) m hT hTi (fun x hx => (hTO hx).1)
    (by
      rintro _ ⟨v, rfl⟩
      exact (hTO ⟨v, rfl⟩).2) 2
  obtain ⟨f, rfl, -⟩ := BasedSurface.exists_diffeo_of_isIsotopicToIdIn hf fun h => h.2 rfl
  have hrest : ∀ x ∈ e'.arc, ∀ᶠ y in 𝓝 x, (m.trans f) y = y := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hTe hx
    refine hT.isOpenMap.nhds_le v (?_ : ∀ᶠ u in 𝓝 v, f (m (T u)) = T u)
    filter_upwards [isOpen_ball.mem_nhds (show v ∈ ball 0 2 by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.1 hv).trans_lt one_lt_two)] with u hu
    exact hfT u (ball_subset_closedBall hu)
  obtain ⟨g₂, hK₂, hg₂⟩ := K'.exists_induces_of_eventually_eq (m.trans f) fun z hz =>
    hrest z (.inl hz)
  have hg₂' : ∀ x ∈ e'.curve.range, g₂ x = x := fun x hx => by
    by_cases hxK : x ∈ K'.curve.range
    · exact (hg₂ x hxK).self_of_nhds
    · have h1 := hK₂.apply_toFun x hxK
      rw [(hrest _ (.inr ⟨x, ⟨hx, hxK⟩, rfl⟩)).self_of_nhds] at h1
      refine (K'.cap.leftInvOn.injOn hxK (fun h' => hxK ?_) h1).symm
      rw [← hK₂.image_curve] at h'
      obtain ⟨y, hy, hyx⟩ := h'
      exact g₂.toDiffeomorph.injective hyx ▸ hy
  have hk : k₁.trans (m.trans f) = k₀.trans f := Diffeo.ext fun x =>
    congrArg (fun y => f (k₀ y)) (k₁.toDiffeomorph.symm_apply_apply x)
  refine ⟨g₁.trans g₂, f, hk ▸ hK₁.trans hK₂, ?_, hf⟩
  rw [← hg₁] at hg₂' ⊢
  exact (image_comp g₂ g₁ _).trans ((image_congr hg₂').trans (image_id' _))

end Cut

end FurtherProofs.FloerNaturality

end
