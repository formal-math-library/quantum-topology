/-
A second handle in another place of a surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SmallHandle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TubeGluing

/-!
# A second handle

A surface with a handle comes by surgery from a surface with one more handle, whose feet are those
of the given handle, moved to another place.

## Main definitions

* `FurtherProofs.FloerNaturality.pushCap`: another copy of the capped surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_plane_of_germ`: small discs are embedded planes.
* `FurtherProofs.FloerNaturality.exists_cut_of_discs`: the handle over two discs.
* `FurtherProofs.FloerNaturality.Cut.exists_copy`: the second handle.
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A smooth disc agrees near its centre with an embedded plane in a given neighbourhood. -/
theorem exists_plane_of_germ {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {f : EuclideanSpace ℝ (Fin 2) → M}
    (hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0) {O : Set M} (hO : O ∈ 𝓝 (f 0)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ D ∧ Injective D ∧
      range D ⊆ O ∧ D =ᶠ[𝓝 0] f := by
  obtain ⟨Φ, h0, hΦ⟩ := id hf
  let A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hA : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), A q ∈ Φ.source ∩ f ⁻¹' O :=
    A.continuous.continuousAt.eventually_mem (by
      rw [map_zero]
      exact inter_mem (Φ.open_source.mem_nhds h0) (hf.contMDiffAt.continuousAt hO))
  obtain ⟨R, hR, hRA⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨σ, hσ, hσd, hσi, hσR⟩ := exists_squash (half_pos hR) (half_lt_self hR)
  have hm : ∀ v, A (Prod.map σ σ (A.symm v)) ∈ Φ.source ∩ f ⁻¹' O := fun v => hRA (by
    rw [dist_zero_right]
    exact max_lt (hσR _) (hσR _))
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  refine ⟨fun v => f (A (Prod.map σ σ (A.symm v))), fun v => ?_, fun v w h => ?_, ?_, ?_⟩
  · have hf' : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (A (Prod.map σ σ (A.symm v))) :=
      ⟨Φ, (hm v).1, hΦ⟩
    exact (((A.symm.toDiffeomorph.isLocalDiffeomorph v).comp
      (hg := isLocalDiffeomorph_prodMap hσ hσ (fun t => (hσd t).ne') (fun t => (hσd t).ne') _)).comp
      (hg := A.toDiffeomorph.isLocalDiffeomorph _)).comp (hg := hf')
  · exact A.symm.injective (hσm.injective.prodMap hσm.injective (A.injective
      (hΦ.injOn_iff.2 Φ.injOn (hm v).1 (hm w).1 h)))
  · rintro _ ⟨v, rfl⟩
    exact (hm v).2
  · have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), A.symm v ∈ ball (0 : ℝ × ℝ) (R / 2) :=
      A.symm.continuous.continuousAt.eventually_mem
        (by rw [map_zero]; exact ball_mem_nhds _ (half_pos hR))
    filter_upwards [hev] with v hv
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (mem_ball_zero_iff.1 hv)
    have : Prod.map σ σ (A.symm v) = A.symm v := Prod.ext (hσi _ h1.le) (hσi _ h2.le)
    rw [this, A.apply_symm_apply]

/-- The capped surface is replaced by a diffeomorphic one. -/
def pushCap {S F : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
    (c : γ.CutAndCap) (h : c.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier)
    (hh : IsOrientationPreserving c.surface.orientation F.orientation h) : γ.CutAndCap where
  surface := F
  band := c.band
  isAnnularBand_band := c.isAnnularBand_band
  band_core := c.band_core
  toFun := h ∘ c.toFun
  invFun := c.invFun ∘ h.symm
  disc₁ := h ∘ c.disc₁
  disc₂ := h ∘ c.disc₂
  isLocalDiffeomorph_disc₁ v := (c.isLocalDiffeomorph_disc₁ v).comp (hg := h.isLocalDiffeomorph _)
  isLocalDiffeomorph_disc₂ v := (c.isLocalDiffeomorph_disc₂ v).comp (hg := h.isLocalDiffeomorph _)
  injective_disc₁ := h.injective.comp c.injective_disc₁
  injective_disc₂ := h.injective.comp c.injective_disc₂
  disjoint_discs := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff h.injective).2 c.disjoint_discs
  contMDiffOn_toFun := h.contMDiff.comp_contMDiffOn c.contMDiffOn_toFun
  contMDiffOn_invFun := c.contMDiffOn_invFun.comp h.symm.contMDiff.contMDiffOn fun y hy hy' =>
    hy (hy'.imp h.toEquiv.symm_apply_eq.1 h.toEquiv.symm_apply_eq.1)
  mapsTo_toFun x hx hx' := c.mapsTo_toFun hx (hx'.imp (fun e => h.injective e)
    fun e => h.injective e)
  mapsTo_invFun y hy := c.mapsTo_invFun fun hy' =>
    hy (hy'.imp h.toEquiv.symm_apply_eq.1 h.toEquiv.symm_apply_eq.1)
  leftInvOn x hx := (congrArg c.invFun (h.symm_apply_apply _)).trans (c.leftInvOn hx)
  rightInvOn y hy := (congrArg h (c.rightInvOn fun hy' =>
    hy (hy'.imp h.toEquiv.symm_apply_eq.1 h.toEquiv.symm_apply_eq.1))).trans (h.apply_symm_apply y)
  preservesOrientationAt x hx := PreservesOrientationAt.comp (hh _) (c.preservesOrientationAt x hx)
    (h.contMDiff.mdifferentiable (by simp) _)
    ((CutAndCap.contMDiffAt_toFun hx).mdifferentiableAt (by simp))
  toFun_band_pos q hq := congrArg h (c.toFun_band_pos q hq)
  toFun_band_neg q hq := congrArg h (c.toFun_band_neg q hq)

/-- **The handle over two discs.** Two disjoint discs of a based surface, oriented like the caps of
some cut and with their centres off the basepoint, are the caps of a cut of another surface. -/
theorem exists_cut_of_discs {F F' : BasedSurface} (L : Cut F')
    {δ : Bool → EuclideanSpace ℝ (Fin 2) → F} (hδ : ∀ b, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (δ b))
    (hi : ∀ b, Injective (δ b)) (hdis : Disjoint (range (δ true)) (range (δ false)))
    (ho : ∀ b (o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))),
      IsOrientationPreserving o L.base.surface.orientation (L.disc b) →
        IsOrientationPreserving o F.surface.orientation (δ b)) (hw : ∀ b, F.point ≠ δ b 0) :
    ∃ (F₂ : BasedSurface) (K : Cut F₂) (h : K.base = F), ∀ b v,
      cast (congrArg (fun F : BasedSurface => (F : Type)) h) (K.disc b v) = δ b v := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hex : ∀ b, ∃ o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      IsOrientationPreserving o L.base.surface.orientation (L.disc b) := fun b =>
    ⟨_, L.base.surface.orientation.isOrientationPreserving_comap (L.disc b)
      ((L.isLocalDiffeomorph_disc b).contMDiff.of_le (by simp)) fun v =>
        bijective_differential (L.isLocalDiffeomorph_disc b v) (by simp)⟩
  obtain ⟨o₁, ho₁⟩ := hex true
  obtain ⟨o₂, ho₂⟩ := hex false
  obtain ⟨G, γ, c₀, g, hg, hg₁, hg₂⟩ := exists_cutAndCap_of_discs L.cap (hδ true) (hδ false)
    (hi true) (hi false) hdis ho₁ ho₂ (ho true o₁ ho₁) (ho false o₂ ho₂)
  let c : γ.CutAndCap := pushCap c₀ g hg
  have hc : ∀ v, c.disc₁ v = δ true v := hg₁
  have hc' : ∀ v, c.disc₂ v = δ false v := hg₂
  have hwc : F.point ∈ c.centresᶜ := by
    rintro (h | h)
    · exact hw true (h.trans (hc 0))
    · exact hw false (h.trans (hc' 0))
  have hγ : IsConnected γ.rangeᶜ := by
    have hcompl : c.invFun '' c.centresᶜ = γ.rangeᶜ :=
      Subset.antisymm (image_subset_iff.2 c.mapsTo_invFun) fun x hx =>
        ⟨c.toFun x, c.mapsTo_toFun hx, c.leftInvOn hx⟩
    rw [← hcompl]
    refine IsConnected.image ⟨⟨_, hwc⟩, ?_⟩ _ c.contMDiffOn_invFun.continuousOn
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_finite (M := F) hrank isOpen_univ isPreconnected_univ
      CutAndCap.finite_centres
  have : ConnectedSpace G.carrier := by
    rw [connectedSpace_iff_univ]
    refine hγ.subset_closure (subset_univ _) fun x _ => ?_
    by_cases hx : x ∈ γ.range
    · exact closure_mono (c.isAnnularBand_band.image_prod_subset_compl c.band_core (S := Ioi 0)
        (by simp)) (c.isAnnularBand_band.range_core_subset_closure c.band_core (by simp) hx)
    · exact subset_closure hx
  let F₂ : BasedSurface := { surface := G, point := c.invFun F.point }
  let K : Cut F₂ := ⟨γ, c.mapsTo_invFun hwc, hγ, c⟩
  have hK : K.base = F := congrArg (BasedSurface.mk F.surface) (c.rightInvOn hwc)
  refine ⟨F₂, K, hK, fun b v => ?_⟩
  cases b
  · exact (cast_eq _ _).trans (hc' v)
  · exact (cast_eq _ _).trans (hc v)

/-- The map back to the surface is a local diffeomorphism off the two new points. -/
theorem Cut.isLocalDiffeomorphAt_invFun {F : BasedSurface} (K : Cut F) {y : K.base}
    (hy : y ∉ K.cap.centres) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.cap.invFun : K.base → F) y := by
  refine IsLocalDiffeomorphAt.of_comp (K.isLocalDiffeomorphAt_toFun (K.cap.mapsTo_invFun hy))
    (CutAndCap.contMDiffAt_invFun hy).continuousAt ?_
  exact ((Diffeomorph.refl (𝓡 2) K.base ∞).isLocalDiffeomorph y).congr_of_eventuallyEq
    (eventually_of_mem (CutAndCap.isOpen_compl_centres.mem_nhds hy) fun z hz => K.cap.rightInvOn hz)

/-- **A second handle, in another place**: the surface comes by surgery from one with a further
handle, whose feet are those of the given handle, moved by a diffeomorphism of the capped surface.
-/
theorem Cut.exists_copy {F : BasedSurface} (L : Cut F) (t : Diffeo L.base L.base)
    (ht : ∀ b, t (L.disc b 0) ∉ insert L.base.point L.cap.centres) :
    ∃ (F₂ : BasedSurface) (K : Cut F₂) (h : K.base = F), ∀ b, ∀ᶠ v in 𝓝 0,
      cast (congrArg (fun F : BasedSurface => (F : Type)) h) (K.disc b v) =
        L.cap.invFun (t (L.disc b v)) := by
  let f : Bool → EuclideanSpace ℝ (Fin 2) → F := fun b v => L.cap.invFun (t (L.disc b v))
  have hc : ∀ b, t (L.disc b 0) ∉ L.cap.centres := fun b h => ht b (.inr h)
  have hf : ∀ b, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f b) 0 := fun b =>
    ((L.isLocalDiffeomorph_disc b 0).comp (hg := t.toDiffeomorph.isLocalDiffeomorph _)).comp
      (hg := L.isLocalDiffeomorphAt_invFun (hc b))
  have hne : f true 0 ≠ f false 0 := fun h => by
    have h1 := t.toDiffeomorph.injective (L.cap.rightInvOn.injOn (hc true) (hc false) h)
    exact disjoint_left.1 L.cap.disjoint_discs ⟨0, rfl⟩ ⟨0, h1.symm⟩
  obtain ⟨U, V, hU, hV, hfU, hfV, hUV⟩ := t2_separation hne
  choose D hD hDi hDr hDf using fun b => exists_plane_of_germ (hf b)
    (O := if b then U else V) (by cases b; exacts [hV.mem_nhds hfV, hU.mem_nhds hfU])
  have hw : ∀ b, F.point ≠ D b 0 := fun b hw => ht b (.inl (by
    rw [(hDf b).self_of_nhds] at hw
    exact (L.cap.rightInvOn (hc b)).symm.trans (congrArg L.cap.toFun hw.symm)))
  have ho : ∀ b (o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))),
      IsOrientationPreserving o L.base.surface.orientation (L.disc b) →
        IsOrientationPreserving o F.surface.orientation (D b) := fun b o ho v => by
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (hD b z).contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential (hD b z) (by simp)) (mem_univ 0) ?_ (mem_univ v)
    refine PreservesOrientationAt.congr ?_ (hDf b)
    have h1 := (L.isLocalDiffeomorph_disc b 0).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    have h2 := t.toDiffeomorph.contMDiff.mdifferentiable (by simp) (L.disc b 0)
    exact PreservesOrientationAt.comp (f := t ∘ L.disc b) (o' := L.base.surface.orientation)
      (CutAndCap.preservesOrientationAt_invFun (hc b)) (PreservesOrientationAt.comp
        (o' := L.base.surface.orientation) (t.isOrientationPreserving _) (ho 0) h2 h1)
      ((CutAndCap.contMDiffAt_invFun (hc b)).mdifferentiableAt (by simp)) (h2.comp _ h1)
  obtain ⟨F₂, K, h, hK⟩ := exists_cut_of_discs L hD hDi (hUV.mono (hDr true) (hDr false)) ho hw
  exact ⟨F₂, K, h, fun b => (hDf b).mono fun v hv => (hK b v).trans hv⟩

end FurtherProofs.FloerNaturality

end
