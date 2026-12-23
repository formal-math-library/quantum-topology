/-
The genus of a surface whose cut curves leave a planar complement.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Recognition
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.AlphaSystems.SmoothCurve
import Canon.Lemmas.Surface.PolygonSurface.Sphere

/-!
# Genus from cut curves

Disjoint curves of a closed surface which together do not separate it number at most the genus.
If fewer, one more curve of a cut system can be moved into their complement without separating
it; a complement which maps injectively to the sphere has no such curve, by the Jordan curve
theorem.  So a body cut into balls by slabs has as many slabs as the genus of its surface.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CutGenus`, over fewer
files.

## Main results

* `Surface.IsOfType.card_eq_of_planar_compl`.
* `Canon.SlabsInBody.genus_eq`.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff
open FurtherProofs.ImmersedCurves Surface Canon

namespace FurtherProofs.ImmersedCurves

namespace Surface

/-- An open set of a surface which goes injectively into the sphere is separated by every simple
closed curve in it. -/
theorem not_isPreconnected_diff_of_planar {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {W : Set M} (hW : IsOpen W)
    {φ : M → EuclideanSpace ℝ (Fin 3)} (hφ : ContinuousOn φ W) (hinj : InjOn φ W)
    (hmaps : MapsTo φ W (sphere 0 1)) {γ : Circle → M} (hγ : Continuous γ) (hγi : Injective γ)
    (hγW : range γ ⊆ W) (hne : (W \ range γ).Nonempty) : ¬IsPreconnected (W \ range γ) := by
  classical
  intro hpre
  obtain ⟨x₀, hx₀⟩ := hne
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨φ x₀, hmaps hx₀.1⟩
  obtain ⟨ψ⟩ := exists_homeomorph_compl_singleton (Homeomorph.refl _) p
  -- the plane map off `x₀`
  have hW' : IsOpen (W \ {x₀}) := hW.sdiff isClosed_singleton
  have hmem : ∀ x : ↥(W \ {x₀}), (⟨φ x, hmaps x.2.1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
      ({p}ᶜ : Set _) := fun x h => x.2.2 (hinj x.2.1 hx₀.1 (congrArg Subtype.val h))
  let f : M → ℂ := fun x => if h : x ∈ W \ {x₀} then ψ ⟨_, hmem ⟨x, h⟩⟩ else 0
  have hf : ∀ (x : M) (h : x ∈ W \ {x₀}), f x = ψ ⟨_, hmem ⟨x, h⟩⟩ := fun x h => dif_pos h
  have hfc : ContinuousOn f (W \ {x₀}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (ψ.continuous.comp ((((hφ.mono sdiff_subset).domRestrict).subtype_mk
      fun x => hmaps x.2.1).subtype_mk hmem)).congr fun x => ?_
    exact (hf x.1 x.2).symm
  have hfi : InjOn f (W \ {x₀}) := fun x hx y hy h => by
    rw [hf x hx, hf y hy] at h
    exact hinj hx.1 hy.1 (congrArg (fun z => ((z : sphere _ _) : EuclideanSpace ℝ (Fin 3)))
      (congrArg Subtype.val (ψ.injective h)))
  have hγ' : ∀ t, γ t ∈ W \ {x₀} := fun t =>
    ⟨hγW (mem_range_self t), fun h => hx₀.2 ⟨t, h⟩⟩
  have hc : Continuous (f ∘ γ) := hfc.comp_continuous hγ hγ'
  have hi : Injective (f ∘ γ) := fun s t h => hγi (hfi (hγ' s) (hγ' t) h)
  set C := range (f ∘ γ)
  have hCc : IsClosed C := (isCompact_range hc).isClosed
  -- the image of a neighbourhood of a point of the curve
  set z := γ 1
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) z
  let L := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hopen : IsOpen (f '' ((W \ {x₀}) ∩ c.source)) := by
    have hV : IsOpen (L ⁻¹' (c '' ((W \ {x₀}) ∩ c.source))) :=
      (c.isOpen_image_of_subset_source (hW'.inter c.open_source) inter_subset_right).preimage
        L.continuous
    have hmap : MapsTo (fun w => c.symm (L w)) (L ⁻¹' (c '' ((W \ {x₀}) ∩ c.source)))
        ((W \ {x₀}) ∩ c.source) := by
      rintro w ⟨x, hx, hxw⟩
      show c.symm (L w) ∈ _
      rw [← hxw, c.left_inv hx.2]
      exact hx
    have hV' : ∀ w ∈ L ⁻¹' (c '' ((W \ {x₀}) ∩ c.source)), L w ∈ c.target := by
      rintro w ⟨x, hx, hxw⟩
      exact hxw ▸ c.map_source hx.2
    have himage : (fun w => f (c.symm (L w))) '' (L ⁻¹' (c '' ((W \ {x₀}) ∩ c.source))) =
        f '' ((W \ {x₀}) ∩ c.source) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_image_of_mem f (hmap hw)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨L.symm (c x), by simpa using mem_image_of_mem c hx, by simp [c.left_inv hx.2]⟩
    rw [← himage]
    refine Brouwer.isOpen_image_of_injOn hV ?_ ?_
    · exact hfc.comp (c.continuousOn_symm.comp L.continuous.continuousOn fun w hw => hV' w hw)
        fun w hw => (hmap hw).1
    · intro a ha b hb h
      exact L.injective (c.symm.injOn (hV' a ha) (hV' b hb) (hfi (hmap ha).1 (hmap hb).1 h))
  have hzO : f z ∈ f '' ((W \ {x₀}) ∩ c.source) :=
    mem_image_of_mem f ⟨hγ' 1, mem_chart_source _ z⟩
  -- the image of the complement is connected and meets both sides
  have hcon : IsPreconnected (f '' ((W \ {x₀}) \ range γ)) := by
    refine IsPreconnected.image ?_ f (hfc.mono sdiff_subset)
    rw [sdiff_right_comm]
    refine Manifold.isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2)) (I := 𝓡 2) ?_
      (hW.sdiff (isCompact_range hγ).isClosed) hpre
      (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_singleton x₀)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast one_lt_two
  have hsub : f '' ((W \ {x₀}) \ range γ) ⊆ Jordan.inside C ∪ Jordan.outside C := by
    rw [Jordan.inside_union_outside]
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht⟩
    exact hx.2 ⟨t, hfi (hγ' t) hx.1 ht⟩
  have hmeet : ∀ S : Set ℂ, S ⊆ Cᶜ → f z ∈ closure S →
      (f '' ((W \ {x₀}) \ range γ) ∩ S).Nonempty := fun S hS hcl => by
    obtain ⟨y, ⟨x, hx, rfl⟩, hyS⟩ := mem_closure_iff.1 hcl _ hopen hzO
    exact ⟨_, ⟨x, ⟨hx.1, fun ⟨t, ht⟩ => hS hyS ⟨t, congrArg f ht⟩⟩, rfl⟩, hyS⟩
  have hzC : f z ∈ C := mem_range_self (1 : Circle)
  obtain ⟨y, -, h1, h2⟩ := hcon (Jordan.inside C) (Jordan.outside C) (Jordan.isOpen_inside hCc)
    (Jordan.isOpen_outside hCc) hsub
    (hmeet _ (fun y hy => hy.1) (frontier_subset_closure
      ((Jordan.frontier_inside_range hc hi).symm ▸ hzC)))
    (hmeet _ (fun y hy => hy.1) (frontier_subset_closure
      ((Jordan.frontier_outside_range hc hi).symm ▸ hzC)))
  exact disjoint_left.1 (Jordan.disjoint_inside_outside C) h1 h2

/-- **A planar complement has genus many curves.** -/
theorem IsOfType.card_eq_of_planar_compl {X : Type*} [TopologicalSpace X] {g n : ℕ}
    (hX : IsOfType X g 0 0) {a : Fin n → Set X} (ha : ∀ i, IsSimpleClosedCurve (a i))
    (had : Pairwise (Disjoint on a)) (hac : IsConnected (⋃ i, a i)ᶜ)
    {φ : X → EuclideanSpace ℝ (Fin 3)} (hφ : ContinuousOn φ (⋃ i, a i)ᶜ)
    (hinj : InjOn φ (⋃ i, a i)ᶜ) (hmaps : MapsTo φ (⋃ i, a i)ᶜ (sphere 0 1)) : n = g := by
  obtain ⟨d⟩ := hX.nonempty_homeomorph_standardCollar
  obtain ⟨v⟩ := Canon.StandardSurface.nonempty_cutVertex g
  set M := Canon.StandardCollar.surface g
  have : ConnectedSpace M.carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface g))
  obtain ⟨G, z, -, hz⟩ := exists_homeomorph_forall_image_eq_range
    (fun i => (ha i).image d.symm.isEmbedding)
    (fun i j hij => (disjoint_image_iff d.symm.injective).2 (had hij))
  let k : M.carrier ≃ₜ X := G.symm.trans d
  have hzr : ∀ i, (z i).range = k ⁻¹' a i := fun i => by
    rw [← hz i, ← image_comp, show ⇑G ∘ ⇑d.symm = ⇑k.symm from rfl, k.image_symm]
  have hU : (⋃ i, (z i).range)ᶜ = k ⁻¹' (⋃ i, a i)ᶜ := by
    rw [preimage_compl, preimage_iUnion, iUnion_congr hzr]
  have hcut : Canon.IsCutSystem z := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (z i).range (z j).range
      rw [hzr, hzr]
      exact (had hij).preimage _
    · rw [hU, ← k.image_symm]
      exact hac.image _ k.symm.continuous.continuousOn
  have hle : n ≤ g := by
    have := Canon.IsCutSystem.eulerChar_le (S := M) (Canon.StandardSurface.hasEulerChar_surface g)
      hcut
    omega
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hx' := v.isCutSystem
  obtain ⟨T, hT, hTz⟩ := Canon.exists_isTwistGenerated_image_eq M.orientation hcut
    (y := fun i : Fin n => v.curve (i.castLE hlt.le))
    ⟨fun i j hij => hx'.1 ((Fin.castLE_injective _).ne hij),
      (hx'.2.nonempty.mono (compl_subset_compl.2 (iUnion_subset fun i =>
        subset_iUnion (fun j => (v.curve j).range) _))),
      by have h := hx'.isPreconnected_compl (range fun i : Fin n => i.castLE hlt.le)
         rwa [biUnion_range] at h⟩
  have himage : ∀ S : Set M.carrier, T '' Sᶜ = (T '' S)ᶜ := fun S =>
    (image_compl_eq hT.bijective)
  have hWo : IsOpen (⋃ i, (z i).range)ᶜ :=
    (isClosed_iUnion_of_finite fun i => (z i).isCompact_range.isClosed).isOpen_compl
  set j₀ : Fin g := ⟨n, hlt⟩
  obtain ⟨w, hw, -⟩ := (v.curve j₀).exists_map hT
  have hwr : w.range = T '' (v.curve j₀).range := by
    rw [Canon.SimpleClosedCurve.range, Canon.SimpleClosedCurve.range, hw, range_comp]
  obtain ⟨η, hη, hηr⟩ := w.isSimpleClosedCurve_range
  -- the moved curve does not separate the complement of the given ones
  have hTU : (⋃ i, (z i).range) = T '' ⋃ i : Fin n, (v.curve (i.castLE hlt.le)).range := by
    rw [image_iUnion]
    exact (iUnion_congr hTz).symm
  have hsub : range η ⊆ (⋃ i, (z i).range)ᶜ := by
    rw [hηr, hwr, hTU, ← himage]
    refine image_mono fun x hx hmem => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    exact disjoint_left.1 (hx'.1 (Fin.ne_of_val_ne (by simpa using i.isLt.ne))) hi hx
  have hdiff : (⋃ i, (z i).range)ᶜ \ range η = T '' ((⋃ i : Fin n,
      (v.curve (i.castLE hlt.le)).range)ᶜ \ (v.curve j₀).range) := by
    rw [hηr, hwr, hTU, ← himage, image_sdiff hT.bijective.1]
  have hdom : IsPreconnected ((⋃ i : Fin n, (v.curve (i.castLE hlt.le)).range)ᶜ \
      (v.curve j₀).range) := by
    convert hx'.isPreconnected_compl (insert j₀ (range fun i : Fin n => i.castLE hlt.le)) using 1
    rw [biUnion_insert, biUnion_range, compl_union, Set.sdiff_eq, inter_comm]
  refine not_isPreconnected_diff_of_planar hWo (φ := φ ∘ k) (hU ▸ hφ.comp k.continuous.continuousOn
      (mapsTo_preimage _ _)) ?_ ?_ hη.continuous hη.injective hsub ?_ ?_
  · exact fun x hx y hy h => k.injective (hinj (hU.le hx) (hU.le hy) h)
  · exact fun x hx => hmaps (hU.le hx)
  · rw [hdiff]
    refine (hx'.2.nonempty.mono fun x hx => ?_).image T
    exact ⟨fun h => hx (iUnion_subset (fun i => subset_iUnion (fun j => (v.curve j).range) _) h),
      fun h => hx (mem_iUnion.2 ⟨j₀, h⟩)⟩
  · rw [hdiff]
    exact hdom.image T hT.contMDiff.continuous.continuousOn

end Surface

namespace Canon

variable {X : Type*} [TopologicalSpace X] {g : ℕ} {U F : Set X}
  {e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → X}

/-- **Slabs count the genus.** -/
theorem SlabsInBody.genus_eq [T2Space X] (h : SlabsInBody e U F)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hconn : IsConnected (F \ ⋃ i, middleRim e i)) {g' : ℕ} (hF : Surface.IsOfType F g' 0 0) :
    g = g' := by
  classical
  have hne : U.Nonempty := hconn.nonempty.mono (sdiff_subset.trans h.subset)
  obtain ⟨P⟩ := h.nonempty_cuttingMap hne hball hconn.isPreconnected (fun _ => rfl)
    (c := middleRim e)
  set s : Set X := F \ ⋃ i, middleRim e i
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let q : B → X := B.domRestrict P.toFun
  have hq : Continuous q := P.continuousOn_toFun.domRestrict
  have hsphere : ∀ x : q ⁻¹' s, ‖((x : B) : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun x =>
    mem_sphere_zero_iff_norm.1 ((P.mem_iff x.1.2).1 x.2.1).1
  have hbij : Bijective (s.restrictPreimage q) := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rcases P.eq_or_of_apply_eq x.1.2 y.1.2 (congrArg Subtype.val hxy) with
        hxy | ⟨i, b, w, hw, hx, -⟩
      · exact Subtype.ext (Subtype.ext hxy)
      · exfalso
        rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw' | hw'
        · exact ((P.mem_iff x.1.2).1 x.2.1).2 (i, b) ⟨w, mem_ball_zero_iff.2 hw', hx.symm⟩
        · refine x.2.2 (mem_iUnion.2 ⟨i, (P.rim_eq (i, b)).le ⟨P.disc (i, b) w, ?_, ?_⟩⟩)
          · exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw')
          · rw [← hx]
            rfl
    · obtain ⟨x, hx, hxy⟩ := P.image_eq.ge (h.subset y.2.1)
      exact ⟨⟨⟨x, hx⟩, show P.toFun x ∈ s from hxy ▸ y.2⟩, Subtype.ext hxy⟩
  let σ : q ⁻¹' s ≃ₜ s := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
    hq.restrictPreimage (hq.isClosedMap.restrictPreimage s)
  set a : Fin g → Set F := fun i => Subtype.val ⁻¹' middleRim e i
  have hmem : ∀ x : ↥(⋃ i, a i)ᶜ, ((x : F) : X) ∈ s := fun x =>
    ⟨x.1.2, fun hx => x.2 (by simpa [a] using hx)⟩
  let φ : F → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ (⋃ i, a i)ᶜ then (σ.symm ⟨_, hmem ⟨x, hx⟩⟩ : B) else 0
  obtain ⟨ha, had⟩ := h.isSimpleClosedCurve_middleRim
  have hφ : ∀ (x : F) (hx : x ∈ (⋃ i, a i)ᶜ),
      φ x = ((σ.symm ⟨_, hmem ⟨x, hx⟩⟩ : q ⁻¹' s).1 : EuclideanSpace ℝ (Fin 3)) :=
    fun x hx => dif_pos hx
  refine hF.card_eq_of_planar_compl ha had (isConnected_compl_middleRim hconn) (φ := φ) ?_ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (continuous_subtype_val.comp (σ.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hmem)))).congr fun x => ?_
    exact (hφ x.1 x.2).symm
  · intro x hx y hy hxy
    rw [hφ x hx, hφ y hy] at hxy
    exact Subtype.ext (congrArg Subtype.val (σ.symm.injective (Subtype.ext (Subtype.ext hxy))) :)
  · intro x hx
    rw [hφ x hx]
    exact mem_sphere_zero_iff_norm.2 (hsphere _)

/-- A body cut into balls by slabs is a handlebody, the genus of its surface not given. -/
theorem SlabsInBody.exists_homeomorph_handlebody_of_isOfType [T2Space X] (h : SlabsInBody e U F)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hconn : IsConnected (F \ ⋃ i, middleRim e i)) {g' : ℕ} (hF : Surface.IsOfType F g' 0 0) :
    g = g' ∧ ∃ Φ : U ≃ₜ Manifold3.handlebody g,
      ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) :=
  ⟨h.genus_eq hball hconn hF,
    h.exists_homeomorph_handlebody hball hconn (h.genus_eq hball hconn hF ▸ hF)⟩

end Canon

end FurtherProofs.ImmersedCurves
