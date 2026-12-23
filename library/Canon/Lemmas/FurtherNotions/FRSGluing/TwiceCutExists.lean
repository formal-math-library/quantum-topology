/-
Surfaces can be cut along circles, and cut twice.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCobordism
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Assembly
import Canon.Lemmas.FurtherNotions.FRSGluing.CutSurface
import Canon.Lemmas.FurtherNotions.FRSGluing.ThroughGraph

/-!
# Surfaces that are cut along circles exist

For the pieces of a surface that is cut along circles, with points of opposite signs at the poles of
the hemispheres, the cylinder in which the hemispheres of each circle are identified on top, with
vertical ribbons, is a cobordism back to the old surface.

Let a decorated surface be cut along circles, with points of the same sign at the poles of the
hemispheres.  If the classes of cohomology that come from the Lagrangian subspace of the old surface
lie in that of the new one, the new surface and some round spheres are the old one cut twice.

## Main results

* `FurtherNotions.FRSGluing.exists_isCobordism`: the cobordism back from a cut surface.
* `FurtherNotions.FRSGluing.exists_twiceCut`: the surface cut twice.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.CapModel DefectTQFT.FRS.HalfAngle
open DefectTQFT.MappingCylinder DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open CGP (planeEuclid)
open DefectTQFT.RoundSheets (ofSpace_spacePoint spacePoint sqLength_spacePoint)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Cobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U : ι → C}
  {K : CutPieces (M := E.surface) f ε Γ.surface}

section Identified

variable {colour : ι → Bool → C}
  (hK : CutPieces.IsMarked (E := E) K (fun _ => false) colour) {n : ℕ} (σ : ι ≃ Fin n)
  (coupon : ∀ i, (colour i false)ᘁ ⟶ colour i true)

/-- The points of the hemispheres that are identified. -/
theorem identified_arcPairs_iff {x y : Γ.surface.carrier} :
    (K.arcPairs hK σ coupon).Identified x y ↔ ∃ i u, 0 ≤ height u ∧
      ((x = K.cap i true u ∧ y = K.cap i false (mirror u)) ∨
        (y = K.cap i true u ∧ x = K.cap i false (mirror u))) := by
  constructor
  · rintro ⟨j, p, hp, h⟩
    have e : mirror (ofSpace p) = ofSpace (flipZ p) := by
      rw [mirror, spacePoint_ofSpace_of_sqLength hp.1]
    refine ⟨σ.symm j, ofSpace p, ?_, by rwa [e]⟩
    rw [height, spacePoint_ofSpace_of_sqLength hp.1]
    simpa using hp.2
  · rintro ⟨i, u, hu, h⟩
    refine ⟨σ i, spacePoint u, ⟨sqLength_spacePoint u, by simpa [height] using hu⟩, ?_⟩
    simpa [CutPieces.arcPairs, ofSpace_spacePoint, mirror] using h

/-- The rims are the images of the equator. -/
theorem exists_of_mem_rims {x : Γ.surface.carrier} (h : x ∈ (K.arcPairs hK σ coupon).rims) :
    ∃ i b u, height u = 0 ∧ x = K.cap i b u := by
  obtain ⟨j, h⟩ := mem_iUnion.1 h
  obtain ⟨b, p, ⟨hp, hp0⟩, rfl⟩ := mem_iUnion.1 h
  refine ⟨σ.symm j, b, ofSpace p, ?_, rfl⟩
  rw [height, spacePoint_ofSpace_of_sqLength hp.1, hp0]

variable {glue : Γ.surface.carrier → E.surface.carrier}
  (G : CapProjection (T := E) (K.arcPairs hK σ coupon) glue)

/-- **The two sides of an identified disc fit smoothly.** -/
theorem contMDiffAt_across (i : ι) {u : S2} (hu : 0 < height u) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun a : ℝ × S2 => G.proj (projIcc (0 : ℝ) 1 zero_le_one (1 - |a.1|),
        if a.1 < 0 then K.cap i false (mirror a.2) else K.cap i true a.2)) (0, u) := by
  set F : ℝ × S2 → ℝ × ℝ × ℝ := fun a => (a.1, (spacePoint a.2).1, -(spacePoint a.2).2.1)
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => ((p.1, p.2.1, -p.2.2.1) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst.neg)
    exact h.contMDiff.comp
      (contMDiff_fst.prodMk_space (DefectTQFT.RoundSheets.contMDiff_spacePoint.comp contMDiff_snd))
  have hpl : ∀ v : S2, ‖planeEuclid ((spacePoint v).1, (spacePoint v).2.1)‖ ^ 2 =
      1 - height v ^ 2 := fun v => by
    have h := sqLength_spacePoint v
    simp only [sqLength] at h
    rw [CGP.norm_planeEuclid_sq, height]
    linarith
  have hth : ∀ a : ℝ × S2, throughPlane (F a) =
      planeEuclid ((spacePoint a.2).1, (spacePoint a.2).2.1) := fun a => by
    simp [throughPlane, F]
  have hmem : ∀ a : ℝ × S2, |a.1| < 1 → 0 < height a.2 → F a ∈ throughDomain := fun a h1 h2 => by
    refine ⟨h1, ?_⟩
    rw [hth]
    have := hpl a.2
    nlinarith [norm_nonneg (planeEuclid ((spacePoint a.2).1, (spacePoint a.2).2.1))]
  refine ((G.smooth_through (σ i) (F (0, u)) (hmem _ (by simp) hu)).1.comp (0, u)
    hF.contMDiffAt).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ a : ℝ × S2 in 𝓝 (0, u), |a.1| < 1 :=
    (continuous_fst.abs).continuousAt.eventually (Iio_mem_nhds (by simp))
  have h2 : ∀ᶠ a : ℝ × S2 in 𝓝 (0, u), 0 < height a.2 :=
    (continuous_height.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hu)
  filter_upwards [h1, h2] with a ha ha'
  have hd : ∀ b, discPoint b (planeEuclid ((spacePoint a.2).1, (spacePoint a.2).2.1)) =
      ((spacePoint a.2).1, (spacePoint a.2).2.1, side b * (spacePoint a.2).2.2) := fun b => by
    rw [discPoint, hpl, sub_sub_cancel, Real.sqrt_sq ha'.le]
    simp [height]
  refine Eq.trans (congrArg (fun y => G.proj (projIcc (0 : ℝ) 1 zero_le_one (1 - |a.1|), y)) ?_)
    (ArcPairs.through_eq (P := K.arcPairs hK σ coupon) G.proj (σ i) (hmem a ha ha')).symm
  show _ = K.cap (σ.symm (σ i)) (sideOf a.1) (ofSpace (discPoint (sideOf a.1) (throughPlane (F a))))
  rw [σ.symm_apply_apply, hth, hd]
  rcases lt_or_ge a.1 0 with h | h
  · simp [sideOf, h, not_le.2 h, side, mirror, flipZ]
  · simp [sideOf, h, not_lt.2 h, side, ofSpace_spacePoint]

end Identified

/-- **The cobordism back from a cut surface exists.** -/
theorem exists_isCobordism (hm : K.IsMarked (! ·) fun i _ => U i) :
    ∃ N proj, CutPieces.IsCobordism (E := E) (Γ := Γ) K N proj := by
  have := K.finite_index
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  let colour : ι → Bool → C := fun i b => cond b (U i)ᘁ (U i)
  have hf := isFolded_glue hm (colour := colour) σ fun i => 𝟙 _
  set P := CutPieces.arcPairs (S := markedCut hm (fun _ => false) colour) K
    (isMarked_markedCut hm _ _) σ fun i => 𝟙 _
  obtain ⟨G⟩ := hf.nonempty_capProjection
  obtain ⟨k, ⟨D⟩⟩ := exists_markTubes (markedCut hm (fun _ => false) colour)
  choose col hcol using fun j => D.exists_mark
    (poleMark (Γ := Γ) hm (fun _ => false) colour (σ.symm j, false)) (Or.inr ⟨_, rfl⟩)
  let L : CapLayout P D :=
    { col := col
      mark_col := fun j => congrArg MarkedPoint.pt (hcol j)
      scale := fun _ _ => 1
      scale_pos := fun _ _ => one_pos
      width := 1 / 2
      width_pos := by norm_num
      width_lt_one := by norm_num }
  have hL : IsThreaded L (fun j => U (σ.symm j))
      (markedCut hm (! ·) fun i _ => U i).marks := by
    have hc : ∀ q : ι × Bool, K.cap q.1 q.2 (ofSpace (pole q.2)) ∈ P.centres := fun q =>
      ⟨(σ q.1, q.2), congrArg (fun i => K.cap i q.2 (ofSpace (pole q.2))) (σ.symm_apply_apply q.1)⟩
    refine ⟨(markedCut hm (! ·) fun i _ => U i).finite_marks,
      (markedCut hm (! ·) fun i _ => U i).injOn_pt, fun p hp => or_congr Iff.rfl ⟨?_, ?_⟩,
      fun j b => ⟨poleMark (Γ := Γ) hm (! ·) (fun i _ => U i) (σ.symm j, b), Or.inr ⟨_, rfl⟩, rfl,
        rfl, rfl, (one_smul ℝ _).symm⟩⟩
    · rintro ⟨q, rfl⟩
      exact absurd (hc q) hp
    · rintro ⟨q, rfl⟩
      exact absurd (hc q) hp
  let N := reframeIn (lineCobordism G hf hL) Γ.finite_marks Γ.injOn_pt (sameRays_markedCut hm)
  refine ⟨N, G.proj, ?_⟩
  exact
    { continuous := G.continuous_proj
      surjective := G.surjective_proj
      eq_iff := fun a b => (G.proj_eq_iff a b).trans (or_congr_right (and_congr_right'
        (and_congr_right' (identified_arcPairs_iff (isMarked_markedCut hm _ _) σ _))))
      oriented := fun a ha => G.smooth a fun h => by
        obtain ⟨i, b, u, hu, e⟩ := exists_of_mem_rims (isMarked_markedCut hm _ _) σ _ h.2
        exact ha h.1 i b u hu e
      across := fun i u hu => contMDiffAt_across (isMarked_markedCut hm _ _) σ _ G i hu
      bottom := fun p => (G.inCollar_eq p).symm
      top := fun x hx => (G.proj_top (K.rest x) fun h => rest_notMem_closedCaps
        (isMarked_markedCut hm _ _) σ _ hx (P.openCaps_subset_closedCaps h)).trans
          (congrArg G.space.outEnd (glue_rest K hx))
      collar := fun m h => by
        have hx := hm.notMem m h
        have hs : K.rest m.pt ∈ G.safe := G.mark_mem_safe (restMark (Γ := Γ) hm ⟨m, h⟩)
          (Or.inl ⟨_, rfl⟩) (rest_notMem_centres (isMarked_markedCut hm _ _) σ _ hx)
        have h1 := (continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
          (Iio_mem_nhds (show halfLineCoord (halfLineMk 0, m.pt).1 < G.height by
            rw [halfLineCoord_mk_of_nonneg le_rfl]
            exact G.height_pos))
        have h2 := (continuousAt_snd (p := (halfLineMk 0, m.pt))).eventually
          ((K.isClosed_equators.isOpen_compl.eventually_mem hx).and
            ((K.rest_oriented _ hx).1.continuousAt.eventually (G.isOpen_safe.eventually_mem hs)))
        filter_upwards [h1, h2] with p hu hp
        exact (G.outCollar_eq _ hp.2 _ hu).symm.trans
          (congrArg (fun y => G.space.outCollar (p.1, y)) (glue_rest K hp.1))
      ribbons := by
        have h1 := figure_reframeIn (lineCobordism G hf hL) Γ.finite_marks Γ.injOn_pt
          (sameRays_markedCut hm)
        have h2 := verticalFigure_withMarks (T := markedCut hm (! ·) fun i _ => U i) Γ.finite_marks
          Γ.injOn_pt (sameRays_markedCut hm) fun t x => G.proj (projIcc (0 : ℝ) 1 zero_le_one t, x)
        refine Eq.trans (Set.ext fun z => and_congr (Eq.to_iff (congrArg (z ∈ ·.1) h1)) ?_)
          ((figure_lineCobordism_fst G hf hL).trans (congrArg Prod.fst h2).symm)
        refine ⟨fun h j => h (σ.symm j), fun h i e => h (σ i) (e.trans ?_)⟩
        exact congrArg (fun i => G.proj (⟨1, right_mem_Icc.2 zero_le_one⟩,
          K.cap i true (ofSpace (pole true)))) (σ.symm_apply_apply i).symm
      coupons := (congrArg Prod.snd (figure_reframeIn (lineCobordism G hf hL) Γ.finite_marks
        Γ.injOn_pt (sameRays_markedCut hm))).trans (figure_lineCobordism_snd G hf hL)
      weight := rfl }

end Cobordism

section Twice

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}

/-- **The Lagrangian subspace of a surface that is cut along circles** is carried back from that of
the old surface, if it has the classes that agree with the old ones off the circles. -/
theorem lagrangian_eq_pullLagrangian {K : CutPieces (M := E.surface) f ε S.surface}
    {N : DecoratedCobordism S E} {proj : _} (h : K.IsCobordism N proj)
    (hK : ∀ y ∈ E.lagrangian, ∀ x, singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f) y → x ∈ S.lagrangian) :
    S.lagrangian = N.toBordismB.pullLagrangian E.lagrangian := by
  have hle : N.toBordismB.pullLagrangian E.lagrangian ≤ S.lagrangian := by
    rintro _ ⟨w, hw, rfl⟩
    exact hK _ hw _ (h.map_inEnd w)
  obtain ⟨β, hβ, hβL⟩ := S.isLagrangian
  obtain ⟨β', hβ', hβL'⟩ := E.isLagrangian
  exact le_antisymm ((N.toBordismB.isLagrangianB_pullLagrangian hβ hβ' hβL').2 _ hle hβL.1) hle

/-- Matching pieces with the right marked points are a surface that is cut twice. -/
theorem exists_twiceCut_of_isTwicePieces {S' : DecoratedSurface C}
    {K : CutPieces (M := E.surface) f ε S.surface} {K₁ : CutPieces (M := E.surface) f ε S'.surface}
    {K₂ : CutPieces (M := S'.surface) (fun i u => K₁.cap i false (halfTurn u)) ε (S.sum H).surface}
    {sphere : ι → S2 → H.surface.carrier} (h : IsTwicePieces K sphere K₁ K₂)
    (hs : IsSpheres sphere U U') (hm₁ : K₁.IsMarked (! ·) fun i _ => U i)
    (hm₂ : K₂.IsMarked (E := S') (! ·) fun i _ => U' i)
    (hK₁ : ∀ y ∈ E.lagrangian, ∀ x, singularCohomologyB.map ℝ ℝ 1 K₁.restMap x =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f) y → x ∈ S'.lagrangian)
    (hK : ∀ y ∈ E.lagrangian, ∀ x, singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f) y → x ∈ S.lagrangian) :
    ∃ T : TwiceCut E f ε U U' S H, T.rest = K.rest ∧ T.cap = K.cap ∧ T.sphere = sphere := by
  obtain ⟨N₁, proj₁, h₁⟩ := exists_isCobordism hm₁
  obtain ⟨N₂, proj₂, h₂⟩ := exists_isCobordism hm₂
  have hL := lagrangian_eq_pullLagrangian h₁ hK₁
  exact ⟨⟨S', .ofPieces K₁ N₁ proj₁ hm₁ h₁ hL,
    .ofPieces K₂ N₂ proj₂ hm₂ h₂ (h.lagrangian_eq hs h₁ h₂ hL hK), K.rest, K.cap, sphere, h.rest,
    h.upper, h.lower, h.south, h.north⟩, rfl, rfl, rfl⟩

/-- **A surface can be cut twice**, with given pieces and round spheres. -/
theorem exists_twiceCut (K : CutPieces (M := E.surface) f ε S.surface)
    (hm : K.IsMarked (fun _ => false) fun i b => if b then U i else U' i)
    {sphere : ι → S2 → H.surface.carrier} (hs : IsSpheres sphere U U')
    (hK : ∀ y ∈ E.lagrangian, ∀ x, singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f) y → x ∈ S.lagrangian) :
    ∃ T : TwiceCut E f ε U U' S H, T.rest = K.rest ∧ T.cap = K.cap ∧ T.sphere = sphere :=
  exists_twiceCut_of_isTwicePieces (isTwicePieces_second hm hs) hs (isMarked_markedCut hm _ _)
    (isMarked_second hm hs) hK hK

end Twice

end FurtherNotions.FRSGluing

end
