import Canon.Lemmas.Links2.Proofs.SkeinCategory.Match
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightPath
import Canon.Published2.SkeinCategory.ImageAlong

/-!
# Images of diagrams of the skein category under isotopies of the surface

The proofs move a diagram of the skein category of a surface by a family of maps of the surface and
a path of parameters: the points at each height are moved by the map at the time of this height. The
official image of a ribbon diagram under an isotopy of embeddings is the same diagram up to isotopy,
and the same diagram if the path is the official time.

## Main results

* `Published2.Links.SkeinCategory.SurfaceMatch.moved`: the image along the official time.
* `Published2.Links.SkeinCategory.exists_surfaceMatch_moved`: the image along each path.
* `Published2.Links.SkeinCategory.PointsMatch.map`: the images of the boundaries.
-/

universe v u

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (SkeinObject SkeinDiagram IsImmersionFamily IsHeightPath)
open RibbonGraphB RibbonGraphB.SkeinCat
open Published2.SkeinCategory (imageAlong)

/-- Composing with a map keeps two squares the same coupon. -/
theorem isSameCoupon_comp {Z Z' : Type*} {w w' : unitSquare → Z} (h : IsSameCoupon w w')
    (f : Z → Z') : IsSameCoupon (f ∘ w) (f ∘ w') := by
  obtain ⟨ρ, h1, h2⟩ := h
  exact ⟨ρ, fun q => congrArg f (h1 q), h2⟩

/-- The map of space that lifts a map of the plane fixes the vertical vectors. -/
theorem liftPlane_vertical (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s : ℝ) : liftPlane L (0, 0, s) = (0, 0, s) := by
  rw [liftPlane_apply, show ((0, 0) : ℝ × ℝ) = 0 from rfl, map_zero]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The differential of a smooth map of the thickened surface, on tangent vectors and on triples. -/
theorem prodAssoc_mfderiv {Θ : M × ℝ → M × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ Θ) (q : M × ℝ)
    (v : (ℝ × ℝ) × ℝ) : ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Θ q v : (ℝ × ℝ) × ℝ) =
        spaceMapCLM Θ q (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ v) := by
  rw [spaceMapCLM_eq_mfderiv (hΘ.mdifferentiableAt (by simp)),
    ContinuousLinearEquiv.symm_apply_apply]

section Points

variable {V : Type*} {X X' : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {f : M → M}

/-- The image of a point of a family is the image of the same point of a boundary. -/
theorem IsSamePoint.map {i : Fin X.size} {j : Fin X'.size}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × V × Bool} (h : IsSamePoint X i a)
    (hf : 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1.proj : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hj : X'.point j = tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (X.point i) ∧
      X'.colour j = X.colour i ∧ X'.upward j = X.upward i) :
    IsSamePoint X' j (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨hp, hc, hu⟩ := hj
  refine ⟨(congrArg f h1).trans (congrArg Bundle.TotalSpace.proj hp).symm, h2.trans hc.symm,
    h3.trans hu.symm, ?_⟩
  rw [hp, hu]
  generalize X.point i = x at h1 h4 ⊢
  obtain ⟨⟨p, w⟩, c⟩ := a
  obtain ⟨q, v⟩ := x
  obtain rfl : p = q := h1
  exact (mul_pos hf h4).trans_eq
    ((det3_mapDeriv f p _ _ _).symm.trans (congrArg (fun u => det3 u _ _) (liftPlane_vertical _ _)))

/-- The images of a family of points and of the same boundary are the same, for a map of the surface
that keeps the orientation. -/
theorem PointsMatch.map {U W : Opens M} {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V} (h : PointsMatch X A)
    {hW : ∀ p ∈ U, f p ∈ W} {hinj : InjOn f U}
    {hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)}
    (hf : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hX : SkeinObject.IsMovedTo f X X') : PointsMatch X' (A.map f W hW hinj hd) := by
  obtain ⟨e, he⟩ := hX
  constructor
  · refine e.surjective.forall.2 fun i => ?_
    obtain ⟨a, ha, h⟩ := h.exists_mem i
    exact ⟨_, ⟨a, ha, rfl⟩, h.map (hf _ (A.mem_surface a ha)) (he i)⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, h⟩ := h.exists_index a ha
    exact ⟨e i, h.map (hf _ (A.mem_surface a ha)) (he i)⟩

end Points

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {U W : Opens M} {X Y X' Y' : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {T : SkeinDiagram X Y}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V} {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W V}
  {D : SurfaceDiagram U A B}

/-- The strands of a diagram of the skein category lie in the support of the same ribbon diagram. -/
theorem SurfaceMatch.curve_mem_support (m : SurfaceMatch T D) {e : T.graph.Strand} {t : ℝ}
    (ht : t ∈ T.graph.domain e) : T.graph.curve e t ∈ D.support := by
  rw [← m.strand_eq e t ht]
  rcases e with i | i
  · obtain ⟨s, hs, h⟩ := (D.annular_periodic _ (m.annular_eq (.inl i))).1.exists_mem_Ico₀ one_pos
      (dirParam (D.graph.dir (m.ribbon (.inl i))) t)
    exact .inl (mem_iUnion.2 ⟨_, s, Ico_subset_Icc_self hs, h.symm⟩)
  · exact .inl (mem_iUnion.2 ⟨_, _, dirParam_mem_Icc ht, rfl⟩)

/-- If a diagram of the skein category is a ribbon diagram over the surface, so are their images
under a map of the thickened surface that keeps the heights and the orientation. -/
def SurfaceMatch.mapAcross (m : SurfaceMatch T D) {Θ : M × ℝ → M × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ Θ)
    (hinj : Function.Injective Θ)
    (himm : ∀ x, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) Θ x))
    (hh : ∀ x, (Θ x).2 = x.2) (he : SkeinObject.MapsEnds Θ X Y X' Y')
    {hinj' hin hend hcover hder hdet hup}
    (hpos : ∀ q ∈ D.support, 0 < det3 (spaceMapCLM Θ q (1, 0, 0)) (spaceMapCLM Θ q (0, 1, 0))
      (spaceMapCLM Θ q (0, 0, 1))) :
    SurfaceMatch (T.mapTo hΘ hinj himm hh he)
      (D.mapAcross A' B' hΘ hinj' hin hend hcover hder hdet hup) where
  ribbon := m.ribbon
  coupon := m.coupon
  annular_eq := m.annular_eq
  colour_eq := m.colour_eq
  strand_eq e t ht := (congrArg Θ (m.strand_eq e t ht)).trans
    (T.graph.curve_map hΘ hinj himm e t).symm
  framing_pos e t ht := by
    have h1 := (congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)
      (T.graph.velocity_map hΘ hinj himm e ht)).trans (prodAssoc_mfderiv hΘ _ _)
    have h2 := (congrArg (fun b : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) =>
      ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ (b.2 : (ℝ × ℝ) × ℝ))
        (T.graph.band_map hΘ hinj himm e t)).trans (prodAssoc_mfderiv hΘ _ _)
    have h3 := congrArg (fun q => spaceMapCLM Θ q
      (D.framing (m.ribbon e) (dirParam (D.graph.dir (m.ribbon e)) t))) (m.strand_eq e t ht)
    exact (mul_pos (hpos _ (m.curve_mem_support ht)) (m.framing_pos e t ht)).trans_eq
      ((det3_map _ _ _ _).symm.trans
        (congr (congr (congrArg det3 h1.symm) h2.symm) h3.symm))
  arrow_eq := m.arrow_eq
  isSameCoupon c := isSameCoupon_comp (m.isSameCoupon c) Θ

/-- The official time is a path of parameters from `0` to `1`. -/
theorem isHeightPath_time : IsHeightPath traced.time 0 1 :=
  ⟨traced.contDiff_time, 1 / 4, by norm_num, fun _ => traced.time_of_near_bottom, fun _ h =>
    traced.time_of_near_top (by linarith)⟩

/-- **The images of a diagram along the official time.** If a diagram of the skein category is a
ribbon diagram over the surface, its image along the official time is the official image of the
ribbon diagram, for each isotopy of orientation preserving embeddings of the surface. -/
def SurfaceMatch.moved (m : SurfaceMatch T D) {σ : ℝ → M → M}
    (hσ : IsImmersionFamily (I := 𝓘(ℝ, ℝ × ℝ)) σ) (hX : SkeinObject.IsMovedTo (σ 0) X X')
    (hY : SkeinObject.IsMovedTo (σ 1) Y Y') (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ W)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    SurfaceMatch (T.moved hσ isHeightPath_time hX hY)
      (imageAlong D σ hσ.smooth hW (fun t _ => (hσ.injective t).injOn) hdet) :=
  m.mapAcross _ _ _ _ _ fun _ hq =>
    det3_isotopyTrack_pos hσ.smooth hdet (D.fst_mem_of_mem_support hq)

/-- **The images of a diagram along each path.** Let a diagram of the skein category be a ribbon
diagram over the surface. Its image along a path of parameters of a family of maps is isotopic to
the official image of the ribbon diagram under each isotopy of orientation preserving embeddings in
this family with the same ends. -/
theorem exists_surfaceMatch_moved (m : SurfaceMatch T D) {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {F : Q → M → M} (hF : IsImmersionFamily (I := 𝓘(ℝ, ℝ × ℝ)) F) {a b : ℝ → Q}
    (hb : ContDiff ℝ ∞ b) (ha : IsHeightPath a (b 0) (b 1))
    (hX : SkeinObject.IsMovedTo (F (b 0)) X X') (hY : SkeinObject.IsMovedTo (F (b 1)) Y Y')
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, F (b t) p ∈ W)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (F (b t)) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    ∃ T' : SkeinDiagram X' Y', (T.moved hF ha hX hY).IsIsotopic T' ∧ Nonempty (SurfaceMatch T'
      (imageAlong D (fun t => F (b t))
        (hF.smooth.comp ((hb.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) hW
        (fun t _ => (hF.injective (b t)).injOn) hdet)) := by
  have hσ : IsImmersionFamily (I := 𝓘(ℝ, ℝ × ℝ)) fun t => F (b t) :=
    ⟨hF.smooth.comp ((hb.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      fun t => hF.injective (b t), fun t => hF.immersion (b t)⟩
  have hb' : IsHeightPath (b ∘ traced.time) (b 0) (b 1) :=
    ⟨hb.comp traced.contDiff_time, 1 / 4, by norm_num,
      fun _ h => congrArg b (traced.time_of_near_bottom h),
      fun _ h => congrArg b (traced.time_of_near_top (by linarith))⟩
  refine ⟨_, ?_, ⟨m.moved hσ hX hY hW hdet⟩⟩
  rw [← T.moved_congr hF hb' hX hY hσ isHeightPath_time hX hY fun _ => rfl]
  exact T.isIsotopic_moved hF ha hb' hX hY

end Published2.Links.SkeinCategory

end
