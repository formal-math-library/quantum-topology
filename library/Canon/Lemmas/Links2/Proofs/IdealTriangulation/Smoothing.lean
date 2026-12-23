/-
Smoothing an ideal triangulation of a punctured surface.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.TriangulationIsotopy
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Lens
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.ArcParam
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.TopFaces

/-!
# Ideal triangulations can be made smooth

An ideal triangulation of a surface without its marked points, given by glued ideal triangles
(`Surface.IdealTriangulation`), is only continuous.  One given by arcs and characteristic maps
(`Canon.IdealTriangulation`) is smooth.  Every triangulation of the first kind is isotopic to one of
the second: the edges inside the surface are made smooth one at a time, each by an isotopy within a
disc about it; the boundary edges only need another parameter.

## Main results

* `Published2.Links.IdealTriangulation.exists_isIsotopic_toOfficial`.
-/

open Set Filter Metric Function Surface
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.IdealTriangulation

/-- The diameter of the disc, run through at constant speed. -/
def diameter (s : ℝ) : ℂ := ((2 * s - 1 : ℝ) : ℂ)

/-- The diameter is an arc across the disc. -/
theorem isDiscArc_diameter : Canon.IsDiscArc diameter where
  continuousOn := by unfold diameter; fun_prop
  injOn s _ t _ h := by
    have := Complex.ofReal_injective h
    linarith
  norm_zero := by simp [diameter]
  norm_one := by norm_num [diameter]
  mapsTo s hs := by
    rw [mem_ball_zero_iff, diameter, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2]

/-- An arc across the disc lies in the closed disc. -/
theorem mapsTo_closedBall {u : ℝ → ℂ} (hu : Canon.IsDiscArc u) :
    MapsTo u (Icc 0 1) (closedBall 0 1) := fun s hs => by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
  exacts [mem_closedBall_zero_iff.2 hu.norm_zero.le, mem_closedBall_zero_iff.2 hu.norm_one.le,
    ball_subset_closedBall (hu.mapsTo hs)]

/-- A map of the closed disc that is the identity on the circle and bijective on the open disc
carries an arc across the disc to another. -/
theorem isDiscArc_comp {u : ℝ → ℂ} (hu : Canon.IsDiscArc u) {τ : ℂ → ℂ}
    (hτc : ContinuousOn τ (closedBall 0 1)) (hτS : ∀ z ∈ sphere (0 : ℂ) 1, τ z = z)
    (hτ : BijOn τ (ball 0 1) (ball 0 1)) : Canon.IsDiscArc (τ ∘ u) := by
  have hs0 := mem_sphere_zero_iff_norm.2 hu.norm_zero
  have hs1 := mem_sphere_zero_iff_norm.2 hu.norm_one
  have hm := mapsTo_closedBall hu
  have hi : InjOn τ (closedBall 0 1) := by
    intro z hz w hw h
    rw [← ball_union_sphere] at hz hw
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact hτ.injOn hz hw h
    · have := hτ.mapsTo hz
      rw [h, hτS w hw, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw] at this
      exact absurd this (lt_irrefl _)
    · have := hτ.mapsTo hw
      rw [← h, hτS z hz, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at this
      exact absurd this (lt_irrefl _)
    · rwa [hτS z hz, hτS w hw] at h
  exact ⟨hτc.comp hu.continuousOn hm, hi.comp hu.injOn hm, by
    rw [comp_apply, hτS _ hs0, hu.norm_zero], by rw [comp_apply, hτS _ hs1, hu.norm_one],
    hτ.mapsTo.comp hu.mapsTo⟩

variable {M : Canon.MarkedSurface} {F E : Type*} (T : Surface.IdealTriangulation M.punctured F E)

/-- The edges of a triangulation moved by a homeomorphism of the marked surface. -/
theorem coe_image_congr_edgeSet {φ : M.carrier ≃ₜ M.carrier} {g : M.punctured ≃ₜ M.punctured}
    (hg : ∀ x : M.punctured, φ x = g x) (e : E) :
    Subtype.val '' (T.congr g).edgeSet e = φ '' (Subtype.val '' T.edgeSet e) := by
  rw [T.congr_edgeSet, image_image, image_image]
  exact image_congr fun x _ => (hg x).symm

/-- **One edge.**  An edge that is two sides can be moved onto a smooth arc by an isotopy of the
surface that fixes all other edges. -/
theorem exists_smooth_edge {P Q : F × Fin 3} (hne : P ≠ Q)
    (hs : T.side P.1 P.2 = T.side Q.1 Q.2) :
    ∃ φ : M.carrier ≃ₜ M.carrier, Canon.MarkedSurface.IsIsotopicToId φ ∧
      (∀ e, e ≠ T.side P.1 P.2 → ∀ x ∈ T.edgeSet e, φ x = x) ∧
      ∃ a : Canon.IdealArc M, a.inner = φ '' (Subtype.val '' T.edgeSet (T.side P.1 P.2)) := by
  obtain ⟨τ, hτc, hτS, hτm, hτ, hd⟩ := Canon.exists_disc_reparametrisation
    ((continuousOn_lens hne hs).mono ball_subset_closedBall)
    ((injOn_lens hne hs).mono ball_subset_lensDomain) (mapsTo_lens hne hs)
  have hu := isDiscArc_diameter
  have hv := isDiscArc_comp hu hτc hτS hτ
  have hs0 := mem_sphere_zero_iff_norm.2 hu.norm_zero
  have hs1 := mem_sphere_zero_iff_norm.2 hu.norm_one
  obtain ⟨φ, hφ, hfix, hmove⟩ := (lensChart T P Q hne hs).exists_isotopy hu hv
    (hτS _ hs0).symm (hτS _ hs1).symm
  refine ⟨φ, hφ, fun e he x hx => hfix _ ?_, ?_⟩
  · rintro ⟨z, hz, h⟩
    exact he (eq_of_lens_mem_edgeSet hne hs (ball_subset_lensDomain hz) hx h)
  have hend : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ lensDomain → lens T P Q (τ z) ∈ M.marked :=
    fun z hz h => by
      rw [hτS z hz]
      exact lens_mem_marked (sphere_subset_closedBall hz) h
  have hw : ∀ s, HasDerivAt diameter 2 s := fun s => by
    have : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 : ℝ) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
    exact_mod_cast this.ofReal_comp
  have hws : ContDiff ℝ ∞ diameter := by
    have : ContDiff ℝ ∞ fun s : ℝ => 2 * s - 1 := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp this
  refine ⟨{
    toFun := fun s => lens T P Q (τ (diameter s))
    continuousOn := (continuousOn_lens hne hs).comp hv.continuousOn (mapsTo_closedBall hv)
    zero_mem := hend _ hs0 fun h => by simpa [diameter] using h.2
    one_mem := hend _ hs1 fun h => by
      have := h.2
      norm_num [diameter] at this
    injOn := ((injOn_lens hne hs).mono ball_subset_lensDomain).comp
      (hv.injOn.mono Ioo_subset_Icc_self) hv.mapsTo
    notMem_marked := fun s hs => lens_notMem_marked (ball_subset_lensDomain (hv.mapsTo hs))
    contMDiffOn := fun s hs => ((hd _ (hu.mapsTo hs)).contMDiffAt.comp s
      hws.contMDiff.contMDiffAt).contMDiffWithinAt
    immersion := fun s hs' => by
      have hD := hd _ (hu.mapsTo hs')
      have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) diameter s _ :=
        (hw s).hasFDerivAt.hasMFDerivAt
      have h2 := (hD.mdifferentiableAt (by simp)).hasMFDerivAt.comp s h1
      have h3 : mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun s => lens T P Q (τ (diameter s))) s (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (lens T P Q ∘ τ) (diameter s) ((1 : ℝ) • (2 : ℂ)) := by
        exact congrArg (fun L => L (1 : ℝ)) h2.mfderiv
      rw [h3]
      intro h
      have := (hD.mfderivToContinuousLinearEquiv (by simp)).injective (h.trans (map_zero _).symm)
      exact two_ne_zero (α := ℂ) ((one_smul ℝ (2 : ℂ)).symm.trans this)
    interior_or_boundary := .inl ((mapsTo_lens hne hs).comp hv.mapsTo) }, ?_⟩
  rw [← image_lens (Q := Q), image_image]
  exact image_congr fun s hs' => (hmove s (Ioo_subset_Icc_self hs')).symm

/-- A boundary edge, however parametrised, is an ideal arc. -/
theorem exists_idealArc_of_isBoundaryEdge {e : E} (he : T.IsBoundaryEdge e) :
    ∃ a : Canon.IdealArc M, a.inner = Subtype.val '' T.edgeSet e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  have himg : (fun s => T.markedFace f (planeSide k s)) '' Ioo 0 1 =
      Subtype.val '' T.edgeSet (T.side f k) := by
    rw [← T.markedFace_image_side, ← image_planeSide, image_image]
  have hc : Continuous (planeSide k) := by unfold planeSide; fun_prop
  have hmem : MapsTo (planeSide k) (Icc 0 1) Canon.stdTriangle := fun s hs => by
    rw [mem_stdTriangle_iff, planeToTriangle_planeSide]
    intro i
    fin_cases k <;> fin_cases i <;> simp [sideAt] <;> linarith [hs.1, hs.2]
  obtain ⟨a, ha, -⟩ := Canon.MarkedSurface.exists_idealArc_of_boundary_path
    (γ := fun s => T.markedFace f (planeSide k s))
    ((T.continuousOn_markedFace f).comp hc.continuousOn hmem)
    (by
      show T.markedFace f (planeSide k 0) ∈ _
      rw [show planeSide k 0 = Canon.stdTriangleVertex k by simp [planeSide], T.markedFace_vertex]
      exact T.markedCorner_mem _)
    (by
      show T.markedFace f (planeSide k 1) ∈ _
      rw [show planeSide k 1 = Canon.stdTriangleVertex (k + 1) by simp [planeSide],
        T.markedFace_vertex]
      exact T.markedCorner_mem _)
    ((T.injOn_markedFace_side f k).comp (planeSide_injective k).injOn
      (mapsTo_iff_image_subset.2 (image_planeSide k).le))
    (by
      rw [mapsTo_iff_image_subset, himg]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(T.forall_coe_mem_boundary_iff _).2 he x hx, x.2⟩)
  exact ⟨a, ha.trans himg⟩

/-- **All edges.**  Every triangulation of the punctured surface can be moved by an isotopy of the
surface to one whose edges are smooth arcs. -/
theorem exists_smooth_edges : ∃ φ : M.carrier ≃ₜ M.carrier,
    Canon.MarkedSurface.IsIsotopicToId φ ∧
      ∀ e, ∃ a : Canon.IdealArc M, a.inner = φ '' (Subtype.val '' T.edgeSet e) := by
  classical
  have hE := T.finite_edges
  have key : ∀ s : Set E, (∀ e ∈ s, ¬T.IsBoundaryEdge e) → ∃ φ : M.carrier ≃ₜ M.carrier,
      Canon.MarkedSurface.IsIsotopicToId φ ∧
        ∀ e ∈ s, ∃ a : Canon.IdealArc M, a.inner = φ '' (Subtype.val '' T.edgeSet e) := by
    intro s
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨Homeomorph.refl _, .refl, fun e he => he.elim⟩
    | @insert e s hes _ ih =>
      intro h
      obtain ⟨φ, hφ, hs⟩ := ih fun e he => h e (mem_insert_of_mem _ he)
      obtain ⟨g, hg⟩ := SharedLemmasB.TriangulationIsotopy.exists_restrict hφ
      have hgT := coe_image_congr_edgeSet T hg
      obtain ⟨P, Q, hne, hP, hQ⟩ : ∃ P Q : F × Fin 3, P ≠ Q ∧ T.side P.1 P.2 = e ∧
          T.side Q.1 Q.2 = e := by
        have h1 := (T.ncard_sides e).2 (h e (mem_insert _ _))
        obtain ⟨P, Q, hne, h2⟩ := ncard_eq_two.1 h1
        have hP : P ∈ {p : F × Fin 3 | T.side p.1 p.2 = e} := h2 ▸ mem_insert _ _
        have hQ : Q ∈ {p : F × Fin 3 | T.side p.1 p.2 = e} := h2 ▸ mem_insert_of_mem _ rfl
        exact ⟨P, Q, hne, hP, hQ⟩
      obtain ⟨ψ, hψ, hfix, a, ha⟩ := exists_smooth_edge (T.congr g) hne (hP.trans hQ.symm)
      refine ⟨φ.trans ψ, hφ.trans hψ, ?_⟩
      have himg : ∀ e, φ.trans ψ '' (Subtype.val '' T.edgeSet e) =
          ψ '' (Subtype.val '' (T.congr g).edgeSet e) := fun e => by
        rw [hgT, ← image_comp ψ φ]
        rfl
      rintro e' (rfl | he')
      · exact ⟨a, ha.trans (by rw [himg]; exact congrArg _ (congrArg _ (congrArg _ hP)))⟩
      · obtain ⟨b, hb⟩ := hs e' he'
        refine ⟨b, ?_⟩
        rw [himg, hb, ← hgT]
        have hne' : e' ≠ (T.congr g).side P.1 P.2 := fun h => hes (hP ▸ h ▸ he')
        rw [image_image]
        exact image_congr fun x hx => (hfix e' hne' x hx).symm
  obtain ⟨φ, hφ, h⟩ := key {e | ¬T.IsBoundaryEdge e} fun e he => he
  refine ⟨φ, hφ, fun e => ?_⟩
  by_cases he : T.IsBoundaryEdge e
  · obtain ⟨g, hg⟩ := SharedLemmasB.TriangulationIsotopy.exists_restrict hφ
    obtain ⟨a, ha⟩ := exists_idealArc_of_isBoundaryEdge (T.congr g) (e := e) he
    exact ⟨a, ha.trans (coe_image_congr_edgeSet T hg e)⟩
  · exact h e he

/-- A triangulation of the punctured surface whose edges are smooth arcs has the edges of an ideal
triangulation of the marked surface, numbered in any way. -/
theorem exists_inner_eq {m : ℕ} (eE : Fin m ≃ E)
    (h : ∀ e, ∃ a : Canon.IdealArc M, a.inner = Subtype.val '' T.edgeSet e) :
    ∃ (U : Canon.IdealTriangulation M) (hm : U.numEdges = m),
      ∀ i, (U.edge i).inner = Subtype.val '' T.edgeSet (eE (Fin.cast hm i)) := by
  classical
  have hF := T.finite_faces
  have := Fintype.ofFinite F
  let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  choose a ha using fun i => h (eE i)
  have hface : ∀ (f : F) {z}, z ∈ Canon.stdTriangleInterior →
      ∃ x : idealTriangle, T.markedFace f z = (T.faceMap f x : M.carrier) ∧
        ∀ i, 0 < (x : Fin 3 → ℝ) i := fun f z hz =>
    ⟨⟨_, planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hz)⟩,
      T.markedFace_of_mem f _, mem_stdTriangleInterior_iff.1 hz⟩
  have hef : ∀ (e : E) (f : F), Disjoint (Subtype.val '' T.edgeSet e)
      (T.markedFace f '' Canon.stdTriangleInterior) := fun e f => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, h⟩
    obtain ⟨y, hy, hpos⟩ := hface f hz
    rw [hy] at h
    exact T.faceMap_notMem_edgeSet_of_pos hpos e (Subtype.val_injective h ▸ hx)
  have hcard : ∀ i, {p : Fin (Fintype.card F) × Fin 3 | eE.symm (T.side (eF p.1) p.2) = i}.ncard =
      {p : F × Fin 3 | T.side p.1 p.2 = eE i}.ncard := fun i => by
    rw [← Set.ncard_image_of_injective _ ((eF.prodCongr (Equiv.refl (Fin 3))).injective)]
    congr 1
    ext ⟨f, k⟩
    simp [Equiv.symm_apply_eq, Prod.ext_iff]
    exact ⟨fun ⟨f', h, h'⟩ => h' ▸ h, fun h => ⟨eF.symm f, by simp [h], eF.apply_symm_apply f⟩⟩
  obtain ⟨U, hm, hU⟩ := Canon.exists_idealTriangulation_of_topFaces a
    (fun f k => eE.symm (T.side (eF f) k)) (fun f => T.markedFace (eF f))
    (fun f => T.continuousOn_markedFace _)
    (fun f z hz w hw h => (T.eq_of_markedFace_eq hz
      (planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hw)) h).2)
    (fun f z hz => by
      obtain ⟨x, hx, hpos⟩ := hface (eF f) hz
      refine ⟨?_, hx ▸ (T.faceMap _ x).2⟩
      show T.markedFace (eF f) z ∈ (𝓡∂ 2).interior M.carrier
      rw [hx]
      by_contra hn
      have hb : ((T.faceMap (eF f) x : M.punctured) : M.carrier) ∈
          (𝓡∂ 2).boundary M.carrier := by
        rwa [← ModelWithCorners.compl_interior]
      obtain ⟨e, -, he⟩ := (T.coe_mem_boundary_iff _).1 hb
      exact T.faceMap_notMem_edgeSet_of_pos hpos e he)
    (fun f k => by
      show BijOn _ _ (a (eE.symm (T.side (eF f) k))).inner
      rw [ha, eE.apply_symm_apply, ← T.markedFace_image_side]
      exact (T.injOn_markedFace_side (eF f) k).bijOn_image)
    (fun i j hij => by
      show Disjoint (a i).inner (a j).inner
      rw [ha, ha]
      exact (T.edgeSet_disjoint (eE.injective.ne hij)).image Subtype.val_injective.injOn
        (subset_univ _) (subset_univ _))
    (fun f g hfg => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hfg (eF.injective (T.eq_of_markedFace_eq hz
        (planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hw)) h.symm).1))
    (fun i f => ha i ▸ hef _ _)
    (fun x => by
      by_cases hx : x ∈ M.marked
      · exact Or.inl hx
      obtain ⟨f, y, hy⟩ := T.exists_faceMap_eq ⟨x, hx⟩
      by_cases hpos : ∀ i, 0 < (y : Fin 3 → ℝ) i
      · refine Or.inr (Or.inr ⟨eF.symm f, planePoint y, ?_, ?_⟩)
        · exact mem_stdTriangleInterior_iff.2 (planeToTriangle_planePoint y.2.1 ▸ hpos)
        · have hp := planeToTriangle_planePoint y.2.1
          rw [eF.apply_symm_apply, T.markedFace_of_mem f (hp ▸ y.2)]
          rw [show (⟨planeToTriangle (planePoint y), hp ▸ y.2⟩ : idealTriangle) = y from
            Subtype.ext hp, hy]
      · push Not at hpos
        obtain ⟨i, hi⟩ := hpos
        obtain ⟨k, hk⟩ := exists_side_of_eq_zero (le_antisymm hi (idealTriangle_nonneg y.2 i))
        refine Or.inr (Or.inl ⟨eE.symm (T.side f k), ?_⟩)
        rw [ha, eE.apply_symm_apply]
        exact ⟨⟨x, hx⟩, ⟨f, k, y, rfl, hk, hy⟩, rfl⟩)
    (fun i h => (hcard i).trans ((T.ncard_sides _).1 ((T.forall_coe_mem_boundary_iff _).1
      fun x hx => h ((ha i).symm ▸ mem_image_of_mem _ hx))))
    (fun i h => (hcard i).trans ((T.ncard_sides _).2 fun hb => by
      obtain ⟨x, hx⟩ := T.edgeSet_nonempty (eE i)
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h ((ha i).symm ▸ mem_image_of_mem _ hx)) ((T.forall_coe_mem_boundary_iff _).2 hb x hx)))
  exact ⟨U, hm, fun i => by rw [hU, ha]⟩

/-- **Smoothing.**  Every triangulation of the punctured surface by glued ideal triangles is
isotopic to the one given by an ideal triangulation of the marked surface, whose edges may be
numbered in any way. -/
theorem exists_isIsotopic_toOfficial {m : ℕ} (σ : E ≃ Fin m) :
    ∃ (U : Canon.IdealTriangulation M) (hm : m = U.numEdges),
      T.IsIsotopic (toOfficial U) (σ.trans (finCongr hm)) := by
  obtain ⟨φ, hφ, h⟩ := exists_smooth_edges T
  obtain ⟨g, hg⟩ := SharedLemmasB.TriangulationIsotopy.exists_restrict hφ
  obtain ⟨U, hm, hU⟩ := exists_inner_eq (T.congr g) σ.symm fun e => by
    rw [coe_image_congr_edgeSet T hg]
    exact h e
  refine ⟨U, hm.symm, g, SharedLemmasB.TriangulationIsotopy.isotopicB_refl_iff.2 ⟨φ, hφ, hg⟩,
    fun e => Subtype.val_injective.image_injective ?_⟩
  rw [image_edgeSet_toOfficial, hU, T.congr_edgeSet]
  congr 3
  exact (σ.symm_apply_apply e).symm

end Published2.Links.IdealTriangulation
