/-
Retractions of collars that are homotopic to the identity relative to the boundary.
-/
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.CollarPushRel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.CollarPush
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport

/-!
# The retraction of a raised boundary, relative to the boundary

The realisation of a triangulated 3-manifold is carried onto the one raised over the boundary, and
forgetting the height is then a map of the manifold which is homotopic to the identity relative to
the boundary.

## Main results

* `FieldTheoryResults.HQFTComparison.exists_relRetraction`: the bijections and the homotopy.
-/

open Set Function Topology AbstractSimplicialComplex
open Geometry (SimplicialComplex)
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary IsPiecewiseAffineBijOn plBoundary)
open Canon.Ends (raised IsHeight)
open FieldTheoryResults.Orbifold (boundaryCoords raisedSet mem_raisedSet coe_mem_boundaryCoords)
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.HQFTComparison

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {B : Set X}

open Classical in
/-- **The retraction of a small collar.**  Raised by a small constant over the boundary the
realisation is piecewise affinely the same, the top going to the boundary, and forgetting the
height is homotopic to the identity relative to the boundary. -/
theorem exists_relRetraction [Nonempty X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hB : B = manifoldBoundary 3 X) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (g : (Fin T.numVertices → ℝ) × ℝ → Fin T.numVertices → ℝ)
        (G : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) × ℝ) (k : C(X, X)),
      IsPiecewiseAffineBijOn g (raisedSet T B ε) T.complex.stdRealization ∧
        IsPiecewiseAffineBijOn G T.complex.stdRealization (raisedSet T B ε) ∧
        InvOn G g (raisedSet T B ε) T.complex.stdRealization ∧
        (∀ z ∈ boundaryCoords T B, g (z, ε) = z) ∧
        (∀ y v : T.complex.stdRealization, (G y.1).1 = v.1 →
          k (T.toHomeomorph y) = T.toHomeomorph v) ∧
        k.HomotopicRel (ContinuousMap.id X) B := by
  have := T.complex.compactSpace_realization
  have : CompactSpace X := T.toHomeomorph.compactSpace
  set K : SimplicialComplex ℝ (Fin T.numVertices → ℝ) :=
    (⟨T.numVertices, T.complex, T.toHomeomorph⟩ : Canon.Triangulation X).geometricComplex
  have hK : K.faces.Finite := Canon.Triangulation.finite_faces_geometricComplex _
  have hsp : K.space = T.complex.stdRealization := Canon.Triangulation.space_geometricComplex _
  let h : X ≃ₜ K.space := T.toHomeomorph.symm.trans (Homeomorph.setCongr hsp.symm)
  have hKpl : Canon.IsPLManifoldSet 3 K.space :=
    Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK (hX.of_homeomorph h)
  have hbd : boundaryCoords T B ⊆ plBoundary 3 K.space := by
    rintro _ ⟨y, hy, rfl⟩
    have e : (h (T.toHomeomorph y)).1 = y.1 :=
      congrArg Subtype.val (T.toHomeomorph.symm_apply_apply y)
    rw [← e, Canon.mem_plBoundary_iff_mem_manifoldBoundary hKpl, ← Canon.image_manifoldBoundary h,
      h.injective.mem_set_image, ← hB]
    exact hy
  have hbd' : plBoundary 3 K.space ⊆ boundaryCoords T B := fun z hz => by
    obtain ⟨x, hx⟩ := h.surjective ⟨z, hz.1⟩
    refine ⟨T.toHomeomorph.symm x, ?_, congrArg Subtype.val hx⟩
    show T.toHomeomorph _ ∈ B
    rw [T.toHomeomorph.apply_symm_apply, hB, ← h.injective.mem_set_image,
      Canon.image_manifoldBoundary h, ← Canon.mem_plBoundary_iff_mem_manifoldBoundary hKpl, hx]
    exact hz
  have hBc : IsCompact (boundaryCoords T B) := by
    rw [subset_antisymm hbd hbd', Canon.GluingSpines.plBoundary_eq_space_boundary hK hKpl]
    exact (hK.subset fun s hs => hs.1).isCompact_biUnion
      fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  -- the manifold reached from a neighbourhood of the realisation
  let f : (Fin T.numVertices → ℝ) → X := fun y =>
    if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩ else Classical.arbitrary X
  have hf : ContinuousOn f T.complex.stdRealization := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine T.toHomeomorph.continuous.congr fun y => ?_
    simp only [f, Set.domRestrict_apply, dif_pos y.2]
  obtain ⟨U, r, hU, hTU, hr, hrf⟩ := exists_openExtension hX
    (isCompact_iff_compactSpace.2 T.complex.compactSpace_realization).isClosed hf
  have hrT : ∀ y : T.complex.stdRealization, r y.1 = T.toHomeomorph y := fun y =>
    (hrf y.2).trans (dif_pos y.2)
  obtain ⟨ε₁, hε₁, hpush⟩ := exists_collarPush_homotopicRel (n := 2) hK hBc hbd hU
    (hsp.le.trans hTU) hr
  obtain ⟨ε₂, hε₂, hsymm⟩ := FieldTheoryResults.Orbifold.exists_collarPush (T := T) hX hB isOpen_univ
    (subset_univ B)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεle => ?_⟩
  have hδ : IsHeight 2 K.space (boundaryCoords T B)
      ((boundaryCoords T B).indicator fun _ => ε) :=
    ⟨fun z => indicator_nonneg (fun _ _ => hε.le) z, fun z hz => indicator_of_notMem hz _,
      (Canon.Ends.isPiecewiseAffineOn_const ε _).congr fun z hz => indicator_of_mem (hbd' hz) _⟩
  obtain ⟨g, hg, htop, hhom⟩ := hpush _ hδ fun z =>
    (indicator_le_self' (fun _ _ => hε.le) z).trans (hεle.trans (min_le_left _ _))
  obtain ⟨-, G₀, -, hG₀, -⟩ := hsymm ε hε (hεle.trans (min_le_right _ _))
  have hrs : raised K.space ((boundaryCoords T B).indicator fun _ => ε) = raisedSet T B ε := by
    rw [hsp]
    rfl
  have hg' : IsPiecewiseAffineBijOn g (raisedSet T B ε) T.complex.stdRealization := by
    rw [← hrs, ← hsp]
    exact hg
  obtain ⟨N, hN, hNinv⟩ := Canon.Ends.exists_symm_space (L := K) hK (f := g ∘ G₀)
    (by rw [hsp]; exact hg'.comp hG₀)
  rw [hsp] at hN hNinv
  set G := G₀ ∘ N
  have hG : IsPiecewiseAffineBijOn G T.complex.stdRealization (raisedSet T B ε) := hG₀.comp hN
  have hinv : InvOn G g (raisedSet T B ε) T.complex.stdRealization := by
    refine ⟨fun p hp => ?_, fun y hy => hNinv.2 hy⟩
    obtain ⟨y, hy, rfl⟩ := hG₀.bijOn.surjOn hp
    exact congrArg G₀ (hNinv.1 hy)
  have htop' : ∀ z ∈ boundaryCoords T B, g (z, ε) = z := fun z hz => by
    simpa [indicator_of_mem hz] using htop z hz
  -- forgetting the height
  let cG : C(X, raised K.space ((boundaryCoords T B).indicator fun _ => ε)) :=
    ⟨fun x => ⟨G (T.toHomeomorph.symm x).1, hrs.ge (hG.bijOn.mapsTo (T.toHomeomorph.symm x).2)⟩,
      ((continuousOn_iff_continuous_domRestrict.1 hG.isPiecewiseAffineOn.1).comp
        T.toHomeomorph.symm.continuous).subtype_mk _⟩
  obtain ⟨hp, hq⟩ := continuous_comp_raised hr (hsp.le.trans hTU) hg.isPiecewiseAffineOn.1
    hg.bijOn.mapsTo
  obtain ⟨H⟩ := hhom ⟨_, hq⟩ ⟨_, hp⟩ (fun _ => rfl) fun _ => rfl
  let k : C(X, X) := (⟨_, hp⟩ : C(_, X)).comp cG
  have hid : ∀ x, r (g (cG x)) = x := fun x => by
    show r (g (G (T.toHomeomorph.symm x).1)) = x
    rw [hinv.2 (T.toHomeomorph.symm x).2, hrT, T.toHomeomorph.apply_symm_apply]
  refine ⟨g, G, k, hg', hG, hinv, htop', fun y v hyv => ?_, ContinuousMap.HomotopicRel.symm ⟨{
    toFun := fun s => H (s.1, cG s.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => (H.apply_zero _).trans (hid x)
    map_one_left := fun x => H.apply_one _
    prop' := fun s x hx => (H.eq_fst s (x := cG x) ?_).trans (hid x) }⟩⟩
  · show r (G (T.toHomeomorph.symm (T.toHomeomorph y)).1).1 = _
    rw [T.toHomeomorph.symm_apply_apply, hyv, hrT]
  · have hy : (T.toHomeomorph.symm x).1 ∈ boundaryCoords T B :=
      coe_mem_boundaryCoords.2 (by rwa [T.toHomeomorph.apply_symm_apply])
    have hm : ((T.toHomeomorph.symm x).1, ε) ∈ raisedSet T B ε :=
      (mem_raisedSet hε.le).2 ⟨(T.toHomeomorph.symm x).2, hε.le, Or.inr ⟨hy, le_rfl⟩⟩
    have e := hinv.1 hm
    rw [htop' _ hy] at e
    show (G _).1 ∈ _ ∧ (G _).2 = indicator _ _ (G _).1
    rw [e, indicator_of_mem hy]
    exact ⟨hy, rfl⟩

end FieldTheoryResults.HQFTComparison
