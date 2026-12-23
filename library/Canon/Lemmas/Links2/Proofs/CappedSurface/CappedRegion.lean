import Canon.Lemmas.Links2.Proofs.Surface.Punctured
import Canon.Lemmas.Surface.PuncturedCompletion
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Region

/-!
# Capped regions as punctured surfaces

`Canon.CappedRegion P R` caps a component `R` of the complement of a simple diagram `P` on a surface
with discs.  The region is then the capped surface without the centres of the discs, so it is a
punctured surface in the official sense.  On a closed connected oriented surface all presentations
of the region as a punctured surface come from such cappings.

* `exists_isPuncturedSurface`: a capping presents the region as a punctured surface.
* `exists_isPuncturedSurface_iff`: all its presentations are cappings.
-/

open Canon Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.CappedRegion

/-- A closed connected oriented surface is of some genus. -/
theorem exists_isOfType (W : ClosedOrientedManifold 2) [ConnectedSpace W.carrier] :
    ∃ g, Surface.IsOfType W.carrier g 0 0 := by
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  obtain ⟨g, b, h, -⟩ := (isOrientableManifold_of_manifoldOrientation
    W.orientation).exists_isSurfaceOfType x
  have : IsEmpty (manifoldBoundary 2 W.carrier) := ⟨fun y => y.2 <| by
    rw [manifoldInterior_eq_univ_of_chartedSpace]
    exact mem_univ _⟩
  obtain ⟨e⟩ := h.boundaryComponents
  have : IsEmpty (Fin b) := ⟨fun i => (ConnectedComponents.surjective_coe (e.symm i)).elim
    fun y _ => isEmptyElim y⟩
  obtain rfl : b = 0 := by rwa [← not_nonempty_iff, ← Fin.pos_iff_nonempty, not_lt,
    Nat.le_zero] at this
  exact ⟨g, Surface.isOfType_of_isSurfaceOfType h⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : SimpleDiagram (𝓡 2) F} {R : Set F}

/-- **A capped region is a punctured surface**: the region lies in the capped surface as the
complement of the centres of the discs, and this presents it officially as a closed surface without
as many points as there are discs.  This holds for all cappings. -/
theorem exists_isPuncturedSurface (C : CappedRegion P R) :
    ∃ (g : ℕ) (ι : R → C.surface.carrier), Surface.IsPuncturedSurface ι g C.numEnds ∧
      ∀ x, C.toRegion (ι x) = x ∧ ∀ k, ι x ≠ C.chart k 0 := by
  have := C.connectedSpace
  obtain ⟨g, hg⟩ := exists_isOfType C.surface
  set K := range fun k => C.chart k 0
  have hK : IsOpen Kᶜ := (finite_range _).isClosed.isOpen_compl
  have h1 : IsOpenEmbedding (C.toRegion ∘ (Subtype.val : ↥Kᶜ → C.surface.carrier)) := by
    refine (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (IsLocalHomeomorphOn.comp (t := Kᶜ)
      (IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 2) (J := 𝓡 2) (n := ∞) fun w => ?_)
      hK.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun w _ => w.2)).isOpenEmbedding_of_injective C.injOn_toRegion.injective
    exact C.isLocalDiffeomorphAt_toRegion w fun k hk => w.2 ⟨k, hk.symm⟩
  have h2 : range (C.toRegion ∘ (Subtype.val : ↥Kᶜ → C.surface.carrier)) = R := by
    rw [range_comp, Subtype.range_coe, C.image_toRegion]
  let e : R ≃ₜ ↥Kᶜ := (Homeomorph.setCongr h2.symm).trans h1.toHomeomorph.symm
  have h3 : range (Subtype.val ∘ e) = Kᶜ := by rw [e.surjective.range_comp, Subtype.range_coe]
  refine ⟨g, Subtype.val ∘ e, ⟨hg, hK.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, ?_⟩,
    fun x => ⟨?_, fun k hk => (e x).2 ⟨k, hk.symm⟩⟩⟩
  · rw [h3, compl_compl]
    exact finite_range _
  · have h4 : Function.Injective fun k => C.chart k 0 := fun k l h => by_contra fun hkl =>
      disjoint_left.1 (C.disjoint_chart hkl) (mem_range_self 0) ⟨0, h.symm⟩
    rw [h3, compl_compl, show K = (fun k => C.chart k 0) '' univ from image_univ.symm,
      ncard_image_of_injective _ h4, ncard_univ, Nat.card_fin]
  · exact congrArg Subtype.val (h1.toHomeomorph.apply_symm_apply (Homeomorph.setCongr h2.symm x))

/-- **The presentations of a region as a punctured surface are its cappings**: let `R` be a
component of the complement of a simple diagram, with at least one curve, on a closed connected
oriented surface.  A map of `R` to a space `T` presents `R` officially as a closed surface without
`p` points if and only if some capping of `R` with `p` discs is homeomorphic to `T` over `R`. -/
theorem exists_isPuncturedSurface_iff [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F]
    [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F) (hP : 0 < P.numComponents) {x : F}
    (hx : x ∉ P.support) {T : Type*} [TopologicalSpace T]
    (ι : connectedComponentIn P.supportᶜ x → T) (p : ℕ) :
    (∃ g, Surface.IsPuncturedSurface ι g p) ↔
      ∃ (C : CappedRegion P (connectedComponentIn P.supportᶜ x)) (h : C.surface.carrier ≃ₜ T),
        C.numEnds = p ∧ ∀ y, ∃ w, h w = ι y ∧ C.toRegion w = y ∧ ∀ k, w ≠ C.chart k 0 := by
  constructor
  · rintro ⟨g, hι⟩
    obtain ⟨C⟩ := P.nonempty_cappedRegion o hP hx
    obtain ⟨g', j, hj, hj'⟩ := exists_isPuncturedSurface C
    obtain ⟨H, hH⟩ := hι.exists_homeomorph_completion hj.2.1 hj.2.2.1 fun w _ =>
      ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) w).transHomeomorph
        Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, mem_chart_source _ w⟩
    refine ⟨C, H, ?_, fun y => ⟨j y, congrFun hH y, hj' y⟩⟩
    rw [← hj.2.2.2, ← hι.2.2.2, ← hH, range_comp, ← image_compl_eq H.bijective,
      ncard_image_of_injective _ H.injective]
  · rintro ⟨C, h, rfl, hC⟩
    obtain ⟨g, j, hj, hj'⟩ := exists_isPuncturedSurface C
    have hι : ι = h ∘ j := funext fun y => by
      obtain ⟨w, hw, hwy, hwk⟩ := hC y
      rw [← hw, Function.comp_apply, C.injOn_toRegion (fun ⟨k, hk⟩ => hwk k hk.symm)
        (fun ⟨k, hk⟩ => (hj' y).2 k hk.symm) (hwy.trans (hj' y).1.symm)]
    have hr : (range ι)ᶜ = h '' (range j)ᶜ := by
      rw [hι, range_comp, image_compl_eq h.bijective]
    refine ⟨g, hj.1.of_homeomorph h, hι ▸ h.isOpenEmbedding.comp hj.2.1, ?_, ?_⟩
    · exact hr ▸ hj.2.2.1.image h
    · rw [hr, ncard_image_of_injective _ h.injective, hj.2.2.2]

end Published2.Links.CappedRegion
