/-
A marking of the closed sphere with one cut.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.FurtherTheory.GraphMarking.OfCharts
import Canon.Lemmas.FurtherTheory.GraphMarking.WithoutCuts
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.StandardSmooth

/-!
# A marking of the closed sphere with one cut

The equator cuts the sphere into two discs, each of which carries a star with one leg.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_discChart`: a disc bounded by a cut is a piece.
* `FurtherTheorems.MaximalMarkings.exists_marking_sphere`: the marking.
* `FurtherTheorems.MaximalMarkings.nonempty_eSurface_standard`: closed surfaces are e-surfaces.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface.Planar Topology FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A disc bounded by a cut is a piece.** -/
theorem exists_discChart (X : ESurface I S) {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {C : Set (Set S)}
    {V : Set S} (hC : ψ '' sphere 0 1 ∈ C) (hr : ψ '' ball 0 1 ⊆ region I C)
    (hV : ψ (-Complex.I) ∈ V) :
    ∃ φ, IsPieceChart X C V 1 ∅ φ ∧ φ '' openHoledDisc 1 ∅ = ψ '' ball 0 1 := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  have ho : openHoledDisc 1 ∅ = ball 0 1 := by simp [openHoledDisc]
  have key : ∀ {φ : ℂ → S}, IsOpenEmbedding φ → PreservesOrientationAt X.orientation φ 0 →
      φ '' ball 0 1 = ψ '' ball 0 1 → φ '' sphere 0 1 = ψ '' sphere 0 1 →
        φ (-Complex.I) = ψ (-Complex.I) → IsPieceChart X C V 1 ∅ φ := by
    intro φ hφ hφo hb hs hv
    refine isPieceChart_of_circles X one_pos (by simp) (by simp) hφ.continuous.continuousOn
      hφ.injective.injOn ((ho ▸ (convex_ball 0 1).isPreconnected).image φ
        hφ.continuous.continuousOn) (by rwa [ho, hb]) (fun c hc hn => absurd hc hn)
      (ho ▸ mem_ball_self one_pos) hφo ?_ ?_ sdiff_subset
    · rintro _ (rfl | ⟨z, hz, rfl⟩)
      · exact ⟨hφ.injective.injOn, .inl (hs ▸ hC)⟩
      · simp at hz
    · rintro _ (rfl | ⟨z, hz, rfl⟩)
      · simpa [hv] using hV
      · simp at hz
  rcases BordismPresentation.preservesOrientationAt_or_conj X.finrank_eq_two X.orientation
    isOpen_univ hψ.continuous.continuousOn hψ.injective.injOn (mem_univ 0) with h | h
  · exact ⟨ψ, key hψ h rfl rfl rfl, by rw [ho]⟩
  · let ρ : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (.neg ℝ)
    have hb : ρ '' ball 0 1 = ball 0 1 := by rw [ρ.image_ball, map_zero]
    have hn : IsOrientationPreservingAt (fun w : ℂ => -w) 0 :=
      Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_id _).neg (by norm_num)
        (.of_forall fun _ => continuous_neg.continuousAt)
    have hρ : PreservesOrientationAt X.orientation (ψ ∘ ρ) 0 := by
      have h : PreservesOrientationAt X.orientation (ψ ∘ conj) (-0) := by simpa using h
      exact (h.comp_right hn).congr (.of_forall fun w => by simp [ρ])
    exact ⟨ψ ∘ ρ, key (hψ.comp ρ.toHomeomorph.isOpenEmbedding) hρ (by rw [image_comp, hb])
      (by rw [image_comp, ρ.image_sphere, map_zero]) (by simp [ρ]), by rw [ho, image_comp, hb]⟩

/-- **The closed sphere has a marking with one cut**, the pieces of which are discs. -/
theorem exists_marking_sphere (X : ESurface I S) (hS : IsOfType S 0 0 0) :
    ∃ M : Marking X, M.curves.ncard = 1 ∧ ∀ U, IsCutComponent I M.curves U →
      ∃ φ, IsPieceChart X M.curves (M.points ∪ X.markedPoints) 1 ∅ φ ∧
        φ '' openHoledDisc 1 ∅ = U := by
  obtain ⟨f⟩ := nonempty_homeomorph_standard hS
  let L := Complex.orthonormalBasisOneI.repr
  let ψ : ℂ → S := f.symm ∘ stereoPlane ∘ L
  let ψ' : ℂ → S := f.symm ∘ stereoUpper ∘ L
  have hψ : IsOpenEmbedding ψ := f.symm.isOpenEmbedding.comp
    (isOpenEmbedding_stereoPlane.comp L.toHomeomorph.isOpenEmbedding)
  have hψ' : IsOpenEmbedding ψ' := f.symm.isOpenEmbedding.comp
    (isOpenEmbedding_stereoUpper.comp L.toHomeomorph.isOpenEmbedding)
  have he : EqOn ψ ψ' (sphere 0 1) := fun z hz => by
    refine congrArg f.symm (Subtype.ext ?_)
    have h : (stereoPlane (L z) : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      simp [stereoPlane, stereo, mem_sphere_zero_iff_norm.1 hz]
    show _ = point₃ _ _ (-(stereoPlane (L z) : EuclideanSpace ℝ (Fin 3)) 2)
    rw [h, neg_zero, ← h]
    exact (point₃_eta _).symm
  have hcov : ∀ x, x ∈ ψ '' ball 0 1 ∨ x ∈ ψ' '' ball 0 1 ∨ x ∈ ψ '' sphere 0 1 := fun x => by
    rcases le_or_gt ((f x : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h
    · obtain ⟨v, hv, e⟩ := image_stereoPlane_closedBall.superset h
      have e : ψ (L.symm v) = x := by simp [ψ, e]
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hv | hv
      · exact .inl ⟨_, by simpa using hv, e⟩
      · exact .inr (.inr ⟨_, by simpa using hv, e⟩)
    · obtain ⟨v, hv, e⟩ := image_stereoUpper_ball.superset h
      exact .inr (.inl ⟨L.symm v, by simpa using hv, by simp [ψ', e]⟩)
  have hb : I.boundary S = ∅ :=
    (boundary_eq_empty_iff I X.finrank_eq_two).2 fun x => hS.isPlanarAt_of_closed x
  have hr : ∀ {U : Set S}, Disjoint U (ψ '' sphere 0 1) → U ⊆ region I {ψ '' sphere 0 1} :=
    fun h x hx => mem_region.2 ⟨hb ▸ notMem_empty x, by simpa using disjoint_left.1 h hx⟩
  obtain ⟨φ, hφ, hφb⟩ := exists_discChart X hψ (C := {ψ '' sphere 0 1})
    (V := {ψ (-Complex.I)} ∪ X.markedPoints) rfl
    (hr ((disjoint_image_iff hψ.injective).2 sphere_disjoint_ball.symm)) (.inl rfl)
  obtain ⟨φ', hφ', hφb'⟩ := exists_discChart X hψ' (C := {ψ '' sphere 0 1})
    (V := {ψ (-Complex.I)} ∪ X.markedPoints) he.image_eq.symm
    (hr (he.image_eq ▸ (disjoint_image_iff hψ'.injective).2 sphere_disjoint_ball.symm))
    (.inl (he (by simp)).symm)
  have hch : ∀ x ∈ region I {ψ '' sphere 0 1}, ∃ φ, IsPieceChart X {ψ '' sphere 0 1}
      ({ψ (-Complex.I)} ∪ X.markedPoints) 1 ∅ φ ∧ x ∈ φ '' openHoledDisc 1 ∅ := fun x hx => by
    rcases hcov x with h | h | h
    · exact ⟨φ, hφ, hφb ▸ h⟩
    · exact ⟨φ', hφ', hφb' ▸ h⟩
    · exact absurd h ((mem_region.1 hx).2 _ rfl)
  have hG : IsStandardGraph 1 ∅ _ _ := ⟨by simp, by simp, -(3 / 4 : ℝ) * Complex.I, by
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I]
    norm_num, by simp; norm_num, rfl, rfl⟩
  have hp : ψ (-Complex.I) ∈ ψ '' sphere 0 1 := mem_image_of_mem ψ (by simp)
  obtain ⟨M, hM, hMp⟩ := Marking.exists_of_charts (X := X) (𝒢 := IsStandardGraph)
    (C := {ψ '' sphere 0 1}) (P := {ψ (-Complex.I)}) (finite_singleton _)
    (by rintro _ rfl; exact (isSimpleClosedCurve_sphere 0 one_pos).image hψ.isEmbedding)
    (pairwise_singleton _ _) (fun c _ => hb ▸ disjoint_empty c) (by simpa using hp)
    (by rintro _ rfl; exact ⟨_, ⟨rfl, hp⟩, fun q hq => hq.1⟩)
    fun x hx => by
      obtain ⟨φ, hφ, hxφ⟩ := hch x hx
      exact ⟨1, ∅, _, _, φ, hG, hG.ncard_eq.2.2, fun A hA => hG.edge hA, hφ, hxφ⟩
  refine ⟨M, by rw [hM, ncard_singleton], ?_⟩
  rw [hM, hMp]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨φ, hφ, hxφ⟩ := hch x hx
  obtain ⟨y, -, e⟩ := id hφ.2.2.1
  exact ⟨φ, hφ, e.trans (connectedComponentIn_eq (e ▸ hxφ))⟩

/-- **The standard closed surfaces are e-surfaces**, without marked points. -/
theorem nonempty_eSurface_standard (g : ℕ) : Nonempty (ESurface (𝓡 2) (standard g)) :=
  ⟨{ orientation := standardOrientation g
     finrank_eq_two := by simp
     t2Space := inferInstance
     compactSpace := isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
     markedPoints := ∅
     markedPoints_subset := empty_subset _
     existsUnique_markedPoint := fun x hx => absurd hx (boundary_standard g ▸ notMem_empty x) }⟩

end FurtherTheorems.MaximalMarkings
