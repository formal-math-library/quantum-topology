/-
The infinite cyclic cover of the complement of a double, cut along the cover of the equator.
-/
import Canon.Lemmas.FoxMilnor.DoubleCollar
import Canon.Lemmas.Covering.PullbackPieces

/-!
# Symmetric covers of the complement of a double

Let `D` be a closed nonempty subset of the closed unit ball of `ℝⁿ`, and let `p₀` be a quotient
covering map, for an action of the integers, onto the complement of the double of `D` in the
unit sphere of `ℝⁿ⁺¹`.  Pulling `p₀` back along the squeezed folding retraction gives a covering
of the complement on which the reflection in the equator lifts; the lift exchanges the parts over
the upper and lower pieces, and these meet in a set homotopy equivalent to the restriction of
`p₀` to the equator.
-/

open Metric Set TopManifold

namespace FoxMilnor

variable {n : ℕ} {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}

/-- **The symmetric cover of the complement of a double.**  Let `p₀ : E₀ → Sⁿ ∖ double D` be a
quotient covering map for an action of the integers, whose restriction to the complement of the
double in the equator has a path connected total space `EY`, and suppose that the complement of
the double is path connected.  Then there are a quotient covering map `p : E → Sⁿ ∖ double D` for
an action of the integers with `E` path connected, a homeomorphism `r` of `E` commuting with the
action, and open path connected subsets `A` and `B` of `E`, invariant under the action, that cover
`E` and are exchanged by `r`, together with a homotopy equivalence from `EY` to `A ∩ B` that
commutes with the actions. -/
theorem exists_symmetric_cover (hD : IsClosed D) (hne : D.Nonempty)
    [PathConnectedSpace ↥(double n D)ᶜ] {E₀ : Type} [TopologicalSpace E₀] [AddAction ℤ E₀]
    {p₀ : E₀ → ↥(double n D)ᶜ} (hp₀ : IsAddQuotientCoveringMap p₀ ℤ)
    [PathConnectedSpace
      {z : ↥(equator n ⁻¹' double n D)ᶜ × E₀ // equatorCompl D z.1 = p₀ z.2}] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (p : E → ↥(double n D)ᶜ),
      IsAddQuotientCoveringMap p ℤ ∧ PathConnectedSpace E ∧
      ∃ (r : E ≃ₜ E) (A B : Set E), (∀ (k : ℤ) (e : E), r (k +ᵥ e) = k +ᵥ r e) ∧
        IsOpen A ∧ IsOpen B ∧ A ∪ B = univ ∧ r '' A = B ∧
        (∀ (k : ℤ) (e : E), e ∈ A → k +ᵥ e ∈ A) ∧ (∀ (k : ℤ) (e : E), e ∈ B → k +ᵥ e ∈ B) ∧
        IsPathConnected A ∧ IsPathConnected B ∧
        letI := hp₀.pullbackAddAction (equatorCompl D)
        ∃ h : ContinuousMap.HomotopyEquiv
            {z : ↥(equator n ⁻¹' double n D)ᶜ × E₀ // equatorCompl D z.1 = p₀ z.2} ↥(A ∩ B),
          ∀ (k : ℤ) (y : {z : ↥(equator n ⁻¹' double n D)ᶜ × E₀ //
              equatorCompl D z.1 = p₀ z.2}),
            ((h.toFun (k +ᵥ y) : ↥(A ∩ B)) : E) = k +ᵥ ((h.toFun y : ↥(A ∩ B)) : E) := by
  have hg := continuous_foldSqueeze D
  let := hp₀.pullbackAddAction (foldSqueeze D)
  let := hp₀.pullbackAddAction (equatorCompl D)
  have hp := hp₀.pullback hg
  -- the first projection of the pull-back
  set p : {z : ↥(double n D)ᶜ × E₀ // foldSqueeze D z.1 = p₀ z.2} → ↥(double n D)ᶜ :=
    fun z => z.1.1 with hpdef
  have hpc : Continuous p := continuous_fst.comp continuous_subtype_val
  -- the inclusion of the cover of the equator
  let j : {z : ↥(equator n ⁻¹' double n D)ᶜ × E₀ // equatorCompl D z.1 = p₀ z.2} →
      {z : ↥(double n D)ᶜ × E₀ // foldSqueeze D z.1 = p₀ z.2} :=
    fun z => ⟨(equatorCompl D z.1.1, z.1.2), (foldSqueeze_equatorCompl D _).trans z.2⟩
  have hj : Continuous j := Continuous.subtype_mk
    (((continuous_equatorCompl D).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  obtain ⟨y₀⟩ := (inferInstance : Nonempty
    {z : ↥(equator n ⁻¹' double n D)ᶜ × E₀ // equatorCompl D z.1 = p₀ z.2})
  have hT : IsPathConnected (p ⁻¹' range (equatorCompl D)) := by
    have h : p ⁻¹' range (equatorCompl D) = range j := by
      ext z
      constructor
      · rintro ⟨y, hy⟩
        have hy' : equatorCompl D y = z.1.1 := hy
        refine ⟨⟨(y, z.1.2), ?_⟩, Subtype.ext (Prod.ext hy' rfl)⟩
        rw [← foldSqueeze_equatorCompl D y, hy']
        exact z.2
      · rintro ⟨y, rfl⟩
        exact ⟨y.1.1, rfl⟩
    rw [h]
    exact isPathConnected_range hj
  have hcu : range (equatorCompl D) ⊆ upperPiece D := by
    rintro _ ⟨y, rfl⟩
    exact collarCompl_subset_upperPiece D (equatorCompl_mem_collarCompl hD hne y)
  have hA : IsPathConnected (p ⁻¹' upperPiece D) :=
    isPathConnected_preimage_fst_pullback hp₀.isCoveringMap hg hcu hT fun u hu => by
      obtain ⟨y, hy⟩ := exists_joinedIn_upperPiece hD hne y₀.1.1 hu
      exact ⟨_, mem_range_self y, hy⟩
  have hr : pullbackSelfHomeomorph (p₀ := p₀) (reflectCompl D) (foldSqueeze_reflectCompl D) ''
      (p ⁻¹' upperPiece D) = p ⁻¹' lowerPiece D := by
    rw [hpdef, pullbackSelfHomeomorph_image_preimage, reflectCompl_image_upperPiece]
  have hB : IsPathConnected (p ⁻¹' lowerPiece D) := by
    rw [← hr]
    exact hA.image (pullbackSelfHomeomorph _ _).continuous
  have hAB : p ⁻¹' upperPiece D ∩ p ⁻¹' lowerPiece D = p ⁻¹' collarCompl D := by
    rw [← preimage_inter, upperPiece_inter_lowerPiece]
  have hcover : p ⁻¹' upperPiece D ∪ p ⁻¹' lowerPiece D = univ := by
    rw [← preimage_union, upperPiece_union_lowerPiece hD hne, preimage_univ]
  have hE : PathConnectedSpace {z : ↥(double n D)ᶜ × E₀ // foldSqueeze D z.1 = p₀ z.2} := by
    rw [pathConnectedSpace_iff_univ, ← hcover]
    refine hA.union hB ⟨j y₀, ?_, ?_⟩
    · exact hcu (mem_range_self _)
    · exact Or.inr (equatorCompl_mem_collarCompl hD hne _)
  refine ⟨_, inferInstance, hp₀.pullbackAddAction (foldSqueeze D), p, hp, hE,
    pullbackSelfHomeomorph (reflectCompl D) (foldSqueeze_reflectCompl D),
    p ⁻¹' upperPiece D, p ⁻¹' lowerPiece D, fun k e => rfl,
    (isOpen_upperPiece D).preimage hpc, (isOpen_lowerPiece D).preimage hpc, hcover, hr,
    fun k e he => he, fun k e he => he, hA, hB, ?_⟩
  -- the homotopy equivalence with the part over the collar
  let h₀ := pullbackHomotopyEquivOfDeformation (p₀ := p₀) (g := foldSqueeze D)
    (ι := equatorCompl D) (W := collarCompl D) ⟨equatorCompl D, continuous_equatorCompl D⟩
    (equatorCompl_mem_collarCompl hD hne) (foldSqueeze_equatorCompl D)
    ⟨collarProj D, continuous_collarProj D⟩ (equatorCompl_collarProj D)
    (fun y => collarProj_equatorCompl D y _) ⟨collarSlide D, continuous_collarSlide D⟩
    (collarSlide_zero D) (collarSlide_one D) (fun t w => collarProj_collarSlide D (t, w))
  exact ⟨h₀.trans (Homeomorph.setCongr hAB.symm).toHomotopyEquiv, fun k y => rfl⟩

end FoxMilnor
