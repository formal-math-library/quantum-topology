/-
Discrete faithful representations of surface groups lift to matrices of determinant one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingFamily
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothLift
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Fuchsian groups of surfaces in `SL(2, ℝ)`

A discrete faithful representation of the group of a closed surface of genus at least two in
`PSL(2, ℝ)` is conjugate in `PGL(2, ℝ)` to a member of a connected family that contains a
representation in `SL(2, ℝ)`, so it lifts to `SL(2, ℝ)`.  The exchange of the two curves of every
handle, with the order of the handles reversed, is an automorphism of the surface group that
inverts the relator, so it negates the area of the relator polygon.  So the lift can be chosen with
an area of either sign.

## Main results

* `UnitaryBundles.exists_projectivise_eq`
* `UnitaryBundles.relatorArea_comp_handleSwap`
-/

open FurtherTheory.Faithful FurtherTheory.Faithful.Marking FlatConnection FockGoncharov
open GarsideBaxter.HigherTeichmuller LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups

noncomputable section

namespace UnitaryBundles

variable {g : ℕ}

/-- **Discrete faithful representations of surface groups lift to `SL(2, ℝ)`.** -/
theorem exists_projectivise_eq (hg : 2 ≤ g) {σ : RelatorGroup g →* PSL(2, ℝ)}
    (hσ : IsDiscreteFaithful σ) : ∃ ι : RelatorGroup g →* SL(2, ℝ), projectivise ι = σ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨e⟩ := nonempty_cellGroup_mulEquiv_relatorGroup r
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨ι₀, hι₀⟩ := exists_isTeichmullerPoint hg
  obtain ⟨N, Φ, Θ, hΦ, hΦs, hconj, -, -, -⟩ := exists_smoothCellCoord r
  -- the representations in `PGL(2, ℝ)` of the group of the cell
  let P (κ : RelatorGroup (r + 2) →* PSL(2, ℝ)) : CellGroup r →* RealPGL 2 :=
    pslToPGL.comp (κ.comp e.toMonoidHom)
  have hP : ∀ κ, IsDiscreteFaithful κ → IsDiscreteFaithful (P κ) := fun κ hκ =>
    (isPositiveRep_iff_isDiscreteFaithful M).1 (isPositiveRep_pslToPGL_comp M
      (isDiscreteFaithful_comp_mulEquiv hκ e))
  -- the smooth family of the cell through `ι₀`, in `PSL(2, ℝ)` and then in `SL(2, ℝ)`
  obtain ⟨c, hc⟩ := hconj (P (projectivise ι₀)) (hP _ (isTeichmullerPoint_inflate_iff.1 hι₀).1)
  have hΨ : ∀ w, ∃ τ : CellGroup r →* PSL(2, ℝ), ∀ γ, pslToPGL (τ γ) = c * Φ w γ * c⁻¹ :=
    fun w => by
      obtain ⟨C, rfl⟩ := QuotientGroup.mk_surjective c
      have h1 : IsPositiveRep M.hol ((MulAut.conj (C : RealPGL 2)).toMonoidHom.comp (Φ w)) :=
        IsPositiveRep.conj ((isPositiveRep_iff_isDiscreteFaithful M).2 (hΦ w)) C fun _ => rfl
      obtain ⟨τ, h2, -⟩ := exists_pslToPGL_comp_eq_cellGroup
        ((isPositiveRep_iff_isDiscreteFaithful M).1 h1)
      exact ⟨τ, fun γ => DFunLike.congr_fun h2 γ⟩
  choose τ hτc using hΨ
  have hA : ∀ x : Fin (r + 2) × Fin 2, ∃ A : EuclideanSpace ℝ (Fin N) → SL(2, ℝ),
      (∀ i j, ContDiff ℝ ∞ fun y => (A y).1 i j) ∧
        ∀ y, (A y : PSL(2, ℝ)) = τ y (e.symm (PresentedGroup.of x)) := fun x => by
    refine SmoothClassOn.exists_specialLinear ?_
    simp only [hτc]
    exact ((SmoothClassOn.const _ _ c).mul (hΦs (e.symm (PresentedGroup.of x)))).mul
      (SmoothClassOn.const _ _ c).inv
  choose A hAs hAτ using hA
  obtain ⟨f, hf⟩ := exists_relatorHom_of_connected (fun x =>
      Continuous.subtype_mk (continuous_matrix fun i j => (hAs x i j).continuous) _)
    (τ := fun y => (τ y).comp e.symm.toMonoidHom) (fun y x => (hAτ x y).symm)
    (y₀ := Θ (P (projectivise ι₀))) (ι₀ := ι₀) (MonoidHom.ext fun γ =>
      pslToPGL_continuous_injective.2 <| by
        simpa [P] using (hc (e.symm γ)).trans (hτc _ _).symm)
  -- the representation `σ` is conjugate to a member of the family
  obtain ⟨b, hb⟩ := hconj (P σ) (hP σ hσ)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (b * c⁻¹)
  refine ⟨(conjHom B).comp (f (Θ (P σ))), MonoidHom.ext fun γ => pslToPGL_continuous_injective.2 ?_⟩
  have hfτ : projectivise (f (Θ (P σ))) = (τ (Θ (P σ))).comp e.symm.toMonoidHom :=
    PresentedGroup.ext fun x => (congrArg QuotientGroup.mk (hf _ x)).trans (hAτ x _)
  have h1 : pslToPGL (σ γ) = P σ (e.symm γ) := by simp [P]
  have h2 : pslToPGL (projectivise (f (Θ (P σ))) γ) = c * Φ (Θ (P σ)) (e.symm γ) * c⁻¹ := by
    rw [hfτ]
    exact hτc _ _
  rw [h1, hb]
  refine (pslToPGL_conjHom B (f (Θ (P σ)) γ)).trans ?_
  rw [show (B : RealPGL 2) = b * c⁻¹ from hB]
  refine (congrArg (fun x => b * c⁻¹ * x * (b * c⁻¹)⁻¹) h2).trans ?_
  group

/-! ### The sign of the area -/

/-- The exchange of the two curves of every handle, with the handles in reverse order. -/
def handleSwapIndex (g : ℕ) : Equiv.Perm (Fin g × Fin 2) :=
  Equiv.prodCongr Fin.revPerm Fin.revPerm

/-- The exchange inverts the relator. -/
theorem map_handleSwapIndex_surfaceWord (g : ℕ) :
    FreeGroup.map (handleSwapIndex g) (FreeGroup.mk (surfaceWord g)) =
      (FreeGroup.mk (surfaceWord g))⁻¹ := by
  rw [FreeGroup.map.mk, FreeGroup.inv_mk]
  refine congrArg FreeGroup.mk ?_
  rw [FreeGroup.invRev, surfaceWord, List.map_flatMap, List.map_flatMap, List.reverse_flatMap,
    List.finRange_reverse, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp [handleSwapIndex]

/-- The exchange as a homomorphism of the surface group. -/
def handleSwapHom (g : ℕ) : RelatorGroup g →* RelatorGroup g :=
  PresentedGroup.toGroup (f := fun x => PresentedGroup.of (handleSwapIndex g x)) fun r hr => by
    have e : FreeGroup.lift (fun x => PresentedGroup.of (rels := {FreeGroup.mk (surfaceWord g)})
        (handleSwapIndex g x)) = (PresentedGroup.mk _).comp (FreeGroup.map (handleSwapIndex g)) :=
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    rw [Set.mem_singleton_iff.1 hr, e, MonoidHom.comp_apply, map_handleSwapIndex_surfaceWord,
      map_inv, PresentedGroup.one_of_mem (Set.mem_singleton _), inv_one]

/-- The exchange as an automorphism of the surface group. -/
def handleSwap (g : ℕ) : RelatorGroup g ≃* RelatorGroup g :=
  have h : (handleSwapHom g).comp (handleSwapHom g) = MonoidHom.id _ :=
    PresentedGroup.ext fun ⟨i, j⟩ => by simp [handleSwapHom, handleSwapIndex]
  (handleSwapHom g).toMulEquiv (handleSwapHom g) h h

/-- **The exchange negates the area of the relator polygon.** -/
theorem relatorArea_comp_handleSwap (ι : RelatorGroup g →* SL(2, ℝ)) :
    relatorArea (inflate (ι.comp (handleSwap g).toMonoidHom)) UpperHalfPlane.I =
      -relatorArea (inflate ι) UpperHalfPlane.I := by
  have h1 := lift_flatLift_surfaceWord (inflate_centre (ι.comp (handleSwap g).toMonoidHom))
  have h2 := lift_flatLift_surfaceWord (inflate_centre ι)
  have e : FreeGroup.lift (fun x => flatLift
      (markedGenerator (inflate (ι.comp (handleSwap g).toMonoidHom)) x)) =
        (FreeGroup.lift fun x => flatLift (markedGenerator (inflate ι) x)).comp
          (FreeGroup.map (handleSwapIndex g)) :=
    FreeGroup.ext_hom _ _ fun x => by simp [handleSwap, handleSwapHom]
  rw [e, MonoidHom.comp_apply, map_handleSwapIndex_surfaceWord, map_inv, h2] at h1
  simpa [centralHom] using (congrArg AreaLift.area h1).symm

/-- An isomorphism of the source keeps the image of a homomorphism. -/
theorem range_comp_mulEquiv {G H K : Type*} [Group G] [Group H] [Group K] (f : H →* K)
    (e : G ≃* H) : (f.comp e.toMonoidHom).range = f.range := by
  rw [MonoidHom.range_comp, (MonoidHom.range_eq_top (f := e.toMonoidHom)).2 e.surjective,
    ← MonoidHom.range_eq_map]

/-- **The Fuchsian group of a surface is the image of the mirror image of a marking.** -/
theorem exists_range_mirrorMarking (hg : 2 ≤ g) {σ : RelatorGroup g →* PSL(2, ℝ)}
    (hσ : IsDiscreteFaithful σ) :
    ∃ h : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h ∧
      (mirrorMarking h).range.map (QuotientGroup.mk' _) = σ.range := by
  obtain ⟨ι, rfl⟩ := exists_projectivise_eq hg hσ
  obtain ⟨κ, hκ, hr, ha⟩ : ∃ κ : RelatorGroup g →* SL(2, ℝ), IsDiscreteFaithful (projectivise κ) ∧
      κ.range = ι.range ∧ relatorArea (inflate κ) UpperHalfPlane.I < 0 := by
    have h0 : relatorArea (inflate ι) UpperHalfPlane.I ≠ 0 := by
      refine relatorArea_inflate_ne_zero (zero_lt_two.trans_le hg) ?_
      first
        | exact GarsideBaxter.HigherTeichmuller.isProperCocompact_of_isDiscreteFaithful hg hσ
        | exact QuantumRep.SUn.isProperCocompact_of_isDiscreteFaithful hg hσ
        | exact QuantumRep.isProperCocompact_of_isDiscreteFaithful hg hσ
        | exact FlatConnection.isProperCocompact_of_isDiscreteFaithful hg hσ
        | exact FockGoncharov.isProperCocompact_of_isDiscreteFaithful hg hσ
        | exact _root_.isProperCocompact_of_isDiscreteFaithful hg hσ
        | have hp := isProperCocompact_of_isDiscreteFaithful hg hσ
          have hm : ∀ γ (z : UpperHalfPlane),
              ((ι γ • z : UpperHalfPlane) : ℂ) = moebius (ι γ) (z : ℂ) := fun γ z => by
            first
              | rfl
              | (rw [UpperHalfPlane.specialLinearGroup_apply]; rfl)
              | simp [moebius, UpperHalfPlane.specialLinearGroup_apply]
          have hc : ∀ K : Set ℂ, IsCompact K → K ⊆ UpperHalfPlane.upperHalfPlaneSet →
              IsCompact ((fun z : UpperHalfPlane => (z : ℂ)) ⁻¹' K) := fun K hK hKs =>
            (UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff
              fun z hz => ⟨⟨z, hKs hz⟩, rfl⟩).2 hK
          refine ⟨fun K L hK hKs hL hLs => (hp.1 _ _ (hc K hK hKs) (hc L hL hLs)).subset ?_, ?_⟩
          · rintro γ ⟨z, hz, hzL⟩
            refine ⟨⟨z, hKs hz⟩, hz, ?_⟩
            rw [Set.mem_preimage, hm]
            exact hzL
          · obtain ⟨K, hK, h⟩ := hp.2
            refine ⟨(fun z : UpperHalfPlane => (z : ℂ)) '' K,
              hK.image UpperHalfPlane.continuous_coe, ?_, fun w hw => ?_⟩
            · rintro _ ⟨z, -, rfl⟩
              exact z.im_pos
            · obtain ⟨γ, hγ⟩ := h ⟨w, hw⟩
              exact ⟨γ, _, hγ, hm γ ⟨w, hw⟩⟩
    rcases h0.lt_or_gt with ha | ha
    · exact ⟨ι, hσ, rfl, ha⟩
    · exact ⟨ι.comp (handleSwap g).toMonoidHom, isDiscreteFaithful_comp_mulEquiv hσ (handleSwap g),
        range_comp_mulEquiv ι (handleSwap g),
        relatorArea_comp_handleSwap ι ▸ neg_neg_of_pos ha⟩
  have hm : mirrorMarking (inflate (mirror.comp κ)) = inflate κ := MonoidHom.ext fun y => by
    ext i j
    change (reflection * (mirror (inflate κ y)).1 * reflection) i j = (inflate κ y).1 i j
    fin_cases i <;> fin_cases j <;>
      simp [reflection, coe_mirror, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨_, isTeichmullerPoint_mirror hκ ha, ?_⟩
  rw [hm, range_inflate, hr, projectivise, MonoidHom.range_comp]

end UnitaryBundles
