import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Invariance
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.ImageJoined
import Canon.Lemmas.FurtherNotions.KahlerFloer.SphereCohomology
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Joined
import Canon.Lemmas.SymplecticKhovanov.TrivialLoop

/-!
# The Floer cohomology of data on one strand

The Lagrangian submanifold of one arc is a two-sphere, and has with every submanifold that is
isotopic to it the Floer cohomology of a two-sphere.  On one strand there is only the trivial braid,
whose closure is the unknot.  Its loops can be contracted, so the image of the sphere under the
transport is isotopic to it, and all data have this cohomology.

## Main results

* `KhovanovStudies.SymplecticKhovanov.cohomology_of_isNested`
* `KhovanovStudies.SymplecticKhovanov.floer_cohomology_one`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid SeidelSmith FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith.Transport FurtherNotions.KahlerFloer
open FurtherNotions.AbouzaidSmith.Sphere
open scoped ContDiff

namespace KhovanovStudies.SymplecticKhovanov

/-- **The Floer cohomology of the Lagrangian submanifold of one arc** with an isotopic one. -/
theorem cohomology_of_isNested {t : Fin (2 * 1) → ℝ} (ht : StrictMono t) {L L' : Set (Slice 1)}
    (hL : IsNestedMatchingLagrangian 1 t L) {a a' : Slice 1 → ℝ}
    (h : AreJoined (fibreVolume 1) (fun _ => fibre 1 fun k => (t k : ℂ)) L a L' a')
    (D : FloerData (fibre 1 fun k => (t k : ℂ)) (fibreVolume 1) L a L' a') (k : ℤ) :
    (k = 0 ∨ k = 2 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ 0 → k ≠ 2 → Subsingleton (D.cohomology k)) := by
  obtain ⟨θ₀, D₀, h0, -⟩ := exists_floerData_cohomology
  -- the points move to the symmetric ones
  let c : ℝ → Fin (2 * 1) → ℝ := fun r j => (1 - r) * t j + r * symmetricPoints 1 j
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono (c r) := fun r hr i j hij => by
    have h1 := sub_pos.2 (ht hij)
    have h2 := sub_pos.2 (strictMono_symmetricPoints 1 hij)
    have h3 : 0 < (1 - r) * (t j - t i) + r * (symmetricPoints 1 j - symmetricPoints 1 i) := by
      rcases hr.1.eq_or_lt with rfl | h4
      · simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr.2) h1.le) (mul_pos h4 h2)
    simp only [c]
    linarith
  have hc0 : c 0 = t := by simp [c]
  have hc1 : c 1 = symmetricPoints 1 := by simp [c]
  obtain ⟨m, h₀⟩ := exists_areJoined_of_isNested le_rfl hc hm (L := L) (L' := roundSphere)
    (hc0 ▸ hL) (hc1 ▸ isNestedMatchingLagrangian_roundSphere) h.isGrading_left
    D₀.isGradedLagrangian_fst.2.2.2.2
  have hT := isTameFamily_fibreEquation (n := 1) le_rfl
  have hη := isVolumeFamily_fibreEquation (n := 1) le_rfl
  have hb : ContDiff ℝ ∞ fun r j => (c r j : ℂ) := contDiff_pi.2 fun j =>
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hc j)
  have hO : ∀ r ∈ Icc (0 : ℝ) 1, (fun j => (c r j : ℂ)) ∈ {μ | Injective μ} := fun r hr =>
    Complex.ofReal_injective.comp (hm r hr).injective
  have hY : level (fibreEquation 1) (fun j => (c 0 j : ℂ)) = fibre 1 fun k => (t k : ℂ) := by
    rw [hc0, level_fibreEquation le_rfl]
  have hY' : level (fibreEquation 1) (fun j => (c 1 j : ℂ)) = sphereFibre := by
    rw [hc1, level_fibreEquation le_rfl]
  simp only [← level_fibreEquation (n := 1) le_rfl fun j => (c _ j : ℂ)] at h₀
  have h₁ := h₀.change hT hη hb hO (h.congr fun _ _ => hY.symm) h₀.right
  obtain ⟨e⟩ := nonempty_cohomology_equiv_of_areJoined hT hη (finrank_slice_eq_add 1) hb hO h₀ h₁
    hY hY' D (shiftFloer D₀ m) k
  obtain ⟨e'⟩ := cohomology_shiftFloer D₀ m k
  exact ⟨fun hk => ((h0 k).1 hk).map fun f => (e.trans e').trans f, fun h2 h3 =>
    have := (h0 k).2 h2 h3
    (e.trans e').injective.subsingleton⟩

/-- **The Floer cohomology of all data on one strand**, whose closure is the unknot. -/
theorem floer_cohomology_one {β : BraidGroup 1} (D : InvariantData 1 β) (k : ℤ) :
    (k = 0 ∨ k = 2 → Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ 0 → k ≠ 2 → Subsingleton (D.floer.cohomology k)) := by
  have := BraidGroup.subsingleton_of_le_one (n := 1) le_rfl
  obtain rfl := Subsingleton.elim β 1
  have hl := D.isBraidLoop
  rw [map_one] at hl
  obtain ⟨a, p, hp, H⟩ := BraidLoops.homotopic_refl_of_isBraidLoop_one hl
  -- the image is joined to the sphere along the loop, which can be contracted
  have h2 : JoinedAlong p D.lagrangian D.grading
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading :=
    ⟨D.loop, p, hl.1.1, hp.hasTrace, .refl p, areJoined_image le_rfl D⟩
  exact cohomology_of_isNested D.strictMono D.isNestedMatchingLagrangian
    (h2.areJoined le_rfl (c := fun _ k => (D.points k : ℂ)) contDiff_const (q := Path.refl a)
      (fun s => by
        have h4 := hp.hasTrace 0
        rwa [Path.source, Icc.coe_zero, hl.1.2.1] at h4) H.symm) D.floer k

end KhovanovStudies.SymplecticKhovanov
