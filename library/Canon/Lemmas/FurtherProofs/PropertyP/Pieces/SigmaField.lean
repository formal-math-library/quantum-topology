/-
Maps of disjoint unions which carry complex structures.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField

/-!
# Complex structures on disjoint unions

A map on a disjoint union of pieces carries a complex structure if it does so on every part.

## Main results

* `FurtherProofs.PropertyP.Piece.isPart_of_sigma`
* `FurtherProofs.PropertyP.Piece.carriesField_of_sigma`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} {W : α → Piece G q} {X Y : Piece G q}
  {j : ∀ a, W a → X} (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, W a => j p.1 p.2)
  {φ : X → Y}

include hj hb

/-- An injective map on a disjoint union is an embedding of the union if it is one of every part. -/
theorem isPart_of_sigma (hφ : Injective φ) (h : ∀ a, IsPart fun x => φ (j a x)) : IsPart φ := by
  have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := contMDiff_of_sigma hj hb fun a => (h a).contMDiff
  refine ⟨hφ, h1, fun g z => ?_, fun z => ?_⟩ <;> obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
  · rw [← (hj a).map_smul]
    exact (h a).map_smul g x
  · obtain ⟨A, hA, hA'⟩ := (h a).exists_matrix x
    exact ⟨A, hA, fun i => ((hj a).mfderiv_eq_of_comp_eq h1 (fun _ => rfl) i x).trans (hA' i)⟩

/-- **Maps of disjoint unions carry complex structures** if they do so on every part. -/
theorem carriesField_of_sigma (hφ : ∀ a, IsPart fun x => φ (j a x)) {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]}
    (h : ∀ a, CarriesField (fun x => φ (j a x)) (fun x => s (j a x)) s') : CarriesField φ s s' := by
  choose T hT hs using h
  have hX := exists_eq_of_sigma hb
  have h1 : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := contMDiff_of_sigma hj hb fun a => (hφ a).contMDiff
  have hl : ∀ a x, sigmaElim hb (fun a => (T a).left) (j a x) = (T a).left x := sigmaElim_apply hb _
  have hr : ∀ a x, sigmaElim hb (fun a => (T a).right) (j a x) = (T a).right x :=
    sigmaElim_apply hb _
  have hp : ∀ t a x, sigmaElim hb (fun a x => (T a).path (t, x)) (j a x) = (T a).path (t, x) :=
    fun t => sigmaElim_apply hb _
  refine ⟨{ left := sigmaElim hb fun a => (T a).left
            right := sigmaElim hb fun a => (T a).right
            path := fun p => sigmaElim hb (fun a x => (T a).path (p.1, x)) p.2
            contMDiff_left := contMDiff_of_sigma hj hb fun a => ?_
            contMDiff_right := contMDiff_of_sigma hj hb fun a => ?_
            contMDiff_path := fun i k => fun ⟨t, z⟩ => ?_
            norm_left := fun z => ?_
            norm_right := fun z => ?_
            det_ne_zero := fun ⟨t, z⟩ => ?_
            left_smul := fun g z => ?_
            right_smul := fun g z => ?_
            path_smul := fun g t z => ?_
            path_zero := fun z => ?_ }, fun i z => ?_, fun z => ?_⟩
  · simp only [hl]
    exact (T a).contMDiff_left
  · simp only [hr]
    exact (T a).contMDiff_right
  · obtain ⟨a, x, rfl⟩ := hX z
    refine (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
      ((hj a).isLocalDiffeomorph x)).contMDiffAt_comp_iff.1 (((T a).contMDiff_path i k
        (t, x)).congr_of_eventuallyEq (.of_forall fun p => ?_))
    exact congrFun₂ (hp p.1 a p.2) i k
  all_goals obtain ⟨a, x, rfl⟩ := hX z
  · rw [hl, (T a).norm_left]
  · rw [hr, (T a).norm_right]
  · rw [hp]
    exact (T a).det_ne_zero _
  · rw [← (hj a).map_smul, hl, hl, (T a).left_smul]
  · rw [← (hj a).map_smul, hr, hr, (T a).right_smul]
  · simp only
    rw [← (hj a).map_smul, hp, hp, (T a).path_smul]
  · simp only
    rw [hp, (T a).path_zero]
  · refine ((hj a).mfderiv_eq_of_comp_eq h1 (fun _ => rfl) i x).trans ?_
    simp only [SpinTurn.matrix, hl, hr, hp]
    exact hT a i x
  · simp only [hl]
    exact hs a x

end FurtherProofs.PropertyP.Piece
