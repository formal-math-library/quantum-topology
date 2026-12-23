/-
The thickened surface without the centres of all intervals embeds in its part off some of them.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.OperatorMap
import Canon.Lemmas.FurtherNotions.PointAction.ThinPlanes
import Canon.Lemmas.Skein.BallCompress

/-!
# Squeezing a thickened surface off intervals

A surface carries two systems `P` and `Q` of banded points, and `B` has the points of both.  The
thickened surface without the centres of `B` embeds in the thickened surface without the centres of
`P`.  The embedding misses the intervals of `Q`, has bounded height, and moves nothing over a given
closed set off the intervals of `Q` at small heights.

## Main results

* `FurtherNotions.PointAction.exists_squeeze_off`
-/

open scoped Manifold ContDiff
open BordismB Function QuantumRep Set Skein TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface}

/-- A smooth increasing function of the line is the identity on an interval and has values in a
given larger one. -/
theorem exists_squeezeLine {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t, |t| ≤ b → h t = t) ∧
      ∀ t, |h t| < a := by
  have hε : 0 < 3 / b * (a - b) := by have := sub_pos.2 hba; positivity
  have h3 : 0 < 3 / b := by positivity
  refine ⟨fun t => b / 3 * compressLine (3 / b * (a - b)) (3 / b * t),
    contDiff_const.mul ((contDiff_compressLine _).comp (contDiff_const.mul contDiff_id)),
    fun t => ?_, fun t ht => ?_, fun t => ?_⟩
  · have hd := (((hasDerivAt_compressLine hε (3 / b * t)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul (3 / b))).const_mul (b / 3)).deriv
    refine lt_of_lt_of_eq ?_ hd.symm
    have := deriv_compressLine_pos hε (3 / b * t)
    positivity
  · have h3t : |3 / b * t| ≤ 3 := by
      rw [abs_mul, abs_of_pos h3, div_mul_eq_mul_div, div_le_iff₀ hb]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    refine (congrArg (b / 3 * ·) (compressLine_of_abs_le hε h3t)).trans ?_
    field_simp
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < b / 3)]
    refine (mul_lt_mul_of_pos_left (abs_compressLine_lt hε _) (by positivity)).trans_eq ?_
    field_simp
    ring

/-- **Squeezing a thickened surface off intervals.**  The thickened surface without the centres of
all banded points embeds in the thickened surface without the centres of some of them, off the
intervals of the others.  The heights are bounded, and a given closed set stays at small heights. -/
theorem exists_squeeze_off {P Q B : BandedPoints S}
    (hB : markedPoints B = markedPoints P ∪ markedPoints Q)
    (hPQ : Disjoint (markedPoints P) (intervalSet Q)) {K : Set S.surface.carrier}
    (hK : IsClosed K) (hKQ : Disjoint K (intervalSet Q)) {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∃ f : punctured (markedPoints B) × ℝ → punctured (markedPoints P) × ℝ,
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f ∧ Injective f ∧
      (markedOrientation B).Preserves (markedOrientation P) f ∧
      (∀ y, (y.1 : S.surface.carrier) ∈ K → |y.2| ≤ b →
        Prod.map Subtype.val id (f y) = Prod.map Subtype.val id y) ∧
      ∀ y, |(f y).2| < a ∧ ((f y).1 : S.surface.carrier) ∉ intervalSet Q := by
  obtain ⟨s, hsd, hso, hsi, hsI, hsK⟩ := exists_fill_intervals Q
    (hK.union (isClosed_markedPoints P)) (disjoint_union_left.2 ⟨hKQ, hPQ⟩)
  obtain ⟨h, hh, hhd, hhb, hha⟩ := exists_squeezeLine hb hba
  have hQ : ∀ x : punctured (markedPoints B), (x : S.surface.carrier) ∉ markedPoints Q :=
    fun x hx => x.2 (subset_closure (hB.ge (Or.inr hx)))
  have hP : ∀ x : punctured (markedPoints B), s x ∉ markedPoints P := fun x hx => by
    have hx' : s x ∉ markedPoints Q := fun h' =>
      disjoint_left.1 hPQ hx (markedPoints_subset_intervalSet Q h')
    refine x.2 (subset_closure (hB.ge (Or.inl ?_)))
    rwa [hsi (hQ x) hx' (hsK _ (Or.inr hx)).symm]
  let s' : punctured (markedPoints B) → punctured (markedPoints P) := fun x =>
    ⟨s x, mem_punctured.2 ((isClosed_markedPoints P).closure_eq.symm ▸ hP x)⟩
  have hs' : ContMDiff (𝓡 2) (𝓡 2) ∞ s' := (ContMDiff.subtypeVal_comp_iff _ s').1 fun x =>
    (hsd x (hQ x)).contMDiffAt.comp x (contMDiff_subtype_val x)
  have hso' : (S.surface.orientation.restrictOpens (punctured (markedPoints B))).Preserves
      (S.surface.orientation.restrictOpens (punctured (markedPoints P))) s' :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := s) (fun _ => rfl)
      (fun x => (hs' x).mdifferentiableAt (by simp))
      (fun x hx => (hsd x (hQ ⟨x, hx⟩)).mdifferentiableAt (by simp))
      fun x hx => hso x (hQ ⟨x, hx⟩)
  have hc := contMDiff_prodMap_id hs'
  have hch := Height.contMDiff_prodMap_id (IF := 𝓡 2) (F := punctured (markedPoints P)) hh
  refine ⟨Prod.map id h ∘ Prod.map s' id, hch.comp hc,
    (injective_id.prodMap (Height.injective_of_deriv_pos hhd)).comp
      (Injective.prodMap (fun x y hxy => Subtype.ext (hsi (hQ x) (hQ y)
        (congrArg Subtype.val hxy))) injective_id),
    fun y => ?_, fun y hy hyb => Prod.ext (hsK _ (Or.inl hy)) (hhb _ hyb),
    fun y => ⟨hha _, hsI _ (hQ y.1)⟩⟩
  exact (thickenedOrientation_preserves_prodMap_id _ (hh.differentiable (by simp)) hhd _).comp
    (preserves_prodMap_id_of_contMDiff hs' hso' y) (hch.mdifferentiable (by simp) _)
    (hc.mdifferentiable (by simp) y)

end FurtherNotions.PointAction
