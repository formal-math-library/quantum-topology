/-
The curves on the map of a stage after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Isos
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Sites
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidStage
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageCurves

/-!
# The curves of a stage after a slide

After a slide of a free circle over another one at a site in the working set, the map of the stage
with its curves is the slid map with the slid curves.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_slid_curves`.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedSlides

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

/-- **The curves of the stage after a slide** are the slid curves, with the old darts at their
crossings. -/
theorem IsBased.exists_slid_curves (h : IsBased γ w b₀ b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {site : (stageSystem γ b (stageBase C H ρ w)).SlideSite (cappedFrame C H).orientation}
    (hsub : site.map '' bridgeDomain site.width ⊆ workSet C H ρ) {i : Fin H.genus}
    (hi : upperIndex C H site.src = .inr i)
    {t e : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hs : IsBasedSlide site G t e (range (stageBase C H ρ w))) :
    ∃ b', IsBased γ w b' b' ρ ∧ IsPolygonal γ w b' ρ ∧ range (b' i) = site.slidCircle ∧
      (∀ l, l ≠ i → b' l = b l) ∧
      ∃ (G' : (stageSystem γ b' (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
        (φ : (slid (M := G.toSquareMap) hs.canSlide_bare).Iso G'.toSquareMap),
        (∀ x, ((φ.toEquiv (.inl x)).1 : Capped C H) = x.1) ∧
        KeepsCurves φ (slidCurves (M := G.toSquareMap) hs.canSlide_bare (stageCurves G))
          (stageCurves G') := by
  obtain ⟨b', hb', hp, hr, hne, G', φ, hφ, hpar, hα, hβ⟩ := h.exists_slid_map hsub hi hs
  refine ⟨b', hb', hp, hr, hne, G', φ, hφ, hpar, fun X => ?_, fun X => ?_, fun X => ?_, rfl, rfl⟩
  · refine congrArg (lowerIndex C H) ((hα X).trans ?_)
    rcases X with x | x <;> rfl
  · rcases X with x | x
    · exact congrArg (upperIndex C H) (hβ (.inl x))
    · exact congrArg (upperIndex C H) ((hβ (.inr x)).trans
        (congrArg Prod.fst hs.ends.onEdge_src.sideOf_eq).symm)
  · rcases X with x | ⟨x, k⟩
    · exact iff_of_eq (congrArg (· ∈ outer C H) (hφ x))
    · have hout : ∀ {z}, z ∈ site.map '' bridgeDomain site.width → z ∈ outer C H := fun hz =>
        (hsub hz).1
      refine iff_of_true (hout (site.slidCircle_subset (hr ▸ ?_))) (hout ?_)
      · have := (mem_circle_iff G' (a := false) _).2 (hβ (.inr (x, k)))
        have hu : upperFamily γ b' site.src = b' i := by rw [upperFamily, hi]; rfl
        exact hu ▸ this
      · have := (mem_circle_iff G (a := false) _).2
          ((SlideSite.mem_side_iff hs.ends).1 x.2).fst_eq
        obtain ⟨u, hu⟩ := site.range_over.symm.subset this
        exact ⟨_, .inr (.inl (show (2 : ℝ) < 3 by norm_num)), hu⟩

end FurtherProofs.BorderedNice
