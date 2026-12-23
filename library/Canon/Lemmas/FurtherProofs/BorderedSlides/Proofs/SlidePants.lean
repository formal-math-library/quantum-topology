/-
The pants of a slide of a β-circle, read on the surface before the slide.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Canon.Lemmas.FloerAnalysis.HS.SlideBase
import Canon.Lemmas.FurtherProofs.BorderedGlue.Shrunk

/-!
# The pants of a slide

A slide of a β-circle after an isotopy is read on the first surface.  There the pants lie between
two β-circles and a third circle, and the β-circles with the third one in place of the slid one are
isotopic to those of the second diagram.  With a smaller chart at the puncture, the pants miss the
closed chart.

## Main definitions

* `FurtherProofs.BorderedSlides.IsSlidePants`: the pants between two β-circles.
* `FurtherProofs.BorderedSlides.pantsBeta`: the β-circles after the slide.

## Main results

* `FurtherProofs.BorderedSlides.exists_slidePants`: the pants of a slide.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves
open FloerAnalysis.HS (PantsShape roundCircle)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open FurtherProofs.BorderedGlue (shrinkTo)

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {S T : AnalyticBorderedDiagram Z}

/-- The map `ψ` gives pants off the closed chart at the puncture, whose holes are bounded by the
β-circles `i` and `j` and which meet no other β-circle. -/
structure IsSlidePants (H : AnalyticBorderedDiagram Z) (i j : Fin H.genus) (p : PantsShape)
    (ψ : ℂ → H.Surface) (O : Set ℂ) : Prop where
  /-- The two circles are different. -/
  ne : i ≠ j
  /-- The map is a disc about the pants. -/
  isDisc : BP.IsDisc ψ O
  /-- The pants are in its domain. -/
  subset : p.pants ⊆ O
  /-- The first hole is bounded by the first circle. -/
  old : ψ '' roundCircle p.oldLeft p.oldRight = range (H.beta i)
  /-- The second hole is bounded by the second circle. -/
  kept : ψ '' roundCircle p.keptLeft p.keptRight = range (H.beta j)
  /-- The pants meet no other β-circle. -/
  disjoint : ∀ l, l ≠ i → l ≠ j → Disjoint (ψ '' p.pants) (range (H.beta l))
  /-- They miss the closed chart at the puncture. -/
  disjoint_chart : Disjoint (ψ '' p.pants) (closure H.endChart.source)

open Classical in
/-- The β-circles with the outer circle of the pants in place of the circle `i`. -/
def pantsBeta (H : AnalyticBorderedDiagram Z) (i : Fin H.genus) (p : PantsShape)
    (ψ : ℂ → H.Surface) (l : Fin H.genus) : Set H.Surface :=
  if l = i then ψ '' roundCircle p.outLeft p.outRight else range (H.beta l)

/-- The new circle. -/
theorem pantsBeta_self (H : AnalyticBorderedDiagram Z) (i : Fin H.genus) (p : PantsShape)
    (ψ : ℂ → H.Surface) : pantsBeta H i p ψ i = ψ '' roundCircle p.outLeft p.outRight :=
  if_pos rfl

/-- The other circles. -/
theorem pantsBeta_of_ne {H : AnalyticBorderedDiagram Z} {i l : Fin H.genus} (h : l ≠ i)
    (p : PantsShape) (ψ : ℂ → H.Surface) : pantsBeta H i p ψ l = range (H.beta l) :=
  if_neg h

/-- **The pants of a slide** on the surface before it, with a smaller chart at the puncture.  The
circles after the slide are isotopic to the β-circles of the second diagram. -/
theorem exists_slidePants (h : IsBetaSlide S T) :
    ∃ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (i j : Fin (shrinkTo S hs).genus) (p : PantsShape)
      (ψ : ℂ → (shrinkTo S hs).Surface) (O : Set ℂ), IsSlidePants (shrinkTo S hs) i j p ψ O ∧
      ∃ e : SurfaceMatch (shrinkTo S hs) T, e.MatchesAlpha ∧ e.MatchesArcs ∧
        ∃ N ∈ 𝓝 T.puncture, ∃ (A : AmbientIsotopy 𝓘(ℝ, ℂ) N)
          (σ : Fin (shrinkTo S hs).genus ≃ Fin T.genus),
          ∀ l, A.map 1 '' (e.map '' pantsBeta (shrinkTo S hs) i p ψ l) = range (T.beta (σ l)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real S.Surface
  obtain ⟨e, ha, hc, N, hN, A, hsl⟩ := h
  set D : T.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S.Surface := (A.map 1).symm.trans e.map.symm
  have hD : ∀ X : Set T.Surface, A.map 1 '' (e.map '' (D '' X)) = X := fun X => by
    simp only [image_image]
    refine (image_congr fun x _ => ?_).trans (image_id X)
    show A.map 1 (e.map (e.map.symm ((A.map 1).symm x))) = x
    rw [e.map.apply_symm_apply, (A.map 1).apply_symm_apply]
  have hg : S.genus = T.genus := Fin.equiv_iff_eq.1 ⟨hsl.choose⟩
  have hsl' := MOV.isSmoothHandleslide_map (isSmoothHandleslide_reindex
    (δ := fun j => A.map 1 ∘ e.map ∘ S.beta j) (δ' := fun j => T.beta (Fin.cast hg j)) hsl
    (Equiv.refl _) (finCongr hg.symm) (fun _ => rfl) fun _ => rfl) D
  have hp : D '' {T.puncture} = {S.puncture} := by
    rw [image_singleton, show D T.puncture = e.map.symm ((A.map 1).symm T.puncture) from rfl,
      show (A.map 1).symm T.puncture = T.puncture from
        A.inv.map_eq_self 1 _ (mem_of_mem_nhds hN)]
    exact congrArg _ e.symm.map_puncture
  have hβ : ∀ l, D ∘ (A.map 1 ∘ e.map ∘ S.beta l) = S.beta l := fun l => funext fun u => by
    show e.map.symm ((A.map 1).symm (A.map 1 (e.map (S.beta l u)))) = _
    rw [(A.map 1).symm_apply_apply, e.map.symm_apply_apply]
  rw [hp] at hsl'
  obtain ⟨σ, j, i, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hdis, hbd⟩ := hsl'
  simp only [hβ] at hl hdis hbd
  obtain ⟨p, ψ, O, hψ, hpO, hpants, hC, hB, hA⟩ := HS.exists_pantsDisc hU hsub hinj hP hd hbd
  -- a small chart at the puncture misses the pants
  have hcl : IsClosed (ψ '' p.pants) :=
    (p.isCompact_pants.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono hpO)).isClosed
  obtain ⟨ρ, hρ, hdisj⟩ := BorderedGlue.exists_radius_disjoint hcl fun hq =>
    disjoint_left.1 hav (hpants ▸ hq) rfl
  have hs : min (ρ / 2) (1 / 2) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (min_le_right _ _).trans (by norm_num)⟩
  let m : SurfaceMatch S (shrinkTo S hs) :=
    surfaceMatchOfSelf (A := (AlphaCurves.self S).shrink hs.1 hs.2)
      (B := (BetaCurves.self S).shrink hs.2) hs S.transverse
  refine ⟨_, hs, i, j, p, ψ, O, ⟨hij.symm, hψ, hpO, hB, hA, fun l hi hj => hpants ▸ hdis l hj hi,
    ?_⟩, m.symm.trans e, SurfaceMatch.MatchesAlpha.trans ⟨Equiv.refl _, fun _ => image_id _⟩ ha,
    SurfaceMatch.MatchesArcs.trans (fun _ => image_id _) hc, N, hN, A, σ.trans (finCongr hg),
    fun l => ?_⟩
  · exact (hdisj _ ((min_le_left _ _).trans_lt (half_lt_self hρ))).symm.mono_right
      (BorderedGlue.closure_source_shrinkTo_subset hs ((min_le_right _ _).trans_lt (by norm_num)))
  · have key : ∀ X : Set S.Surface, X = range (D ∘ T.beta (Fin.cast hg (σ l))) →
        A.map 1 '' (e.map '' X) = range (T.beta (Fin.cast hg (σ l))) := fun X hX => by
      rw [hX, range_comp, hD]
    refine key _ ?_
    by_cases hli : l = i
    · subst hli
      exact (pantsBeta_self _ _ _ _).trans hC
    · exact (pantsBeta_of_ne hli _ _).trans (hl l hli).symm

end FurtherProofs.BorderedSlides

end
