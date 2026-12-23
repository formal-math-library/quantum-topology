/-
Homogeneous lifts of webs and of the foams between them.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.Scalars
import Canon.Lemmas.FoamCategories.Foamation.Images

/-!
# Homogeneous lifts

A web on labels that fit is a retract of the ladder of a word by foams of opposite degrees, and the
homogeneous foams between two such webs come from homogeneous diagrams between the words.

* `Supplements.exists_isDeg_incl`: the inclusion of a lift is homogeneous.
* `Supplements.exists_homogeneous_lift`: the retracts and the diagrams.
-/

universe u

open PresentedBicategory KacMoody FoamCat FoamCat.FoamHomogeneous

namespace Supplements

variable {k : Type u} [CommRing k] {n m : ℕ} {s t : List ℕ}

/-- The inclusion of the lift of a vertex is homogeneous. -/
theorem exists_isDeg_stepLift {l : WebStep} (h : FitLabels n m s)
    (hl : webAct n l (some s) = some t) : ∃ d, IsDeg (stepLift k n m l s).incl d := by
  obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
  cases v with
  | merge a b => exact exists_isDeg_travelSplit _ _ _ _
  | split a b =>
    simp only [Vertex.input, Vertex.step] at h ⊢
    have e : ∃ d, IsDeg (splitLift k n m A a b B).1 d :=
      (Classical.epsilon_spec (exists_isSplitLift (h.of_split hv.1 hv.2)
        (h.1 (a + b) (by simp)).2)).2
    simpa [stepLift, List.drop_append, List.drop_eq_nil_of_le] using e

/-- **The inclusion of the lift of a web is homogeneous.** -/
theorem exists_isDeg_incl : ∀ {w : List WebStep} {t : List ℕ}, FitLabels n m s →
    wordAct (webAct n) w (some s) = some t → ∃ d, IsDeg (webLift k n m w s).incl d
  | [], _, _, _ => ⟨0, isDeg_one⟩
  | l :: w, t, h, hw => by
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨_, e⟩ := exists_isDeg_incl h hr
    obtain ⟨_, e'⟩ := exists_isDeg_stepLift (k := k) (isWordLift_webLift (k := k) h hr).1 hl
    rw [webLift, stateAfter_eq hr]
    exact ⟨_, isDeg_mul (isDeg_whisk _ _ e') (isDeg_whisk _ _ e)⟩

/-- **Homogeneous lifts.** The web `w` is a retract of the ladder of its word by foams of opposite
degrees, and each homogeneous foam from `w` to another web gives, between the ladders, the foam of a
homogeneous diagram. -/
theorem exists_homogeneous_lift (h : FitLabels n m s) {w : List WebStep}
    (hw : wordAct (webAct n) w (some s) = some t) {d : ℤ}
    (hd : IsDeg (webLift k n m w s).incl (-d)) :
    ∃ v ∈ foamCells k n (some s) (rungWord n (webLift k n m w s).word (spreadWeight m s)) w,
      IsDeg v d ∧ FoamEq k n (some s) w w ((webLift k n m w s).incl * v) 1 ∧
      ∀ {z : List WebStep} {ρ : FoamCell k} {p e : ℤ}, wordAct (webAct n) z (some s) = some t →
        ρ ∈ foamCells k n (some s) w z → IsDeg ρ p → IsDeg (webLift k n m z s).incl e →
        ∃ γ ∈ glCells k (spreadWeight m s) (webLift k n m w s).word (webLift k n m z s).word,
          γ ∈ PreCell.homogeneousPart k (glDegree m) (d + (p + e)) ∧
          FoamEq k n (some s) (rungWord n (webLift k n m w s).word (spreadWeight m s))
            (rungWord n (webLift k n m z s).word (spreadWeight m s))
            (v * (ρ * (webLift k n m z s).incl)) (diagramFoam n k (spreadWeight m s) γ) := by
  obtain ⟨-, hv, hr, -⟩ := webLift_spec (k := k) h hw
  refine ⟨_, proj_mem_cells _ hv d, ⟨proj_mem_homogeneousPart hv d⟩, ?_, fun hz hρ hp he => ?_⟩
  · have e := hr.proj 0
    rwa [proj_of_mem one_mem_homogeneousPart, if_pos rfl, ← neg_add_cancel d,
      proj_isDeg_mul hv hd] at e
  · obtain ⟨γ, hγ, e⟩ := (translatableCell_of_mem (k := k) h hw hz hρ).trans
    refine ⟨_, proj_mem_cells _ hγ _, (proj_diagramFoam (n := n) hγ _).2, ?_⟩
    rw [← (proj_diagramFoam hγ _).1, ← proj_mul_of_isDeg hv (isDeg_mul hp he), ← mul_assoc]
    rw [h.weightLabels_eq] at e
    exact e.proj _

end Supplements
