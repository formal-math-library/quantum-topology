/-
Thick edges that appear or disappear are realised on the frames of resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylPlaced
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylTransition
import Mathlib.Order.Interval.Finset.Fin

/-!
# The unit and the counit in frames

For letters `u` above a letter `a` above `v` the closure of a braid with these letters has two
resolutions with the words `u ++ v` and `u ++ a :: v`, and a step between them in either direction
according to the sign of the letter.  Its membrane realises the thick edge that appears or
disappears below `u`.

* `GlFoam.BraidDrawing.exists_stepFrame`: the resolutions.
* `GlFoam.BraidDrawing.hasRealisation_unit`, `GlFoam.BraidDrawing.hasRealisation_counit`: the
  pieces.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

attribute [local instance 2000] OreLocalization.instAlgebra

namespace BraidDrawing

open Vinyl

variable {m N : ℕ}

/-- A braid word with a marked letter of a given sign and the two resolutions that differ there,
with a thick edge at every other letter. -/
theorem exists_stepFrame (b : Bool) {u v : List ℕ} {a : ℕ}
    (hv : ∀ x ∈ u ++ a :: v, x + 1 < m) :
    ∃ (w : List (Fin (m - 1) × Bool)) (c : Fin w.length) (s t : (diagram w).State),
      (w.get c).1.1 = a ∧ (w.get c).2 = b ∧ wide w s c = false ∧ wide w t c = true ∧
      (∀ d, d ≠ c → wide w t d = wide w s d) ∧
      u.length = (Finset.univ.filter fun d => d < c ∧ wide w s d = true).card ∧
      wideWord w s = u ++ v ∧ wideWord w t = u ++ a :: v := by
  classical
  let w : List (Fin (m - 1) × Bool) :=
    (u ++ a :: v).pmap (fun x hx => (⟨x, hx⟩, b)) fun x hx => Nat.lt_sub_of_add_lt (hv x hx)
  have hlen : w.length = u.length + (v.length + 1) := by simp [w]
  let c : Fin w.length := ⟨u.length, by omega⟩
  have hget : ∀ d : Fin w.length,
      (w.get d).1.1 = (u ++ a :: v)[d.1]'(by simpa [w] using d.isLt) ∧ (w.get d).2 = b :=
    fun d => by
      simp only [w, List.get_eq_getElem, List.getElem_pmap, and_self]
  refine ⟨w, c, (stateEquiv w).symm fun d => decide (d ≠ c), (stateEquiv w).symm fun _ => true,
    (hget c).1.trans (by simp [c]), (hget c).2, ?_⟩
  have hwide : ∀ ε, wide w ((stateEquiv w).symm ε) = ε := fun ε => by
    rw [← stateEquiv_apply, Equiv.apply_symm_apply]
  rw [hwide, hwide]
  have hmap : (List.finRange w.length).map (fun d => (w.get d).1.1) = u ++ a :: v :=
    List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by
      rw [List.getElem_map, List.getElem_finRange]
      exact (hget _).1
  obtain ⟨A, B, hA, hf⟩ := exists_filter_update (fun _ : Fin w.length => true) c
  have hs : (fun d => decide (d ≠ c)) = Function.update (fun _ : Fin w.length => true) c false :=
    funext fun d => by by_cases hd : d = c <;> simp [hd]
  have hfs : (List.finRange w.length).filter (fun d => decide (d ≠ c)) = A ++ B := by
    rw [hs]; exact hf false
  have hft : (List.finRange w.length).filter (fun _ => true) = A ++ c :: B := by
    have h := hf true
    rwa [if_pos rfl, Function.update_eq_self_iff.2 rfl] at h
  rw [List.filter_true] at hft
  have hA' : A.length = u.length := hA.trans (by
    simp only [and_true]
    rw [show (Finset.univ.filter fun d : Fin w.length => d < c) = Finset.Iio c from
      Finset.ext fun d => by simp, Fin.card_Iio])
  rw [hft, List.map_append, List.map_cons] at hmap
  obtain ⟨hu, hv'⟩ := List.append_inj hmap (by simpa using hA')
  refine ⟨by simp, rfl, fun d hd => by simp [hd], ?_, ?_, ?_⟩
  · rw [← hA', hA]
    exact congrArg Finset.card (Finset.filter_congr fun d _ =>
      and_congr_right fun hd => by simp [hd.ne])
  · rw [wideWord, presentLetters, hwide, hfs, List.map_append, hu, (List.cons.inj hv').2]
  · rw [wideWord, presentLetters, hwide, List.filter_true, hft, List.map_append, List.map_cons,
      hu, hv']

/-- **The unit.** -/
theorem hasRealisation_unit {a : ℕ} (h : a + 1 < m) (v : List ℕ) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv v h).symm.toLinearMap.comp (unitMap _ _ _ (letter_ne h))) g)
    (hv₁ : ∀ x ∈ v₁, x + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  obtain ⟨u, rfl, rfl, hL, hd⟩ := hg.exists_prefix (N := N)
  obtain ⟨w, c, s, t, hc, hsign, hu, hv, hoff, hlen, hws, hwt⟩ :=
    exists_stepFrame (m := m) false (u := u) (v := v) (a := a) fun x hx => by
      simp only [List.mem_append, List.mem_cons] at hx hv₁
      rcases hx with hx | rfl | hx
      exacts [hv₁ x (Or.inl hx), h, hv₁ x (Or.inr hx)]
  have hstep : (diagram w).IsStepAt c s t := (isStepAt_iff w s t c).2
    ⟨hu.trans hsign.symm, funext fun d => by
      rcases eq_or_ne d c with rfl | hd'
      · rw [Function.update_self, hv, hsign]; rfl
      · rw [Function.update_of_ne hd', hoff d hd']⟩
  obtain ⟨P, hs, he, hP⟩ := DrawnDiagram.exists_stepFoam_eq _ hstep
  have hM := (diagram w).isMatrixOfDegree_stepFoam N hstep
  rw [he, combinationMatrix_membrane w hs] at hM
  refine ⟨_, resolutionFrame_mem w N s hws, _, resolutionFrame_mem w N t hwt, 1,
    isRealised_of_colourMatrix hws hwt (hL _ (hasLocalMatrix_unit h v))
      (fun D x hx => hd 1 (fun hy => unit_mem_homogeneousPart h v hy) hx) hM fun a' b' => ?_⟩
  rw [entries_unit hP hoff (isFillable_levelColouringEquiv w s) (isFillable_levelColouringEquiv w t)
    a' b' hu hv hlen hwt]
  subst hc
  rfl

/-- **The counit.** -/
theorem hasRealisation_counit {a : ℕ} (h : a + 1 < m) (v : List ℕ) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((counitMap _ _ _ (letter_ne h)).comp (consEquiv v h).toLinearMap) g)
    (hv₁ : ∀ x ∈ v₁, x + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  obtain ⟨u, rfl, rfl, hL, hd⟩ := hg.exists_prefix (N := N)
  obtain ⟨w, c, t, s, hc, hsign, hu, hv, hoff, hlen, hwt, hws⟩ :=
    exists_stepFrame (m := m) true (u := u) (v := v) (a := a) hv₁
  have hstep : (diagram w).IsStepAt c s t := (isStepAt_iff w s t c).2
    ⟨hv.trans hsign.symm, funext fun d => by
      rcases eq_or_ne d c with rfl | hd'
      · rw [Function.update_self, hu, hsign]; rfl
      · rw [Function.update_of_ne hd', hoff d hd']⟩
  obtain ⟨P, hs, he, hP⟩ := DrawnDiagram.exists_stepFoam_eq _ hstep
  have hM := (diagram w).isMatrixOfDegree_stepFoam N hstep
  rw [he, combinationMatrix_membrane w hs] at hM
  refine ⟨_, resolutionFrame_mem w N s hws, _, resolutionFrame_mem w N t hwt, 1,
    isRealised_of_colourMatrix hws hwt (hL _ (hasLocalMatrix_counit h v))
      (fun D x hx => hd 1 (fun hy => counit_mem_homogeneousPart h v hy) hx) hM fun a' b' => ?_⟩
  exact entries_counit hP (fun d hd' => (hoff d hd').symm) (isFillable_levelColouringEquiv w s)
    (isFillable_levelColouringEquiv w t) a' b' hu hv hlen hws

end BraidDrawing

end GlFoam
