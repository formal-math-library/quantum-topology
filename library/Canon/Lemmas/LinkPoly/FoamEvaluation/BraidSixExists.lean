/-
Six-valent frames for given letters before and after.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixLevels
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebStates

/-!
# Six-valent frames of given words

For letters `u` and `v` and a letter `a` there is a six-valent frame in the closure of a braid word
with the letters `u`, `a`, `a + 1`, `a`, `a + 1`, `v`, all but one of the four of the frame thick,
so the words of its two ends are those of the two sides of the six-valent map below `u`, the
letters before it.

* `GlFoam.BraidDrawing.exists_sixFrame`: the frame.
-/

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m : ℕ}

/-- **A frame with given letters around it.** -/
theorem exists_sixFrame (back : Bool) {a : ℕ} (h : a + 1 + 1 < m) {u v : List ℕ}
    (hu : ∀ x ∈ u, x + 1 < m) (hv : ∀ x ∈ v, x + 1 < m) :
    ∃ (w : List (Fin (m - 1) × Bool)) (c : Fin 4 → Fin w.length) (r r' : (diagram w).State),
      IsSixFrame w c a u.length back r r' ∧
      (IsSixFrame.before w r u.length).map (fun d => (w.get d).1.1) = u ∧
      wideWord w r = u ++ (((BraidSix.labelled back).map fun x => a + x.1) ++ v) ∧
      wideWord w r' = u ++ (((BraidSix.labelled (!back)).map fun x => a + x.1) ++ v) := by
  classical
  have hlt : ∀ x ∈ u ++ ([a, a + 1, a, a + 1] ++ v), x < m - 1 := fun x hx => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | (rfl | rfl | rfl | rfl) | hx
    · have := hu x hx; omega
    all_goals first | omega | (have := hv x hx; omega)
  let w : List (Fin (m - 1) × Bool) :=
    (u ++ ([a, a + 1, a, a + 1] ++ v)).pmap (fun x hx => (⟨x, hx⟩, true)) hlt
  have hlen : w.length = u.length + (4 + v.length) := by simp [w]; omega
  let c : Fin 4 → Fin w.length := fun x => ⟨u.length + x, by omega⟩
  have hmap : (List.finRange w.length).map (fun d => (w.get d).1.1) =
      u ++ ([a, a + 1, a, a + 1] ++ v) :=
    List.ext_getElem (by simp [hlen]; omega) fun i h₁ h₂ => by
      simp only [w, List.getElem_map, List.getElem_finRange, List.get_eq_getElem,
        List.getElem_pmap]
      rfl
  have hletter : ∀ x, ((w.get (c x)).1 : ℕ) = a + BraidSix.position x := fun x => by
    simp only [w, c, List.get_eq_getElem, List.getElem_pmap]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp)]
    fin_cases x <;> simp [BraidSix.position]
  let f : Bool → Fin w.length → Bool := fun top d =>
    if hd : ∃ x, c x = d then BraidSix.wideAt top hd.choose else true
  have hf : ∀ top x, f top (c x) = BraidSix.wideAt top x := fun top x => by
    have hd : ∃ y, c y = c x := ⟨x, rfl⟩
    simp only [f, dif_pos hd]
    exact congrArg _ (Fin.ext (by simpa [c, Fin.ext_iff] using hd.choose_spec))
  have hwide : ∀ top, wide w ((stateEquiv w).symm (f top)) = f top := fun top =>
    (stateEquiv w).apply_symm_apply (f top)
  have hout : ∀ top d, (∀ x, c x ≠ d) → f top d = true := fun top d hd =>
    dif_neg fun ⟨x, hx⟩ => hd x hx
  have hF : IsSixFrame w c a u.length back ((stateEquiv w).symm (f back))
      ((stateEquiv w).symm (f !back)) :=
    ⟨fun x => rfl, hletter, fun x => by rw [hwide, hf], fun x => by rw [hwide, hf],
      fun d hd => by rw [hwide, hwide, hout _ d hd, hout _ d hd]⟩
  have hbefore : (IsSixFrame.before w ((stateEquiv w).symm (f back)) u.length).map
      (fun d => (w.get d).1.1) = u := by
    rw [IsSixFrame.before, List.filter_eq_self.2 fun d hd => ?_, List.map_take, hmap,
      List.take_left]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    simp only [List.getElem_take, List.getElem_finRange, hwide]
    refine hout _ _ fun x e => ?_
    simp [c, Fin.ext_iff] at e hi
    omega
  have hafter : (IsSixFrame.after w ((stateEquiv w).symm (f back)) u.length).map
      (fun d => (w.get d).1.1) = v := by
    rw [IsSixFrame.after, List.filter_eq_self.2 fun d hd => ?_, List.map_drop, hmap,
      ← List.drop_drop, List.drop_left]
    · rfl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    simp only [List.getElem_drop, List.getElem_finRange, hwide]
    refine hout _ _ fun x e => ?_
    simp [c, Fin.ext_iff] at e
    omega
  refine ⟨w, c, _, _, hF, hbefore, by rw [hF.wideWord_eq, hbefore, hafter], ?_⟩
  rw [hF.symm.wideWord_eq, hF.before_after.1, hF.before_after.2, hbefore, hafter]

end BraidDrawing

end GlFoam
