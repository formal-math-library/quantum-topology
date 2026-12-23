/-
The isotopy relations hold in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.SeamSound
import Canon.Lemmas.FoamCategories.SymModel.Slide
import Canon.Lemmas.FoamCategories.SymModel.Zigzag

/-!
# Isotopies in the colouring model

* `FoamCat.SymModel.exists_of_mem_webSucc_step`: a vertex at a place of a colouring.
* `FoamCat.SymModel.stateOp_isotopyRel`: the zigzags, the exchanges of heights, the slides and
  the equality of the mates vanish on the paths.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ}

/-- A vertex at a place of a colouring in three parts. -/
theorem exists_of_mem_webSucc_step {w : Vertex} {pre W post c' : List (Finset (Fin n))} {p : ℕ}
    (hp : pre.length = p) (hW : W.length = w.input.length)
    (h : c' ∈ webSucc (w.step p) (pre ++ W ++ post)) :
    ∃ W' ∈ webSucc (w.step 0) W, c' = pre ++ W' ++ post := by
  subst hp
  rw [step_eq_shift, webSucc_shift (hW.symm ▸ stepLength_vertex w), Finset.mem_image] at h
  obtain ⟨W', hW', rfl⟩ := h
  exact ⟨W', hW', rfl⟩

variable {K : Type*} [Field K] {x : Fin n → K}

/-- **The isotopy relations hold.** -/
theorem stateOp_isotopyRel (hx : Function.Injective x) {o : Option (List ℕ)}
    {u v : List WebStep} {ρ : FoamCell K} (hρ : ρ ∈ isotopyRel K n o u v)
    {c c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} (hc : webOk o c)
    (hs : IsPath (succStep webSucc) u c c' s) :
    stateOp (foamLoc x) ρ (single s 1) = 0 := by
  simp only [isotopyRel, Set.mem_ofPred_eq] at hρ
  rcases hρ with ⟨L, a, b, R, rfl, rfl, -, h⟩ | ⟨L, a, b, R, rfl, rfl, -, h⟩ |
    ⟨L, w₁, M, w₂, R, rfl, h⟩ | ⟨L, w, M, π, R, rfl, rfl, -, rfl⟩ |
    ⟨L, π, M, w, R, rfl, rfl, -, rfl⟩ | ⟨L, a, b, e, R, rfl, h⟩
  · exact stateOp_mergeZigzag hx h hc hs
  · exact stateOp_splitZigzag hx h hc hs
  · exact stateOp_interchange_inverse
      (h.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩) hc hs
  · obtain ⟨l, hl, hc⟩ := hc
    cases hl
    obtain ⟨c₁, CR, rfl, h₁, -⟩ := List.map_eq_append_iff.1 hc
    obtain ⟨c₂, T, rfl, h₂, hT⟩ := List.map_eq_append_iff.1 h₁
    obtain ⟨c₃, N, rfl, h₃, hN⟩ := List.map_eq_append_iff.1 h₂
    obtain ⟨CL, W, rfl, hL, hW⟩ := List.map_eq_append_iff.1 h₃
    replace hL : CL.length = L.length := by simpa using congrArg List.length hL
    replace hN : N.length = M.length := by simpa using congrArg List.length hN
    replace hW : W.length = w.input.length := by simpa using congrArg List.length hW
    obtain ⟨d, r, hd, hstep, rfl⟩ := hs
    obtain ⟨m, hm⟩ := wordLength_bottom π
    rw [show π.source.length = T.length by simpa using (congrArg List.length hT).symm] at hm
    rw [show L.length + w.input.length + M.length = (CL ++ W ++ N).length by
      simp [hL, hW, hN, Nat.add_assoc], isPath_shift hm] at hd
    obtain ⟨T', t, ht, rfl, rfl⟩ := hd
    obtain ⟨W', hW', rfl⟩ := exists_of_mem_webSucc_step hL hW
      (post := N ++ T' ++ CR) (by simpa [succStep, List.append_assoc] using hstep)
    have h := stateOp_slideLeft x (R := R) (CR := CR) hL hN hW hW' hT ht
    simpa [List.append_assoc] using h
  · obtain ⟨l, hl, hc⟩ := hc
    cases hl
    obtain ⟨c₁, CR, rfl, h₁, -⟩ := List.map_eq_append_iff.1 hc
    obtain ⟨c₂, W, rfl, h₂, hW⟩ := List.map_eq_append_iff.1 h₁
    obtain ⟨c₃, N, rfl, h₃, hN⟩ := List.map_eq_append_iff.1 h₂
    obtain ⟨CL, T, rfl, hL, hT⟩ := List.map_eq_append_iff.1 h₃
    replace hL : CL.length = L.length := by simpa using congrArg List.length hL
    replace hN : N.length = M.length := by simpa using congrArg List.length hN
    replace hW : W.length = w.input.length := by simpa using congrArg List.length hW
    obtain ⟨d, r, hd, hstep, rfl⟩ := hs
    obtain ⟨m, hm⟩ := wordLength_bottom π
    rw [show π.source.length = T.length by simpa using (congrArg List.length hT).symm] at hm
    have hc' : CL ++ T ++ N ++ W ++ CR = CL ++ T ++ (N ++ W ++ CR) := by simp [List.append_assoc]
    rw [hc', ← hL, isPath_shift hm] at hd
    obtain ⟨T', t, ht, rfl, rfl⟩ := hd
    rw [show (stateAfter n π.bottom π.source).length = T'.length by
      rw [← hT, stateAfter_of_isPath ht, List.length_map]] at hstep ⊢
    obtain ⟨W', hW', rfl⟩ := exists_of_mem_webSucc_step (pre := CL ++ T' ++ N) (W := W) (w := w)
      (p := L.length + T'.length + M.length) (by simp [hL, hN, Nat.add_assoc]) hW
      (post := CR) (by simpa [succStep, List.append_assoc] using hstep)
    have h := stateOp_slideRight x (R := R) (CR := CR) (q := L.length + π.source.length + M.length)
      (p := L.length + T'.length + M.length) hL hN hW hW' hT ht
    simpa [List.append_assoc] using h
  · refine stateOp_mates hx (h.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩) hc hs

end FoamCat.SymModel
