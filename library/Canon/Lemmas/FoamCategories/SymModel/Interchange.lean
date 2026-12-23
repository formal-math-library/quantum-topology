/-
The exchange of the heights of two distant vertices in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.VertexShift
import Canon.Lemmas.FoamCategories.SymModel.FoamPieces

/-!
# Exchanges of heights

Two distant vertices change their own facets only, so the paths through them in either order are
in bijection, and both exchanges have weight one.

* `FoamCat.SymModel.isPath_distant`, `FoamCat.SymModel.isPath_distant'`: the paths in the two
  orders.
* `FoamCat.SymModel.stateOp_interchange`, `FoamCat.SymModel.stateOp_interchangeInv`: the values.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {u v : Vertex} {U U' M V V' CL CR : List (Finset (Fin n))}

/-- The left vertex above the right one. -/
theorem isPath_distant (hU : U.length = u.input.length) (hV : V.length = v.input.length)
    {c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} :
    IsPath (succStep webSucc) [u.step 0, v.step (u.input.length + M.length)] (U ++ M ++ V) c' s ↔
      ∃ U' ∈ webSucc (u.step 0) U, ∃ V' ∈ webSucc (v.step 0) V,
        c' = U' ++ M ++ V' ∧ s = [U' ++ M ++ V', U ++ M ++ V', U ++ M ++ V] := by
  have h₁ : webSucc (v.step (u.input.length + M.length)) (U ++ M ++ V) =
      (webSucc (v.step 0) V).image fun V' => U ++ M ++ V' := by
    have h := webSucc_shift (pre := U ++ M) (t := V) (post := [])
      (hV.symm ▸ stepLength_vertex v)
    rw [List.length_append, hU, ← step_eq_shift] at h
    simpa using h
  have h₂ : ∀ V', webSucc (u.step 0) (U ++ M ++ V') =
      (webSucc (u.step 0) U).image fun U' => U' ++ M ++ V' := fun V' => by
    have h := webSucc_shift (pre := []) (t := U) (post := M ++ V')
      (hU.symm ▸ stepLength_vertex u)
    rw [List.length_nil, ← step_eq_shift] at h
    simpa [List.append_assoc] using h
  simp only [IsPath, succStep]
  constructor
  · rintro ⟨d, s₁, ⟨d₀, s₀, ⟨rfl, rfl⟩, hd, rfl⟩, hc, rfl⟩
    obtain ⟨V', hV', rfl⟩ := Finset.mem_image.1 (h₁ ▸ hd)
    obtain ⟨U', hU', rfl⟩ := Finset.mem_image.1 (h₂ V' ▸ hc)
    exact ⟨U', hU', V', hV', rfl, rfl⟩
  · rintro ⟨U', hU', V', hV', rfl, rfl⟩
    exact ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, h₁.symm ▸ Finset.mem_image_of_mem _ hV', rfl⟩,
      (h₂ V').symm ▸ Finset.mem_image_of_mem _ hU', rfl⟩

/-- The right vertex above the left one. -/
theorem isPath_distant' (hU : U.length = u.input.length) (hV : V.length = v.input.length)
    {c' : List (Finset (Fin n))} {s : List (List (Finset (Fin n)))} :
    IsPath (succStep webSucc) [v.step (u.output.length + M.length), u.step 0] (U ++ M ++ V) c' s ↔
      ∃ U' ∈ webSucc (u.step 0) U, ∃ V' ∈ webSucc (v.step 0) V,
        c' = U' ++ M ++ V' ∧ s = [U' ++ M ++ V', U' ++ M ++ V, U ++ M ++ V] := by
  have h₁ : webSucc (u.step 0) (U ++ M ++ V) =
      (webSucc (u.step 0) U).image fun U' => U' ++ M ++ V := by
    have h := webSucc_shift (pre := []) (t := U) (post := M ++ V)
      (hU.symm ▸ stepLength_vertex u)
    rw [List.length_nil, ← step_eq_shift] at h
    simpa [List.append_assoc] using h
  have h₂ : ∀ U' ∈ webSucc (u.step 0) U, webSucc (v.step (u.output.length + M.length))
      (U' ++ M ++ V) = (webSucc (v.step 0) V).image fun V' => U' ++ M ++ V' := fun U' hU' => by
    have h := webSucc_shift (pre := U' ++ M) (t := V) (post := [])
      (hV.symm ▸ stepLength_vertex v)
    rw [List.length_append, length_of_mem_webSucc (hU.symm ▸ stepLength_vertex u) hU',
      ← step_eq_shift] at h
    simpa using h
  simp only [IsPath, succStep]
  constructor
  · rintro ⟨d, s₁, ⟨d₀, s₀, ⟨rfl, rfl⟩, hd, rfl⟩, hc, rfl⟩
    obtain ⟨U', hU', rfl⟩ := Finset.mem_image.1 (h₁ ▸ hd)
    obtain ⟨V', hV', rfl⟩ := Finset.mem_image.1 (h₂ U' hU' ▸ hc)
    exact ⟨U', hU', V', hV', rfl, rfl⟩
  · rintro ⟨U', hU', V', hV', rfl, rfl⟩
    exact ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, h₁.symm ▸ Finset.mem_image_of_mem _ hU', rfl⟩,
      (h₂ U' hU').symm ▸ Finset.mem_image_of_mem _ hV', rfl⟩

variable {K : Type*} [Field K] (x : Fin n → K) {L R N : List ℕ} {uw vw : List WebStep}
  {pre post : List (List (Finset (Fin n)))}

/-- **An exchange of heights** carries the path of one order to that of the other. -/
theorem stateOp_interchange (hpre : pre.length = uw.length) (hpost : post.length = vw.length)
    (hL : CL.length = L.length) (hU : U.length = u.input.length) (hN : M.length = N.length)
    (hV : V.length = v.input.length) (hU' : U' ∈ webSucc (u.step 0) U)
    (hV' : V' ∈ webSucc (v.step 0) V) :
    stateOp (foamLoc x) (FreeAlgebra.ι K (uw, (⟨L, .interchange u N v, R⟩ : FoamGen), vw))
        (single (pre ++ [CL ++ (U' ++ M ++ V') ++ CR, CL ++ (U ++ M ++ V') ++ CR,
          CL ++ (U ++ M ++ V) ++ CR] ++ post) 1) =
      single (pre ++ [CL ++ (U' ++ M ++ V') ++ CR, CL ++ (U' ++ M ++ V) ++ CR,
        CL ++ (U ++ M ++ V) ++ CR] ++ post) (1 : K) := by
  set π := FoamPiece.interchange u N v with hπ
  have hlen : (U ++ M ++ V).length = π.source.length := by
    simp [hπ, FoamPiece.source, hU, hN, hV]
  obtain ⟨m, hm⟩ := wordLength_bottom π
  obtain ⟨m', hm'⟩ := wordLength_top π
  rw [← hlen] at hm hm'
  have hbot : IsPath (succStep webSucc) (⟨L, π, R⟩ : FoamGen).dom (CL ++ (U ++ M ++ V) ++ CR)
      (CL ++ (U' ++ M ++ V') ++ CR)
      [CL ++ (U' ++ M ++ V') ++ CR, CL ++ (U ++ M ++ V') ++ CR, CL ++ (U ++ M ++ V) ++ CR] := by
    rw [show (⟨L, π, R⟩ : FoamGen).dom = π.bottom.map (WebStep.shift CL.length) by
      rw [hL]; rfl, isPath_shift hm]
    refine ⟨_, [U' ++ M ++ V', U ++ M ++ V', U ++ M ++ V], ?_, rfl, rfl⟩
    simp only [hπ, FoamPiece.bottom, ← hN]
    exact (isPath_distant hU hV).2 ⟨U', hU', V', hV', rfl, rfl⟩
  rw [foamLoc, stateOp_layer_weightLoc webSucc FoamGen.cod _ _ hpre hpost hbot,
    show (⟨L, π, R⟩ : FoamGen).cod = π.top.map (WebStep.shift CL.length) by rw [hL]; rfl,
    pathsBetween_shift hm',
    show pathsBetween webSucc π.top (U ++ M ++ V) (U' ++ M ++ V') =
      {[U' ++ M ++ V', U' ++ M ++ V, U ++ M ++ V]} by
      ext s
      rw [mem_pathsBetween, Finset.mem_singleton]
      simp only [hπ, FoamPiece.top, ← hN]
      rw [isPath_distant' hU hV]
      constructor
      · rintro ⟨A, hA, B, hB, e, rfl⟩
        rw [List.append_assoc, List.append_assoc] at e
        obtain ⟨rfl, e'⟩ := List.append_inj e (by
          rw [length_of_mem_webSucc (hU.symm ▸ stepLength_vertex u) hA,
            length_of_mem_webSucc (hU.symm ▸ stepLength_vertex u) hU'])
        obtain rfl := List.append_cancel_left e'
        rfl
      · rintro rfl
        exact ⟨U', hU', V', hV', rfl, rfl⟩,
    Finset.image_singleton, Finset.sum_singleton]
  simp [foamWeight, hπ]

/-- **The reverse exchange of heights.** -/
theorem stateOp_interchangeInv (hpre : pre.length = uw.length) (hpost : post.length = vw.length)
    (hL : CL.length = L.length) (hU : U.length = u.input.length) (hN : M.length = N.length)
    (hV : V.length = v.input.length) (hU' : U' ∈ webSucc (u.step 0) U)
    (hV' : V' ∈ webSucc (v.step 0) V) :
    stateOp (foamLoc x) (FreeAlgebra.ι K (uw, (⟨L, .interchangeInv u N v, R⟩ : FoamGen), vw))
        (single (pre ++ [CL ++ (U' ++ M ++ V') ++ CR, CL ++ (U' ++ M ++ V) ++ CR,
          CL ++ (U ++ M ++ V) ++ CR] ++ post) 1) =
      single (pre ++ [CL ++ (U' ++ M ++ V') ++ CR, CL ++ (U ++ M ++ V') ++ CR,
        CL ++ (U ++ M ++ V) ++ CR] ++ post) (1 : K) := by
  set π := FoamPiece.interchangeInv u N v with hπ
  have hlen : (U ++ M ++ V).length = π.source.length := by
    simp [hπ, FoamPiece.source, hU, hN, hV]
  obtain ⟨m, hm⟩ := wordLength_bottom π
  obtain ⟨m', hm'⟩ := wordLength_top π
  rw [← hlen] at hm hm'
  have hbot : IsPath (succStep webSucc) (⟨L, π, R⟩ : FoamGen).dom (CL ++ (U ++ M ++ V) ++ CR)
      (CL ++ (U' ++ M ++ V') ++ CR)
      [CL ++ (U' ++ M ++ V') ++ CR, CL ++ (U' ++ M ++ V) ++ CR, CL ++ (U ++ M ++ V) ++ CR] := by
    rw [show (⟨L, π, R⟩ : FoamGen).dom = π.bottom.map (WebStep.shift CL.length) by
      rw [hL]; rfl, isPath_shift hm]
    refine ⟨_, [U' ++ M ++ V', U' ++ M ++ V, U ++ M ++ V], ?_, rfl, rfl⟩
    simp only [hπ, FoamPiece.bottom, ← hN]
    exact (isPath_distant' hU hV).2 ⟨U', hU', V', hV', rfl, rfl⟩
  rw [foamLoc, stateOp_layer_weightLoc webSucc FoamGen.cod _ _ hpre hpost hbot,
    show (⟨L, π, R⟩ : FoamGen).cod = π.top.map (WebStep.shift CL.length) by rw [hL]; rfl,
    pathsBetween_shift hm',
    show pathsBetween webSucc π.top (U ++ M ++ V) (U' ++ M ++ V') =
      {[U' ++ M ++ V', U ++ M ++ V', U ++ M ++ V]} by
      ext s
      rw [mem_pathsBetween, Finset.mem_singleton]
      simp only [hπ, FoamPiece.top, ← hN]
      rw [isPath_distant hU hV]
      constructor
      · rintro ⟨A, hA, B, hB, e, rfl⟩
        rw [List.append_assoc, List.append_assoc] at e
        obtain ⟨rfl, e'⟩ := List.append_inj e (by
          rw [length_of_mem_webSucc (hU.symm ▸ stepLength_vertex u) hA,
            length_of_mem_webSucc (hU.symm ▸ stepLength_vertex u) hU'])
        obtain rfl := List.append_cancel_left e'
        rfl
      · rintro rfl
        exact ⟨U', hU', V', hV', rfl, rfl⟩,
    Finset.image_singleton, Finset.sum_singleton]
  simp [foamWeight, hπ]

end FoamCat.SymModel
