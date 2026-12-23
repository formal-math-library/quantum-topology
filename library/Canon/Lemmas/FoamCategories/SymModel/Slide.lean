/-
Foams slide past distant vertices in the colouring model.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.SymModel.Interchange

/-!
# Slides past a distant vertex

A vertex slides along a word of distant vertices by exchanges of heights of weight one, and the
weight of a piece of foam only sees the facets of that piece.  So the two ways around agree.

* `FoamCat.SymModel.stateOp_slideLeftVertex`, `FoamCat.SymModel.stateOp_slideRightVertex`: a
  vertex slides along a word.
* `FoamCat.SymModel.stateOp_slideLeft`, `FoamCat.SymModel.stateOp_slideRight`: the relations.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ}

/-- A vertex changes only the facets at its own place. -/
theorem exists_of_mem_webSucc {l : WebStep} {d d' : List (Finset (Fin n))} (h : d' ∈ webSucc l d)
    (t : List ℕ) :
    ∃ D₁ V V' D₂, d = D₁ ++ V ++ D₂ ∧ d' = D₁ ++ V' ++ D₂ ∧ D₁.length = l.pos ∧
      V.length = (l.vertex t).input.length ∧ V' ∈ webSucc ((l.vertex t).step 0) V := by
  cases l with
  | merge p =>
    obtain ⟨pre, A, B, post, hp, hd, hne, rfl, rfl⟩ := mem_mergeSucc.1 h
    exact ⟨pre, [A, B], [A ∪ B], post, rfl, rfl, hp, rfl,
      mem_mergeSucc.2 ⟨[], A, B, [], rfl, hd, hne, rfl, rfl⟩⟩
  | split p a =>
    obtain ⟨pre, A, B, post, hp, hd, ha, hA, hB, rfl, rfl⟩ := mem_splitSucc.1 h
    exact ⟨pre, [A ∪ B], [A, B], post, rfl, rfl, hp, rfl,
      mem_splitSucc.2 ⟨[], A, B, [], rfl, hd, ha, hA, hB, rfl, rfl⟩⟩

/-- The labels after a word are those of the end of a path. -/
theorem stateAfter_of_isPath {w : List WebStep} {c c' : List (Finset (Fin n))}
    {s : List (List (Finset (Fin n)))} (h : IsPath (succStep webSucc) w c c' s) :
    stateAfter n w (c.map Finset.card) = c'.map Finset.card := by
  obtain ⟨l, e, hl⟩ := stepsAllowed_webSucc.ok_of_isPath (a := some (c.map Finset.card))
    ⟨_, rfl, rfl⟩ h
  rw [stateAfter, e, Option.getD_some, ← hl]

variable {K : Type*} [Field K] (x : Fin n → K)

/-- The weight of a piece only sees the facets of the piece. -/
theorem foamWeight_context {π : FoamPiece} {left right : List ℕ}
    {pre post T T' : List (Finset (Fin n))} {t s s' : List (List (Finset (Fin n)))}
    (hp : left.length = pre.length) (hT : T.length = π.source.length)
    (h : IsPath (succStep webSucc) π.bottom T T' t) :
    foamWeight x ⟨left, π, right⟩ (t.map fun d => pre ++ d ++ post) s =
      foamWeight x ⟨[], π, []⟩ t s' := by
  cases π with
  | dot a j =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨S, rfl⟩ := List.length_eq_one_iff.1 hT
    simp [foamWeight, hp, List.getD_eq_getElem?_getD]
  | zip a b =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨A, B, rfl⟩ := List.length_eq_two.1 hT
    simp [foamWeight, hp, List.getD_eq_getElem?_getD]
  | cap a b =>
    obtain ⟨d, t₁, ⟨d₀, t₀, ⟨rfl, rfl⟩, hd, rfl⟩, -, rfl⟩ := h
    obtain ⟨A, B, rfl⟩ := List.length_eq_two.1 (length_of_mem_webSucc (m' := 2)
      (show StepLength (WebStep.split 0 a) d₀.length 2 by
        rw [hT]; exact ⟨le_refl _, rfl⟩) hd)
    simp [foamWeight, hp, List.getD_eq_getElem?_getD]
  | _ => simp [foamWeight]

/-- A piece between sheets acts as it does alone. -/
theorem stateOp_piece_context {π : FoamPiece} {left right : List ℕ} {uw vw : List WebStep}
    {P Q : List (List (Finset (Fin n)))} {pre post T T' : List (Finset (Fin n))}
    {t : List (List (Finset (Fin n)))} (hP : P.length = uw.length) (hQ : Q.length = vw.length)
    (hp : left.length = pre.length) (hT : T.length = π.source.length)
    (h : IsPath (succStep webSucc) π.bottom T T' t) :
    stateOp (foamLoc x) (FreeAlgebra.ι K (uw, (⟨left, π, right⟩ : FoamGen), vw))
        (single (P ++ (t.map fun d => pre ++ d ++ post) ++ Q) 1) =
      ∑ t' ∈ pathsBetween webSucc π.top T T',
        single (P ++ (t'.map fun d => pre ++ d ++ post) ++ Q) (foamWeight x ⟨[], π, []⟩ t t') := by
  obtain ⟨m, hm⟩ := wordLength_bottom π
  obtain ⟨m', hm'⟩ := wordLength_top π
  rw [← hT] at hm hm'
  have hbot : IsPath (succStep webSucc) (⟨left, π, right⟩ : FoamGen).dom (pre ++ T ++ post)
      (pre ++ T' ++ post) (t.map fun d => pre ++ d ++ post) := by
    rw [show (⟨left, π, right⟩ : FoamGen).dom = π.bottom.map (WebStep.shift pre.length) by
      rw [← hp]; rfl, isPath_shift hm]
    exact ⟨T', t, h, rfl, rfl⟩
  rw [foamLoc, stateOp_layer_weightLoc webSucc FoamGen.cod _ _ hP hQ hbot,
    show (⟨left, π, right⟩ : FoamGen).cod = π.top.map (WebStep.shift pre.length) by
      rw [← hp]; rfl,
    pathsBetween_shift hm', Finset.sum_image fun _ _ _ _ e =>
      List.map_injective_iff.2 (context_injective pre post) e]
  exact Finset.sum_congr rfl fun t' _ => by rw [foamWeight_context x hp hT h (s' := t')]

variable {L M R : List ℕ} {w : Vertex} {CL N W W' CR : List (Finset (Fin n))}
  (hL : CL.length = L.length) (hN : N.length = M.length) (hW : W.length = w.input.length)
  (hW' : W' ∈ webSucc (w.step 0) W)
include hL hN hW hW'

/-- **A vertex on the left slides along a word.** -/
theorem stateOp_slideLeftVertex {z : List WebStep} {T T' : List (Finset (Fin n))}
    {t : List (List (Finset (Fin n)))} (h : IsPath (succStep webSucc) z T T' t) :
    stateOp (foamLoc x) (slideLeftVertex K n L w M R z (T.map Finset.card))
        (single ((CL ++ W' ++ N ++ T' ++ CR) :: t.map fun d => CL ++ W ++ N ++ d ++ CR) 1) =
      single ((t.map fun d => CL ++ W' ++ N ++ d ++ CR) ++ [CL ++ W ++ N ++ T ++ CR])
        (1 : K) := by
  induction z generalizing T' t with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    simp [slideLeftVertex]
  | cons l rest ih =>
    obtain ⟨d, t', hd, hstep, rfl⟩ := h
    obtain ⟨r, rfl⟩ := hd.exists_cons
    simp only [slideLeftVertex, stateAfter_of_isPath hd, stateOp_mul, LinearMap.comp_apply]
    set v := l.vertex (d.map Finset.card) with hv
    obtain ⟨D₁, V, V', D₂, e₁, e₂, hD₁, hV, hV'⟩ := exists_of_mem_webSucc hstep (d.map Finset.card)
    rw [← hv] at hV hV'
    have hlen : (N ++ D₁).length = (M ++ (d.map Finset.card).take l.pos).length := by
      rw [List.length_append, List.length_append, List.length_take, List.length_map, hN, e₁,
        List.length_append, List.length_append, hD₁]
      omega
    have hr : (r.map fun d => CL ++ W ++ N ++ d ++ CR).length =
        (rest.map (WebStep.shift (L.length + w.input.length + M.length))).length := by
      simpa using hd.length_eq
    have h₁ := stateOp_interchange x (K := K) (u := w) (v := v) (uw := [])
      (vw := rest.map (WebStep.shift (L.length + w.input.length + M.length))) (pre := [])
      (post := r.map fun d => CL ++ W ++ N ++ d ++ CR)
      (R := (d.map Finset.card).drop (l.pos + v.input.length) ++ R)
      (N := M ++ (d.map Finset.card).take l.pos) (CR := D₂ ++ CR) rfl hr hL hW hlen hV hW' hV'
    have eV : ∀ U, CL ++ (U ++ (N ++ D₁) ++ V) ++ (D₂ ++ CR) = CL ++ U ++ N ++ d ++ CR :=
      fun U => by simp [e₁, List.append_assoc]
    have eV' : ∀ U, CL ++ (U ++ (N ++ D₁) ++ V') ++ (D₂ ++ CR) = CL ++ U ++ N ++ T' ++ CR :=
      fun U => by simp [e₂, List.append_assoc]
    rw [eV W, eV W', eV' W, eV' W'] at h₁
    simp only [List.nil_append, List.cons_append, List.map_cons] at h₁ ⊢
    rw [h₁]
    have h₂ := LinearMap.congr_fun (stateOp_whisk_comp_embed (foamLoc x)
      [l.shift (L.length + w.output.length + M.length)] []
      (pre := [CL ++ W' ++ N ++ T' ++ CR]) (post := []) rfl rfl
      (slideLeftVertex K n L w M R rest (T.map Finset.card)))
      (single ((CL ++ W' ++ N ++ d ++ CR) :: (d :: r).map fun d => CL ++ W ++ N ++ d ++ CR) 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, ih hd, embed_single] at h₂
    simpa using h₂

/-- **A vertex on the right slides along a word.** -/
theorem stateOp_slideRightVertex {z : List WebStep} {T T' : List (Finset (Fin n))}
    {t : List (List (Finset (Fin n)))} (h : IsPath (succStep webSucc) z T T' t) :
    stateOp (foamLoc x) (slideRightVertex K n L M w R z (T.map Finset.card))
        (single ((CL ++ T' ++ (N ++ W' ++ CR)) :: t.map fun d => CL ++ d ++ (N ++ W ++ CR)) 1) =
      single ((t.map fun d => CL ++ d ++ (N ++ W' ++ CR)) ++ [CL ++ T ++ (N ++ W ++ CR)])
        (1 : K) := by
  induction z generalizing T' t with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    simp [slideRightVertex]
  | cons l rest ih =>
    obtain ⟨d, t', hd, hstep, rfl⟩ := h
    obtain ⟨r, rfl⟩ := hd.exists_cons
    simp only [slideRightVertex, stateAfter_of_isPath hd, stateOp_mul, LinearMap.comp_apply]
    set v := l.vertex (d.map Finset.card) with hv
    obtain ⟨D₁, V, V', D₂, e₁, e₂, hD₁, hV, hV'⟩ := exists_of_mem_webSucc hstep (d.map Finset.card)
    rw [← hv] at hV hV'
    have hlen : (D₂ ++ N).length =
        ((d.map Finset.card).drop (l.pos + v.input.length) ++ M).length := by
      rw [List.length_append, List.length_append, List.length_drop, List.length_map, hN, e₁,
        List.length_append, List.length_append, hD₁, hV]
      omega
    have hleft : (CL ++ D₁).length = (L ++ (d.map Finset.card).take l.pos).length := by
      rw [List.length_append, List.length_append, List.length_take, List.length_map, hL, e₁,
        List.length_append, List.length_append, hD₁]
      omega
    have hr : (r.map fun d => CL ++ d ++ (N ++ W ++ CR)).length =
        (rest.map (WebStep.shift L.length)).length := by
      simpa using hd.length_eq
    have h₁ := stateOp_interchangeInv x (K := K) (u := v) (v := w) (uw := [])
      (vw := rest.map (WebStep.shift L.length)) (pre := [])
      (post := r.map fun d => CL ++ d ++ (N ++ W ++ CR))
      (L := L ++ (d.map Finset.card).take l.pos)
      (R := R) (N := (d.map Finset.card).drop (l.pos + v.input.length) ++ M)
      (CR := CR) rfl hr hleft hV hlen hW hV' hW'
    have eV : ∀ U, CL ++ D₁ ++ (V ++ (D₂ ++ N) ++ U) ++ CR = CL ++ d ++ (N ++ U ++ CR) :=
      fun U => by simp [e₁, List.append_assoc]
    have eV' : ∀ U, CL ++ D₁ ++ (V' ++ (D₂ ++ N) ++ U) ++ CR = CL ++ T' ++ (N ++ U ++ CR) :=
      fun U => by simp [e₂, List.append_assoc]
    rw [eV W, eV W', eV' W, eV' W'] at h₁
    simp only [List.nil_append, List.cons_append, List.map_cons] at h₁ ⊢
    rw [h₁]
    have h₂ := LinearMap.congr_fun (stateOp_whisk_comp_embed (foamLoc x)
      [l.shift L.length] [] (pre := [CL ++ T' ++ (N ++ W' ++ CR)]) (post := []) rfl rfl
      (slideRightVertex K n L M w R rest (T.map Finset.card)))
      (single ((CL ++ d ++ (N ++ W' ++ CR)) :: (d :: r).map fun d => CL ++ d ++ (N ++ W ++ CR)) 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, ih hd, embed_single] at h₂
    simpa using h₂

variable {π : FoamPiece} {T T' : List (Finset (Fin n))} {t : List (List (Finset (Fin n)))}

/-- **A piece slides past a vertex on its left.** -/
theorem stateOp_slideLeft (hT : T.map Finset.card = π.source)
    (h : IsPath (succStep webSucc) π.bottom T T' t) :
    stateOp (foamLoc x)
        (FreeAlgebra.ι K ([w.step L.length], (⟨L ++ w.input ++ M, π, R⟩ : FoamGen), []) *
            slideLeftVertex K n L w M R π.top π.source -
          slideLeftVertex K n L w M R π.bottom π.source *
            FreeAlgebra.ι K ([], (⟨L ++ w.output ++ M, π, R⟩ : FoamGen), [w.step L.length]))
        (single ((CL ++ W' ++ N ++ T' ++ CR) :: t.map fun d => CL ++ W ++ N ++ d ++ CR) 1) = 0 := by
  have hW'l : W'.length = w.output.length :=
    length_of_mem_webSucc (hW.symm ▸ stepLength_vertex w) hW'
  have hTl : T.length = π.source.length := by rw [← hT, List.length_map]
  rw [← hT]
  simp only [map_sub, LinearMap.sub_apply, stateOp_mul, LinearMap.comp_apply]
  have e₁ := stateOp_piece_context x (K := K) (right := R) (uw := [w.step L.length]) (vw := [])
    (left := L ++ w.input ++ M) (P := [CL ++ W' ++ N ++ T' ++ CR]) (Q := [])
    (pre := CL ++ W ++ N) (post := CR) rfl rfl (by simp [hL, hW, hN]) hTl h
  have e₂ := stateOp_piece_context x (K := K) (right := R) (uw := []) (vw := [w.step L.length])
    (left := L ++ w.output ++ M) (P := []) (Q := [CL ++ W ++ N ++ T ++ CR])
    (pre := CL ++ W' ++ N) (post := CR) rfl rfl (by simp [hL, hW'l, hN]) hTl h
  simp only [List.cons_append, List.nil_append, List.append_nil] at e₁ e₂
  rw [e₁, stateOp_slideLeftVertex x hL hN hW hW' h, e₂, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  rw [← Finsupp.smul_single_one, map_smul,
    stateOp_slideLeftVertex x hL hN hW hW' ((mem_pathsBetween webSucc).1 ht'),
    Finsupp.smul_single_one]

/-- **A piece slides past a vertex on its right.** -/
theorem stateOp_slideRight (hT : T.map Finset.card = π.source)
    (h : IsPath (succStep webSucc) π.bottom T T' t) {p q : ℕ} :
    stateOp (foamLoc x)
        (FreeAlgebra.ι K ([w.step p], (⟨L, π, M ++ w.input ++ R⟩ : FoamGen), []) *
            slideRightVertex K n L M w R π.top π.source -
          slideRightVertex K n L M w R π.bottom π.source *
            FreeAlgebra.ι K ([], (⟨L, π, M ++ w.output ++ R⟩ : FoamGen), [w.step q]))
        (single ((CL ++ T' ++ (N ++ W' ++ CR)) :: t.map fun d => CL ++ d ++ (N ++ W ++ CR)) 1) =
      0 := by
  have hTl : T.length = π.source.length := by rw [← hT, List.length_map]
  rw [← hT]
  simp only [map_sub, LinearMap.sub_apply, stateOp_mul, LinearMap.comp_apply]
  have e₁ := stateOp_piece_context x (K := K) (right := M ++ w.input ++ R) (uw := [w.step p])
    (vw := []) (left := L) (P := [CL ++ T' ++ (N ++ W' ++ CR)]) (Q := [])
    (pre := CL) (post := N ++ W ++ CR) rfl rfl hL.symm hTl h
  have e₂ := stateOp_piece_context x (K := K) (right := M ++ w.output ++ R) (uw := [])
    (vw := [w.step q]) (left := L) (P := []) (Q := [CL ++ T ++ (N ++ W ++ CR)])
    (pre := CL) (post := N ++ W' ++ CR) rfl rfl hL.symm hTl h
  simp only [List.cons_append, List.nil_append, List.append_nil] at e₁ e₂
  rw [e₁, stateOp_slideRightVertex x hL hN hW hW' h, e₂, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  rw [← Finsupp.smul_single_one, map_smul,
    stateOp_slideRightVertex x hL hN hW hW' ((mem_pathsBetween webSucc).1 ht'),
    Finsupp.smul_single_one]

end FoamCat.SymModel
