/-
A vertex slides past a web standing beside it.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.LocalPieces

/-!
# A vertex slides past a web beside it

`slideLeftVertex` moves a vertex from above a web that stands to its right to below it, and
`slideRightVertex` one that stands to the left.

* `FoamCat.slideLeftVertex_mem`, `FoamCat.slideRightVertex_mem`: the webs between which they go.
* `FoamCat.slideLeftVertex_append`, `FoamCat.slideRightVertex_append`: composite webs.
* `FoamCat.slideLeftVertex_natural`, `FoamCat.slideRightVertex_natural`: every foam between two
  webs beside the vertex commutes with the slide.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The labels after a web that leaves a sequence non-zero. -/
theorem stateAfter_eq {z : List WebStep} {s t : List ℕ}
    (h : wordAct (webAct n) z (some s) = some t) : stateAfter n z s = t := by
  simp [stateAfter, h]

/-- The labels after a composite web. -/
theorem stateAfter_append {y z : List WebStep} {s r : List ℕ}
    (h : wordAct (webAct n) z (some s) = some r) :
    stateAfter n (y ++ z) s = stateAfter n y r := by
  simp [stateAfter, wordAct_append, h]

/-- A web beside further labels acts as before. -/
theorem wordAct_beside {z : List WebStep} {s t : List ℕ}
    (h : wordAct (webAct n) z (some s) = some t) (A B : List ℕ) {q : ℕ} (hq : q = A.length) :
    wordAct (webAct n) (z.map (WebStep.shift q)) (some (A ++ s ++ B)) = some (A ++ t ++ B) :=
  hq ▸ wordAct_map_shift h A B

/-- A foam `g` between two parts of a web commutes with three slides past the three parts when
it commutes with the middle one: the interchange law applied twice. -/
theorem three_slides {e₀ e₁ e₂ e₃ : WebStep} {o o₁ o₁' o₂ : Option (List ℕ)}
    {uI uO dI dO cI cO vI vO : List WebStep} {g g' U T D V : FoamCell k}
    (hv : wordAct (webAct n) vI o = o₁)
    (hd : wordAct (webAct n) (dI ++ vI) o = o₂)
    (hev : wordAct (webAct n) (e₁ :: vI) o = o₁')
    (hg : g ∈ foamCells k n o₁ dI cI) (hg' : g' ∈ foamCells k n o₁' dO cO)
    (hU : U ∈ foamCells k n o₂ (e₃ :: uI) (uO ++ [e₂]))
    (hT : T ∈ foamCells k n o₁ (e₂ :: cI) (cO ++ [e₁]))
    (hD : D ∈ foamCells k n o₁ (e₂ :: dI) (dO ++ [e₁]))
    (hV : V ∈ foamCells k n o (e₁ :: vI) (vO ++ [e₀]))
    (G : FoamEq k n o₁ (e₂ :: dI) (cO ++ [e₁])
      (whisk k [e₂] [] g * T) (D * whisk k [] [e₁] g')) :
    FoamEq k n o (e₃ :: (uI ++ dI ++ vI)) (uO ++ cO ++ vO ++ [e₀])
      (whisk k (e₃ :: uI) vI g * whisk k [] (cI ++ vI) U * whisk k uO vI T *
        whisk k (uO ++ cO) [] V)
      (whisk k [] (dI ++ vI) U * whisk k uO vI D * whisk k (uO ++ dO) [] V *
        whisk k uO (vO ++ [e₀]) g') := by
  have S₁ := FoamEq.exchange (whisk_mem (X := dI ++ vI) (Y := cI ++ vI) [] vI hg hv (by simp)
    (by simp)) hd hU
  have G' := G.whisk uO vI hv rfl rfl
  have S₃ := (FoamEq.exchange (q := dO) (r := cO) hV hev hg').whisk uO [] rfl rfl rfl
  have mU := whisk_mem (X := e₃ :: (uI ++ dI ++ vI)) (Y := uO ++ [e₂] ++ dI ++ vI) [] (dI ++ vI)
    hU hd (by simp) (by simp)
  have mT := whisk_mem (X := uO ++ [e₂] ++ cI ++ vI) (Y := uO ++ cO ++ [e₁] ++ vI) uO vI hT hv
    (by simp) (by simp)
  have mD := whisk_mem (X := uO ++ [e₂] ++ dI ++ vI) (Y := uO ++ dO ++ [e₁] ++ vI) uO vI hD hv
    (by simp) (by simp)
  have mV := whisk_mem (X := uO ++ cO ++ [e₁] ++ vI) (Y := uO ++ cO ++ vO ++ [e₀]) (uO ++ cO) []
    hV rfl (by simp) (by simp)
  simp only [whisk_whisk, map_mul, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, mul_assoc] at S₁ G' S₃ mU mT mD mV ⊢
  have E₁ := S₁.symm.mul_right (mul_mem_cells mT mV)
  have E₂ := FoamEq.mul_left mU (G'.mul_right mV)
  have E₃ := FoamEq.mul_left (mul_mem_cells mU mD) S₃
  simp only [mul_assoc] at E₁ E₂ E₃
  exact E₁.trans (E₂.trans E₃)

section Left

variable (L : List ℕ) (w : Vertex) (M R : List ℕ)

/-- A slide past a web with a given last vertex. -/
theorem slideLeftVertex_cons {rest : List WebStep} {s A B : List ℕ} (v : Vertex)
    (h : wordAct (webAct n) rest (some s) = some (A ++ v.input ++ B)) :
    slideLeftVertex k n L w M R (v.step A.length :: rest) s =
      FreeAlgebra.ι k (([] : List WebStep), (⟨L, .interchange w (M ++ A) v, B ++ R⟩ : FoamGen),
          rest.map (WebStep.shift (L.length + w.input.length + M.length))) *
        whisk k [v.step (L.length + w.output.length + M.length + A.length)] []
          (slideLeftVertex k n L w M R rest s) := by
  rw [slideLeftVertex, stateAfter_eq h, Vertex.vertex_step]
  simp [Vertex.shift_step, List.drop_append, List.drop_eq_nil_of_le]

/-- A slide goes from the web with the vertex above to the web with the vertex below. -/
theorem slideLeftVertex_mem {z : List WebStep} {s t : List ℕ} (hw : w.Fits n)
    (hz : wordAct (webAct n) z (some s) = some t) :
    slideLeftVertex k n L w M R z s ∈ foamCells k n (some (L ++ w.input ++ M ++ s ++ R))
      (w.step L.length :: z.map (WebStep.shift (L.length + w.input.length + M.length)))
      (z.map (WebStep.shift (L.length + w.output.length + M.length)) ++ [w.step L.length]) := by
  induction z generalizing t with
  | nil => exact one_mem_cells_of_eq _ (by simp)
  | cons l rest ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨A, v, B, hv, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideLeftVertex_cons L w M R v hr]
    refine mul_mem_cells (y := v.step (L.length + w.output.length + M.length + A.length) ::
      w.step L.length :: rest.map (WebStep.shift (L.length + w.input.length + M.length))) ?_ ?_
    · have hg := (interchange_gen_mem (k := k) L (M ++ A) (B ++ R) (w.fits_iff.1 hw)
        (v.fits_iff.1 hv)).1
      have := whisk_mem (X := w.step L.length :: (v.step A.length :: rest).map
          (WebStep.shift (L.length + w.input.length + M.length)))
        (Y := v.step (L.length + w.output.length + M.length + A.length) :: w.step L.length ::
          rest.map (WebStep.shift (L.length + w.input.length + M.length)))
        [] (rest.map (WebStep.shift (L.length + w.input.length + M.length))) hg
        ((wordAct_beside hr (L ++ w.input ++ M) R (by simp [Nat.add_assoc])).trans
          (by simp [List.append_assoc]))
        (by simp [Vertex.shift_step, Nat.add_assoc]) (by simp [Nat.add_assoc])
      simpa [whisk_ι] using this
    · refine whisk_mem _ [] (ih hr) rfl (by simp) ?_
      simp [Vertex.shift_step, Nat.add_assoc]

/-- A slide past a composite web is a composite of slides. -/
theorem slideLeftVertex_append (y : List WebStep) {z : List WebStep} {s r : List ℕ}
    (hz : wordAct (webAct n) z (some s) = some r) :
    slideLeftVertex k n L w M R (y ++ z) s =
      whisk k [] (z.map (WebStep.shift (L.length + w.input.length + M.length)))
          (slideLeftVertex k n L w M R y r) *
        whisk k (y.map (WebStep.shift (L.length + w.output.length + M.length))) []
          (slideLeftVertex k n L w M R z s) := by
  induction y with
  | nil => simp [slideLeftVertex]
  | cons l y ih =>
    simp only [List.cons_append, slideLeftVertex, stateAfter_append hz, ih, map_mul, whisk_whisk,
      whisk_ι, List.map_cons, List.map_append, List.nil_append, List.append_nil, mul_assoc]

/-- A slide past a web that stands between further labels. -/
theorem slideLeftVertex_shift {z : List WebStep} {s t : List ℕ}
    (hz : wordAct (webAct n) z (some s) = some t) (A B : List ℕ) :
    slideLeftVertex k n L w M R (z.map (WebStep.shift A.length)) (A ++ s ++ B) =
      slideLeftVertex k n L w (M ++ A) (B ++ R) z s := by
  induction z generalizing t with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨C, v, D, hv, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideLeftVertex_cons L w (M ++ A) (B ++ R) v hr, List.map_cons, Vertex.shift_step,
      ← List.length_append, slideLeftVertex_cons L w M R v (A := A ++ C) (B := D ++ B)
        ((wordAct_map_shift hr A B).trans (by simp)), ih hr]
    simp [List.append_assoc, Nat.add_assoc]

/-- Every piece commutes with a slide of a vertex on its left. -/
theorem slideLeftVertex_piece {π : FoamPiece} {p : List ℕ} (hw : w.Fits n)
    (hb : wordAct (webAct n) π.bottom (some π.source) = some p)
    (ht : wordAct (webAct n) π.top (some π.source) = some p) :
    FoamEq k n (some (L ++ w.input ++ M ++ π.source ++ R))
      (w.step L.length :: π.bottom.map (WebStep.shift (L.length + w.input.length + M.length)))
      (π.top.map (WebStep.shift (L.length + w.output.length + M.length)) ++ [w.step L.length])
      (FreeAlgebra.ι k ([w.step L.length], (⟨L ++ w.input ++ M, π, R⟩ : FoamGen), []) *
        slideLeftVertex k n L w M R π.top π.source)
      (slideLeftVertex k n L w M R π.bottom π.source *
        FreeAlgebra.ι k ([], (⟨L ++ w.output ++ M, π, R⟩ : FoamGen), [w.step L.length])) := by
  refine FoamEq.of_rel_sub ?_
    (mul_mem_cells (y := w.step L.length ::
        π.top.map (WebStep.shift (L.length + w.input.length + M.length)))
      (ι_mem_cells ⟨?_, ?_, ?_, ?_⟩) (slideLeftVertex_mem L w M R hw ht))
    (mul_mem_cells (slideLeftVertex_mem L w M R hw hb) (ι_mem_cells ⟨?_, ?_, ?_, ?_⟩))
  · simp only [foamRel, Set.mem_union]
    exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl
      ⟨L, w, M, π, R, rfl, rfl, rfl, rfl⟩))))))))
  · simp [FoamGen.reg]
  · exact (wordAct_beside hb (L ++ w.input ++ M) R rfl).trans
      (wordAct_beside ht (L ++ w.input ++ M) R rfl).symm
  · simp [FoamGen.dom, Nat.add_assoc]
  · simp [FoamGen.cod, isDiag_nil_iff, Nat.add_assoc]
  · simp only [FoamGen.reg, wordAct_cons, wordAct_nil]
    simpa [List.append_assoc] using (hw.act L (M ++ π.source ++ R)).symm
  · exact (wordAct_beside hb (L ++ w.output ++ M) R rfl).trans
      (wordAct_beside ht (L ++ w.output ++ M) R rfl).symm
  · simp [FoamGen.dom, Nat.add_assoc]
  · simp [FoamGen.cod, isDiag_nil_iff, Nat.add_assoc]

/-- A layer commutes with a slide of a vertex on its left. -/
theorem slideLeftVertex_layer {l : Layer WebStep FoamGen} {s t : List ℕ} (hw : w.Fits n)
    (h1 : FoamGen.reg l.2.1 = wordAct (webAct n) l.2.2 (some s))
    (h2 : wordAct (webAct n) l.2.1.dom (FoamGen.reg l.2.1) =
      wordAct (webAct n) l.2.1.cod (FoamGen.reg l.2.1))
    (hx : wordAct (webAct n) (l.1 ++ l.2.1.dom ++ l.2.2) (some s) = some t) :
    FoamEq k n (some (L ++ w.input ++ M ++ s ++ R))
      (w.step L.length :: (l.1 ++ l.2.1.dom ++ l.2.2).map
        (WebStep.shift (L.length + w.input.length + M.length)))
      ((l.1 ++ l.2.1.cod ++ l.2.2).map
        (WebStep.shift (L.length + w.output.length + M.length)) ++ [w.step L.length])
      (whisk k [w.step L.length] [] (sheeted k (L ++ w.input ++ M) R (FreeAlgebra.ι k l)) *
        slideLeftVertex k n L w M R (l.1 ++ l.2.1.cod ++ l.2.2) s)
      (slideLeftVertex k n L w M R (l.1 ++ l.2.1.dom ++ l.2.2) s *
        whisk k [] [w.step L.length] (sheeted k (L ++ w.output ++ M) R (FreeAlgebra.ι k l))) := by
  obtain ⟨u, ⟨A, π, B⟩, v⟩ := l
  simp only at h1 h2 hx ⊢
  obtain ⟨r, hr, hr'⟩ := exists_of_wordAct_append hx
  obtain ⟨r', hd, hu⟩ := exists_of_wordAct_append hr'
  obtain rfl : A ++ π.source ++ B = r := Option.some.inj (h1.trans hr)
  obtain ⟨p, hb, ht, rfl⟩ := FoamGen.exists_local ⟨A, π, B⟩ hd h2
  have hc : wordAct (webAct n) (FoamGen.cod ⟨A, π, B⟩) (some (A ++ π.source ++ B)) =
      some (A ++ p ++ B) := wordAct_map_shift ht A B
  have G : FoamEq k n (some (L ++ w.input ++ M ++ (A ++ π.source ++ B) ++ R))
      (w.step L.length :: (FoamGen.dom ⟨A, π, B⟩).map
        (WebStep.shift (L.length + w.input.length + M.length)))
      ((FoamGen.cod ⟨A, π, B⟩).map
        (WebStep.shift (L.length + w.output.length + M.length)) ++ [w.step L.length])
      (whisk k [w.step L.length] [] (FreeAlgebra.ι k ([],
          (⟨L ++ w.input ++ M ++ A, π, B ++ R⟩ : FoamGen), [])) *
        slideLeftVertex k n L w M R (FoamGen.cod ⟨A, π, B⟩) (A ++ π.source ++ B))
      (slideLeftVertex k n L w M R (FoamGen.dom ⟨A, π, B⟩) (A ++ π.source ++ B) *
        whisk k [] [w.step L.length] (FreeAlgebra.ι k ([],
          (⟨L ++ w.output ++ M ++ A, π, B ++ R⟩ : FoamGen), []))) := by
    have h := slideLeftVertex_piece (k := k) L w (M ++ A) (B ++ R) hw hb ht
    simp only [FoamGen.dom, FoamGen.cod, slideLeftVertex_shift L w M R ht A B,
      slideLeftVertex_shift L w M R hb A B, whisk_ι, map_shift_shift]
    simpa [List.append_assoc, Nat.add_assoc] using h
  have gm : FreeAlgebra.ι k ([], (⟨L ++ w.input ++ M ++ A, π, B ++ R⟩ : FoamGen), []) ∈
      foamCells k n (some (L ++ w.input ++ M ++ (A ++ π.source ++ B) ++ R))
      ((FoamGen.dom ⟨A, π, B⟩).map (WebStep.shift (L.length + w.input.length + M.length)))
      ((FoamGen.cod ⟨A, π, B⟩).map (WebStep.shift (L.length + w.input.length + M.length))) := by
    refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩
    · simp [FoamGen.reg]
    · exact (wordAct_beside hb (L ++ w.input ++ M ++ A) (B ++ R) rfl).trans
        (wordAct_beside ht (L ++ w.input ++ M ++ A) (B ++ R) rfl).symm
    · simp [FoamGen.dom, Nat.add_assoc]
    · simp [FoamGen.cod, isDiag_nil_iff, Nat.add_assoc]
  have gm' : FreeAlgebra.ι k ([], (⟨L ++ w.output ++ M ++ A, π, B ++ R⟩ : FoamGen), []) ∈
      foamCells k n (some (L ++ w.output ++ M ++ (A ++ π.source ++ B) ++ R))
      ((FoamGen.dom ⟨A, π, B⟩).map (WebStep.shift (L.length + w.output.length + M.length)))
      ((FoamGen.cod ⟨A, π, B⟩).map (WebStep.shift (L.length + w.output.length + M.length))) := by
    refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩
    · simp [FoamGen.reg]
    · exact (wordAct_beside hb (L ++ w.output ++ M ++ A) (B ++ R) rfl).trans
        (wordAct_beside ht (L ++ w.output ++ M ++ A) (B ++ R) rfl).symm
    · simp [FoamGen.dom, Nat.add_assoc]
    · simp [FoamGen.cod, isDiag_nil_iff, Nat.add_assoc]
  have hvI := wordAct_beside hr (L ++ w.input ++ M) R
    (q := L.length + w.input.length + M.length) (by simp [Nat.add_assoc])
  have hdI := wordAct_append_of_eq hvI (wordAct_beside hd (L ++ w.input ++ M) R
    (q := L.length + w.input.length + M.length) (by simp [Nat.add_assoc]))
  have heI : wordAct (webAct n)
      (w.step L.length :: v.map (WebStep.shift (L.length + w.input.length + M.length)))
      (some (L ++ w.input ++ M ++ s ++ R)) =
      some (L ++ w.output ++ M ++ (A ++ π.source ++ B) ++ R) := by
    rw [wordAct_cons, hvI]
    simpa [List.append_assoc] using hw.act L (M ++ (A ++ π.source ++ B) ++ R)
  have key := three_slides (vO := v.map (WebStep.shift (L.length + w.output.length + M.length)))
    hvI hdI heI gm gm' (slideLeftVertex_mem (k := k) L w M R hw hu)
    (slideLeftVertex_mem (k := k) L w M R hw hc) (slideLeftVertex_mem (k := k) L w M R hw hd)
    (slideLeftVertex_mem (k := k) L w M R hw hr) G
  rw [List.append_assoc u (FoamGen.dom ⟨A, π, B⟩) v, List.append_assoc u (FoamGen.cod ⟨A, π, B⟩) v,
    slideLeftVertex_append L w M R u (wordAct_append_of_eq hr hd),
    slideLeftVertex_append L w M R (FoamGen.dom ⟨A, π, B⟩) hr,
    slideLeftVertex_append L w M R u (wordAct_append_of_eq hr hc),
    slideLeftVertex_append L w M R (FoamGen.cod ⟨A, π, B⟩) hr]
  simpa [whisk_whisk, map_mul, mul_assoc, Nat.add_assoc] using key

/-- Every foam between two webs to the right of a vertex commutes with the slide of the vertex. -/
theorem slideLeftVertex_natural {σ : FoamCell k} {x y : List WebStep} {s t : List ℕ}
    (hw : w.Fits n) (hx : wordAct (webAct n) x (some s) = some t)
    (hσ : σ ∈ foamCells k n (some s) x y) :
    FoamEq k n (some (L ++ w.input ++ M ++ s ++ R))
      (w.step L.length :: x.map (WebStep.shift (L.length + w.input.length + M.length)))
      (y.map (WebStep.shift (L.length + w.output.length + M.length)) ++ [w.step L.length])
      (whisk k [w.step L.length] [] (sheeted k (L ++ w.input ++ M) R σ) *
        slideLeftVertex k n L w M R y s)
      (slideLeftVertex k n L w M R x s *
        whisk k [] [w.step L.length] (sheeted k (L ++ w.output ++ M) R σ)) := by
  induction hσ using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      obtain rfl := isDiag_nil_iff.1 hd
      simp [FoamEq.refl]
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := hd
      have hl : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some s)
          (l.1 ++ l.2.1.dom ++ l.2.2) (l.1 ++ l.2.1.cod ++ l.2.2) [l] := ⟨h1, h2, rfl, rfl⟩
      have hy : wordAct (webAct n) (l.1 ++ l.2.1.cod ++ l.2.2) (some s) = some t :=
        hl.wordAct_eq.symm.trans hx
      have lm := prod_mem_cells (k := k) hl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at lm
      have hw' : wordAct (webAct n) [w.step L.length] (some (L ++ w.input ++ M ++ s ++ R)) =
          some (L ++ w.output ++ M ++ s ++ R) := by
        simpa [List.append_assoc] using hw.act L (M ++ s ++ R)
      have m₁ := whisk_mem (o := some (L ++ w.input ++ M ++ s ++ R))
        (X := w.step L.length :: (l.1 ++ l.2.1.dom ++ l.2.2).map
          (WebStep.shift (L ++ w.input ++ M).length))
        (Y := w.step L.length :: (l.1 ++ l.2.1.cod ++ l.2.2).map
          (WebStep.shift (L ++ w.input ++ M).length)) [w.step L.length] []
        (sheeted_mem (L ++ w.input ++ M) R hx lm) rfl (by simp) (by simp)
      have m₂ := whisk_mem (o := some (L ++ w.input ++ M ++ s ++ R))
        (X := (l.1 ++ l.2.1.cod ++ l.2.2).map (WebStep.shift (L ++ w.output ++ M).length) ++
          [w.step L.length])
        (Y := y.map (WebStep.shift (L ++ w.output ++ M).length) ++ [w.step L.length])
        [] [w.step L.length] (sheeted_mem (L ++ w.output ++ M) R hy (prod_mem_cells (k := k) h4))
        hw' (by simp) (by simp)
      simp only [List.length_append] at m₁ m₂
      have e₁ := FoamEq.mul_left m₁ (ih hy h4)
      have e₂ := (slideLeftVertex_layer (k := k) L w M R hw h1 h2 hx).mul_right m₂
      simp only [List.map_cons, List.prod_cons, map_mul, mul_assoc] at e₁ e₂ ⊢
      exact e₁.trans e₂
  | zero => simp [FoamEq.refl]
  | add a b _ _ ha hb => simpa [add_mul, mul_add] using ha.add hb
  | smul c a _ ha => simpa using ha.smul c

end Left

section Right

variable (L M : List ℕ) (w : Vertex) (R : List ℕ)

/-- A slide past a web with a given last vertex. -/
theorem slideRightVertex_cons {rest : List WebStep} {s A B : List ℕ} (v : Vertex)
    (h : wordAct (webAct n) rest (some s) = some (A ++ v.input ++ B)) :
    slideRightVertex k n L M w R (v.step A.length :: rest) s =
      FreeAlgebra.ι k (([] : List WebStep),
          (⟨L ++ A, .interchangeInv v (B ++ M) w, R⟩ : FoamGen),
          rest.map (WebStep.shift L.length)) *
        whisk k [v.step (L.length + A.length)] [] (slideRightVertex k n L M w R rest s) := by
  rw [slideRightVertex, stateAfter_eq h, Vertex.vertex_step]
  simp [Vertex.shift_step, List.drop_append, List.drop_eq_nil_of_le]

/-- A slide goes from the web with the vertex above to the web with the vertex below. -/
theorem slideRightVertex_mem {z : List WebStep} {s t : List ℕ} (hw : w.Fits n)
    (hz : wordAct (webAct n) z (some s) = some t) :
    slideRightVertex k n L M w R z s ∈ foamCells k n (some (L ++ s ++ M ++ w.input ++ R))
      (w.step (L.length + t.length + M.length) :: z.map (WebStep.shift L.length))
      (z.map (WebStep.shift L.length) ++ [w.step (L.length + s.length + M.length)]) := by
  induction z generalizing t with
  | nil =>
    obtain rfl : s = t := Option.some.inj hz
    exact one_mem_cells_of_eq _ (by simp)
  | cons l rest ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideRightVertex_cons L M w R v hr]
    refine mul_mem_cells (y := v.step (L.length + A.length) ::
      w.step (L.length + (A ++ v.input ++ B).length + M.length) ::
        rest.map (WebStep.shift L.length)) ?_ ?_
    · have hg := (interchange_gen_mem (k := k) (L ++ A) (B ++ M) R (v.fits_iff.1 hv)
        (w.fits_iff.1 hw)).2
      have := whisk_mem (X := w.step (L.length + (A ++ v.output ++ B).length + M.length) ::
          (v.step A.length :: rest).map (WebStep.shift L.length))
        (Y := v.step (L.length + A.length) ::
          w.step (L.length + (A ++ v.input ++ B).length + M.length) ::
            rest.map (WebStep.shift L.length))
        [] (rest.map (WebStep.shift L.length)) hg
        ((show wordAct (webAct n) (rest.map (WebStep.shift L.length))
          (some (L ++ s ++ M ++ w.input ++ R)) = _ from
          (show L ++ s ++ M ++ w.input ++ R = L ++ s ++ (M ++ w.input ++ R) by simp) ▸
            wordAct_beside hr L (M ++ w.input ++ R) rfl).trans (by simp))
        (by simp [Vertex.shift_step, Nat.add_assoc]) (by simp [Nat.add_assoc])
      simpa [whisk_ι] using this
    · refine whisk_mem _ [] (ih hr) rfl (by simp) ?_
      simp [Vertex.shift_step]

/-- A slide past a composite web is a composite of slides. -/
theorem slideRightVertex_append (y : List WebStep) {z : List WebStep} {s r : List ℕ}
    (hz : wordAct (webAct n) z (some s) = some r) :
    slideRightVertex k n L M w R (y ++ z) s =
      whisk k [] (z.map (WebStep.shift L.length)) (slideRightVertex k n L M w R y r) *
        whisk k (y.map (WebStep.shift L.length)) [] (slideRightVertex k n L M w R z s) := by
  induction y with
  | nil => simp [slideRightVertex]
  | cons l y ih =>
    simp only [List.cons_append, slideRightVertex, stateAfter_append hz, ih, map_mul, whisk_whisk,
      whisk_ι, List.map_cons, List.map_append, List.nil_append, List.append_nil, mul_assoc]

/-- A slide past a web that stands between further labels. -/
theorem slideRightVertex_shift {z : List WebStep} {s t : List ℕ}
    (hz : wordAct (webAct n) z (some s) = some t) (A B : List ℕ) :
    slideRightVertex k n L M w R (z.map (WebStep.shift A.length)) (A ++ s ++ B) =
      slideRightVertex k n (L ++ A) (B ++ M) w R z s := by
  induction z generalizing t with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨C, v, D, hv, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideRightVertex_cons (L ++ A) (B ++ M) w R v hr, List.map_cons, Vertex.shift_step,
      ← List.length_append, slideRightVertex_cons L M w R v (A := A ++ C) (B := D ++ B)
        ((wordAct_map_shift hr A B).trans (by simp)), ih hr]
    simp [List.append_assoc, Nat.add_assoc]

/-- Every piece commutes with a slide of a vertex on its right. -/
theorem slideRightVertex_piece {π : FoamPiece} {p : List ℕ} (hw : w.Fits n)
    (hb : wordAct (webAct n) π.bottom (some π.source) = some p)
    (ht : wordAct (webAct n) π.top (some π.source) = some p) :
    FoamEq k n (some (L ++ π.source ++ M ++ w.input ++ R))
      (w.step (L.length + p.length + M.length) :: π.bottom.map (WebStep.shift L.length))
      (π.top.map (WebStep.shift L.length) ++ [w.step (L.length + π.source.length + M.length)])
      (FreeAlgebra.ι k ([w.step (L.length + p.length + M.length)],
          (⟨L, π, M ++ w.input ++ R⟩ : FoamGen), []) *
        slideRightVertex k n L M w R π.top π.source)
      (slideRightVertex k n L M w R π.bottom π.source *
        FreeAlgebra.ι k ([], (⟨L, π, M ++ w.output ++ R⟩ : FoamGen),
          [w.step (L.length + π.source.length + M.length)])) := by
  refine FoamEq.of_rel_sub ?_
    (mul_mem_cells (y := w.step (L.length + p.length + M.length) ::
        π.top.map (WebStep.shift L.length))
      (ι_mem_cells ⟨?_, ?_, ?_, ?_⟩) (slideRightVertex_mem L M w R hw ht))
    (mul_mem_cells (slideRightVertex_mem L M w R hw hb) (ι_mem_cells ⟨?_, ?_, ?_, ?_⟩))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨L, π, M, w, R, ?_, ?_, ?_, ?_⟩)))))))))
    all_goals simp [stateAfter_eq hb]
  · simp [FoamGen.reg]
  · exact (wordAct_beside hb L (M ++ w.input ++ R) rfl).trans
      (wordAct_beside ht L (M ++ w.input ++ R) rfl).symm
  · simp [FoamGen.dom]
  · simp [FoamGen.cod, isDiag_nil_iff]
  · simp only [FoamGen.reg, wordAct_cons, wordAct_nil]
    simpa [List.append_assoc, Nat.add_assoc] using (hw.act (L ++ π.source ++ M) R).symm
  · exact (wordAct_beside hb L (M ++ w.output ++ R) rfl).trans
      (wordAct_beside ht L (M ++ w.output ++ R) rfl).symm
  · simp [FoamGen.dom]
  · simp [FoamGen.cod, isDiag_nil_iff]

/-- A layer commutes with a slide of a vertex on its right. -/
theorem slideRightVertex_layer {l : Layer WebStep FoamGen} {s t : List ℕ} (hw : w.Fits n)
    (h1 : FoamGen.reg l.2.1 = wordAct (webAct n) l.2.2 (some s))
    (h2 : wordAct (webAct n) l.2.1.dom (FoamGen.reg l.2.1) =
      wordAct (webAct n) l.2.1.cod (FoamGen.reg l.2.1))
    (hx : wordAct (webAct n) (l.1 ++ l.2.1.dom ++ l.2.2) (some s) = some t) :
    FoamEq k n (some (L ++ s ++ M ++ w.input ++ R))
      (w.step (L.length + t.length + M.length) ::
        (l.1 ++ l.2.1.dom ++ l.2.2).map (WebStep.shift L.length))
      ((l.1 ++ l.2.1.cod ++ l.2.2).map (WebStep.shift L.length) ++
        [w.step (L.length + s.length + M.length)])
      (whisk k [w.step (L.length + t.length + M.length)] []
          (sheeted k L (M ++ w.input ++ R) (FreeAlgebra.ι k l)) *
        slideRightVertex k n L M w R (l.1 ++ l.2.1.cod ++ l.2.2) s)
      (slideRightVertex k n L M w R (l.1 ++ l.2.1.dom ++ l.2.2) s *
        whisk k [] [w.step (L.length + s.length + M.length)]
          (sheeted k L (M ++ w.output ++ R) (FreeAlgebra.ι k l))) := by
  obtain ⟨u, ⟨A, π, B⟩, v⟩ := l
  simp only at h1 h2 hx ⊢
  obtain ⟨r, hr, hr'⟩ := exists_of_wordAct_append hx
  obtain ⟨r', hd, hu⟩ := exists_of_wordAct_append hr'
  obtain rfl : A ++ π.source ++ B = r := Option.some.inj (h1.trans hr)
  obtain ⟨p, hb, ht, rfl⟩ := FoamGen.exists_local ⟨A, π, B⟩ hd h2
  have hc : wordAct (webAct n) (FoamGen.cod ⟨A, π, B⟩) (some (A ++ π.source ++ B)) =
      some (A ++ p ++ B) := wordAct_map_shift ht A B
  have G : FoamEq k n (some (L ++ (A ++ π.source ++ B) ++ (M ++ w.input ++ R)))
      (w.step (L.length + (A ++ p ++ B).length + M.length) ::
        (FoamGen.dom ⟨A, π, B⟩).map (WebStep.shift L.length))
      ((FoamGen.cod ⟨A, π, B⟩).map (WebStep.shift L.length) ++
        [w.step (L.length + (A ++ π.source ++ B).length + M.length)])
      (whisk k [w.step (L.length + (A ++ p ++ B).length + M.length)] []
          (FreeAlgebra.ι k ([], (⟨L ++ A, π, B ++ M ++ w.input ++ R⟩ : FoamGen), [])) *
        slideRightVertex k n L M w R (FoamGen.cod ⟨A, π, B⟩) (A ++ π.source ++ B))
      (slideRightVertex k n L M w R (FoamGen.dom ⟨A, π, B⟩) (A ++ π.source ++ B) *
        whisk k [] [w.step (L.length + (A ++ π.source ++ B).length + M.length)]
          (FreeAlgebra.ι k ([], (⟨L ++ A, π, B ++ M ++ w.output ++ R⟩ : FoamGen), []))) := by
    have h := slideRightVertex_piece (k := k) (L ++ A) (B ++ M) w R hw hb ht
    simp only [FoamGen.dom, FoamGen.cod, slideRightVertex_shift L M w R ht A B,
      slideRightVertex_shift L M w R hb A B, whisk_ι, map_shift_shift]
    simpa [List.append_assoc, Nat.add_assoc] using h
  have gm : ∀ E : List ℕ, FreeAlgebra.ι k ([], (⟨L ++ A, π, B ++ E⟩ : FoamGen), []) ∈
      foamCells k n (some (L ++ (A ++ π.source ++ B) ++ E))
      ((FoamGen.dom ⟨A, π, B⟩).map (WebStep.shift L.length))
      ((FoamGen.cod ⟨A, π, B⟩).map (WebStep.shift L.length)) := fun E => by
    refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩
    · simp [FoamGen.reg]
    · exact (wordAct_beside hb (L ++ A) (B ++ E) rfl).trans
        (wordAct_beside ht (L ++ A) (B ++ E) rfl).symm
    · simp [FoamGen.dom]
    · simp [FoamGen.cod, isDiag_nil_iff]
  have g₁ := gm (M ++ w.input ++ R)
  have g₂ := gm (M ++ w.output ++ R)
  simp only [← List.append_assoc B M, ← List.append_assoc B (M ++ _)] at g₁ g₂
  have hvI : wordAct (webAct n) (v.map (WebStep.shift L.length))
      (some (L ++ s ++ M ++ w.input ++ R)) =
      some (L ++ (A ++ π.source ++ B) ++ (M ++ w.input ++ R)) := by
    simpa [List.append_assoc] using wordAct_beside hr L (M ++ w.input ++ R) rfl
  have hdI := wordAct_append_of_eq hvI (wordAct_beside hd L (M ++ w.input ++ R) rfl)
  have heI : wordAct (webAct n)
      (w.step (L.length + (A ++ π.source ++ B).length + M.length) ::
        v.map (WebStep.shift L.length))
      (some (L ++ s ++ M ++ w.input ++ R)) =
      some (L ++ (A ++ π.source ++ B) ++ (M ++ w.output ++ R)) := by
    rw [wordAct_cons, hvI]
    simpa [List.append_assoc, Nat.add_assoc] using hw.act (L ++ (A ++ π.source ++ B) ++ M) R
  have mem : ∀ {z : List WebStep} {a b : List ℕ}, wordAct (webAct n) z (some a) = some b →
      slideRightVertex k n L M w R z a ∈ foamCells k n (some (L ++ a ++ (M ++ w.input ++ R)))
        (w.step (L.length + b.length + M.length) :: z.map (WebStep.shift L.length))
        (z.map (WebStep.shift L.length) ++ [w.step (L.length + a.length + M.length)]) :=
    fun h => by simpa [List.append_assoc] using slideRightVertex_mem (k := k) L M w R hw h
  have key := three_slides (vO := v.map (WebStep.shift L.length))
    hvI hdI heI g₁ g₂ (mem hu) (mem hc) (mem hd)
    (slideRightVertex_mem (k := k) L M w R hw hr) G
  rw [List.append_assoc u (FoamGen.dom ⟨A, π, B⟩) v, List.append_assoc u (FoamGen.cod ⟨A, π, B⟩) v,
    slideRightVertex_append L M w R u (wordAct_append_of_eq hr hd),
    slideRightVertex_append L M w R (FoamGen.dom ⟨A, π, B⟩) hr,
    slideRightVertex_append L M w R u (wordAct_append_of_eq hr hc),
    slideRightVertex_append L M w R (FoamGen.cod ⟨A, π, B⟩) hr]
  simpa [whisk_whisk, map_mul, mul_assoc, Nat.add_assoc, List.append_assoc] using key

/-- Every foam between two webs to the left of a vertex commutes with the slide of the vertex. -/
theorem slideRightVertex_natural {σ : FoamCell k} {x y : List WebStep} {s t : List ℕ}
    (hw : w.Fits n) (hx : wordAct (webAct n) x (some s) = some t)
    (hσ : σ ∈ foamCells k n (some s) x y) :
    FoamEq k n (some (L ++ s ++ M ++ w.input ++ R))
      (w.step (L.length + t.length + M.length) :: x.map (WebStep.shift L.length))
      (y.map (WebStep.shift L.length) ++ [w.step (L.length + s.length + M.length)])
      (whisk k [w.step (L.length + t.length + M.length)] []
          (sheeted k L (M ++ w.input ++ R) σ) * slideRightVertex k n L M w R y s)
      (slideRightVertex k n L M w R x s *
        whisk k [] [w.step (L.length + s.length + M.length)]
          (sheeted k L (M ++ w.output ++ R) σ)) := by
  induction hσ using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      obtain rfl := isDiag_nil_iff.1 hd
      simp [FoamEq.refl]
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := hd
      have hl : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some s)
          (l.1 ++ l.2.1.dom ++ l.2.2) (l.1 ++ l.2.1.cod ++ l.2.2) [l] := ⟨h1, h2, rfl, rfl⟩
      have hy : wordAct (webAct n) (l.1 ++ l.2.1.cod ++ l.2.2) (some s) = some t :=
        hl.wordAct_eq.symm.trans hx
      have lm := prod_mem_cells (k := k) hl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at lm
      have hw' : wordAct (webAct n) [w.step (L.length + s.length + M.length)]
          (some (L ++ s ++ M ++ w.input ++ R)) = some (L ++ s ++ (M ++ w.output ++ R)) := by
        simpa [List.append_assoc, Nat.add_assoc] using hw.act (L ++ s ++ M) R
      have m₁ := whisk_mem (o := some (L ++ s ++ (M ++ w.input ++ R)))
        (X := w.step (L.length + t.length + M.length) ::
          (l.1 ++ l.2.1.dom ++ l.2.2).map (WebStep.shift L.length))
        (Y := w.step (L.length + t.length + M.length) ::
          (l.1 ++ l.2.1.cod ++ l.2.2).map (WebStep.shift L.length))
        [w.step (L.length + t.length + M.length)] []
        (sheeted_mem L (M ++ w.input ++ R) hx lm) rfl (by simp) (by simp)
      have m₂ := whisk_mem (o := some (L ++ s ++ M ++ w.input ++ R))
        (X := (l.1 ++ l.2.1.cod ++ l.2.2).map (WebStep.shift L.length) ++
          [w.step (L.length + s.length + M.length)])
        (Y := y.map (WebStep.shift L.length) ++ [w.step (L.length + s.length + M.length)])
        [] [w.step (L.length + s.length + M.length)]
        (sheeted_mem L (M ++ w.output ++ R) hy (prod_mem_cells (k := k) h4))
        hw' (by simp) (by simp)
      simp only [List.append_assoc] at m₁ m₂ ih hy h4 ⊢
      have e₁ := FoamEq.mul_left m₁ (ih hy h4)
      have e₂ := slideRightVertex_layer (k := k) L M w R hw h1 h2 hx
      simp only [List.append_assoc] at e₂
      have e₂ := e₂.mul_right m₂
      simp only [List.map_cons, List.prod_cons, map_mul, mul_assoc] at e₁ e₂ ⊢
      exact e₁.trans e₂
  | zero => simp [FoamEq.refl]
  | add a b _ _ ha hb => simpa [add_mul, mul_add] using ha.add hb
  | smul c a _ ha => simpa using ha.smul c

end Right

end FoamCat
