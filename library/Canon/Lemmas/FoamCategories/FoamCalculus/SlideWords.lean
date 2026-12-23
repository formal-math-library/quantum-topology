/-
Two webs standing side by side exchange their heights.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.SlideVertex

/-!
# Two webs standing side by side exchange their heights

For a web `w` on the labels `p` and a web `z` on the labels `q` to its right, `slideWords` takes
`w` from above `z` to below it and `slideBack` takes it back.

* `FoamCat.slideWords_mem`, `FoamCat.slideBack_mem`: the webs between which they go.
* `FoamCat.slideWords_append_left`, `FoamCat.slideWords_append_right`: composite webs.
* `FoamCat.slideWords_mul_slideBack`: the slide followed by the slide back is the identity.
* `FoamCat.slideWords_natural_right`, `FoamCat.slideWords_natural_left`: foams on either side
  commute with them.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ)

/-- The web `w` on the labels `p` moves from above the web `z` on the labels `q` to below it;
`L`, `M` and `R` are the labels to the left, between and to the right. -/
noncomputable def slideWords : List WebStep → List ℕ → List ℕ → List ℕ → List WebStep → List ℕ →
    FoamCell k
  | [], _, _, _, _, _ => 1
  | l :: w, p, M, R, z, q =>
    let r := stateAfter n w p
    let v := l.vertex r
    whisk k [l.shift L.length] [] (slideWords w p M R z q) *
      whisk k [] (w.map (WebStep.shift L.length))
        (slideLeftVertex k n (L ++ r.take l.pos) v (r.drop (l.pos + v.input.length) ++ M) R z q)

/-- The web `w` on the labels `p` moves from below the web `z` on the labels `q` back to above
it. -/
noncomputable def slideBack : List WebStep → List ℕ → List ℕ → List ℕ → List WebStep → List ℕ →
    FoamCell k
  | _, _, _, _, [], _ => 1
  | w, p, M, R, l :: z, q =>
    let r := stateAfter n z q
    let v := l.vertex r
    whisk k [l.shift (L.length + (stateAfter n w p).length + M.length)] []
        (slideBack w p M R z q) *
      whisk k [] (z.map (WebStep.shift (L.length + p.length + M.length)))
        (slideRightVertex k n L (M ++ r.take l.pos) v (r.drop (l.pos + v.input.length) ++ R) w p)

variable {k n}

/-- A square with two inverse sides turns around. -/
theorem FoamEq.turn_square {o : Option (List ℕ)} {x x' y y' : List WebStep}
    {S R S' R' A B : FoamCell k} (hS : S ∈ foamCells k n o x x') (hA : A ∈ foamCells k n o x y)
    (hB : B ∈ foamCells k n o x' y') (hS' : S' ∈ foamCells k n o y y')
    (hSR : FoamEq k n o x x (S * R) 1) (hRS' : FoamEq k n o y' y' (R' * S') 1)
    (h : FoamEq k n o x' y (B * R') (R * A)) :
    FoamEq k n o x y' (A * S') (S * B) := by
  have e₁ := (hSR.mul_right hA).symm.mul_right hS'
  have e₂ := (FoamEq.mul_left hS h.symm).mul_right hS'
  have e₃ := FoamEq.mul_left (mul_mem_cells hS hB) hRS'
  simp only [one_mul, mul_one, mul_assoc] at e₁ e₂ e₃
  exact e₁.trans (e₂.trans e₃)

/-- Nested inverse pairs are inverse. -/
theorem FoamEq.mul_nested {o : Option (List ℕ)} {x y : List WebStep} {A A' B B' : FoamCell k}
    (hA : A ∈ foamCells k n o x y) (hA' : A' ∈ foamCells k n o y x)
    (h₁ : FoamEq k n o x x (A * A') 1) (h₂ : FoamEq k n o y y (B * B') 1) :
    FoamEq k n o x x (A * B * (B' * A')) 1 := by
  have e := (FoamEq.mul_left hA h₂).mul_right hA'
  simp only [mul_one, mul_assoc] at e ⊢
  exact e.trans h₁

variable {w : List WebStep} {p p' M R : List ℕ} {z : List WebStep} {q q' : List ℕ}

/-- A slide of a web with a given first vertex. -/
theorem slideWords_cons {A B : List ℕ} (v : Vertex) (z : List WebStep) (q : List ℕ)
    (hw : wordAct (webAct n) w (some p) = some (A ++ v.input ++ B)) :
    slideWords k n L (v.step A.length :: w) p M R z q =
      whisk k [v.step (L.length + A.length)] [] (slideWords k n L w p M R z q) *
        whisk k [] (w.map (WebStep.shift L.length))
          (slideLeftVertex k n (L ++ A) v (B ++ M) R z q) := by
  rw [slideWords, stateAfter_eq hw, Vertex.vertex_step]
  simp [Vertex.shift_step, List.drop_append, List.drop_eq_nil_of_le]

/-- A slide back past a web with a given first vertex. -/
theorem slideBack_cons {A B : List ℕ} (v : Vertex)
    (hw : wordAct (webAct n) w (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some (A ++ v.input ++ B)) :
    slideBack k n L w p M R (v.step A.length :: z) q =
      whisk k [v.step (L.length + p'.length + M.length + A.length)] []
          (slideBack k n L w p M R z q) *
        whisk k [] (z.map (WebStep.shift (L.length + p.length + M.length)))
          (slideRightVertex k n L (M ++ A) v (B ++ R) w p) := by
  rw [slideBack, stateAfter_eq hz, stateAfter_eq hw, Vertex.vertex_step]
  simp [Vertex.shift_step, List.drop_append, List.drop_eq_nil_of_le]

/-- The labels after two webs side by side, the right one below. -/
theorem wordAct_beside_two (hw : wordAct (webAct n) w (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') :
    wordAct (webAct n) (w.map (WebStep.shift L.length) ++
        z.map (WebStep.shift (L.length + p.length + M.length)))
      (some (L ++ p ++ M ++ q ++ R)) = some (L ++ p' ++ M ++ q' ++ R) := by
  refine wordAct_append_of_eq (wordAct_beside hz (L ++ p ++ M) R (by simp [Nat.add_assoc])) ?_
  simpa [List.append_assoc] using wordAct_beside hw L (M ++ q' ++ R) rfl

/-- A slide goes between the two orders of the two webs. -/
theorem slideWords_mem (hw : wordAct (webAct n) w (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') :
    slideWords k n L w p M R z q ∈ foamCells k n (some (L ++ p ++ M ++ q ++ R))
      (w.map (WebStep.shift L.length) ++ z.map (WebStep.shift (L.length + p.length + M.length)))
      (z.map (WebStep.shift (L.length + p'.length + M.length)) ++
        w.map (WebStep.shift L.length)) := by
  induction w generalizing p' with
  | nil =>
    obtain rfl : p = p' := Option.some.inj hw
    exact one_mem_cells_of_eq _ (by simp)
  | cons l w ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideWords_cons L v z q hr]
    refine mul_mem_cells (y := v.step (L.length + A.length) ::
      (z.map (WebStep.shift (L.length + (A ++ v.input ++ B).length + M.length)) ++
        w.map (WebStep.shift L.length))) ?_ ?_
    · exact whisk_mem _ [] (ih hr) rfl (by simp [Vertex.shift_step]) (by simp)
    · refine whisk_mem [] _ (slideLeftVertex_mem (L ++ A) v (B ++ M) R hv hz) ?_
        (by simp [Nat.add_assoc]) (by simp [Vertex.shift_step, Nat.add_assoc])
      simpa [List.append_assoc] using wordAct_beside hr L (M ++ q ++ R) rfl

/-- A slide back goes between the two orders of the two webs. -/
theorem slideBack_mem (hw : wordAct (webAct n) w (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') :
    slideBack k n L w p M R z q ∈ foamCells k n (some (L ++ p ++ M ++ q ++ R))
      (z.map (WebStep.shift (L.length + p'.length + M.length)) ++ w.map (WebStep.shift L.length))
      (w.map (WebStep.shift L.length) ++
        z.map (WebStep.shift (L.length + p.length + M.length))) := by
  induction z generalizing q' with
  | nil => exact one_mem_cells_of_eq _ (by simp)
  | cons l z ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideBack_cons L v hw hr]
    refine mul_mem_cells (y := v.step (L.length + p'.length + M.length + A.length) ::
      (w.map (WebStep.shift L.length) ++
        z.map (WebStep.shift (L.length + p.length + M.length)))) ?_ ?_
    · exact whisk_mem _ [] (ih hr) rfl (by simp [Vertex.shift_step]) (by simp)
    · refine whisk_mem [] _ (slideRightVertex_mem L (M ++ A) v (B ++ R) hv hw) ?_
        (by simp [Nat.add_assoc]) (by simp [Vertex.shift_step, Nat.add_assoc])
      simpa [List.append_assoc] using
        wordAct_beside hr (L ++ p ++ M) R (q := L.length + p.length + M.length)
          (by simp [Nat.add_assoc])

/-- A slide of a composite web is a composite of slides. -/
theorem slideWords_append_left {w' : List WebStep} {r : List ℕ} (z : List WebStep) (q : List ℕ)
    (h' : wordAct (webAct n) w' (some p) = some r)
    (h : wordAct (webAct n) w (some r) = some p') :
    slideWords k n L (w ++ w') p M R z q =
      whisk k (w.map (WebStep.shift L.length)) [] (slideWords k n L w' p M R z q) *
        whisk k [] (w'.map (WebStep.shift L.length)) (slideWords k n L w r M R z q) := by
  induction w generalizing p' with
  | nil => simp [slideWords]
  | cons l w ih =>
    obtain ⟨r', hr, -⟩ := exists_of_wordAct_cons h
    simp only [List.cons_append, slideWords, stateAfter_append h', ih hr, map_mul, whisk_whisk,
      List.map_cons, List.map_append, List.nil_append, List.append_nil, mul_assoc]

/-- A slide past a composite web is a composite of slides. -/
theorem slideWords_append_right {z' : List WebStep} {r : List ℕ}
    (hw : wordAct (webAct n) w (some p) = some p')
    (h' : wordAct (webAct n) z' (some q) = some r)
    (h : wordAct (webAct n) z (some r) = some q') :
    FoamEq k n (some (L ++ p ++ M ++ q ++ R))
      (w.map (WebStep.shift L.length) ++
        (z ++ z').map (WebStep.shift (L.length + p.length + M.length)))
      ((z ++ z').map (WebStep.shift (L.length + p'.length + M.length)) ++
        w.map (WebStep.shift L.length))
      (slideWords k n L w p M R (z ++ z') q)
      (whisk k [] (z'.map (WebStep.shift (L.length + p.length + M.length)))
          (slideWords k n L w p M R z r) *
        whisk k (z.map (WebStep.shift (L.length + p'.length + M.length))) []
          (slideWords k n L w p M R z' q)) := by
  induction w generalizing p' with
  | nil =>
    obtain rfl : p = p' := Option.some.inj hw
    simp [slideWords, FoamEq.refl]
  | cons l w ih =>
    obtain ⟨s, hs, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    have hz : wordAct (webAct n) (z ++ z') (some q) = some q' := wordAct_append_of_eq h' h
    have hA := slideWords_mem (k := k) (M := M) (R := R) L hs h
    have hA' := slideWords_mem (k := k) (M := M) (R := R) L hs h'
    have hB := slideLeftVertex_mem (k := k) (L ++ A) v (B ++ M) R hv h
    have hB' := slideLeftVertex_mem (k := k) (L ++ A) v (B ++ M) R hv h'
    have hx := FoamEq.exchange (m := slideWords k n L w p M R z' q) (p := slideLeftVertex k n
      (L ++ A) v (B ++ M) R z r) hA' (o' := some ((L ++ A) ++ v.input ++ (B ++ M) ++ r ++ R))
      ((wordAct_beside_two L hs h').trans (by simp [List.append_assoc])) hB
    have m₁ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
      (X := v.step (L.length + A.length) :: (w.map (WebStep.shift L.length) ++
        (z ++ z').map (WebStep.shift (L.length + p.length + M.length))))
      (Y := v.step (L.length + A.length) ::
        (z.map (WebStep.shift (L.length + (A ++ v.input ++ B).length + M.length)) ++
          w.map (WebStep.shift L.length) ++
          z'.map (WebStep.shift (L.length + p.length + M.length))))
      [v.step (L.length + A.length)]
      (z'.map (WebStep.shift (L.length + p.length + M.length))) hA
      (wordAct_beside h' (L ++ p ++ M) R (by simp [Nat.add_assoc])) (by simp) (by simp)
    have m₄ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
      (X := z.map (WebStep.shift (L.length + (A ++ v.output ++ B).length + M.length)) ++
        v.step (L.length + A.length) ::
          (z'.map (WebStep.shift (L.length + (A ++ v.input ++ B).length + M.length)) ++
            w.map (WebStep.shift L.length)))
      (Y := (z ++ z').map (WebStep.shift (L.length + (A ++ v.output ++ B).length + M.length)) ++
        (v.step A.length :: w).map (WebStep.shift L.length))
      (z.map (WebStep.shift (L.length + (A ++ v.output ++ B).length + M.length)))
      (w.map (WebStep.shift L.length)) hB'
      (by simpa [List.append_assoc] using wordAct_beside hs L (M ++ q ++ R) rfl)
      (by simp [Nat.add_assoc]) (by simp [Vertex.shift_step, Nat.add_assoc])
    have e₀ := (ih hs).whisk [v.step (L.length + A.length)] [] rfl
      (X := v.step (L.length + A.length) :: (w.map (WebStep.shift L.length) ++
        (z ++ z').map (WebStep.shift (L.length + p.length + M.length))))
      (Y := v.step (L.length + A.length) ::
        ((z ++ z').map (WebStep.shift (L.length + (A ++ v.input ++ B).length + M.length)) ++
          w.map (WebStep.shift L.length))) (by simp) (by simp)
    have m₅ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
      (X := v.step (L.length + A.length) ::
        ((z ++ z').map (WebStep.shift (L.length + (A ++ v.input ++ B).length + M.length)) ++
          w.map (WebStep.shift L.length)))
      (Y := (z ++ z').map (WebStep.shift (L.length + (A ++ v.output ++ B).length + M.length)) ++
        (v.step A.length :: w).map (WebStep.shift L.length))
      [] (w.map (WebStep.shift L.length))
      (slideLeftVertex_mem (k := k) (L ++ A) v (B ++ M) R hv hz)
      (by simpa [List.append_assoc] using wordAct_beside hs L (M ++ q ++ R) rfl)
      (by simp [Nat.add_assoc]) (by simp [Vertex.shift_step, Nat.add_assoc])
    rw [slideWords_cons L v _ q hs, slideWords_cons L v z r hs, slideWords_cons L v z' q hs,
      slideLeftVertex_append (L ++ A) v (B ++ M) R z h'] at *
    simp only [map_mul, whisk_whisk, List.map_cons, List.map_append, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil, List.length_append, Vertex.shift_step,
      Nat.add_assoc, mul_assoc] at hx m₁ m₄ e₀ m₅ ⊢
    have e₁ := e₀.mul_right m₅
    have e₂ := (FoamEq.mul_left m₁ hx.symm).mul_right m₄
    simp only [mul_assoc] at e₁ e₂
    exact e₁.trans e₂

/-- A web slid past a single vertex and back. -/
theorem slideWords_mul_slideRightVertex {C D : List ℕ} (u : Vertex) (hu : u.Fits n)
    (hw : wordAct (webAct n) w (some p) = some p') :
    FoamEq k n (some (L ++ p ++ M ++ (C ++ u.input ++ D) ++ R))
      (w.map (WebStep.shift L.length) ++ [u.step (L.length + p.length + M.length + C.length)])
      (w.map (WebStep.shift L.length) ++ [u.step (L.length + p.length + M.length + C.length)])
      (slideWords k n L w p M R [u.step C.length] (C ++ u.input ++ D) *
        slideRightVertex k n L (M ++ C) u (D ++ R) w p) 1 ∧
    FoamEq k n (some (L ++ p ++ M ++ (C ++ u.input ++ D) ++ R))
      (u.step (L.length + p'.length + M.length + C.length) :: w.map (WebStep.shift L.length))
      (u.step (L.length + p'.length + M.length + C.length) :: w.map (WebStep.shift L.length))
      (slideRightVertex k n L (M ++ C) u (D ++ R) w p *
        slideWords k n L w p M R [u.step C.length] (C ++ u.input ++ D)) 1 := by
  induction w generalizing p' with
  | nil => simp [slideWords, slideRightVertex, FoamEq.refl]
  | cons l w ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    have hu' : wordAct (webAct n) [u.step C.length] (some (C ++ u.input ++ D)) =
        some (C ++ u.output ++ D) := hu.act C D
    have hst : wordAct (webAct n) (w.map (WebStep.shift L.length))
        (some (L ++ p ++ M ++ (C ++ u.input ++ D) ++ R)) =
        some ((L ++ A) ++ v.input ++ (B ++ M ++ C) ++ u.input ++ (D ++ R)) := by
      simpa [List.append_assoc] using
        wordAct_beside hr L (M ++ (C ++ u.input ++ D) ++ R) rfl
    obtain ⟨h₁, h₂⟩ := interchange_mul_interchangeInv (k := k) (L ++ A) (B ++ M ++ C) (D ++ R)
      (v.fits_iff.1 hv) (u.fits_iff.1 hu)
    obtain ⟨g₁, g₂⟩ := interchange_gen_mem (k := k) (L ++ A) (B ++ M ++ C) (D ++ R)
      (v.fits_iff.1 hv) (u.fits_iff.1 hu)
    have i₁ := h₁.whisk [] (w.map (WebStep.shift L.length)) hst rfl rfl
    have i₂ := h₂.whisk [] (w.map (WebStep.shift L.length)) hst rfl rfl
    have c₁ := whisk_mem [] (w.map (WebStep.shift L.length)) g₁ hst rfl rfl
    have c₂ := whisk_mem [] (w.map (WebStep.shift L.length)) g₂ hst rfl rfl
    have j₁ := (ih hr).1.whisk [v.step (L.length + A.length)] [] rfl rfl rfl
    have j₂ := (ih hr).2.whisk [v.step (L.length + A.length)] [] rfl rfl rfl
    have d₁ := whisk_mem (o := some (L ++ p ++ M ++ (C ++ u.input ++ D) ++ R))
      [v.step (L.length + A.length)] []
      (slideWords_mem (k := k) (M := M) (R := R) L hr hu') rfl rfl rfl
    have d₂ := whisk_mem (o := some (L ++ p ++ (M ++ C) ++ u.input ++ (D ++ R)))
      [v.step (L.length + A.length)] []
      (slideRightVertex_mem (k := k) L (M ++ C) u (D ++ R) hu hr) rfl rfl rfl
    have e₁ : slideWords k n L (v.step A.length :: w) p M R [u.step C.length]
        (C ++ u.input ++ D) =
        whisk k [v.step (L.length + A.length)] []
            (slideWords k n L w p M R [u.step C.length] (C ++ u.input ++ D)) *
          whisk k [] (w.map (WebStep.shift L.length)) (FreeAlgebra.ι k
            ([], (⟨L ++ A, .interchange v (B ++ M ++ C) u, D ++ R⟩ : FoamGen), [])) := by
      rw [slideWords_cons L v _ _ hr, slideLeftVertex_cons (L ++ A) v (B ++ M) R u
        (rest := []) (A := C) (B := D) rfl]
      simp [slideLeftVertex, List.append_assoc]
    have e₂ : slideRightVertex k n L (M ++ C) u (D ++ R) (v.step A.length :: w) p =
        whisk k [] (w.map (WebStep.shift L.length)) (FreeAlgebra.ι k
            ([], (⟨L ++ A, .interchangeInv v (B ++ M ++ C) u, D ++ R⟩ : FoamGen), [])) *
          whisk k [v.step (L.length + A.length)] []
            (slideRightVertex k n L (M ++ C) u (D ++ R) w p) := by
      rw [slideRightVertex_cons L (M ++ C) u (D ++ R) v hr]
      simp [List.append_assoc]
    rw [e₁, e₂]
    simp only [map_mul, map_one, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil, List.length_append, Vertex.shift_step, Nat.add_assoc]
      at i₁ i₂ c₁ c₂ j₁ j₂ d₁ d₂ ⊢
    exact ⟨FoamEq.mul_nested d₁ d₂ j₁ i₁, FoamEq.mul_nested c₂ c₁ i₂ j₂⟩

/-- A slide followed by the slide back, in either order, is the identity. -/
theorem slideWords_mul_slideBack (hw : wordAct (webAct n) w (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') :
    FoamEq k n (some (L ++ p ++ M ++ q ++ R))
      (w.map (WebStep.shift L.length) ++ z.map (WebStep.shift (L.length + p.length + M.length)))
      (w.map (WebStep.shift L.length) ++ z.map (WebStep.shift (L.length + p.length + M.length)))
      (slideWords k n L w p M R z q * slideBack k n L w p M R z q) 1 ∧
    FoamEq k n (some (L ++ p ++ M ++ q ++ R))
      (z.map (WebStep.shift (L.length + p'.length + M.length)) ++ w.map (WebStep.shift L.length))
      (z.map (WebStep.shift (L.length + p'.length + M.length)) ++ w.map (WebStep.shift L.length))
      (slideBack k n L w p M R z q * slideWords k n L w p M R z q) 1 := by
  induction z generalizing q' with
  | nil =>
    have e : ∀ {w : List WebStep} {p p' : List ℕ}, wordAct (webAct n) w (some p) = some p' →
        slideWords k n L w p M R [] q = 1 := by
      intro w
      induction w with
      | nil => simp [slideWords]
      | cons l w ih =>
        intro p p' h
        obtain ⟨r, hr, -⟩ := exists_of_wordAct_cons h
        simp [slideWords, slideLeftVertex, ih hr]
    simp [slideBack, e hw, FoamEq.refl]
  | cons l z ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨C, u, D, hu, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    have hst := wordAct_beside hr (L ++ p ++ M) R (q := L.length + p.length + M.length)
      (by simp [Nat.add_assoc])
    have hu' : wordAct (webAct n) [u.step C.length] (some (C ++ u.input ++ D)) =
        some (C ++ u.output ++ D) := hu.act C D
    obtain ⟨h₁, h₂⟩ := slideWords_mul_slideRightVertex (k := k) (M := M) (R := R) L u hu
      (C := C) (D := D) hw
    have i₁ := h₁.whisk [] (z.map (WebStep.shift (L.length + p.length + M.length))) hst rfl rfl
    have i₂ := h₂.whisk [] (z.map (WebStep.shift (L.length + p.length + M.length))) hst rfl rfl
    have c₁ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) []
      (z.map (WebStep.shift (L.length + p.length + M.length)))
      (slideWords_mem (k := k) (M := M) (R := R) L hw hu') hst rfl rfl
    have c₂ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) []
      (z.map (WebStep.shift (L.length + p.length + M.length)))
      (slideRightVertex_mem (k := k) L (M ++ C) u (D ++ R) hu hw)
      (hst.trans (by simp [List.append_assoc])) rfl rfl
    have j₁ := (ih hr).1.whisk [u.step (L.length + p'.length + M.length + C.length)] [] rfl rfl rfl
    have j₂ := (ih hr).2.whisk [u.step (L.length + p'.length + M.length + C.length)] [] rfl rfl rfl
    have d₁ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
      [u.step (L.length + p'.length + M.length + C.length)] []
      (slideWords_mem (k := k) (M := M) (R := R) L hw hr) rfl rfl rfl
    have d₂ := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
      [u.step (L.length + p'.length + M.length + C.length)] []
      (slideBack_mem (k := k) (M := M) (R := R) L hw hr) rfl rfl rfl
    have ea := slideWords_append_right (k := k) (M := M) (R := R) L
      (z := [u.step C.length]) hw hr hu'
    have hm := mul_mem_cells (slideBack_mem (k := k) (M := M) (R := R) L hw hz)
      (one_mem_cells _ _)
    rw [mul_one] at hm
    rw [slideBack_cons L u hw hr] at hm ⊢
    simp only [map_mul, map_one, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil, List.length_append, Vertex.shift_step,
      Nat.add_assoc] at i₁ i₂ c₁ c₂ j₁ j₂ d₁ d₂ ea hm ⊢
    exact ⟨(ea.mul_right hm).trans (FoamEq.mul_nested c₁ c₂ i₁ j₁),
      (FoamEq.mul_left hm ea).trans (FoamEq.mul_nested d₂ d₁ j₂ i₂)⟩

/-- Every foam between two webs on the right commutes with a slide. -/
theorem slideWords_natural_right {σ : FoamCell k} {y : List WebStep}
    (hw : wordAct (webAct n) w (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') (hy : wordAct (webAct n) y (some q) = some q')
    (hσ : σ ∈ foamCells k n (some q) z y) :
    FoamEq k n (some (L ++ p ++ M ++ q ++ R))
      (w.map (WebStep.shift L.length) ++ z.map (WebStep.shift (L.length + p.length + M.length)))
      (y.map (WebStep.shift (L.length + p'.length + M.length)) ++ w.map (WebStep.shift L.length))
      (whisk k (w.map (WebStep.shift L.length)) [] (sheeted k (L ++ p ++ M) R σ) *
        slideWords k n L w p M R y q)
      (slideWords k n L w p M R z q *
        whisk k [] (w.map (WebStep.shift L.length)) (sheeted k (L ++ p' ++ M) R σ)) := by
  induction w generalizing p' with
  | nil =>
    obtain rfl : p = p' := Option.some.inj hw
    simp [slideWords, FoamEq.refl]
  | cons l w ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    have hst : wordAct (webAct n) (w.map (WebStep.shift L.length))
        (some (L ++ p ++ M ++ q ++ R)) = some ((L ++ A) ++ v.input ++ (B ++ M) ++ q ++ R) := by
      simpa [List.append_assoc] using wordAct_beside hr L (M ++ q ++ R) rfl
    have e₀ := (ih hr).whisk [v.step (L.length + A.length)] [] rfl rfl rfl
    have e₁ := (slideLeftVertex_natural (k := k) (L ++ A) v (B ++ M) R hv hz hσ).whisk []
      (w.map (WebStep.shift L.length)) hst rfl rfl
    have dy := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) []
      (w.map (WebStep.shift L.length))
      (slideLeftVertex_mem (k := k) (L ++ A) v (B ++ M) R hv hy) hst rfl rfl
    have dz := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) [v.step (L.length + A.length)] []
      (slideWords_mem (k := k) (M := M) (R := R) L hr hz) rfl rfl rfl
    rw [slideWords_cons L v z q hr, slideWords_cons L v y q hr]
    simp only [map_mul, whisk_whisk, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil, List.length_append, Vertex.shift_step,
      Nat.add_assoc, mul_assoc] at e₀ e₁ dy dz ⊢
    have f₀ := e₀.mul_right dy
    have f₁ := FoamEq.mul_left dz e₁
    simp only [mul_assoc] at f₀ f₁
    exact f₀.trans f₁

/-- Every foam between two webs on the left commutes with a slide. -/
theorem slideWords_natural_left {σ : FoamCell k} {y : List WebStep}
    (hw : wordAct (webAct n) w (some p) = some p') (hy : wordAct (webAct n) y (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') (hσ : σ ∈ foamCells k n (some p) w y) :
    FoamEq k n (some (L ++ p ++ M ++ q ++ R))
      (w.map (WebStep.shift L.length) ++ z.map (WebStep.shift (L.length + p.length + M.length)))
      (z.map (WebStep.shift (L.length + p'.length + M.length)) ++ y.map (WebStep.shift L.length))
      (whisk k [] (z.map (WebStep.shift (L.length + p.length + M.length)))
          (sheeted k L (M ++ q' ++ R) σ) * slideWords k n L y p M R z q)
      (slideWords k n L w p M R z q *
        whisk k (z.map (WebStep.shift (L.length + p'.length + M.length))) []
          (sheeted k L (M ++ q ++ R) σ)) := by
  induction z generalizing q' with
  | nil =>
    obtain rfl : q = q' := Option.some.inj hz
    have e : ∀ {w : List WebStep} {p p' : List ℕ}, wordAct (webAct n) w (some p) = some p' →
        slideWords k n L w p M R [] q = 1 := by
      intro w
      induction w with
      | nil => simp [slideWords]
      | cons l w ih =>
        intro p p' h
        obtain ⟨r, hr, -⟩ := exists_of_wordAct_cons h
        simp [slideWords, slideLeftVertex, ih hr]
    simp [e hw, e hy, FoamEq.refl]
  | cons l z ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨C, u, D, hu, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
    have hu' : wordAct (webAct n) [u.step C.length] (some (C ++ u.input ++ D)) =
        some (C ++ u.output ++ D) := hu.act C D
    have hst := wordAct_beside hr (L ++ p ++ M) R (q := L.length + p.length + M.length)
      (by simp [Nat.add_assoc])
    -- one vertex
    have T : FoamEq k n (some (L ++ p ++ M ++ (C ++ u.input ++ D) ++ R))
        (w.map (WebStep.shift L.length) ++ [u.step (L.length + p.length + M.length + C.length)])
        (u.step (L.length + p'.length + M.length + C.length) :: y.map (WebStep.shift L.length))
        (whisk k [] [u.step (L.length + p.length + M.length + C.length)]
            (sheeted k L (M ++ (C ++ u.output ++ D) ++ R) σ) *
          slideWords k n L y p M R [u.step C.length] (C ++ u.input ++ D))
        (slideWords k n L w p M R [u.step C.length] (C ++ u.input ++ D) *
          whisk k [u.step (L.length + p'.length + M.length + C.length)] []
            (sheeted k L (M ++ (C ++ u.input ++ D) ++ R) σ)) := by
      have nat := slideRightVertex_natural (k := k) L (M ++ C) u (D ++ R) hu hw hσ
      have S₁ := slideWords_mem (k := k) (M := M) (R := R) L hw hu'
      have S₂ := slideWords_mem (k := k) (M := M) (R := R) L hy hu'
      have A₁ := whisk_mem (o := some (L ++ p ++ M ++ (C ++ u.input ++ D) ++ R))
        [u.step (L.length + p'.length + M.length + C.length)] []
        (sheeted_mem L (M ++ (C ++ u.input ++ D) ++ R) hw hσ) (by simp [List.append_assoc]) rfl rfl
      have A₂ := whisk_mem (o := some (L ++ p ++ M ++ (C ++ u.input ++ D) ++ R)) []
        [u.step (L.length + p.length + M.length + C.length)]
        (sheeted_mem L (M ++ (C ++ u.output ++ D) ++ R) hw hσ)
        (by simpa [List.append_assoc, Nat.add_assoc] using hu.act (L ++ p ++ M ++ C) (D ++ R))
        rfl rfl
      have i₁ := (slideWords_mul_slideRightVertex (k := k) (M := M) (R := R) L u hu (C := C)
        (D := D) hw).1
      have i₂ := (slideWords_mul_slideRightVertex (k := k) (M := M) (R := R) L u hu (C := C)
        (D := D) hy).2
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil, List.length_append, Vertex.shift_step, Nat.add_assoc]
        at nat S₁ S₂ A₁ A₂ i₁ i₂ ⊢
      exact FoamEq.turn_square S₁ A₂ A₁ S₂ i₁ i₂ nat
    have e₁ := T.whisk [] (z.map (WebStep.shift (L.length + p.length + M.length))) hst rfl rfl
    have e₂ := (ih hr).whisk [u.step (L.length + p'.length + M.length + C.length)] [] rfl rfl rfl
    have dy := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
      [u.step (L.length + p'.length + M.length + C.length)] []
      (slideWords_mem (k := k) (M := M) (R := R) L hy hr) rfl rfl rfl
    have dw := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) []
      (z.map (WebStep.shift (L.length + p.length + M.length)))
      (slideWords_mem (k := k) (M := M) (R := R) L hw hu') hst rfl rfl
    have ew := slideWords_append_right (k := k) (M := M) (R := R) L (z := [u.step C.length]) hw hr
      hu'
    have ey := slideWords_append_right (k := k) (M := M) (R := R) L (z := [u.step C.length]) hy hr
      hu'
    have ds := whisk_mem (o := some (L ++ p ++ M ++ q ++ R)) []
      ((u.step C.length :: z).map (WebStep.shift (L.length + p.length + M.length)))
      (sheeted_mem L (M ++ (C ++ u.output ++ D) ++ R) hw hσ)
      ((wordAct_beside hz (L ++ p ++ M) R (by simp [Nat.add_assoc])).trans
        (by simp [List.append_assoc])) rfl rfl
    have dt := whisk_mem (o := some (L ++ p ++ M ++ q ++ R))
      ((u.step C.length :: z).map (WebStep.shift (L.length + p'.length + M.length))) []
      (sheeted_mem L (M ++ q ++ R) hw hσ) (by simp [List.append_assoc]) rfl rfl
    simp only [map_mul, whisk_whisk, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      Vertex.shift_step, Nat.add_assoc] at e₁ e₂ dy dw ew ey ds dt ⊢
    have f₀ := FoamEq.mul_left ds ey
    have f₁ := e₁.mul_right dy
    have f₂ := FoamEq.mul_left dw e₂
    have f₃ := ew.symm.mul_right dt
    simp only [mul_assoc] at f₀ f₁ f₂ f₃
    exact f₀.trans (f₁.trans (f₂.trans f₃))

/-- A slide of a web that stands between further labels. -/
theorem slideWords_shift_left (hw : wordAct (webAct n) w (some p) = some p') (A B : List ℕ) :
    slideWords k n L (w.map (WebStep.shift A.length)) (A ++ p ++ B) M R z q =
      slideWords k n (L ++ A) w p (B ++ M) R z q := by
  induction w generalizing p' with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨C, v, D, hv, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideWords_cons (L ++ A) v z q hr, List.map_cons, Vertex.shift_step,
      ← List.length_append, slideWords_cons L v z q (A := A ++ C) (B := D ++ B)
        ((wordAct_map_shift hr A B).trans (by simp)), ih hr]
    simp [List.append_assoc, Nat.add_assoc]

/-- A slide past a web that stands between further labels. -/
theorem slideWords_shift_right (hw : wordAct (webAct n) w (some p) = some p')
    (hz : wordAct (webAct n) z (some q) = some q') (A B : List ℕ) :
    slideWords k n L w p M R (z.map (WebStep.shift A.length)) (A ++ q ++ B) =
      slideWords k n L w p (M ++ A) (B ++ R) z q := by
  induction w generalizing p' with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨C, v, D, hv, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply hl
    rw [slideWords_cons L v _ _ hr, slideWords_cons L v z q hr, ih hr,
      slideLeftVertex_shift (L ++ C) v (D ++ M) R hz A B]
    simp [List.append_assoc]

end FoamCat
