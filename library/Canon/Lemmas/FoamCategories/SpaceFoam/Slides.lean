/-
Foams that slide past the vertices of a web, as moves of pictures of seams.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate
import Canon.Lemmas.FoamCategories.SpaceFoam.DiagramPictures
import Canon.Lemmas.FoamCategories.SpaceFoam.Passages

/-!
# Foams that slide past the vertices of a web, as moves of pictures of seams

* `FoamCat.SpaceFoam.equivalent_zigzag`: a minimum and a maximum of a seam which cancel.
* `FoamCat.SpaceFoam.equivalent_slideLeft`, `FoamCat.SpaceFoam.equivalent_slideRight`: a vertex
  slides past a foam on its right or on its left.
-/

universe u

open PresentedBicategory

namespace FoamCat.SpaceFoam

variable {n c : ℕ} {k : Type u} [CommRing k] {O : Finset ℕ} {x y l : List ℕ} {D : List Layer}

/-- Every vertex of a web opens or closes one cut. -/
theorem length_cutWord (w : List WebStep) : (cutWord n l w).length = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [cutWord, ih]

/-- The picture of a diagram, read layer by layer. -/
theorem pictureOf_cons (t : PresentedBicategory.Layer WebStep FoamGen)
    (d : List (PresentedBicategory.Layer WebStep FoamGen)) :
    pictureOf n l (t :: d) = (cutWord n (stateAfter n (t.2.1.dom ++ t.2.2) l) t.1, nodeOf t.2.1,
      cutWord n l t.2.2) :: pictureOf n l d := rfl

/-- The picture of two diagrams above each other. -/
theorem pictureOf_append (d e : List (PresentedBicategory.Layer WebStep FoamGen)) :
    pictureOf n l (d ++ e) = pictureOf n l d ++ pictureOf n l e := List.map_append

/-- Every layer of a diagram gives one layer of its picture. -/
theorem length_pictureOf (d : List (PresentedBicategory.Layer WebStep FoamGen)) :
    (pictureOf n l d).length = d.length := List.length_map _

/-- A minimum and a maximum of a seam which cancel. -/
theorem equivalent_zigzag {u u' v v' : List ℕ} (h : IsPath x [(u, .cup c, v), (u', .cap c, v')] y)
    (hu : u'.length = u.length + 1 ∨ u.length = u'.length + 1) :
    Equivalent O x y [(u, .cup c, v), (u', .cap c, v')] [] := by
  obtain ⟨rfl, h₁, rfl⟩ := h
  simp only [Node.dom, Node.cod, List.append_nil] at h₁ ⊢
  rcases hu with hu | hu
  · obtain ⟨e, h₂⟩ := List.append_inj (s₁ := u ++ [c]) (t₁ := c :: v) (s₂ := u') (by simpa using h₁)
      (by simp [hu])
    obtain rfl : v = c :: v' := by simpa using h₂
    subst e
    exact .of_move (.zigzagLeft u v' c) (by simp [Node.dom, Node.cod]) (by simp)
  · obtain ⟨e, h₂⟩ := List.append_inj (s₁ := u) (t₁ := c :: c :: v) (s₂ := u' ++ [c])
      (by simpa using h₁) (by simp [hu])
    obtain rfl : v' = c :: v := by simpa using h₂.symm
    subst e
    exact .of_move (.zigzagRight u' v c) (by simp [Node.dom, Node.cod]) (by simp)

/-- The layers `D` are crossings of one strand of the colour `c`, which begins at the place `i` and
moves to the right. -/
def IsPassage (c : ℕ) : ℕ → List Layer → Prop
  | _, [] => True
  | i, l :: D => l.1.length = i ∧ (∃ k, l.2.1 = .cross c k) ∧ IsPassage c (i + 1) D

/-- A strand that crosses all strands on its right passes them one after the other. -/
theorem IsPassage.eq_pass {i : ℕ} (h : IsPassage c i D) {A w : List ℕ} (hA : A.length = i)
    (hD : D.length = w.length) (hp : IsPath (A ++ c :: w) D y) : D = beside A (pass c w) [] := by
  induction D generalizing i A w with
  | nil =>
    obtain rfl : w = [] := List.length_eq_zero_iff.1 hD.symm
    rfl
  | cons l D ih =>
    obtain ⟨u, g, v⟩ := l
    obtain ⟨rfl, ⟨k, rfl⟩, h⟩ := h
    obtain ⟨h₁, h₂⟩ := hp
    obtain ⟨rfl, h₁⟩ := List.append_inj (by simpa [Node.dom] using h₁) hA
    obtain rfl : w = k :: v := by simpa [Node.dom] using h₁
    have h₃ := ih h (A := A ++ [k]) (w := v) (by simp) (by simpa using hD)
      (by simpa [Node.cod] using h₂)
    rw [h₃]
    simp [pass, beside_beside]

/-- A strand that begins one place further to the right. -/
theorem IsPassage.cons_left {i : ℕ} (h : IsPassage c i D) {D' : List Layer}
    (hD : D'.map (fun l => (l.1.length, l.2.1)) = D.map fun l => (l.1.length + 1, l.2.1)) :
    IsPassage c (i + 1) D' := by
  induction D generalizing i D' with
  | nil =>
    obtain rfl : D' = [] := by simpa using hD
    trivial
  | cons l D ih =>
    obtain _ | ⟨l', D'⟩ := D'
    · simp at hD
    · simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hD
      exact ⟨by rw [hD.1.1, h.1], by rw [hD.1.2]; exact h.2.1, ih h.2.2 hD.2⟩

/-- A vertex that slides past a web on its right is a strand that passes the strands of the web. -/
theorem exists_slideLeftVertex (L : List ℕ) (w : Vertex) (M R : List ℕ) (z : List WebStep)
    (s : List ℕ) : ∃ d : List (PresentedBicategory.Layer WebStep FoamGen),
      slideLeftVertex k n L w M R z s = (d.map (FreeAlgebra.ι k)).prod ∧ d.length = z.length ∧
        ∀ l, IsPassage (vertexCut L.sum w) 0 (pictureOf n l d) := by
  induction z with
  | nil => exact ⟨[], by simp [slideLeftVertex], rfl, fun l => trivial⟩
  | cons a z ih =>
    obtain ⟨d, hd, hz, hl⟩ := ih
    let t := stateAfter n z s
    let g : FoamGen := ⟨L, .interchange w (M ++ t.take a.pos) (a.vertex t),
      t.drop (a.pos + (a.vertex t).input.length) ++ R⟩
    refine ⟨([], g, z.map (WebStep.shift (L.length + w.input.length + M.length))) :: d.map fun x =>
        ([a.shift (L.length + w.output.length + M.length)] ++ x.1, x.2.1, x.2.2 ++ []), ?_,
      by simpa using hz, fun l => ⟨rfl, ⟨_, rfl⟩, (hl l).cons_left ?_⟩⟩
    · rw [slideLeftVertex, hd, whisk_prod, List.map_cons, List.prod_cons]
    · simp [pictureOf, length_cutWord, Function.comp_def]

/-- The sum of the labels does not change. -/
theorem sum_eq_of_wordAct {z : List WebStep} {s t : List ℕ}
    (h : wordAct (webAct n) z (some s) = some t) : t.sum = s.sum := by
  induction z generalizing t with
  | nil => exact congrArg List.sum (Option.some.inj h).symm
  | cons a z ih =>
    obtain ⟨r, hr, h⟩ := exists_of_wordAct_cons h
    obtain ⟨A, v, B, -, -, rfl, rfl⟩ := WebStep.exists_vertex_of_apply h
    simpa [sum_output] using ih hr

/-- A vertex that slides past a web on its left is a strand that passes the strands of the web. -/
theorem exists_slideRightVertex (L M : List ℕ) (w : Vertex) (R : List ℕ) {z : List WebStep}
    {s t : List ℕ} (h : wordAct (webAct n) z (some s) = some t) :
    ∃ d : List (PresentedBicategory.Layer WebStep FoamGen),
      slideRightVertex k n L M w R z s = (d.map (FreeAlgebra.ι k)).prod ∧ d.length = z.length ∧
        ∀ l, IsPassage (vertexCut (L.sum + s.sum + M.sum) w) 0 (pictureOf n l d) := by
  induction z generalizing t with
  | nil => exact ⟨[], by simp [slideRightVertex], rfl, fun l => trivial⟩
  | cons a z ih =>
    obtain ⟨r, hr, ha⟩ := exists_of_wordAct_cons h
    obtain ⟨A, v, B, -, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply ha
    obtain ⟨d, hd, hz, hl⟩ := ih hr
    refine ⟨([], ⟨L ++ A, .interchangeInv v (B ++ M) w, R⟩, z.map (WebStep.shift L.length)) ::
        d.map fun x => ([v.step (L.length + A.length)] ++ x.1, x.2.1, x.2.2 ++ []), ?_,
      by simpa using hz, fun l => ⟨rfl, ⟨vertexCut (L ++ A).sum v, ?_⟩, (hl l).cons_left ?_⟩⟩
    · rw [slideRightVertex_cons _ _ _ _ _ hr, hd, whisk_prod, List.map_cons, List.prod_cons]
    · have := sum_eq_of_wordAct hr
      simp only [List.sum_append] at this
      simp only [nodeOf, List.sum_append, ← this]
      congr 2
      omega
    · simp [pictureOf, length_cutWord, Function.comp_def]

/-- A strand passes a node when it is free from it. -/
theorem equivalent_of_isPassage {g : Node} {u v v' : List ℕ} {S T : List Layer}
    (hf : IsFree O c g) (hg : ∀ k, g ≠ .cross k k) (hP : IsPath (c :: g.dom) ((u, g, v) :: S) y)
    (hQ : IsPath (c :: g.dom) (T ++ [([], g, v')]) y) (hu : u.length = 1) (hS : IsPassage c 0 S)
    (hT : IsPassage c 0 T) (hSg : S.length = g.cod.length) (hTg : T.length = g.dom.length) :
    Equivalent O (c :: g.dom) y ((u, g, v) :: S) (T ++ [([], g, v')]) := by
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨h₁, h₂⟩ := hP
  obtain ⟨rfl, rfl⟩ : c = b ∧ v = [] := by simpa using h₁
  obtain rfl := by simpa using hS.eq_pass (A := []) rfl hSg (by simpa using h₂)
  obtain ⟨z, h₃, h₄⟩ := isPath_append.1 hQ
  obtain rfl := by simpa using hT.eq_pass (A := []) rfl hTg (by simpa using h₃)
  obtain rfl := h₃.right_unique (isPath_pass c g.dom)
  obtain rfl : [c] = v' := by simpa using h₄.1
  obtain rfl : y = g.cod ++ [c] := by simpa using h₄.2.symm
  exact equivalent_pass hf hg

/-- The cut between two facets is open. -/
theorem mem_openCuts {A B : List ℕ} (hA : A ≠ []) (hB : B ≠ []) (i : ℕ) :
    i + A.sum ∈ openCuts i (A ++ B) := by
  induction A generalizing i with
  | nil => exact absurd rfl hA
  | cons a A ih =>
    cases A with
    | nil =>
      obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hB
      simp [openCuts]
    | cons b A =>
      have := ih (by simp) (i + a)
      simp only [List.cons_append, openCuts, List.sum_cons, ← Nat.add_assoc] at this ⊢
      exact Finset.mem_insert_of_mem this

/-- A vertex has an incoming edge. -/
theorem _root_.FoamCat.Vertex.input_ne_nil (v : Vertex) : v.input ≠ [] := by
  cases v <;> simp [Vertex.input]

/-- A generating foam lies over a sequence of edges which is not empty. -/
theorem _root_.FoamCat.FoamPiece.source_ne_nil (π : FoamPiece) : π.source ≠ [] := by
  cases π <;> simp [FoamPiece.source, Vertex.input_ne_nil]

/-- The cuts of a web lie between the facets. -/
theorem lt_of_mem_cutWord {z : List WebStep} {s t : List ℕ}
    (h : wordAct (webAct n) z (some s) = some t) : ∀ c ∈ cutWord n s z, 0 < c ∧ c < s.sum := by
  induction z generalizing t with
  | nil => simp [cutWord]
  | cons a z ih =>
    obtain ⟨r, hr, h⟩ := exists_of_wordAct_cons h
    obtain ⟨A, v, B, hv, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply h
    have hs := sum_eq_of_wordAct hr
    simp only [cutWord, List.forall_mem_cons, stateAfter_eq hr, cutOf_step]
    refine ⟨?_, ih hr⟩
    cases v <;> simp [Vertex.Fits, Vertex.input, vertexCut] at hv hs ⊢ <;> omega

/-- The seams of a generating foam lie over its facets. -/
theorem lt_of_mem_nodeOf {π : FoamPiece} {p q : List ℕ}
    (hp : wordAct (webAct n) π.bottom (some π.source) = some p)
    (hq : wordAct (webAct n) π.top (some π.source) = some q) (L R : List ℕ) :
    ∀ c ∈ (nodeOf ⟨L, π, R⟩).dom ++ (nodeOf ⟨L, π, R⟩).cod,
      L.sum < c ∧ c < L.sum + π.source.sum := by
  rw [(nodeOf_left L R π).1, (nodeOf_left L R π).2, ← cutWord_bottom π hp, ← cutWord_top π hq,
    ← List.map_append, List.forall_mem_map]
  intro c hc
  have := (List.mem_append.1 hc).elim (lt_of_mem_cutWord hp c) (lt_of_mem_cutWord hq c)
  omega

/-- A strand on the left of an open cut is free from a foam on its right. -/
theorem isFree_left {π : FoamPiece} {L R : List ℕ} (hO : L.sum ∈ O) (hc : c < L.sum)
    (h : ∀ c ∈ (nodeOf ⟨L, π, R⟩).dom ++ (nodeOf ⟨L, π, R⟩).cod, L.sum < c) :
    IsFree O c (nodeOf ⟨L, π, R⟩) := by
  cases π
  case dot => exact .inl hc
  all_goals exact ⟨_, hO, .inl ⟨hc, h⟩⟩

/-- A strand on the right of an open cut is free from a foam on its left. -/
theorem isFree_right {π : FoamPiece} {L R : List ℕ} (hO : L.sum + π.source.sum ∈ O)
    (hc : L.sum + π.source.sum < c)
    (h : ∀ c ∈ (nodeOf ⟨L, π, R⟩).dom ++ (nodeOf ⟨L, π, R⟩).cod, c < L.sum + π.source.sum) :
    IsFree O c (nodeOf ⟨L, π, R⟩) := by
  cases π
  case dot => exact .inr hc
  all_goals exact ⟨_, hO, .inr ⟨hc, h⟩⟩

/-- The node of a generating foam depends on the number of sheets on its left alone. -/
theorem nodeOf_congr {L L' R R' : List ℕ} (π : FoamPiece) (h : L.sum = L'.sum) :
    nodeOf ⟨L, π, R⟩ = nodeOf ⟨L', π, R'⟩ := by
  cases π <;> simp [nodeOf, h]

/-- The node of a generating foam has a leg for every vertex of the web below or above. -/
theorem length_nodeOf (L R : List ℕ) (π : FoamPiece) :
    (nodeOf ⟨L, π, R⟩).dom.length = π.bottom.length ∧
      (nodeOf ⟨L, π, R⟩).cod.length = π.top.length := by
  cases π <;> simp [nodeOf, Node.dom, Node.cod, FoamPiece.bottom, FoamPiece.top]

/-- A vertex slides past a piece on its right. -/
theorem equivalent_slideLeft {L M R t t' : List ℕ} {w : Vertex} {π : FoamPiece}
    {S T : List Layer} {u v v' : List ℕ}
    (hX : wordAct (webAct n) (w.step L.length :: π.bottom.map
      (WebStep.shift (L.length + w.input.length + M.length)))
        (some (L ++ w.input ++ M ++ π.source ++ R)) = some t)
    (hY : wordAct (webAct n) (π.top.map (WebStep.shift (L.length + w.output.length + M.length)) ++
      [w.step L.length]) (some (L ++ w.input ++ M ++ π.source ++ R)) = some t')
    (hg : ∀ k, nodeOf ⟨L ++ w.input ++ M, π, R⟩ ≠ .cross k k)
    (hO : (L ++ w.input ++ M).sum ∈ O)
    (hx : x = cutWord n (L ++ w.input ++ M ++ π.source ++ R) (w.step L.length :: π.bottom.map
      (WebStep.shift (L.length + w.input.length + M.length))))
    (hP : IsPath x ((u, nodeOf ⟨L ++ w.input ++ M, π, R⟩, v) :: S) y)
    (hQ : IsPath x (T ++ [([], nodeOf ⟨L ++ w.output ++ M, π, R⟩, v')]) y)
    (hu : u.length = 1) (hS : IsPassage (vertexCut L.sum w) 0 S)
    (hT : IsPassage (vertexCut L.sum w) 0 T) (hSg : S.length = π.top.length)
    (hTg : T.length = π.bottom.length) :
    Equivalent O x y ((u, nodeOf ⟨L ++ w.input ++ M, π, R⟩, v) :: S)
      (T ++ [([], nodeOf ⟨L ++ w.output ++ M, π, R⟩, v')]) := by
  obtain ⟨r, hr, hw⟩ := exists_of_wordAct_cons hX
  have e : L.length + w.input.length + M.length = (L ++ w.input ++ M).length := by
    simp [Nat.add_assoc]
  rw [e] at hr hX hx
  obtain ⟨p, hp, rfl⟩ := π.exists_local hr
  have hwf := (w.fits_of_act (A := L) (B := M ++ p ++ R) (by simpa using hw)).1
  obtain ⟨r', hr', ht⟩ := exists_of_wordAct_append hY
  have hr'' := (wordAct_cons (act := webAct n) _ _ _).symm.trans hr'
  obtain ⟨-, rfl⟩ := w.fits_of_act (A := L) (B := M ++ π.source ++ R) (by simpa using hr')
  have e' : L.length + w.output.length + M.length = (L ++ w.output ++ M).length := by
    simp [Nat.add_assoc]
  rw [e'] at ht
  obtain ⟨q, hq, -⟩ := π.exists_local_top (A := L ++ w.output ++ M) (B := R) (by simpa using ht)
  have hx' : x = vertexCut L.sum w :: (nodeOf ⟨L ++ w.input ++ M, π, R⟩).dom := by
    rw [hx, cutWord, stateAfter_eq hr, ← cutWord_dom _ _ _ hr]
    congr 1
    simpa using cutOf_step w L (M ++ p ++ R)
  subst hx'
  rw [nodeOf_congr (L := L ++ w.output ++ M) (L' := L ++ w.input ++ M) (R' := R) π
    (by simp [sum_output])] at hQ ⊢
  have hb := lt_of_mem_nodeOf hp hq (L ++ w.input ++ M) R
  refine equivalent_of_isPassage (isFree_left hO ?_ fun c hc => (hb c hc).1) hg hP hQ hu hS hT
    (by rw [hSg, (length_nodeOf _ _ π).2]) (by rw [hTg, (length_nodeOf _ _ π).1])
  cases w <;> simp [Vertex.Fits, Vertex.input, vertexCut] at hwf ⊢ <;> omega

/-- A vertex slides past a piece on its left. -/
theorem equivalent_slideRight {L M R t t' : List ℕ} {w : Vertex} {π : FoamPiece}
    {S T : List Layer} {u v v' : List ℕ}
    (hX : wordAct (webAct n)
      (w.step (L.length + (stateAfter n π.bottom π.source).length + M.length) ::
        π.bottom.map (WebStep.shift L.length)) (some (L ++ π.source ++ M ++ w.input ++ R)) = some t)
    (hY : wordAct (webAct n) (π.top.map (WebStep.shift L.length) ++
      [w.step (L.length + π.source.length + M.length)])
        (some (L ++ π.source ++ M ++ w.input ++ R)) = some t')
    (hg : ∀ k, nodeOf ⟨L, π, M ++ w.input ++ R⟩ ≠ .cross k k)
    (hO : L.sum + π.source.sum ∈ O)
    (hx : x = cutWord n (L ++ π.source ++ M ++ w.input ++ R)
      (w.step (L.length + (stateAfter n π.bottom π.source).length + M.length) ::
        π.bottom.map (WebStep.shift L.length)))
    (hP : IsPath x ((u, nodeOf ⟨L, π, M ++ w.input ++ R⟩, v) :: S) y)
    (hQ : IsPath x (T ++ [([], nodeOf ⟨L, π, M ++ w.output ++ R⟩, v')]) y)
    (hu : u.length = 1) (hS : IsPassage (vertexCut (L.sum + π.source.sum + M.sum) w) 0 S)
    (hT : IsPassage (vertexCut (L.sum + π.source.sum + M.sum) w) 0 T)
    (hSg : S.length = π.top.length) (hTg : T.length = π.bottom.length) :
    Equivalent O x y ((u, nodeOf ⟨L, π, M ++ w.input ++ R⟩, v) :: S)
      (T ++ [([], nodeOf ⟨L, π, M ++ w.output ++ R⟩, v')]) := by
  obtain ⟨r, hr, hw⟩ := exists_of_wordAct_cons hX
  obtain ⟨p, hp, rfl⟩ := π.exists_local (A := L) (B := M ++ w.input ++ R) (by simpa using hr)
  rw [stateAfter_eq hp] at hw hX hx
  have e : L.length + p.length + M.length = (L ++ p ++ M).length := by simp [Nat.add_assoc]
  rw [e] at hw hX hx
  have hwf := (w.fits_of_act (A := L ++ p ++ M) (B := R) (by simpa using hw)).1
  obtain ⟨r', hr', ht⟩ := exists_of_wordAct_append hY
  have e' : L.length + π.source.length + M.length = (L ++ π.source ++ M).length := by
    simp [Nat.add_assoc]
  rw [e'] at hr'
  obtain ⟨-, rfl⟩ := w.fits_of_act (A := L ++ π.source ++ M) (B := R) (by simpa using hr')
  obtain ⟨q, hq, -⟩ := π.exists_local_top (A := L) (B := M ++ w.output ++ R) (by simpa using ht)
  have hx' : x = vertexCut (L.sum + π.source.sum + M.sum) w ::
      (nodeOf ⟨L, π, M ++ w.input ++ R⟩).dom := by
    have h₁ := cutWord_dom L (M ++ w.input ++ R) π (n := n) (t := L ++ p ++ (M ++ w.input ++ R))
      (by simpa [FoamGen.dom] using hr)
    have h₂ := cutOf_step w (L ++ p ++ M) R
    rw [hx, cutWord, stateAfter_eq hr, ← h₁]
    congr 1
    · simpa [sum_eq_of_wordAct hp, Nat.add_assoc] using h₂
    · simp [FoamGen.dom]
  subst hx'
  rw [nodeOf_congr (L := L) (R := M ++ w.output ++ R) (R' := M ++ w.input ++ R) π rfl] at hQ ⊢
  have hb := lt_of_mem_nodeOf hp hq L (M ++ w.input ++ R)
  refine equivalent_of_isPassage (isFree_right hO ?_ fun c hc => (hb c hc).2) hg hP hQ hu hS hT
    (by rw [hSg, (length_nodeOf _ _ π).2]) (by rw [hTg, (length_nodeOf _ _ π).1])
  cases w <;> simp [Vertex.Fits, vertexCut] at hwf ⊢ <;> omega

end FoamCat.SpaceFoam
