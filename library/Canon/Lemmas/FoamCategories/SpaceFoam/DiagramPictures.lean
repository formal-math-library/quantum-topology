/-
A diagram of foams is the foam of its picture.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.CutWords
import Canon.Lemmas.FoamCategories.SpaceFoam.Passing

/-!
# A diagram of foams is the foam of its picture

* `FoamCat.SpaceFoam.web_cutWord`: a web is read off its cuts.
* `FoamCat.SpaceFoam.nodeOf_spec`: a generating foam is the foam of its node.
* `FoamCat.SpaceFoam.pictureCell_pictureOf`: a diagram of foams is the foam of its picture.
-/

universe u

open PresentedBicategory

namespace FoamCat.SpaceFoam

variable {n : ℕ} {l : List ℕ}

/-- The edges at a vertex of a web have positive labels. -/
theorem pos_of_mem_labels {v : Vertex} (hv : v.Fits n) : ∀ x ∈ v.labels, 0 < x := by
  cases v <;> simp [Vertex.labels, Vertex.Fits] at hv ⊢ <;> omega

/-- **A web is read off its cuts.** -/
theorem web_cutWord {w : List WebStep} {l' : List ℕ} (hl : IsLegal n l)
    (hw : wordAct (webAct n) w (some l) = some l') :
    web l.sum (openCuts 0 l) (cutWord n l w) = w ∧
      IsLevel l.sum n (openCuts 0 l) (cutWord n l w) ∧
      openAt (openCuts 0 l) (cutWord n l w) = openCuts 0 l' ∧ IsLegal n l' ∧ l'.sum = l.sum := by
  induction w generalizing l' with
  | nil =>
    obtain rfl := Option.some.inj hw
    exact ⟨rfl, isThin_openCuts hl, rfl, hl, rfl⟩
  | cons v w ih =>
    obtain ⟨r, hr, hv⟩ := exists_of_wordAct_cons hw
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih hr
    obtain ⟨A, u, B, hu, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hv
    obtain ⟨e₁, e₂, -, e₄, e₅⟩ := vertex_of_labels rfl (fun x hx => (h₄ x hx).1)
      (pos_of_mem_labels hu)
    rw [h₅] at e₂ e₅
    have hl' : IsLegal n (A ++ u.output ++ B) := fun x hx => by
      have h := h₄ x
      cases u with
      | merge a b =>
        simp only [Vertex.Fits, Vertex.output, Vertex.input, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hu hx h
        rcases hx with (hx | rfl) | hx
        exacts [h (by simp [hx]), by omega, h (by simp [hx])]
      | split a b =>
        have := h₄ (a + b) (by simp [Vertex.input])
        simp only [Vertex.Fits, Vertex.output, Vertex.input, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hu hx h
        rcases hx with (hx | rfl | rfl) | hx
        exacts [h (by simp [hx]), by omega, by omega, h (by simp [hx])]
    have hs : (A ++ u.output ++ B).sum = l.sum := by
      simp only [← h₅, List.sum_append, sum_output]
    rw [cutWord, stateAfter_eq hr, cutOf_step]
    refine ⟨?_, ⟨e₅, ?_, h₂⟩, ?_, hl', hs⟩
    · rw [web, h₁, h₃, seamWord_eq e₅.1 e₅.2, e₁, e₂]
      rfl
    · rw [openAt_cons, h₃, e₄, ← hs]
      exact isThin_openCuts hl'
    · rw [openAt_cons, h₃, e₄]

/-- The vertices of a web with two vertices. -/
theorem fits_of_two {A B A' B' r t : List ℕ} {u v : Vertex} (hr : r = A ++ v.input ++ B)
    (hm : A ++ v.output ++ B = A' ++ u.input ++ B')
    (h : wordAct (webAct n) [u.step A'.length, v.step A.length] (some r) = some t) :
    v.Fits n ∧ u.Fits n := by
  obtain ⟨hv, hu⟩ := Vertex.fits_of_acts (hr ▸ h)
  exact ⟨hv, (u.fits_of_act (hm ▸ hu)).1⟩

variable {k : Type u} [CommRing k]

/-- A piece between legal labels. -/
theorem pieceCell_of_legal {L R : List ℕ} {π : FoamPiece} (hL : ∀ x ∈ L, 0 < x)
    (hR : ∀ x ∈ R, 0 < x) (hπ : ∀ x ∈ π.labels, 0 < x) :
    pieceCell k L π R = FreeAlgebra.ι k ([], ⟨L, π, R⟩, []) := by
  rw [pieceCell, if_neg fun h => (hπ 0 h).ne rfl, eraseZeros_eq_self fun h => (hL 0 h).ne rfl,
    eraseZeros_eq_self fun h => (hR 0 h).ne rfl]

/-- A merge stands at an open cut. -/
theorem seamVertex_eq_merge {i j c a b : ℕ} {S : Finset ℕ} : seamVertex i j S c = .merge a b ↔
    c ∈ S ∧ leftOfCut i S c = a ∧ rightOfCut j S c = b := by
  unfold seamVertex
  split_ifs with h <;> simp [h]

/-- A split stands at a closed cut. -/
theorem seamVertex_eq_split {i j c a b : ℕ} {S : Finset ℕ} : seamVertex i j S c = .split a b ↔
    c ∉ S ∧ leftOfCut i S c = a ∧ rightOfCut j S c = b := by
  unfold seamVertex
  split_ifs with h <;> simp [h]

/-- A dot is the foam of its node. -/
theorem nodeOf_dot {L R r : List ℕ} {a : ℕ} {j : Fin a} (hr : r = L ++ [a] ++ R)
    (hl : ∀ x ∈ r, 0 < x) : nodeCell k r.sum (openCuts 0 r) (.dot L.sum a j) =
      FreeAlgebra.ι k ([], ⟨L, .dot a j, R⟩, []) ∧
        (Node.dot L.sum a j).Fits r.sum (openCuts 0 r) := by
  subst hr
  have h₁ : facets (openCuts 0 (L ++ [a] ++ R)) 0 L.sum = L :=
    facets_eq_of_openCuts (X := []) (Y := L) (Z := a :: R) (i := 0) (by simpa using hl) rfl
      (by simp) fun x _ _ => by simp
  have h₂ : facets (openCuts 0 (L ++ [a] ++ R)) (L.sum + a) (L ++ [a] ++ R).sum = R :=
    facets_eq_of_openCuts (X := L ++ [a]) (Y := R) (Z := []) (i := 0) (by simpa using hl)
      (by simp) (by simp [Nat.add_assoc]) fun x _ _ => by simp
  refine ⟨?_, j.2, by simp, ?_, ?_, fun x hx hx' => ?_⟩
  · rw [nodeCell, dif_pos j.2, h₁, h₂, pieceCell_of_legal (fun x hx => hl x (by simp [hx]))
      (fun x hx => hl x (by simp [hx])) fun x hx => hl x (by simp [List.mem_singleton.1 hx])]
  · rcases eq_or_ne L [] with rfl | hL
    · exact .inl rfl
    · rw [List.append_assoc]
      exact .inr (sum_mem_openCuts hL (by simp))
  · rcases eq_or_ne R [] with rfl | hR
    · exact .inl (by simp)
    · exact .inr (by simpa using sum_mem_openCuts (X := L ++ [a]) (by simp) hR)
  · simpa using notMem_openCuts_inside (by simpa using hl) hx hx'

/-- The crossing of two splits is the foam of its node. -/
theorem nodeOf_assoc {L R r t : List ℕ} {a b c : ℕ} (hr : r = L ++ [a + b + c] ++ R)
    (hl : ∀ x ∈ r, 0 < x)
    (h : wordAct (webAct n) (FoamGen.dom ⟨L, .assoc a b c, R⟩) (some r) = some t) :
    (crossingCell k 0 r.sum (openCuts 0 r) (L.sum + a) (L.sum + a + b) =
        FreeAlgebra.ι k ([], ⟨L, .assoc a b c, R⟩, []) ∧
      crossingCell k 0 r.sum (openCuts 0 r) (L.sum + a + b) (L.sum + a) =
        FreeAlgebra.ι k ([], ⟨L, .coassoc a b c, R⟩, [])) ∧
    0 < L.sum + a ∧ L.sum + a < L.sum + a + b ∧ L.sum + a + b < r.sum := by
  obtain ⟨hv, hu⟩ := fits_of_two (v := .split (a + b) c) (u := .split a b) (A' := L) (B' := c :: R)
    hr (by simp [Vertex.input, Vertex.output]) h
  simp only [Vertex.Fits] at hv hu
  have hL : ∀ x ∈ L, 0 < x := fun x hx => hl x (by simp [hr, hx])
  have hR : ∀ x ∈ R, 0 < x := fun x hx => hl x (by simp [hr, hx])
  have hl' : ∀ x ∈ L ++ a :: b :: c :: R, 0 < x := fun x hx => by
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | rfl | hx
    exacts [hL x hx, hu.1, hu.2, hv.2, hR x hx]
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, ⟨h₆, h₇⟩, h₈⟩ := crossing_of_labels hl' hr
  have hlt : L.sum + a < L.sum + a + b := by omega
  have habc : ∀ x ∈ [a, b, c], 0 < x := by simp [hu, hv]
  refine ⟨⟨?_, ?_⟩, by omega, hlt, h₈⟩
  · rw [crossingCell, if_pos hlt, if_pos h₁, touchingCell, if_neg h₂, if_neg h₃, h₄, h₅, h₆, h₇,
      Nat.add_sub_cancel_left, pieceCell_of_legal (π := .assoc a b c) hL hR habc]
  · rw [crossingCell, if_neg hlt.not_gt, if_pos h₁, touchingCellInv, if_neg h₂, if_neg h₃, h₄, h₅,
      h₆, h₇, Nat.add_sub_cancel_left, pieceCell_of_legal (π := .coassoc a b c) hL hR habc]

/-- A vertex changes the labels at a cut between them. -/
theorem vertexCut_lt {u : Vertex} (hu : u.Fits n) (b : ℕ) :
    b < vertexCut b u ∧ vertexCut b u < b + u.input.sum := by
  cases u <;> simp only [Vertex.Fits] at hu <;> simp [vertexCut, Vertex.input] <;> omega

/-- The exchange of the heights of two vertices is the foam of its node. -/
theorem nodeOf_interchange {L M R r t : List ℕ} {u v : Vertex} {p q : ℕ}
    (hr : r = L ++ (u.input ++ M ++ v.input) ++ R) (hl : ∀ x ∈ r, 0 < x)
    (hp : p = vertexCut L.sum u) (hq : q = vertexCut (L.sum + u.input.sum + M.sum) v)
    (h : wordAct (webAct n) (FoamGen.dom ⟨L, .interchange u M v, R⟩) (some r) = some t) :
    (crossingCell k 0 r.sum (openCuts 0 r) p q =
        FreeAlgebra.ι k ([], ⟨L, .interchange u M v, R⟩, []) ∧
      crossingCell k 0 r.sum (openCuts 0 r) q p =
        FreeAlgebra.ι k ([], ⟨L, .interchangeInv u M v, R⟩, [])) ∧
    0 < p ∧ p < q ∧ q < r.sum := by
  have e : FoamGen.dom ⟨L, .interchange u M v, R⟩ =
      [u.step L.length, v.step (L ++ u.input ++ M).length] := by
    simp [FoamGen.dom, FoamPiece.bottom, Vertex.shift_step]
  have a₁ : r = L ++ u.input ++ (M ++ v.input ++ R) := by simp [hr]
  have a₂ : r = L ++ u.input ++ M ++ v.input ++ R := by simp [hr]
  obtain ⟨hv, hu⟩ := fits_of_two (B' := M ++ v.output ++ R) a₂ (by simp) (e ▸ h)
  have hu' := pos_of_mem_labels hu
  have hv' := pos_of_mem_labels hv
  obtain ⟨h₁, h₂, h₃, -, h₄, -⟩ := vertex_of_labels a₁ hl hu'
  obtain ⟨i₁, i₂, i₃, -, -, i₄⟩ := vertex_of_labels a₂ hl hv'
  have hq' : q = vertexCut (L ++ u.input ++ M).sum v := by simp [hq, Nat.add_assoc]
  rw [← hp] at h₁ h₂ h₃ h₄
  rw [← hq'] at i₁ i₂ i₃ i₄
  obtain ⟨m, hm⟩ : ∃ m, m = (L ++ u.input).sum := ⟨_, rfl⟩
  have hu₀ : u.input ≠ [] := by cases u <;> simp [Vertex.input]
  have hv₀ : v.input ≠ [] := by cases v <;> simp [Vertex.input]
  have hmS : m ∈ openCuts 0 r := by
    rw [a₁, hm]
    exact sum_mem_openCuts (by simp [hu₀]) (by simp [hv₀])
  have hpm : p < m := by
    rw [hp, hm, List.sum_append]
    exact (vertexCut_lt hu _).2
  have hmq : m < q := by
    have := (vertexCut_lt hv (L.sum + u.input.sum + M.sum)).1
    rw [hq, hm, List.sum_append]
    omega
  have hM : (facets (openCuts 0 r) p q).tail.dropLast = M := by
    have f₁ : facets (openCuts 0 r) m r.sum = M ++ v.input ++ R :=
      facets_eq_of_openCuts (X := L ++ u.input) (Z := []) (i := 0) (by simpa [hr] using hl)
        (by simp [hm]) (by simp [hr]; omega) fun x _ _ => by simp [hr]
    have f₂ : facets (openCuts 0 r) 0 m = L ++ u.input :=
      facets_eq_of_openCuts (X := []) (Y := L ++ u.input) (Z := M ++ v.input ++ R) (i := 0)
        (by simpa [hr] using hl) (by simp) (by simp [hm]) fun x _ _ => by simp [hr]
    have g₁ := (right_of_open (i₄.le.trans' hmq.le) hmS hpm).1
    have g₂ := (left_of_open (Nat.zero_le m) hmS hmq).1
    rw [h₃, f₁] at g₁
    rw [i₁, f₂] at g₂
    rw [facets_between hpm hmq hmS, List.self_eq_append_left.1 g₁, List.nil_append]
    exact (List.append_cancel_left g₂).symm
  have ht : ¬ Touch (openCuts 0 r) p q := fun h => h m hmS ⟨hpm, hmq⟩
  have hpq := hpm.trans hmq
  have hL : ∀ x ∈ L, 0 < x := fun x hx => hl x (by simp [hr, hx])
  have hR : ∀ x ∈ R, 0 < x := fun x hx => hl x (by simp [hr, hx])
  have huv : ∀ x ∈ u.labels ++ v.labels, 0 < x := fun x hx =>
    (List.mem_append.1 hx).elim (hu' x) (hv' x)
  refine ⟨⟨?_, ?_⟩, h₄, hpq, i₄⟩
  · rw [crossingCell, if_pos hpq, if_neg ht, freeCell, h₁, h₂, hM, i₂, i₃,
      pieceCell_of_legal (π := .interchange u M v) hL hR huv]
  · rw [crossingCell, if_neg hpq.not_gt, if_neg ht, freeCellInv, h₁, h₂, hM, i₂, i₃,
      pieceCell_of_legal (π := .interchangeInv u M v) hL hR huv]

/-- A minimum and a maximum of the seam of a closed cut are the foams of their nodes. -/
theorem nodeOf_split {L R r t : List ℕ} {a b : ℕ} (hr : r = L ++ [a + b] ++ R)
    (hl : ∀ x ∈ r, 0 < x)
    (h : wordAct (webAct n) (FoamGen.dom ⟨L, .cap a b, R⟩) (some r) = some t) :
    (cupCell 0 r.sum (openCuts 0 r) (L.sum + a) k = FreeAlgebra.ι k ([], ⟨L, .cup a b, R⟩, []) ∧
      capCell 0 r.sum (openCuts 0 r) (L.sum + a) k = FreeAlgebra.ι k ([], ⟨L, .cap a b, R⟩, [])) ∧
    0 < L.sum + a ∧ L.sum + a < r.sum := by
  have hv := pos_of_mem_labels (fits_of_two (v := .split a b) (u := .merge a b) (A' := L) (B' := R)
    hr (by simp [Vertex.input, Vertex.output]) h).1
  obtain ⟨h₁, h₂, h₃, -, h₄⟩ := vertex_of_labels hr hl hv
  obtain ⟨h₅, h₆, h₇⟩ := seamVertex_eq_split.1 h₂
  simp only [vertexCut] at h₁ h₃ h₄ h₅ h₆ h₇
  have hL : ∀ x ∈ L, 0 < x := fun x hx => hl x (by simp [hr, hx])
  have hR : ∀ x ∈ R, 0 < x := fun x hx => hl x (by simp [hr, hx])
  rw [cupCell, capCell, h₁, h₃, h₆, h₇, if_neg h₅, if_neg h₅,
    pieceCell_of_legal (π := .cup a b) hL hR hv, pieceCell_of_legal (π := .cap a b) hL hR hv]
  exact ⟨⟨rfl, rfl⟩, h₄⟩

/-- A minimum and a maximum of the seam of an open cut are the foams of their nodes. -/
theorem nodeOf_merge {L R r t : List ℕ} {a b : ℕ} (hr : r = L ++ [a, b] ++ R)
    (hl : ∀ x ∈ r, 0 < x)
    (h : wordAct (webAct n) (FoamGen.dom ⟨L, .unzip a b, R⟩) (some r) = some t) :
    (cupCell 0 r.sum (openCuts 0 r) (L.sum + a) k = FreeAlgebra.ι k ([], ⟨L, .zip a b, R⟩, []) ∧
      capCell 0 r.sum (openCuts 0 r) (L.sum + a) k =
        FreeAlgebra.ι k ([], ⟨L, .unzip a b, R⟩, [])) ∧
    0 < L.sum + a ∧ L.sum + a < r.sum := by
  have hv := pos_of_mem_labels (fits_of_two (v := .merge a b) (u := .split a b) (A' := L) (B' := R)
    hr (by simp [Vertex.input, Vertex.output]) h).1
  obtain ⟨h₁, h₂, h₃, -, h₄⟩ := vertex_of_labels hr hl hv
  obtain ⟨h₅, h₆, h₇⟩ := seamVertex_eq_merge.1 h₂
  simp only [vertexCut] at h₁ h₃ h₄ h₅ h₆ h₇
  have hL : ∀ x ∈ L, 0 < x := fun x hx => hl x (by simp [hr, hx])
  have hR : ∀ x ∈ R, 0 < x := fun x hx => hl x (by simp [hr, hx])
  rw [cupCell, capCell, h₁, h₃, h₆, h₇, if_pos h₅, if_pos h₅,
    pieceCell_of_legal (π := .zip a b) hL hR hv, pieceCell_of_legal (π := .unzip a b) hL hR hv]
  exact ⟨⟨rfl, rfl⟩, h₄⟩

/-- **A generating foam is the foam of its node.** -/
theorem nodeOf_spec {g : FoamGen} {r t : List ℕ} (hl : IsLegal n r) (hr : g.reg = some r)
    (hd : wordAct (webAct n) g.dom (some r) = some t)
    (hc : wordAct (webAct n) g.cod (some r) = some t) :
    nodeCell k r.sum (openCuts 0 r) (nodeOf g) = FreeAlgebra.ι k ([], g, []) ∧
      (nodeOf g).Fits r.sum (openCuts 0 r) := by
  obtain ⟨L, π, R⟩ := g
  replace hr : r = L ++ π.source ++ R := (Option.some.inj hr).symm
  replace hl : ∀ x ∈ r, 0 < x := fun x hx => (hl x hx).1
  cases π with
  | dot a j => exact nodeOf_dot hr hl
  | cup a b =>
    obtain ⟨⟨h₁, -⟩, h₂⟩ := nodeOf_split (k := k) hr hl hc
    exact ⟨h₁, h₂⟩
  | cap a b =>
    obtain ⟨⟨-, h₁⟩, h₂⟩ := nodeOf_split (k := k) hr hl hd
    exact ⟨h₁, h₂⟩
  | zip a b =>
    obtain ⟨⟨h₁, -⟩, h₂⟩ := nodeOf_merge (k := k) hr hl hc
    exact ⟨h₁, h₂⟩
  | unzip a b =>
    obtain ⟨⟨-, h₁⟩, h₂⟩ := nodeOf_merge (k := k) hr hl hd
    exact ⟨h₁, h₂⟩
  | assoc a b c =>
    obtain ⟨⟨h₁, -⟩, h₂, h₃, h₄⟩ := nodeOf_assoc (k := k) hr hl hd
    exact ⟨h₁, ⟨h₂, h₃.trans h₄⟩, ⟨h₂.trans h₃, h₄⟩, h₃.ne⟩
  | coassoc a b c =>
    obtain ⟨⟨-, h₁⟩, h₂, h₃, h₄⟩ := nodeOf_assoc (k := k) hr hl hc
    exact ⟨h₁, ⟨h₂.trans h₃, h₄⟩, ⟨h₂, h₃.trans h₄⟩, h₃.ne'⟩
  | interchange u M v =>
    obtain ⟨⟨h₁, -⟩, h₂, h₃, h₄⟩ := nodeOf_interchange (k := k) hr hl rfl rfl hd
    exact ⟨h₁, ⟨h₂, h₃.trans h₄⟩, ⟨h₂.trans h₃, h₄⟩, h₃.ne⟩
  | interchangeInv u M v =>
    obtain ⟨⟨-, h₁⟩, h₂, h₃, h₄⟩ := nodeOf_interchange (k := k) hr hl rfl rfl hc
    exact ⟨h₁, ⟨h₂.trans h₃, h₄⟩, ⟨h₂, h₃.trans h₄⟩, h₃.ne'⟩

/-- **A diagram of foams is the foam of its picture.** -/
theorem pictureCell_pictureOf {x y : List WebStep}
    {d : List (PresentedBicategory.Layer WebStep FoamGen)} (hl : IsLegal n l)
    (hx : wordAct (webAct n) x (some l) ≠ none)
    (hd : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) x y d) :
    pictureCell k l.sum (openCuts 0 l) (pictureOf n l d) = (d.map (FreeAlgebra.ι k)).prod ∧
      IsPath (cutWord n l x) (pictureOf n l d) (cutWord n l y) ∧
      ∀ t ∈ pictureOf n l d, IsLayer l.sum n (openCuts 0 l) t := by
  induction d generalizing x with
  | nil =>
    obtain rfl : x = y := hd
    exact ⟨rfl, rfl, by simp [pictureOf]⟩
  | cons t d ih =>
    obtain ⟨u, g, v⟩ := t
    obtain ⟨hg, hdc, rfl, hd⟩ := hd
    simp only at hg hdc hd hx
    rw [wordAct_append, wordAct_append] at hx
    obtain ⟨r, hr'⟩ : ∃ r, r = g.left ++ g.piece.source ++ g.right := ⟨_, rfl⟩
    have hreg : g.reg = some r := congrArg some hr'.symm
    have hr : wordAct (webAct n) v (some l) = some r := hg.symm.trans hreg
    rw [hreg] at hg hdc
    rw [hr] at hx
    obtain ⟨s, hs⟩ : ∃ s, wordAct (webAct n) g.dom (some r) = some s :=
      Option.ne_none_iff_exists'.1 fun h => hx (by rw [h, wordAct_webAct_none])
    rw [hs] at hx hdc
    obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := web_cutWord hl hr
    obtain ⟨g₁, g₄⟩ := nodeOf_spec (k := k) v₄ hreg hs hdc.symm
    have g₂ : cutWord n r g.dom = (nodeOf g).dom := by
      subst hr'
      exact cutWord_dom _ _ _ hs
    have g₃ : cutWord n r g.cod = (nodeOf g).cod := by
      subst hr'
      exact cutWord_cod _ _ _ hdc.symm
    obtain ⟨-, d₂, d₃, d₄, d₅⟩ := web_cutWord v₄ hs
    obtain ⟨-, c₂, -, -, -⟩ := web_cutWord v₄ hdc.symm
    obtain ⟨u₁, u₂, -, -, -⟩ := web_cutWord d₄ hs'
    have hdv : wordAct (webAct n) (g.dom ++ v) (some l) = some s := by rw [wordAct_append, hr, hs]
    have hcv : wordAct (webAct n) (g.cod ++ v) (some l) = some s := by
      rw [wordAct_append, hr, ← hdc]
    obtain ⟨i₁, i₂, i₃⟩ := ih (by rw [List.append_assoc, wordAct_append, hcv, hs']; simp) hd
    rw [v₅] at g₁ g₄ d₂ d₅ c₂
    rw [g₂] at d₂ d₃
    rw [g₃] at c₂
    rw [d₅] at u₁ u₂
    rw [← v₃] at g₁ g₄ d₂ d₃ c₂
    rw [← d₃, ← openAt_append] at u₁ u₂
    have hcu : cutWord n l (u ++ g.cod ++ v) =
        cutWord n s u ++ (nodeOf g).cod ++ cutWord n l v := by
      rw [List.append_assoc, cutWord_append, cutWord_append, stateAfter_eq hcv, stateAfter_eq hr,
        g₃, List.append_assoc]
    rw [hcu] at i₂
    rw [pictureOf, List.map_cons, ← pictureOf, stateAfter_eq hdv]
    refine ⟨?_, ⟨?_, i₂⟩, ?_⟩
    · rw [pictureCell, List.map_cons, List.prod_cons, ← pictureCell, i₁, layerCell, u₁, v₁, g₁]
      simp [whisk_ι]
    · rw [List.append_assoc, cutWord_append, cutWord_append, stateAfter_eq hdv, stateAfter_eq hr,
        g₂, List.append_assoc]
    · rw [List.forall_mem_cons]
      refine ⟨⟨?_, ?_, g₄⟩, i₃⟩
      · simp only [List.append_assoc, isLevel_append]
        exact ⟨u₂, d₂, v₂⟩
      · simp only [List.append_assoc, isLevel_append, openAt_append]
        rw [openAt_append, openAt_dom] at u₂
        exact ⟨u₂, c₂, v₂⟩

end FoamCat.SpaceFoam
