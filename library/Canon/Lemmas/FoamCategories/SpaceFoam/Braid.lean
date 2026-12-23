/-
Words of crossings and dots with the same ends are equivalent.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Words

/-!
# Braids of seams

The seams of a left-directed foam that pass near a given point of the plane have different colours,
and the cuts that are open at the point stay open nearby.  Seams separated by such a cut cross each
other freely, two others cross at most once, and no three others meet; dots may be anywhere.  Such
a picture is determined up to moves by its dots and the words at its ends.

## Main results

* `FoamCat.SpaceFoam.Equivalent.interchange`: two pictures side by side slide past each other.
* `FoamCat.SpaceFoam.IsBraid.equivalent`: braids with the same dots and the same ends are
  equivalent.
-/

namespace FoamCat.SpaceFoam

attribute [local simp] Node.dom Node.cod

variable {O : Finset ℕ} {x y x' y' z : List ℕ} {D D' E : List Layer} {k : ℕ}

namespace Equivalent

/-- A node slides past a picture on its right. -/
theorem layer_interchange (u v : List ℕ) (g : Node) (hD : IsPath x D y) :
    Equivalent O (u ++ g.dom ++ (v ++ x)) (u ++ g.cod ++ (v ++ y))
      ((u, g, v ++ x) :: SpaceFoam.beside (u ++ g.cod ++ v) D [])
      (SpaceFoam.beside (u ++ g.dom ++ v) D [] ++ [(u, g, v ++ y)]) := by
  induction D generalizing x with
  | nil =>
    obtain rfl : x = y := hD
    exact .refl _
  | cons l D ih =>
    obtain ⟨p, h, s⟩ := l
    obtain ⟨rfl, hD⟩ := hD
    have h₁ : Equivalent O (u ++ g.dom ++ (v ++ (p ++ h.dom ++ s)))
      (u ++ g.cod ++ (v ++ (p ++ h.cod ++ s))) _ _ :=
        .of_move (.exchange u (v ++ p) s g h) (by simp) (by simp)
    have h₂ := h₁.append_right (z := u ++ g.cod ++ (v ++ y))
      (E := SpaceFoam.beside (u ++ g.cod ++ v) D []) (by simpa using hD.beside (u ++ g.cod ++ v) [])
    have h₃ := (ih hD).append_left (x := u ++ g.dom ++ (v ++ (p ++ h.dom ++ s)))
      (D := [(u ++ g.dom ++ (v ++ p), h, s)]) (by simp)
    simpa using h₂.trans (by simpa using h₃)

/-- Two pictures side by side slide past each other. -/
theorem interchange (hD : IsPath x D y) (hD' : IsPath x' D' y') :
    Equivalent O (x ++ x') (y ++ y') (SpaceFoam.beside [] D x' ++ SpaceFoam.beside y D' [])
      (SpaceFoam.beside x D' [] ++ SpaceFoam.beside [] D y') := by
  induction D generalizing x with
  | nil =>
    obtain rfl : x = y := hD
    simpa using .refl _
  | cons l D ih =>
    obtain ⟨u, g, v⟩ := l
    obtain ⟨rfl, hD⟩ := hD
    have h₁ := (ih hD).append_left (x := u ++ g.dom ++ v ++ x') (D := [(u, g, v ++ x')]) (by simp)
    have h₂ := (layer_interchange (O := O) u v g hD').append_right (z := y ++ y')
      (E := SpaceFoam.beside [] D y') (by simpa using hD.beside [] y')
    simpa using h₁.trans (by simpa using h₂)

end Equivalent

/-! ### A strand that crosses others -/

/-- The strand `k` crosses the strands `u` from the right to the left. -/
def pull (k : ℕ) : List ℕ → List Layer
  | [] => []
  | i :: u => beside [i] (pull k u) [] ++ [([], .cross i k, u)]

theorem isPath_pull (k : ℕ) (u : List ℕ) : IsPath (u ++ [k]) (pull k u) (k :: u) := by
  induction u with
  | nil => simp [pull]
  | cons i u ih => exact .append (by simpa using ih.beside [i] []) (by simp)

theorem pull_append (k : ℕ) (u u' : List ℕ) :
    pull k (u ++ u') = beside u (pull k u') [] ++ beside [] (pull k u) u' := by
  induction u with
  | nil => simp [pull]
  | cons i u ih => simp [pull, ih, beside_beside]

theorem isPath_pull_append {u v : List ℕ} (h : IsPath (u ++ v) E z) :
    IsPath (u ++ k :: v) (beside [] (pull k u) v ++ beside [k] E []) (k :: z) :=
  .append (y := k :: (u ++ v)) (by simpa using (isPath_pull k u).beside [] v)
    (by simpa using h.beside [k] [])

/-! ### Cuts that stay open -/

/-- Some cut that is open everywhere in the pictures with the colours `x` separates those of `l`. -/
def Splits (O : Finset ℕ) (x l : List ℕ) : Prop := ∃ m ∈ O, m ∉ x ∧ Separates m l

theorem mem_openAt_iff {m : ℕ} {v : List ℕ} (h : m ∉ v) : m ∈ openAt O v ↔ m ∈ O := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    rw [List.mem_cons, not_or] at h
    simp [Finset.mem_symmDiff, ih h.2, h.1]

theorem Splits.mono {l : List ℕ} (h : Splits O x l) (hy : y ⊆ x) : Splits O y l :=
  let ⟨m, hm, hmx, h⟩ := h
  ⟨m, hm, fun h' => hmx (hy h'), h⟩

theorem Splits.openAt {l : List ℕ} (h : Splits O (x ++ y) l) : Splits (openAt O y) x l :=
  let ⟨m, hm, hmx, h⟩ := h
  ⟨m, (mem_openAt_iff (by simp_all)).2 hm, by simp_all, h⟩

/-- A strand passes over the crossing of two others. -/
theorem Equivalent.cross_pull {i j : ℕ} (p s : List ℕ) (hd : [i, j, k].Nodup)
    (h : Splits O (p ++ [i, j] ++ s) [i, j, k]) :
    Equivalent O (p ++ [i, j] ++ s ++ [k]) (k :: (p ++ [j, i] ++ s))
      ((p, .cross i j, s ++ [k]) :: pull k (p ++ [j, i] ++ s))
      (pull k (p ++ [i, j] ++ s) ++ [(k :: p, .cross i j, s)]) := by
  obtain ⟨m, hm, hmx, h⟩ := h
  induction p with
  | nil =>
    have h₁ := (layer_interchange (O := O) [] [] (.cross i j) (isPath_pull k s)).append_right
      (z := k :: j :: i :: s) (E := [([j], .cross i k, s), ([], .cross j k, i :: s)]) (by simp)
    have h₂ : Equivalent O (i :: j :: k :: s) (k :: j :: i :: s) _ _ :=
      .of_move (.triple [] s hd ((mem_openAt_iff (by simp_all)).2 hm) h) (by simp) (by simp)
    have h₃ := h₂.append_left (x := i :: j :: s ++ [k]) (D := SpaceFoam.beside [i, j] (pull k s) [])
      (by simpa using (isPath_pull k s).beside [i, j] [])
    simpa [pull, beside_beside] using h₁.trans (by simpa using h₃)
  | cons a p ih =>
    have h₁ := ((ih (by simp_all)).beside [] [a]).append_right (z := k :: a :: (p ++ [j, i] ++ s))
      (E := [([], .cross a k, p ++ [j, i] ++ s)]) (by simp)
    have h₂ : Equivalent O (a :: k :: (p ++ [i, j] ++ s)) (k :: a :: (p ++ [j, i] ++ s)) _ _ :=
      (Equivalent.of_move (.exchange [] p s (.cross a k) (.cross i j)) (by simp) (by simp)).symm
    have h₃ := h₂.append_left (x := a :: (p ++ [i, j] ++ s ++ [k]))
      (D := SpaceFoam.beside [a] (pull k (p ++ [i, j] ++ s)) [])
      (by simpa using (isPath_pull k (p ++ [i, j] ++ s)).beside [a] [])
    simpa [pull] using h₁.trans (by simpa using h₃)

/-! ### Braids -/

/-- The nodes of a picture. -/
def nodes (D : List Layer) : List Node := D.map (·.2.1)

@[simp]
theorem nodes_cons (l : Layer) (D : List Layer) : nodes (l :: D) = l.2.1 :: nodes D := rfl

theorem IsPath.eq_nil (hD : IsPath x D []) (h : ∀ g ∈ nodes D, ∃ i j, g = .cross i j) :
    D = [] := by
  induction D generalizing x with
  | nil => rfl
  | cons l D ih =>
    obtain ⟨u, g, v⟩ := l
    obtain ⟨i, j, rfl⟩ := h g (by simp)
    obtain rfl := ih hD.2 fun g hg => h g (List.mem_cons_of_mem _ hg)
    simpa using hD.2

/-- A picture of crossings and dots from the word `x` to the word `y`, in which two strands cross at
most once unless some open cut separates them, and no strand bounds the facet of a dot. -/
structure IsBraid (O : Finset ℕ) (x : List ℕ) (D : List Layer) (y : List ℕ) : Prop where
  isPath : IsPath x D y
  node : ∀ g ∈ nodes D, (∃ i j, g = .cross i j) ∨
    ∃ b a j, g = .dot b a j ∧ ∀ c ∈ x, c < b ∨ b + a < c
  once : ∀ i j, .cross i j ∈ nodes D → .cross j i ∈ nodes D → Splits O x [i, j]

theorem IsBraid.of_subset (h : IsBraid O x D y) (h' : IsPath x' D' y') (hx : x' ⊆ x)
    (hD : nodes D' ⊆ nodes D) : IsBraid O x' D' y' where
  isPath := h'
  node g hg := (h.node g (hD hg)).imp_right fun ⟨b, a, j, hg, hc⟩ =>
    ⟨b, a, j, hg, fun c hc' => hc c (hx hc')⟩
  once i j hi hj := (h.once i j (hD hi) (hD hj)).mono hx

/-- In a braid, the strand that ends on the left can cross all others at the bottom. -/
theorem IsBraid.exists_pull (hx : x.Nodup)
    (h : ∀ l ⊆ x, l.length = 3 → l.Nodup → Splits O x l) (hD : IsBraid O x D (k :: z))
    (hc : ∀ g ∈ nodes D, ∃ i j, g = .cross i j) :
    ∃ u v D', x = u ++ k :: v ∧ IsPath (u ++ v) D' z ∧ (∀ i ∈ u, .cross i k ∈ nodes D) ∧
      nodes D' ⊆ nodes D ∧
      Equivalent O x (k :: z) D (beside [] (pull k u) v ++ beside [k] D' []) := by
  induction D generalizing x with
  | nil =>
    obtain rfl : x = k :: z := hD.isPath
    exact ⟨[], z, [], rfl, rfl, by simp, by simp, by simpa [pull] using .refl _⟩
  | cons l D ih =>
    obtain ⟨p, g, s⟩ := l
    obtain ⟨i, j, rfl⟩ := hc g (by simp)
    obtain ⟨hx', hD'⟩ := hD.isPath
    obtain rfl : x = p ++ [i, j] ++ s := hx'
    have hp : List.Perm (p ++ [i, j] ++ s) (p ++ [j, i] ++ s) :=
      .append_right _ (.append_left _ (.swap _ _ _))
    obtain ⟨u, v, E, hu, hE, hn, hn', he⟩ := ih (hp.nodup_iff.1 hx)
      (fun l hl h₁ h₂ => (h l (List.Subset.trans hl hp.symm.subset) h₁ h₂).mono hp.symm.subset)
      (hD.of_subset hD' hp.symm.subset (List.subset_cons_self _ _))
      fun g hg => hc g (List.mem_cons_of_mem _ hg)
    have he' := he.append_left (x := p ++ [i, j] ++ s) (D := [(p, .cross i j, s)]) (by simp)
    obtain ⟨a, rfl, ha⟩ | ⟨a, rfl, rfl⟩ : (∃ a, u = p ++ a ∧ [j, i] ++ s = a ++ k :: v) ∨
        ∃ a, p = u ++ k :: a ∧ v = a ++ [j, i] ++ s := by
      rw [List.append_assoc, List.append_eq_append_iff] at hu
      obtain h' | ⟨_ | ⟨b, a⟩, rfl, h'⟩ := hu
      · exact .inl h'
      · exact .inl ⟨[], by simp, h'.symm⟩
      · exact .inr ⟨a, by simp_all⟩
    · match a, ha with
      | [], ha =>
        obtain ⟨rfl, rfl⟩ : j = k ∧ i :: s = v := by simpa using ha
        refine ⟨p ++ [i], s, E, by simp, by simpa using hE, by clear * - hn; grind [nodes_cons],
          by simp_all, ?_⟩
        simpa [pull_append, pull, beside_beside] using he'
      | [b], ha =>
        obtain ⟨rfl, rfl, rfl⟩ : j = b ∧ i = k ∧ s = v := by simpa using ha
        refine ⟨p, j :: s, E, by simp, by simpa using hE, by simp_all, by simp_all, he'.trans ?_⟩
        obtain ⟨m, hm, hmx, hs⟩ := hD.once i j (by simp) (by simp_all)
        have h₁ := (Equivalent.of_move (x := p ++ [i, j] ++ s) (y := p ++ [i, j] ++ s)
          (.bigon p s ((mem_openAt_iff (by simp_all)).2 hm) hs) (by simp) (by simp)).append_right
          (z := i :: z) (E := beside [] (pull i p) (j :: s) ++ beside [i] E [])
          (by simpa using isPath_pull_append (u := p) (v := j :: s) (by simpa using hE))
        simpa [pull_append, pull, beside_beside] using h₁
      | b :: c :: a, ha =>
        obtain ⟨rfl, rfl, rfl⟩ : j = b ∧ i = c ∧ s = a ++ k :: v := by simpa using ha
        refine ⟨p ++ [i, j] ++ a, v, (p, .cross i j, a ++ v) :: E, by simp, by simpa using hE,
          by clear * - hn; grind [nodes_cons], by simp_all, he'.trans ?_⟩
        have h₁ := ((Equivalent.cross_pull (O := openAt O v) (i := i) (j := j) (k := k) p a
          (hx.sublist (by simp)) (((h [i, j, k] (by simp) rfl (hx.sublist (by simp))).mono
            (y := p ++ [i, j] ++ a ++ v) (by clear * -; grind)).openAt)).beside v []).append_right
          (z := k :: z) (E := beside [k] E []) (by simpa using hE.beside [k] [])
        simpa using h₁
    · refine ⟨u, a ++ [i, j] ++ s, (u ++ a, .cross i j, s) :: E, by simp, by simpa using hE,
        by simp_all, by simp_all, he'.trans ?_⟩
      have h₁ := (Equivalent.interchange (O := O) (isPath_pull k u)
        (D' := [(a, .cross i j, s)]) (x' := a ++ [i, j] ++ s) (y' := a ++ [j, i] ++ s)
        (by simp)).append_right (z := k :: z) (E := beside [k] E [])
        (by simpa using hE.beside [k] [])
      simpa using h₁.symm

/-- Braids without dots with the same ends are equivalent, when the strands have different colours
and some open cut separates any three of them. -/
theorem IsBraid.equivalent_of_cross (hx : x.Nodup)
    (h : ∀ l ⊆ x, l.length = 3 → l.Nodup → Splits O x l) (hD : IsBraid O x D y)
    (hE : IsBraid O x E y) (hDc : ∀ g ∈ nodes D, ∃ i j, g = .cross i j)
    (hEc : ∀ g ∈ nodes E, ∃ i j, g = .cross i j) : Equivalent O x y D E := by
  induction y generalizing x D E with
  | nil => simpa [hD.isPath.eq_nil hDc, hE.isPath.eq_nil hEc] using .refl _
  | cons k y ih =>
    obtain ⟨u, v, D', rfl, hD', -, hn, he⟩ := hD.exists_pull hx h hDc
    obtain ⟨u', v', E', hu, hE', -, hn', he'⟩ := hE.exists_pull hx h hEc
    obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem (by grind) (by grind)).1 hu
    have hs : u ++ v ⊆ u ++ k :: v := by grind
    have h₁ := ih (hx.sublist (by simp))
      (fun l hl h₁ h₂ => (h l (List.Subset.trans hl hs) h₁ h₂).mono hs)
      (hD.of_subset hD' hs hn) (hE.of_subset hE' hs hn') (fun g hg => hDc g (hn hg))
      fun g hg => hEc g (hn' hg)
    have h₂ := (h₁.beside [] [k]).append_left (x := u ++ k :: v) (D := beside [] (pull k u) v)
      (by simpa using (isPath_pull k u).beside [] v)
    exact he.trans (.trans (by simpa using h₂) he'.symm)

/-! ### Dots -/

/-- The dots of a picture, from the bottom to the top. -/
def dots (D : List Layer) : List (ℕ × ℕ × ℕ) :=
  (nodes D).filterMap fun
    | .dot b a j => some (b, a, j)
    | _ => none

@[simp]
theorem dots_cross (p s : List ℕ) (i j : ℕ) : dots ((p, .cross i j, s) :: D) = dots D := rfl

@[simp]
theorem dots_dot (p s : List ℕ) (b a j : ℕ) :
    dots ((p, .dot b a j, s) :: D) = (b, a, j) :: dots D := rfl

/-- The dots `S` on the left of the strands `x`. -/
def dotted (S : List (ℕ × ℕ × ℕ)) (x : List ℕ) : List Layer :=
  S.map fun d => ([], .dot d.1 d.2.1 d.2.2, x)

theorem isPath_dotted (S : List (ℕ × ℕ × ℕ)) (x : List ℕ) : IsPath x (dotted S x) x := by
  induction S with
  | nil => rfl
  | cons d S ih => exact ⟨by simp, ih⟩

theorem beside_dotted (S : List (ℕ × ℕ × ℕ)) (x : List ℕ) :
    beside [] (dotted S []) x = dotted S x := by
  simp [beside, dotted]

/-- The order of the dots does not matter. -/
theorem Equivalent.dotted_perm {S T : List (ℕ × ℕ × ℕ)} (h : S.Perm T) :
    Equivalent O x x (dotted S x) (dotted T x) := by
  induction h with
  | nil => exact .refl _
  | cons d _ ih => exact ih.append_left (D := [([], .dot d.1 d.2.1 d.2.2, x)]) (by simp)
  | swap d e S =>
    exact (Equivalent.of_move (O := O) (x := x) (y := x) (.exchange [] [] x (.dot e.1 e.2.1 e.2.2)
      (.dot d.1 d.2.1 d.2.2)) (by simp) (by simp)).append_right (isPath_dotted S x)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A dot passes the strands on its left. -/
theorem Equivalent.slide_dot {b a j : ℕ} (p s : List ℕ) (h : ∀ c ∈ p, c < b ∨ b + a < c) :
    Equivalent O (p ++ s) (p ++ s) [(p, .dot b a j, s)] [([], .dot b a j, p ++ s)] := by
  induction p using List.reverseRecOn generalizing s with
  | nil => exact .refl _
  | append_singleton p c ih =>
    have h₁ : Equivalent O (p ++ [c] ++ s) (p ++ [c] ++ s) _ _ :=
      .of_move (.slideDot p s j (h c (by simp))) (by simp) (by simp)
    exact h₁.trans (by simpa using ih (c :: s) fun c hc => h c (by simp [hc]))

/-- The dots of a picture of crossings are moved to the bottom. -/
theorem Equivalent.exists_dotted (hD : IsPath x D y)
    (h : ∀ g ∈ nodes D, (∃ i j, g = .cross i j) ∨
      ∃ b a j, g = .dot b a j ∧ ∀ c ∈ x, c < b ∨ b + a < c) :
    ∃ D', IsPath x D' y ∧ nodes D' ⊆ nodes D ∧ (∀ g ∈ nodes D', ∃ i j, g = .cross i j) ∧
      Equivalent O x y D (dotted (dots D) x ++ D') := by
  induction D generalizing x with
  | nil => exact ⟨[], hD, by simp, by simp [nodes], .refl _⟩
  | cons l D ih =>
    obtain ⟨p, g, s⟩ := l
    obtain ⟨rfl, hD⟩ := hD
    obtain ⟨i, j, rfl⟩ | ⟨b, a, j, rfl, hc'⟩ := h g (by simp)
    · obtain ⟨D', hD', h₁, h₂, h₃⟩ := ih hD fun g hg => by
        simpa [or_left_comm] using h g (by simp [hg])
      refine ⟨(p, .cross i j, s) :: D', ⟨rfl, hD'⟩, List.cons_subset_cons _ h₁, ?_, ?_⟩
      · simpa using h₂
      · have h₄ := h₃.append_left (x := p ++ [i, j] ++ s) (D := [(p, .cross i j, s)]) (by simp)
        have h₅ := (Equivalent.interchange (O := O) (isPath_dotted (dots D) [])
          (D' := [(p, .cross i j, s)]) (x' := p ++ [i, j] ++ s) (y' := p ++ [j, i] ++ s)
          (by simp)).symm.append_right hD'
        simp only [beside_dotted] at h₅
        exact h₄.trans (by simpa using h₅)
    · obtain ⟨D', hD', h₁, h₂, h₃⟩ := ih hD fun g hg => by
        simpa using h g (by simp [hg])
      refine ⟨D', by simpa using hD', fun g hg => List.mem_cons_of_mem _ (h₁ hg), h₂, ?_⟩
      have h₄ := h₃.append_left (x := p ++ s) (D := [(p, .dot b a j, s)]) (by simp)
      have h₅ := (Equivalent.slide_dot (O := O) (j := j) p s fun c hc =>
        hc' c (by simp [hc])).append_right (z := y) (E := dotted (dots D) (p ++ s) ++ D')
        ((isPath_dotted _ _).append (by simpa using hD'))
      simp only [Node.dom, Node.cod, List.append_nil] at h₄ ⊢
      exact h₄.trans h₅

/-- **Braids with the same dots and the same ends** are equivalent, when the strands have different
colours and some open cut separates any three of them. -/
theorem IsBraid.equivalent (hx : x.Nodup) (h : ∀ l ⊆ x, l.length = 3 → l.Nodup → Splits O x l)
    (hD : IsBraid O x D y) (hE : IsBraid O x E y) (hDE : (dots D).Perm (dots E)) :
    Equivalent O x y D E := by
  obtain ⟨D', hD', h₁, h₂, h₃⟩ := Equivalent.exists_dotted (O := O) hD.isPath hD.node
  obtain ⟨E', hE', h₁', h₂', h₃'⟩ := Equivalent.exists_dotted (O := O) hE.isPath hE.node
  refine h₃.trans (.trans ?_ h₃'.symm)
  have h₄ := (hD.of_subset hD' (fun _ h => h) h₁).equivalent_of_cross hx h
    (hE.of_subset hE' (fun _ h => h) h₁') h₂ h₂'
  exact (Equivalent.dotted_perm hDE).append h₄ (isPath_dotted _ _) hD'

end FoamCat.SpaceFoam
