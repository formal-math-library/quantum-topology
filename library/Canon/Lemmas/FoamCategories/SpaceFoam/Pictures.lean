/-
Coloured pictures drawn from lists of slices.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Braid
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SliceMoves

/-!
# Pictures of seams drawn from lists of slices

A list of slices of a planar tangle becomes a picture of seams when its minima and maxima get
colours and its discs are filled with pictures.  Isotopies of lists of slices turn once around the
discs.  When the pictures in the discs may be turned in this way, isotopic lists of slices are drawn
as equivalent pictures.

## Main definitions

* `FoamCat.SpaceFoam.Draws`: a picture drawn from a list of slices.
* `FoamCat.SpaceFoam.IsRound`: the picture in a disc may be turned.

## Main results

* `FoamCat.SpaceFoam.Draws.exists_of_isoIn`: isotopic lists of slices have equivalent pictures.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy

namespace FoamCat.SpaceFoam

variable {ι : Type} {X : ι → Colour} {P : ι → List Layer × List ℕ} {O : Finset ℕ}
  {x y z : List ℕ} {D : List Layer} {w w' l l' s t : List (Slice ι)} {g : Slice ι} {k : ℕ}

/-- What is drawn for a slice: the word below it, a picture, and the word above it.  Minima and
maxima get the colour `k`, and the disc `i` is filled with the picture `(P i).1` of a word
`(P i).2`. -/
def figure (P : ι → List Layer × List ℕ) (k : ℕ) : Slice ι → List ℕ × List Layer × List ℕ
  | .min _ => ([], [([], .cup k, [])], [k, k])
  | .max _ => ([k, k], [([], .cap k, [])], [])
  | .disc _ i => ([], (P i).1, (P i).2)

/-- The picture `D` from the word `x` to the word `y` is drawn from the slices `w`. -/
def Draws (P : ι → List Layer × List ℕ) :
    List ℕ → List (Slice ι) → List Layer → List ℕ → Prop
  | x, [], D, y => D = [] ∧ x = y
  | x, g :: w, D, y => ∃ u k v D', u.length = g.pos ∧ x = u ++ ((figure P k g).1 ++ v) ∧
      D = beside u (figure P k g).2.1 v ++ D' ∧ Draws P (u ++ ((figure P k g).2.2 ++ v)) w D' y

/-- The pictures in the discs start from the empty word, and lead to words of the right lengths. -/
def Fits (X : ι → Colour) (P : ι → List Layer × List ℕ) : Prop :=
  ∀ i, IsPath [] (P i).1 (P i).2 ∧ (P i).2.length = 2 * (X i).2

/-- The disc `i` with its picture may be turned once around, anywhere in a row. -/
def IsRound (X : ι → Colour) (P : ι → List Layer × List ℕ) (O : Finset ℕ) (i : ι) : Prop :=
  ∀ u v l, Turn X [.disc u.length i] l → (∃ D, Draws P (u ++ v) l D (u ++ ((P i).2 ++ v))) ∧
    ∀ D y, Draws P (u ++ v) l D y → y = u ++ ((P i).2 ++ v) ∧
      Equivalent O (u ++ v) y D (beside u (P i).1 v)

theorem length_figure_fst : (figure P k g).1.length = g.inp := by
  cases g <;> rfl

theorem length_figure_snd (hP : Fits X P) : (figure P k g).2.2.length = g.out X := by
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i => exact (hP i).2

theorem isPath_figure (hP : Fits X P) : IsPath (figure P k g).1 (figure P k g).2.1
    (figure P k g).2.2 := by
  cases g with
  | min p => exact ⟨rfl, rfl⟩
  | max p => exact ⟨rfl, rfl⟩
  | disc p i => exact (hP i).1

theorem figure_setPos (p : ℕ) : figure P k (g.setPos p) = figure P k g := by
  cases g <;> rfl

theorem draws_append : Draws P x (s ++ t) D z ↔
    ∃ y D₁ D₂, D = D₁ ++ D₂ ∧ Draws P x s D₁ y ∧ Draws P y t D₂ z := by
  induction s generalizing x D with
  | nil => exact ⟨fun h => ⟨x, [], D, rfl, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, _, h, ⟨h₁, h₂⟩, h₃⟩ => by
      subst h₁ h₂ h; exact h₃⟩
  | cons g s ih =>
    constructor
    · rintro ⟨u, k, v, D', h₁, h₂, rfl, h⟩
      obtain ⟨y, D₁, D₂, rfl, h₄, h₅⟩ := ih.1 h
      exact ⟨y, _, D₂, (List.append_assoc ..).symm, ⟨u, k, v, D₁, h₁, h₂, rfl, h₄⟩, h₅⟩
    · rintro ⟨y, _, D₂, rfl, ⟨u, k, v, D₁, h₁, h₂, rfl, h₄⟩, h₅⟩
      exact ⟨u, k, v, _, h₁, h₂, List.append_assoc .., ih.2 ⟨y, D₁, D₂, rfl, h₄, h₅⟩⟩

/-- A picture that is drawn from a list of slices leads from the lower word to the upper word. -/
theorem Draws.isPath (hP : Fits X P) (h : Draws P x w D y) : IsPath x D y := by
  induction w generalizing x D with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons g w ih =>
    obtain ⟨u, k, v, D', -, rfl, rfl, h⟩ := h
    exact .append (by simpa using (isPath_figure (k := k) (g := g) hP).beside u v)
      (by simpa using ih h)

/-- A list of slices that is drawn leads from the lower strands to the upper strands. -/
theorem Draws.runs (hP : Fits X P) (h : Draws P x w D y) : Runs X x.length w y.length := by
  induction w generalizing x D with
  | nil => exact congrArg List.length h.2
  | cons g w ih =>
    obtain ⟨u, k, v, D', h₁, rfl, -, h⟩ := h
    have h₂ := ih h
    simp only [List.length_append, length_figure_fst, length_figure_snd hP, h₁] at h₂ ⊢
    refine ⟨by omega, ?_⟩
    rwa [show g.pos + (g.inp + v.length) - g.inp + g.out X = g.pos + (g.out X + v.length) by omega]

/-! ### Moves -/

/-- A part of a row on the left of another one. -/
theorem exists_eq_append {u u' a b : List ℕ} (h : u ++ a = u' ++ b) (hu : u.length ≤ u'.length) :
    ∃ q, u' = u ++ q ∧ a = q ++ b := by
  obtain ⟨q, rfl⟩ : ∃ q, u' = u ++ q :=
    (List.prefix_of_prefix_length_le (List.prefix_append u a) (h ▸ List.prefix_append u' b) hu).imp
      fun _ h => h.symm
  exact ⟨q, rfl, by simpa using h⟩

/-- Two figures side by side exchange their heights. -/
theorem equivalent_figure (hP : Fits X P) (u q v : List ℕ) (g h : Slice ι) (k m : ℕ) :
    Equivalent O (u ++ ((figure P k g).1 ++ (q ++ ((figure P m h).1 ++ v))))
      (u ++ ((figure P k g).2.2 ++ (q ++ ((figure P m h).2.2 ++ v))))
      (beside u (figure P k g).2.1 (q ++ ((figure P m h).1 ++ v)) ++
        beside (u ++ ((figure P k g).2.2 ++ q)) (figure P m h).2.1 v)
      (beside (u ++ ((figure P k g).1 ++ q)) (figure P m h).2.1 v ++
        beside u (figure P k g).2.1 (q ++ ((figure P m h).2.2 ++ v))) := by
  have h₁ := Equivalent.beside v (Equivalent.interchange (O := openAt O v)
    (isPath_figure (k := k) (g := g) hP) (by
      simpa using (isPath_figure (k := m) (g := h) hP).beside q [])) u
  simpa [beside_beside] using h₁

/-- Slices that exchange their heights are drawn as equivalent pictures. -/
theorem Draws.exists_of_exchange (hP : Fits X P) {g h : Slice ι} {n : ℕ} :
    (∀ {x y D}, Draws P x [g, h.setPos (g.pos + g.out X + n)] D y →
      ∃ D', Draws P x [h.setPos (g.pos + g.inp + n), g] D' y ∧ Equivalent O x y D D') ∧
    (∀ {x y D}, Draws P x [h.setPos (g.pos + g.inp + n), g] D y →
      ∃ D', Draws P x [g, h.setPos (g.pos + g.out X + n)] D' y ∧ Equivalent O x y D D') := by
  constructor
  · rintro x y D ⟨u, k, v, _, h₁, rfl, rfl, u', m, v', _, h₂, h₃, rfl, rfl, rfl⟩
    have h₄ := length_figure_snd (k := k) (g := g) hP
    rw [pos_setPos] at h₂
    rw [figure_setPos] at h₃ ⊢
    rw [← List.append_assoc] at h₃
    obtain ⟨q, rfl, rfl⟩ := exists_eq_append h₃ (by simp [h₂, h₁, h₄])
    simp only [List.length_append] at h₂
    refine ⟨_, ⟨u ++ ((figure P k g).1 ++ q), m, v', _, ?_, ?_, rfl, u, k,
      q ++ ((figure P m h).2.2 ++ v'), _, h₁, ?_, rfl, rfl, ?_⟩, ?_⟩
    · simp only [List.length_append, pos_setPos, length_figure_fst]
      omega
    · simp [figure_setPos]
    · simp [figure_setPos]
    · simp
    · simpa [figure_setPos] using equivalent_figure hP u q v' g h k m
  · rintro x y D ⟨u', m, v', _, h₂, rfl, rfl, u, k, v, _, h₁, h₃, rfl, rfl, rfl⟩
    have h₄ := length_figure_fst (P := P) (k := k) (g := g)
    rw [pos_setPos] at h₂
    rw [figure_setPos] at h₃ ⊢
    rw [← List.append_assoc u] at h₃
    obtain ⟨q, rfl, rfl⟩ := exists_eq_append h₃.symm (by simp [h₂, h₁, h₄])
    simp only [List.length_append] at h₂
    refine ⟨_, ⟨u, k, q ++ ((figure P m h).1 ++ v'), _, h₁, ?_, rfl,
      u ++ ((figure P k g).2.2 ++ q), m, v', _, ?_, ?_, rfl, rfl, ?_⟩, ?_⟩
    · simp
    · simp only [List.length_append, pos_setPos, length_figure_snd hP]
      omega
    · simp [figure_setPos]
    · simp [figure_setPos]
    · simpa [figure_setPos] using (equivalent_figure hP u q v' g h k m).symm

/-- A minimum is drawn as a cup. -/
theorem draws_min {p : ℕ} : Draws P x (.min p :: w) D y ↔ ∃ u k v D', u.length = p ∧ x = u ++ v ∧
    D = (u, .cup k, v) :: D' ∧ Draws P (u ++ k :: k :: v) w D' y := by
  simp [Draws, figure, Slice.pos]

/-- A maximum is drawn as a cap. -/
theorem draws_max {p : ℕ} : Draws P x (.max p :: w) D y ↔ ∃ u k v D', u.length = p ∧
    x = u ++ k :: k :: v ∧ D = (u, .cap k, v) :: D' ∧ Draws P (u ++ v) w D' y := by
  simp [Draws, figure, Slice.pos]

/-- A disc is drawn as its picture. -/
theorem draws_disc {p : ℕ} {i : ι} : Draws P x (.disc p i :: w) D y ↔ ∃ u v D', u.length = p ∧
    x = u ++ v ∧ D = beside u (P i).1 v ++ D' ∧ Draws P (u ++ ((P i).2 ++ v)) w D' y := by
  simp [Draws, figure, Slice.pos]

/-- A zigzag is drawn as a picture that can be straightened. -/
theorem Draws.equivalent_of_zigzag (h : Zigzag l) (hl : Draws P x l D y) :
    x = y ∧ Equivalent O x y D [] := by
  obtain ⟨p, rfl | rfl⟩ := h
  · obtain ⟨u, k, v, _, h₁, rfl, rfl, h⟩ := draws_min.1 hl
    obtain ⟨u', m, v', _, h₂, h₃, rfl, rfl, rfl⟩ := draws_max.1 h
    obtain ⟨q, rfl, h₄⟩ := exists_eq_append h₃ (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, q = [a] := List.length_eq_one_iff.1 (by simpa [h₁] using h₂)
    obtain ⟨rfl, rfl, rfl⟩ : k = a ∧ k = m ∧ v = m :: v' := by simpa using h₄
    exact ⟨by simp, .of_move (.zigzagLeft u v' k) (by simp [Node.dom, Node.cod])
      (by simp)⟩
  · obtain ⟨u, k, v, _, h₁, rfl, rfl, h⟩ := draws_min.1 hl
    obtain ⟨u', m, v', _, h₂, h₃, rfl, rfl, rfl⟩ := draws_max.1 h
    obtain ⟨q, rfl, h₄⟩ := exists_eq_append h₃.symm (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, q = [a] := List.length_eq_one_iff.1 (by simpa [h₂] using h₁)
    obtain ⟨rfl, rfl, rfl⟩ : m = a ∧ m = k ∧ v' = k :: v := by simpa using h₄
    exact ⟨by simp, .of_move (.zigzagRight u' v m) (by simp [Node.dom, Node.cod])
      (by simp)⟩

/-- Every zigzag that fits is drawn. -/
theorem exists_draws_zigzag {b : ℕ} (h : Zigzag l) (hl : Runs X x.length l b) :
    ∃ D, Draws P x l D x := by
  have key (p : ℕ) (hp : p < x.length) : ∃ u k v, x = u ++ k :: v ∧ u.length = p :=
    ⟨x.take p, x[p], x.drop (p + 1), by simp, by simpa using hp.le⟩
  obtain ⟨p, rfl | rfl⟩ := h
  · have h₁ : p + 1 + 2 ≤ x.length + 2 := hl.2.1
    obtain ⟨u, k, v, rfl, hu⟩ := key p (by omega)
    exact ⟨_, draws_min.2 ⟨u, k, k :: v, _, hu, rfl, rfl, draws_max.2 ⟨u ++ [k], k, v, _,
      by simp [hu], by simp, rfl, rfl, by simp⟩⟩⟩
  · have h₁ : p + 1 ≤ x.length := hl.1
    obtain ⟨u, k, v, rfl, hu⟩ := key p (by omega)
    exact ⟨_, draws_min.2 ⟨u ++ [k], k, v, _, by simp [hu], by simp, rfl, draws_max.2 ⟨u, k,
      k :: v, _, hu, by simp, rfl, rfl, by simp⟩⟩⟩

/-- A disc that is turned once around is drawn as an equivalent picture. -/
theorem Draws.exists_of_turn (hr : ∀ i, IsRound X P O i) (h : Turn X l l') :
    (∀ {x y D}, Draws P x l D y → ∃ D', Draws P x l' D' y ∧ Equivalent O x y D D') ∧
    (∀ {x y D b}, Runs X x.length l b → Draws P x l' D y →
      ∃ D', Draws P x l D' y ∧ Equivalent O x y D D') := by
  obtain ⟨p, i, rfl, -⟩ := id h
  constructor
  · intro x y D hD
    obtain ⟨u, v, _, rfl, rfl, rfl, rfl, rfl⟩ := draws_disc.1 hD
    obtain ⟨⟨D', h₁⟩, h₂⟩ := hr i u v l' h
    exact ⟨D', h₁, by simpa using (h₂ D' _ h₁).2.symm⟩
  · intro x y D b hx hD
    have hp : p + 0 ≤ x.length := hx.1
    obtain ⟨u, v, rfl, rfl⟩ : ∃ u v, x = u ++ v ∧ u.length = p :=
      ⟨x.take p, x.drop p, by simp, by simpa using hp⟩
    obtain ⟨rfl, h₂⟩ := (hr i u v l' h).2 D y hD
    exact ⟨_, draws_disc.2 ⟨u, v, [], rfl, rfl, rfl, rfl, rfl⟩, by simpa using h₂⟩

/-- A part of a list of slices may be replaced by one that is drawn as an equivalent picture. -/
theorem Draws.exists_of_part (hP : Fits X P)
    (h : ∀ {x' y' D b}, Runs X x'.length l' b → Draws P x' l D y' →
      ∃ D', Draws P x' l' D' y' ∧ Equivalent O x' y' D D')
    (hr : Runs X x.length (s ++ l' ++ t) y.length) (hw : Draws P x (s ++ l ++ t) D y) :
    ∃ D', Draws P x (s ++ l' ++ t) D' y ∧ Equivalent O x y D D' := by
  obtain ⟨_, _, D₃, rfl, h₁, h₂⟩ := draws_append.1 hw
  obtain ⟨x', D₁, D₂, rfl, h₃, h₄⟩ := draws_append.1 h₁
  obtain ⟨_, h₅, -⟩ := hr.of_append
  obtain ⟨_, h₆, h₇⟩ := h₅.of_append
  rw [← (h₃.runs hP).eq h₆] at h₇
  obtain ⟨D', h₈, h₉⟩ := h h₇ h₄
  exact ⟨_, draws_append.2 ⟨_, _, _, rfl, draws_append.2 ⟨_, _, _, rfl, h₃, h₈⟩, h₂⟩,
    (h₉.append_left (h₃.isPath hP)).append_right (h₂.isPath hP)⟩

/-- **Isotopic lists of slices are drawn as equivalent pictures**, when the pictures in the discs
may be turned. -/
theorem Draws.exists_of_isoIn (hP : Fits X P) (hO : ∀ i, IsRound X P O i)
    (h : IsoIn X x.length y.length w w') (hw : Draws P x w D y) :
    ∃ D', Draws P x w' D' y ∧ Equivalent O x y D D' := by
  have key : (∀ D, Draws P x w D y → ∃ D', Draws P x w' D' y ∧ Equivalent O x y D D') ∧
      ∀ D, Draws P x w' D y → ∃ D', Draws P x w D' y ∧ Equivalent O x y D D' := by
    clear hw
    induction h with
    | rel w w' h =>
      obtain ⟨h₁, h₂, s, t, l, l', rfl, rfl, h⟩ := h
      rcases h with ⟨h, rfl⟩ | ⟨g, k, n, rfl, rfl⟩ | h
      · refine ⟨fun D => Draws.exists_of_part hP (fun _ h₃ => ?_) h₂,
          fun D => Draws.exists_of_part hP (fun h₃ h₄ => ?_) h₁⟩
        · obtain ⟨rfl, h₄⟩ := h₃.equivalent_of_zigzag h
          exact ⟨[], ⟨rfl, rfl⟩, h₄⟩
        · obtain ⟨rfl, rfl⟩ := h₄
          obtain ⟨D', h₅⟩ := exists_draws_zigzag (P := P) h h₃
          exact ⟨D', h₅, (h₅.equivalent_of_zigzag h).2.symm⟩
      · exact ⟨fun D => Draws.exists_of_part hP (fun _ => (Draws.exists_of_exchange hP).1) h₂,
          fun D => Draws.exists_of_part hP (fun _ => (Draws.exists_of_exchange hP).2) h₁⟩
      · exact ⟨fun D => Draws.exists_of_part hP (fun _ => (Draws.exists_of_turn hO h).1) h₂,
          fun D => Draws.exists_of_part hP (Draws.exists_of_turn hO h).2 h₁⟩
    | refl w => exact ⟨fun D h => ⟨D, h, .refl D⟩, fun D h => ⟨D, h, .refl D⟩⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' =>
      refine ⟨fun D h => ?_, fun D h => ?_⟩
      · obtain ⟨D', h₁, h₂⟩ := ih.1 D h
        obtain ⟨D'', h₃, h₄⟩ := ih'.1 D' h₁
        exact ⟨D'', h₃, h₂.trans h₄⟩
      · obtain ⟨D', h₁, h₂⟩ := ih'.2 D h
        obtain ⟨D'', h₃, h₄⟩ := ih.2 D' h₁
        exact ⟨D'', h₃, h₂.trans h₄⟩
  exact key.1 D hw

end FoamCat.SpaceFoam
