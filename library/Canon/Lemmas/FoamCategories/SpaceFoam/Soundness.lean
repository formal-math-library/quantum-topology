/-
Every move of pictures is an isotopy of foams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Bigon
import Canon.Lemmas.FoamCategories.SpaceFoam.Exchange
import Canon.Lemmas.FoamCategories.SpaceFoam.Nodes
import Canon.Lemmas.FoamCategories.SpaceFoam.SlideDot
import Canon.Lemmas.FoamCategories.SpaceFoam.Stack
import Canon.Lemmas.FoamCategories.SpaceFoam.Triple
import Canon.Lemmas.FoamCategories.SpaceFoam.Turn
import Canon.Lemmas.FoamCategories.SpaceFoam.Zigzag

/-!
# Every move of pictures is an isotopy of foams

Pictures which differ by a move are read from isotopic foams.

## Main results

* `FoamCat.SpaceFoam.areIsotopic_of_isPath`: every picture is read from a foam.
* `FoamCat.SpaceFoam.Step.areIsotopic`: pictures which differ by a move are read from isotopic
  foams.
* `FoamCat.SpaceFoam.Equivalent.eqvGen_areIsotopic`: equivalent pictures are joined by isotopies.
-/

namespace FoamCat.SpaceFoam

variable {N : ℕ} {O : Finset ℕ} {x y : List ℕ} {A B D E : List Layer}

/-! ### Pictures which fit -/

theorem fit_nil : Fit N O [] := by simp [Fit]

theorem fit_cons {l : Layer} : Fit N O (l :: D) ↔
    ((∀ k ∈ l.1 ++ l.2.2, 0 < k ∧ k < N) ∧ l.2.1.Fits N (openAt O l.2.2)) ∧ Fit N O D :=
  List.forall_mem_cons

theorem fit_append : Fit N O (D ++ E) ↔ Fit N O D ∧ Fit N O E := List.forall_mem_append

/-- The seams above a node fit if those below do. -/
theorem Node.Fits.cod {g : Node} (h : g.Fits N O) : ∀ k ∈ g.cod, 0 < k ∧ k < N := by
  cases g with
  | cup k => simpa [Node.cod, Node.Fits] using h
  | cap k => simp [Node.cod]
  | cross k l => simpa [Node.cod] using ⟨h.2.1, h.1⟩
  | dot b a j => simp [Node.cod]

/-- All words of a picture which fits consist of cuts between the sheets. -/
theorem IsPath.colour (h : IsPath x D y) (hD : Fit N O D) (hx : ∀ k ∈ x, 0 < k ∧ k < N) :
    ∀ k ∈ y, 0 < k ∧ k < N := by
  induction D generalizing x with
  | nil =>
    obtain rfl := isPath_nil.1 h
    exact hx
  | cons l D ih =>
    obtain ⟨⟨h₁, h₂⟩, hD⟩ := fit_cons.1 hD
    refine ih h.2 hD fun k hk => ?_
    simp only [List.mem_append] at hk h₁
    rcases hk with (hk | hk) | hk
    exacts [h₁ k (.inl hk), h₂.cod k hk, h₁ k (.inr hk)]

/-- The picture without nodes is read from a foam. -/
theorem areIsotopic_nil (hx : ∀ k ∈ x, 0 < k ∧ k < N) : AreIsotopic N O x x [] [] := by
  obtain ⟨h, hh⟩ := exists_isRow O hx
  obtain ⟨F, hF, hs⟩ := hh.exists_isTube hh Empty.elim
  have hr : F.Reads Empty.elim (-1) x [] 1 x := .nil (by norm_num) fun t _ => hs t
  exact ⟨Empty, inferInstance, Empty.elim, fun _ => F, h, h, hF, hh, hh, hr, hr⟩

/-- **Every picture is read from a foam.** -/
theorem areIsotopic_of_isPath (h : IsPath x D y) (hD : Fit N O D)
    (hx : ∀ k ∈ x, 0 < k ∧ k < N) : AreIsotopic N O x y D D := by
  induction D generalizing x with
  | nil =>
    obtain rfl := isPath_nil.1 h
    exact areIsotopic_nil hx
  | cons l D ih =>
    obtain ⟨⟨h₁, h₂⟩, hD'⟩ := fit_cons.1 hD
    obtain ⟨rfl, h⟩ := h
    simp only [List.mem_append] at h₁
    have h₃ : AreIsotopic N O (l.1 ++ l.2.1.dom ++ l.2.2) (l.1 ++ l.2.1.cod ++ l.2.2) [l] [l] := by
      simpa [beside] using (areIsotopic_node l.2.1 h₂).beside (u := l.1)
        (fun k hk => h₁ k (.inl hk))
        fun k hk => h₁ k (.inr hk)
    refine h₃.append (ih h hD' fun k hk => ?_)
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    exacts [h₁ k (.inl hk), h₂.cod k hk, h₁ k (.inr hk)]

/-- Isotopic pictures between vertical seams. -/
theorem AreIsotopic.between {u v x' y' : List ℕ} {A' B' : List Layer}
    (h : AreIsotopic N (openAt O v) x' y' A' B') (hA' : IsPath x' A' y')
    (hx : ∀ k ∈ x, 0 < k ∧ k < N) (hx' : x = u ++ x' ++ v) (hA : A = SpaceFoam.beside u A' v)
    (hB : B = SpaceFoam.beside u B' v) (hy : IsPath x A y) : AreIsotopic N O x y A B := by
  subst hx' hA hB
  obtain rfl := hy.right_unique (hA'.beside u v)
  simp only [List.mem_append] at hx
  exact h.beside (fun k hk => hx k (.inl (.inl hk))) fun k hk => hx k (.inr hk)

/-- The two sides of a move are read from isotopic foams. -/
theorem Move.areIsotopic (h : Move O A B) (hA : IsPath x A y) (hB : IsPath x B y) (hf : Fit N O A)
    (hx : ∀ k ∈ x, 0 < k ∧ k < N) : AreIsotopic N O x y A B := by
  cases h with
  | exchange u q v g h =>
    have hg : g.Fits N (openAt (openAt O v) (q ++ h.dom)) := by
      simpa [openAt_append] using (fit_cons.1 hf).1.2
    have hh : h.Fits N (openAt O v) := (fit_cons.1 (fit_cons.1 hf).2).1.2
    have h₁ : AreIsotopic N (openAt O v) (q ++ h.dom) (q ++ h.cod) [(q, h, [])] [(q, h, [])] := by
      have := (areIsotopic_node h hh).beside (u := q) (v := []) (O := openAt O v)
        (fun k hk => hx k (by simp [hA.1, hk])) (by simp)
      simpa using this
    exact ((areIsotopic_node g hg).exchange h₁).between (by simp) hx
      (by simpa using hA.1) (by simp) (by simp) hA
  | zigzagLeft u v k =>
    have hk := (fit_cons.1 hf).1.2
    exact (areIsotopic_zigzagLeft hk).between (by simp [Node.dom, Node.cod]) hx
      (by simpa [Node.dom] using hA.1) (by simp) (by simp) hA
  | zigzagRight u v k =>
    have hk := (fit_cons.1 hf).1.2
    exact (areIsotopic_zigzagRight hk).between (by simp [Node.dom, Node.cod]) hx
      (by simpa [Node.dom] using hA.1) (by simp) (by simp) hA
  | turnCup u v h =>
    have hk := (fit_cons.1 (fit_cons.1 hf).2).1.2
    exact (areIsotopic_turnCup hk.1 hk.2.1 h).between (by simp [Node.dom, Node.cod]) hx
      (by simpa [Node.dom] using hA.1) (by simp) (by simp) hA
  | turnCap u v h =>
    have hk := (fit_cons.1 hf).1.2
    exact (areIsotopic_turnCap hk.1 hk.2.1 h).between (by simp [Node.dom, Node.cod]) hx
      (by simpa [Node.dom] using hA.1) (by simp) (by simp) hA
  | bigon u v hm h =>
    have hk := (fit_cons.1 hf).1.2
    exact (areIsotopic_bigon hk.1 hk.2.1 hm h).between (by simp [Node.dom, Node.cod]) hx
      (by simpa [Node.dom] using hA.1) (by simp) (by simp) hA
  | triple u v hd hm h =>
    have hk := (fit_cons.1 hf).1.2
    have hk' := (fit_cons.1 (fit_cons.1 hf).2).1.2
    exact (areIsotopic_triple hk.1 hk.2.1 hk'.2.1 hd hm h).between (by simp [Node.dom, Node.cod]) hx
      (by simpa [Node.dom] using hA.1) (by simp) (by simp) hA
  | @slideDot u v b a c j h =>
    have hk := (fit_cons.1 hf).1.2
    exact (areIsotopic_slideDot (hx c (by simp [hA.1])) hk h).between (by simp [Node.dom, Node.cod])
      hx (by simpa [Node.dom] using hA.1) (by simp) (by simp) hA

/-- **Pictures which differ by a move are read from isotopic foams.** -/
theorem Step.areIsotopic (h : Step O x y D E) (hD : Fit N O D) (hx : ∀ k ∈ x, 0 < k ∧ k < N) :
    AreIsotopic N O x y D E := by
  obtain ⟨hD', hE', P, A, B, S, hm, rfl, rfl⟩ := h
  rw [List.append_assoc] at hD' hE' ⊢
  rw [List.append_assoc]
  rw [List.append_assoc, fit_append, fit_append] at hD
  obtain ⟨z, hP, h⟩ := isPath_append.1 hD'
  obtain ⟨z', hP', h'⟩ := isPath_append.1 hE'
  obtain rfl := hP.right_unique hP'
  obtain ⟨w, hA, hS⟩ := isPath_append.1 h
  obtain ⟨w', hB, hS'⟩ := isPath_append.1 h'
  obtain rfl := hS.left_unique hS'
  have hz := hP.colour hD.1 hx
  exact (areIsotopic_of_isPath hP hD.1 hx).append ((hm.areIsotopic hA hB hD.2.1 hz).append
    (areIsotopic_of_isPath hS hD.2.2 (hA.colour hD.2.1 hz)))

/-- The cuts open on the left of a node. -/
theorem Node.openAt_dom (g : Node) (O : Finset ℕ) : openAt O g.dom = openAt O g.cod := by
  cases g <;> simp [Node.dom, Node.cod, symmDiff_right_comm]

/-- Both sides of a move fit, or none. -/
theorem Move.fit_iff (h : Move O A B) (hA : IsPath x A y) (hx : ∀ k ∈ x, 0 < k ∧ k < N) :
    Fit N O A ↔ Fit N O B := by
  cases h with
  | exchange u q v g h =>
    obtain ⟨rfl, -⟩ := hA
    simp only [List.forall_mem_append] at hx
    have h₁ : openAt O (q ++ h.dom ++ v) = openAt O (q ++ h.cod ++ v) := by
      simp only [openAt_append, h.openAt_dom]
    simp only [fit_cons, List.forall_mem_append, h₁]
    constructor
    · rintro ⟨⟨-, hg⟩, ⟨-, hh⟩, hf⟩
      exact ⟨⟨⟨⟨⟨hx.1.1, hx.1.2⟩, hx.2.1.1⟩, hx.2.2⟩, hh⟩,
        ⟨⟨hx.1.1, ⟨hx.2.1.1, hh.cod⟩, hx.2.2⟩, hg⟩, hf⟩
    · rintro ⟨⟨-, hh⟩, ⟨-, hg⟩, hf⟩
      exact ⟨⟨⟨hx.1.1, hx.2⟩, hg⟩, ⟨⟨⟨⟨hx.1.1, hg.cod⟩, hx.2.1.1⟩, hx.2.2⟩, hh⟩, hf⟩
  | zigzagLeft u v k =>
    have h := hA.1
    subst h
    simp [fit_cons, fit_nil, Node.Fits, Node.dom] at hx ⊢
    have hk := hx k (.inr (.inl rfl))
    grind
  | zigzagRight u v k =>
    have h := hA.1
    subst h
    simp [fit_cons, fit_nil, Node.Fits, Node.dom] at hx ⊢
    have hk := hx k (.inr (.inl rfl))
    grind
  | turnCup u v h =>
    have h := hA.1
    subst h
    simp [fit_cons, fit_nil, Node.Fits, Node.dom] at hx ⊢
    grind
  | turnCap u v h =>
    have h := hA.1
    subst h
    simp [fit_cons, fit_nil, Node.Fits, Node.dom] at hx ⊢
    grind
  | @bigon u v k l m hm h =>
    have h' := hA.1
    subst h'
    simp [fit_cons, fit_nil, Node.Fits, Node.dom, Separates] at hx h ⊢
    have hk := hx k (.inr (.inl rfl))
    have hl := hx l (.inr (.inr (.inl rfl)))
    have hu : ∀ k, k ∈ u ∨ k ∈ v → 0 < k ∧ k < N := fun k hk => hx k (by tauto)
    have hkl : k ≠ l := by omega
    exact ⟨⟨hu, hk, hl, hkl⟩, hu, hl, hk, hkl.symm⟩
  | triple u v hd hm h =>
    have h := hA.1
    subst h
    simp [fit_cons, fit_nil, Node.Fits, Node.dom] at hx hd ⊢
    grind
  | slideDot u v j h =>
    have h' := hA.1
    subst h'
    simp [fit_cons, fit_nil, Node.Fits, Node.dom, Finset.mem_symmDiff] at hx ⊢
    grind

/-- Moves keep the pictures which fit. -/
theorem Step.fit_iff (h : Step O x y D E) (hx : ∀ k ∈ x, 0 < k ∧ k < N) :
    Fit N O D ↔ Fit N O E := by
  obtain ⟨hD, -, P, A, B, S, hm, rfl, rfl⟩ := h
  rw [List.append_assoc] at hD
  obtain ⟨z, hP, h⟩ := isPath_append.1 hD
  obtain ⟨w, hA, -⟩ := isPath_append.1 h
  simp only [fit_append]
  exact and_congr_left' (and_congr_right fun hf => hm.fit_iff hA (hP.colour hf hx))

/-- **Equivalent pictures are joined by a chain of pictures read from isotopic foams.** -/
theorem Equivalent.eqvGen_areIsotopic (h : Equivalent O x y D E) (hx : ∀ k ∈ x, 0 < k ∧ k < N) :
    (Fit N O D ↔ Fit N O E) ∧ (Fit N O D → Relation.EqvGen (AreIsotopic N O x y) D E) := by
  induction h with
  | rel D E h => exact ⟨h.fit_iff hx, fun hD => .rel _ _ (h.areIsotopic hD hx)⟩
  | refl D => exact ⟨.rfl, fun _ => .refl _⟩
  | symm D E _ ih => exact ⟨ih.1.symm, fun hD => .symm _ _ (ih.2 (ih.1.2 hD))⟩
  | trans D E F _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hD => .trans _ _ _ (ih.2 hD) (ih'.2 (ih.1.1 hD))⟩

end FoamCat.SpaceFoam
