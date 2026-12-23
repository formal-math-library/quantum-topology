/-
The reduction of properties of pairs of 1-morphisms of the 2-category of Khovanov and Lauda to
words in the letters `F`.
-/
import Canon.Lemmas.KacMoody.Canonical.SortRetracts

/-!
# Reduction to words in the letters `F`

In the bicategory of shifted 1-morphisms of `U`, let a property of pairs of parallel 1-morphisms
out of a weight pass to a 1-morphism whose identity is a sum of composites through others, and
between the two sides of every adjunction. If it holds for every pair of words in the letters
`F` alone, it holds for every pair: the letters of the second 1-morphism are bent to the first,
whose letters `E` are moved to its left end and bent back as letters `F`.

* `KacMoody.U.forall_of_lowering`: the reduction.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)] {lam : X}

/-- A word in the letters `F`, or a word with a first letter `E` after some letters `F`. -/
theorem all_lowering_or_exists_eq (w : List (Letter I)) :
    (∀ x ∈ w, x.1 = -1) ∨
      ∃ p i q, (∀ x ∈ p, x.1 = -1) ∧ w = p ++ ((1 : ℤˣ), i) :: q := by
  induction w with
  | nil => exact Or.inl fun _ hx => absurd hx List.not_mem_nil
  | cons x w ih =>
    obtain ⟨s, i⟩ := x
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact Or.inr ⟨[], i, w, fun _ hx => absurd hx List.not_mem_nil, rfl⟩
    · rcases ih with ih | ⟨p, j, q, hp, rfl⟩
      · exact Or.inl fun y hy => (List.mem_cons.1 hy).elim (fun e => by rw [e]) (ih y)
      · exact Or.inr ⟨(-1, i) :: p, j, q,
          fun y hy => (List.mem_cons.1 hy).elim (fun e => by rw [e]) (hp y), rfl⟩

/-- A property of pairs of parallel shifted 1-morphisms out of a weight that passes to sums of
composites and between the sides of the adjunctions holds for all pairs when it holds for the
pairs of words in the letters `F`. -/
theorem forall_of_lowering :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (P : ∀ {b : Shifted (U k α h Q c)},
        ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b) →
          (Shifted.mk (obj k α h Q c lam) ⟶ b) → Prop),
      (∀ {b : Shifted (U k α h Q c)}
          (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b) (T : Type)
          [Fintype T] (v : T → _) (p : ∀ t, f ⟶ v t) (q : ∀ t, v t ⟶ f),
          ∑ t, p t ≫ q t = 𝟙 f → (∀ t, P (v t) g) → P f g) →
      (∀ {m b : Shifted (U k α h Q c)} (l : m ⟶ b) (r : b ⟶ m), (l ⊣ r) →
          ∀ f g, P (f ≫ l) g ↔ P f (g ≫ r)) →
      (∀ {b : Shifted (U k α h Q c)}
          (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
          (∀ x ∈ f.1.1, x.1 = -1) → (∀ x ∈ g.1.1, x.1 = -1) → P f g) →
      ∀ {b : Shifted (U k α h Q c)}
        (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b), P f g := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro P hretract hmate hF
  -- the letters `E` of the first 1-morphism are bent to the second
  have hsource : ∀ (ℓ : ℕ) {b : Shifted (U k α h Q c)}
      (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
      f.1.1.length = ℓ → (∀ x ∈ g.1.1, x.1 = -1) → P f g := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
    intro b f g hlen hg
    have key : ∀ (n : ℕ) (p : List (Letter I)) (i : I) (q : List (Letter I)) (f : _ ⟶ b),
        p.length = n → (∀ x ∈ p, x.1 = -1) → f.1.1 = p ++ ((1 : ℤˣ), i) :: q →
        f.1.1.length = ℓ → P f g := by
      intro n
      induction n with
      | zero =>
        intro p i q f hn _ hf hlen
        obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hn
        obtain ⟨b⟩ := b
        obtain ⟨⟨fw, hfw⟩, t⟩ := f
        obtain rfl : fw = ((1 : ℤˣ), i) :: q := hf
        let f' : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
            Shifted.mk (obj k α h Q c (wordAct (act α) q lam)) :=
          Shifted.shift (homMk q rfl) t
        let l : (Shifted.mk (obj k α h Q c (wordAct (act α) q lam)) : Shifted (U k α h Q c)) ⟶
            Shifted.mk b :=
          Shifted.shift (homMk [(1, i)] hfw) 0
        obtain ⟨r, hr, ⟨adj⟩⟩ := exists_shifted_rightAdjoint C hα hQ0 hQ 1 i l rfl
        have e : ((⟨((1 : ℤˣ), i) :: q, hfw⟩, t) :
            (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ Shifted.mk b) = f' ≫ l :=
          Prod.ext (Subtype.ext rfl) (add_zero t).symm
        rw [e]
        refine (hmate l r adj f' g).2 (ih q.length (by simp [← hlen]) f' (g ≫ r) rfl ?_)
        intro x hx
        have hx' : x ∈ r.1.1 ++ g.1.1 := hx
        rw [hr, List.mem_append, List.mem_singleton] at hx'
        exact hx'.elim (fun e => by rw [e]) (hg x)
      | succ n ihn =>
        intro p i q f hn hp hf hlen
        obtain ⟨b⟩ := b
        obtain ⟨p, ⟨s, j⟩, rfl⟩ : ∃ p' x, p = p' ++ [x] :=
          ⟨p.dropLast, p.getLast (by intro e; simp [e] at hn),
            (List.dropLast_append_getLast _).symm⟩
        obtain rfl : s = -1 := hp _ (List.mem_append_right _ List.mem_cons_self)
        have hf' : f.1.1 = p ++ ((-1 : ℤˣ), j) :: (1, i) :: q := by simpa using hf
        refine of_swap C hα hQ0 hQ (fun f => P f g) (fun f => hretract f g) p q i j
          (fun f' hf'' => ihn p i ((-1, j) :: q) f' (by simpa using hn)
            (fun x hx => hp x (List.mem_append_left _ hx)) hf''
            (by rw [hf'', ← hlen, hf']; simp))
          (fun _ f' hf'' => ih _ ?_ f' g rfl hg) f hf'
        rw [hf'', ← hlen, hf']
        simp
    rcases all_lowering_or_exists_eq f.1.1 with hf | ⟨p, i, q, hp, hf⟩
    · exact hF f g hf hg
    · exact key p.length p i q f rfl hp hf hlen
  -- the letters of the second 1-morphism are bent to the first
  intro b f g
  obtain ⟨w, hw⟩ : ∃ w, g.1.1 = w := ⟨_, rfl⟩
  induction w generalizing b with
  | nil => exact hsource _ f g rfl (by simp [hw])
  | cons x w ih =>
    obtain ⟨s, i⟩ := x
    obtain ⟨b⟩ := b
    obtain ⟨⟨gw, hgw⟩, t⟩ := g
    obtain rfl : gw = (s, i) :: w := hw
    let g' : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c (wordAct (act α) w lam)) :=
      Shifted.shift (homMk w rfl) t
    let r : (Shifted.mk (obj k α h Q c (wordAct (act α) w lam)) : Shifted (U k α h Q c)) ⟶
        Shifted.mk b :=
      Shifted.shift (homMk [(s, i)] hgw) 0
    obtain ⟨l, -, ⟨adj⟩⟩ := exists_shifted_leftAdjoint C hα hQ0 hQ s i r rfl
    have e : ((⟨(s, i) :: w, hgw⟩, t) :
        (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ Shifted.mk b) = g' ≫ r :=
      Prod.ext (Subtype.ext rfl) (add_zero t).symm
    rw [e]
    exact (hmate l r adj f g').1 (ih (f ≫ l) g' rfl)

end KacMoody.U
