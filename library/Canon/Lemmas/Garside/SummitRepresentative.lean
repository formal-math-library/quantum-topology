import Canon.Garside.Cycling
import Canon.Lemmas.Garside.CyclingCanonicalForm
import Canon.Lemmas.Garside.SuperSummitConj
import Canon.Lemmas.Braid.Summit

/-!
# Cycling and decycling as functions, summit representatives, and the lattice of prefixes

Let `S`, `Δ`, `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ`.

* The relations `Garside.IsCycling` and `Garside.IsDecycling`, defined through the left-canonical
  form, coincide with the relations `Garside.Summit.IsCyclingStep` and
  `Garside.Summit.IsDecyclingStep`, defined through greatest lower bounds
  (`Hyp.isCycling_iff_isCyclingStep`, `Hyp.isDecycling_iff_isDecyclingStep`); hence each of them
  is the graph of a function (`Hyp.exists_forall_isCycling_iff`,
  `Hyp.exists_forall_isDecycling_iff`).
* The iterates of a cycling function and of a decycling function repeat
  (`Hyp.exists_iterate_cycling_repeat`, `Hyp.exists_iterate_decycling_repeat`), and cycling up
  to a repeat followed by decycling up to a repeat leads into the super summit set
  (`Hyp.iterate_mem_superSummitSet`).
* Two elements are conjugate exactly when a summit representative of the first lies in the
  super summit set of the second (`isConj_iff_mem_superSummitSet`); summit representatives of
  conjugate elements have the same infimum and the same supremum
  (`not_isConj_of_inf_ne_or_sup_ne`).
* The prefix relation `a⁻¹ * b ∈ closure S` on the whole group is a partial order in which any
  two elements have a least upper bound (`Hyp.exists_join`) and a greatest lower bound
  (`Hyp.exists_isMeet`); `Hyp.exists_lattice` packages these facts as a `Lattice` structure on
  the group. For the braid group on `n ≥ 2` strands and the positive braids this is the order
  behind Thurston's solution of the word problem (`Braid.exists_lattice_positiveSubmonoid`).
-/

/-- Two elements `a` and `b` of a group are conjugate exactly when `x⁻¹ * a * x = b` for some
`x`. -/
theorem exists_inv_mul_mul_eq_iff_isConj {G : Type*} [Group G] {a b : G} :
    (∃ x : G, x⁻¹ * a * x = b) ↔ IsConj a b := by
  rw [isConj_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x⁻¹, by rw [inv_inv, hx]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c⁻¹, by rw [inv_inv, hc]⟩

namespace Garside

variable {G : Type*} [Group G] {S : Set G} {Δ : G}

/-- Two elements whose super summit sets hold elements of different infimum or of different
supremum are not conjugate. -/
theorem not_isConj_of_inf_ne_or_sup_ne {W V W' V' : G} (hW' : W' ∈ superSummitSet S Δ W)
    (hV' : V' ∈ superSummitSet S Δ V)
    (hne : inf S Δ W' ≠ inf S Δ V' ∨ sup S Δ W' ≠ sup S Δ V') : ¬IsConj W V := by
  intro hconj
  rw [superSummitSet_eq_of_isConj S Δ hconj] at hV'
  rcases hne with hne | hne
  · exact hne (Summit.Hyp.inf_eq_of_mem_superSummitSet hW' hV')
  · exact hne (Summit.Hyp.sup_eq_of_mem_superSummitSet hW' hV')

/-- Two elements are conjugate exactly when an element of the super summit set of the first
lies in the super summit set of the second. -/
theorem isConj_iff_mem_superSummitSet {W V W' : G} (hW' : W' ∈ superSummitSet S Δ W) :
    IsConj W V ↔ W' ∈ superSummitSet S Δ V := by
  constructor
  · intro hconj
    rwa [superSummitSet_eq_of_isConj S Δ hconj]
  · intro hV
    exact hW'.1.trans hV.1.symm

namespace Summit

namespace Hyp

variable {ℓ : G → ℤ}

/-- The cycling defined through the left-canonical form is the cycling defined through greatest
lower bounds. -/
theorem isCycling_iff_isCyclingStep (h : Hyp S Δ ℓ) {W W' : G} :
    IsCycling S Δ W W' ↔ IsCyclingStep S Δ W W' := by
  constructor
  · rintro (⟨u, hW, rfl⟩ | ⟨u, A, l, hW, rfl⟩)
    · exact h.isCyclingStep_of_isLeftCanonicalForm_nil hW
    · exact h.isCyclingStep_of_isLeftCanonicalForm_cons hW
  · intro hs
    obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm W
    cases l with
    | nil =>
      exact Or.inl ⟨u, hW,
        h.isCyclingStep_unique hs (h.isCyclingStep_of_isLeftCanonicalForm_nil hW)⟩
    | cons A l =>
      exact Or.inr ⟨u, A, l, hW,
        h.isCyclingStep_unique hs (h.isCyclingStep_of_isLeftCanonicalForm_cons hW)⟩

/-- The decycling defined through the left-canonical form is the decycling defined through
greatest lower bounds. -/
theorem isDecycling_iff_isDecyclingStep (h : Hyp S Δ ℓ) {W W' : G} :
    IsDecycling S Δ W W' ↔ IsDecyclingStep S Δ W W' := by
  constructor
  · rintro (⟨u, hW, rfl⟩ | ⟨u, l, A, hW, rfl⟩)
    · exact h.isDecyclingStep_of_isLeftCanonicalForm_nil hW
    · exact h.isDecyclingStep_of_isLeftCanonicalForm_concat hW
  · intro hs
    obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm W
    dsimp only at hW
    rcases List.eq_nil_or_concat' l with rfl | ⟨l', A, rfl⟩
    · exact Or.inl ⟨u, hW,
        h.isDecyclingStep_unique hs (h.isDecyclingStep_of_isLeftCanonicalForm_nil hW)⟩
    · exact Or.inr ⟨u, l', A, hW,
        h.isDecyclingStep_unique hs (h.isDecyclingStep_of_isLeftCanonicalForm_concat hW)⟩

/-- Cycling is a function: some map `c` sends every element to its only cycling. -/
theorem exists_forall_isCycling_iff (h : Hyp S Δ ℓ) :
    ∃ c : G → G, ∀ W W' : G, IsCycling S Δ W W' ↔ W' = c W := by
  choose c hc using h.exists_isCyclingStep
  refine ⟨c, fun W W' => ?_⟩
  rw [h.isCycling_iff_isCyclingStep]
  exact ⟨fun hs => h.isCyclingStep_unique hs (hc W), fun hs => hs ▸ hc W⟩

/-- Decycling is a function: some map `d` sends every element to its only decycling. -/
theorem exists_forall_isDecycling_iff (h : Hyp S Δ ℓ) :
    ∃ d : G → G, ∀ W W' : G, IsDecycling S Δ W W' ↔ W' = d W := by
  choose d hd using h.exists_isDecyclingStep
  refine ⟨d, fun W W' => ?_⟩
  rw [h.isDecycling_iff_isDecyclingStep]
  exact ⟨fun hs => h.isDecyclingStep_unique hs (hd W), fun hs => hs ▸ hd W⟩

/-- The iterates of a cycling function on an element take some value twice. -/
theorem exists_iterate_cycling_repeat (h : Hyp S Δ ℓ) {c : G → G}
    (hc : ∀ W, IsCyclingStep S Δ W (c W)) (W : G) : ∃ i j : ℕ, i < j ∧ c^[i] W = c^[j] W :=
  h.exists_cycling_repeat (c := fun k => c^[k] W) fun k => by
    rw [Function.iterate_succ_apply']
    exact hc _

/-- The iterates of a decycling function on an element take some value twice. -/
theorem exists_iterate_decycling_repeat (h : Hyp S Δ ℓ) {d : G → G}
    (hd : ∀ W, IsDecyclingStep S Δ W (d W)) (W : G) : ∃ k l : ℕ, k < l ∧ d^[k] W = d^[l] W :=
  h.exists_decycling_repeat (d := fun k => d^[k] W) fun k => by
    rw [Function.iterate_succ_apply']
    exact hd _

/-- **Cycling up to a repeat and then decycling up to a repeat leads into the super summit
set**, for a cycling function `c` and a decycling function `d`. -/
theorem iterate_mem_superSummitSet (h : Hyp S Δ ℓ) {c d : G → G}
    (hc : ∀ W, IsCyclingStep S Δ W (c W)) (hd : ∀ W, IsDecyclingStep S Δ W (d W)) {W : G}
    {i j k l : ℕ} (hij : i < j) (hrep : c^[i] W = c^[j] W) (hkl : k < l)
    (hrep' : d^[k] (c^[j] W) = d^[l] (c^[j] W)) :
    d^[l] (c^[j] W) ∈ superSummitSet S Δ W := by
  have key := h.mem_superSummitSet_of_repeat (c := fun m => c^[m] W)
    (d := fun m => d^[m] (c^[j] W))
    (fun m => by rw [Function.iterate_succ_apply']; exact hc _)
    (fun m => by rw [Function.iterate_succ_apply']; exact hd _) hij hrep hrep.symm hkl hrep'
  rw [← hrep']
  exact key

/-- The group is a lattice for the prefix order: there is a lattice structure on the group in
which `a ≤ b` exactly when `a⁻¹ * b` is positive. -/
theorem exists_lattice (h : Hyp S Δ ℓ) :
    ∃ L : Lattice G, ∀ a b : G, L.le a b ↔ a⁻¹ * b ∈ Submonoid.closure S := by
  choose join hjoin using h.exists_join
  choose meet hmeet using h.exists_isMeet
  let L : Lattice G :=
    { le := Le S
      le_refl := Le.refl
      le_trans := fun _ _ _ => Le.trans
      le_antisymm := fun _ _ => h.le_antisymm
      sup := join
      le_sup_left := fun a b => (hjoin a b).1
      le_sup_right := fun a b => (hjoin a b).2.1
      sup_le := fun a b c hac hbc => (hjoin a b).2.2 c hac hbc
      inf := meet
      inf_le_left := fun a b => (hmeet a b).1
      inf_le_right := fun a b => (hmeet a b).2.1
      le_inf := fun a b c hab hac => (hmeet b c).2.2 a hab hac }
  exact ⟨L, fun _ _ => Iff.rfl⟩

end Hyp

end Summit

end Garside

namespace Braid

/-- The braid group on `n ≥ 2` strands is a lattice for the order in which `a ≤ b` means that
`a⁻¹ * b` is a positive braid. -/
theorem exists_lattice_positiveSubmonoid (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : Lattice (BraidGroup n), ∀ a b : BraidGroup n,
      L.le a b ↔ a⁻¹ * b ∈ positiveSubmonoid n :=
  (summitHyp n hn).exists_lattice

end Braid
