/-
Normal surfaces made of a chain of discs, and discs in a solid torus with seven vertices.
-/
import Canon.Lemmas.NormalSurface.FacetComplex
import Canon.Lemmas.NormalSurface.VertexBound

/-!
# Chains of normal discs

A normal surface whose discs form a chain, each glued to the next along an arc at which no other
disc of the surface has a parallel arc, is a minimal vertex solution of the matching equations.

The examples lie in a solid torus.  Its seven tetrahedra `{i, i + 1, i + 2, i + 3}`, with `i` modulo
`7`, form a ring in which each is glued to the next along a triangle.  All vertices and edges are in
the boundary.

## Main definitions

In the namespace `Published3.NormalSurface`:

* `discVector`: the normal coordinates of a list of discs.
* `solidTorus`: the solid torus.
* `ringCore`: a closed path that runs once round the solid torus.
* `meridianDisc`: three discs that form a meridian disc of the solid torus.
* `windingDisc`: nine discs that form a meridian disc; two of them, a triangle and a square, lie in
  the same tetrahedron.
* `crossingDisc`: eleven discs, among them two squares that cross each other.

## Main result

* `isMinimalVertexSolution_of_isChain`: chains are minimal vertex solutions.
-/

namespace Published3.NormalSurface

open Finset _root_.NormalSurface

variable {n : ℕ}

/-- The disc with the number `p.2` in the tetrahedron `p.1` has an arc that cuts off the corner `u`
of the triangle `F`. -/
abbrev HasArc (p : Finset (Fin n) × Fin 7) (F : Finset (Fin n)) (u : Fin n) : Prop :=
  discCut p.1 p.2 ∩ F = {u} ∨ F \ discCut p.1 p.2 = {u}

/-- The normal coordinates of the surface that consists of the discs in the list `L`. -/
def discVector (K : AbstractSimplicialComplex (Fin n)) (L : List (Finset (Fin n) × Fin 7))
    (i : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7) : ℤ :=
  if (i.1.1, i.2) ∈ L then 1 else 0

/-- The discs `p` and `q` are glued along an arc in the common triangle of their tetrahedra, and no
other disc in `L` has a parallel arc there. -/
abbrev Linked (L : List (Finset (Fin n) × Fin 7)) (p q : Finset (Fin n) × Fin 7) : Prop :=
  (p.1 ∩ q.1).card = 3 ∧ ∃ u ∈ p.1 ∩ q.1, HasArc p (p.1 ∩ q.1) u ∧ HasArc q (p.1 ∩ q.1) u ∧
    ∀ r ∈ L, r.1 = p.1 ∨ r.1 = q.1 → HasArc r (p.1 ∩ q.1) u → r = p ∨ r = q

instance (L : List (Finset (Fin n) × Fin 7)) : DecidableRel (Linked L) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The matching equations for the discs in `L` in the tetrahedra `𝒯`. -/
abbrev Matches (𝒯 : Finset (Finset (Fin n))) (L : List (Finset (Fin n) × Fin 7)) : Prop :=
  ∀ s ∈ 𝒯, ∀ s' ∈ 𝒯, (s ∩ s').card = 3 → ∀ u ∈ s ∩ s',
    (∑ k : Fin 7, if HasArc (s, k) (s ∩ s') u then if (s, k) ∈ L then (1 : ℤ) else 0 else 0) =
      ∑ k : Fin 7, if HasArc (s', k) (s ∩ s') u then if (s', k) ∈ L then (1 : ℤ) else 0 else 0

theorem isMatching_discVector {𝒯 : Finset (Finset (Fin n))} (h𝒯 : ∀ t ∈ 𝒯, t.card = 4)
    {L : List (Finset (Fin n) × Fin 7)} (h : Matches 𝒯 L) :
    IsMatching (facetComplex 𝒯) fun i => (discVector (facetComplex 𝒯) L i : ℝ) := by
  intro s s' F hF hs hs' u hu
  by_cases hss : s = s'
  · rw [hss]
  have hsub : F ⊆ s.1 ∩ s'.1 := subset_inter hs hs'
  have hcard : (s.1 ∩ s'.1).card ≤ 3 := by
    by_contra hlt
    have h4 : s.1.card ≤ (s.1 ∩ s'.1).card := by rw [s.2.2]; omega
    have h1 := Finset.eq_of_subset_of_card_le inter_subset_left h4
    have h2 := Finset.eq_of_subset_of_card_le (inter_eq_left.1 h1) (by rw [s.2.2, s'.2.2])
    exact hss (Subtype.ext h2)
  obtain rfl : F = s.1 ∩ s'.1 := Finset.eq_of_subset_of_card_le hsub (by rw [hF]; exact hcard)
  have h' := congrArg (Int.cast : ℤ → ℝ) (h s.1 ((mem_facetComplex_card_four h𝒯).1 s.2) s'.1
    ((mem_facetComplex_card_four h𝒯).1 s'.2) hF u hu)
  push_cast at h'
  simpa only [arcCount, discVector, Int.cast_ite, Int.cast_one, Int.cast_zero] using h'

/-- In a tetrahedron in which `p` is the only disc with an arc at the corner `u` of `F`, the vector
`x` counts `x p` such arcs. -/
theorem arcCount_eq_of_forall {K : AbstractSimplicialComplex (Fin n)}
    {x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ}
    {s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}} {k : Fin 7} {F : Finset (Fin n)} {u : Fin n}
    (hu : HasArc (s.1, k) F u) (h : ∀ l, l ≠ k → HasArc (s.1, l) F u → x (s, l) = 0) :
    arcCount K x s F u = x (s, k) := by
  rw [arcCount, Finset.sum_eq_single k (fun l _ hl => ?_) fun hk => absurd (Finset.mem_univ k) hk,
    if_pos hu]
  split_ifs with hl'
  · exact h l hl hl'
  · rfl

/-- **A chain of normal discs is a minimal vertex solution** of the matching equations, when at each
common arc of two consecutive discs there is no parallel arc of another disc. -/
theorem isMinimalVertexSolution_of_isChain {𝒯 : Finset (Finset (Fin n))}
    (h𝒯 : ∀ t ∈ 𝒯, t.card = 4) {p₀ : Finset (Fin n) × Fin 7} {L : List (Finset (Fin n) × Fin 7)}
    (hL : ∀ p ∈ p₀ :: L, p.1 ∈ 𝒯) (hm : Matches 𝒯 (p₀ :: L))
    (hc : (p₀ :: L).IsChain (Linked (p₀ :: L))) :
    IsMinimalVertexSolution (hakenCone (facetComplex 𝒯))
      (discVector (facetComplex 𝒯) (p₀ :: L)) := by
  classical
  have hmem : ∀ p ∈ p₀ :: L, p.1 ∈ facetComplex 𝒯 ∧ p.1.card = 4 := fun p hp =>
    (mem_facetComplex_card_four h𝒯).2 (hL p hp)
  have hp₀ : p₀ ∈ p₀ :: L := List.mem_cons_self
  refine isMinimalVertexSolution_of_coord_one (⟨p₀.1, hmem p₀ hp₀⟩, p₀.2) (if_pos hp₀) ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc', rfl⟩ := mem_hull_singleton.mp hx
    refine (hakenCone _).smul_mem hc' ⟨fun i => ?_, isMatching_discVector h𝒯 hm⟩
    change (0 : ℝ) ≤ discVector _ (p₀ :: L) i
    unfold discVector
    split_ifs <;> simp
  · intro x y a hx hy ha hxy
    obtain ⟨c, hc', hcxy⟩ := mem_hull_singleton.mp hxy
    -- `x` vanishes off the list
    have h0 : ∀ i, (i.1.1, i.2) ∉ p₀ :: L → x i = 0 := by
      intro i hi
      have h := congrFun hcxy i
      have hi' : discVector _ (p₀ :: L) i = 0 := if_neg hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi', Int.cast_zero, mul_zero] at h
      have h1 := mul_nonneg ha.le (hx.1 i)
      have h2 := hy.1 i
      exact (mul_eq_zero.1 (by linarith : a * x i = 0)).resolve_left ha.ne'
    -- and takes the same value on all its members
    let f : Finset (Fin n) × Fin 7 → ℝ := fun p =>
      if h : p.1 ∈ facetComplex 𝒯 ∧ p.1.card = 4 then x (⟨p.1, h⟩, p.2) else 0
    have hf : ∀ p (hp : p ∈ p₀ :: L), f p = x (⟨p.1, hmem p hp⟩, p.2) := fun p hp =>
      dif_pos (hmem p hp)
    have hstep : ∀ p q, p ∈ p₀ :: L → q ∈ p₀ :: L → Linked (p₀ :: L) p q → f p = f q := by
      rintro p q hp hq ⟨hF, u, hu, hpu, hqu, hr⟩
      have hne : p.1 ≠ q.1 := by
        intro h
        rw [h, inter_self, (hmem q hq).2] at hF
        omega
      have h := hx.2 ⟨p.1, hmem p hp⟩ ⟨q.1, hmem q hq⟩ (p.1 ∩ q.1) hF inter_subset_left
        inter_subset_right u hu
      have hp' : arcCount (facetComplex 𝒯) x ⟨p.1, hmem p hp⟩ (p.1 ∩ q.1) u =
          x (⟨p.1, hmem p hp⟩, p.2) := by
        refine arcCount_eq_of_forall hpu fun l hl hl' => h0 _ fun hmem' => ?_
        rcases hr (p.1, l) hmem' (Or.inl rfl) hl' with h | h
        · exact hl (congrArg Prod.snd h)
        · exact hne (congrArg Prod.fst h :)
      have hq' : arcCount (facetComplex 𝒯) x ⟨q.1, hmem q hq⟩ (p.1 ∩ q.1) u =
          x (⟨q.1, hmem q hq⟩, q.2) := by
        refine arcCount_eq_of_forall hqu fun l hl hl' => h0 _ fun hmem' => ?_
        rcases hr (q.1, l) hmem' (Or.inr rfl) hl' with h | h
        · exact hne (congrArg Prod.fst h :).symm
        · exact hl (congrArg Prod.snd h)
      rw [hf p hp, hf q hq, ← hp', ← hq']
      exact h
    have hall : ∀ p ∈ p₀ :: L, f p₀ = f p := by
      have hc' : (p₀ :: L).IsChain fun p q => f p = f q :=
        hc.imp_of_mem_imp fun p q hp hq h => hstep p q hp hq h
      have : Trans (fun p q => f p = f q) (fun p q => f p = f q) fun p q => f p = f q :=
        ⟨fun h h' => Eq.trans h h'⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hc'.rel_cons hp
    refine mem_hull_singleton.2 ⟨f p₀, ?_, funext fun i => ?_⟩
    · rw [hf p₀ hp₀]
      exact hx.1 _
    · rw [Pi.smul_apply, smul_eq_mul]
      by_cases hi : (i.1.1, i.2) ∈ p₀ :: L
      · have hi' : discVector (facetComplex 𝒯) (p₀ :: L) i = 1 := if_pos hi
        rw [hi', Int.cast_one, mul_one, hall _ hi, hf _ hi]
      · have hi' : discVector (facetComplex 𝒯) (p₀ :: L) i = 0 := if_neg hi
        rw [h0 i hi, hi', Int.cast_zero, mul_zero]

/-! ### The solid torus with seven vertices -/

/-- The seven tetrahedra of the solid torus. -/
def ringTets : Finset (Finset (Fin 7)) := univ.image fun i => {i, i + 1, i + 2, i + 3}

theorem card_ringTets : ∀ t ∈ ringTets, t.card = 4 := by decide +kernel

/-- The solid torus with seven vertices. -/
abbrev solidTorus : AbstractSimplicialComplex (Fin 7) := facetComplex ringTets

/-- The closed path through the vertices `0`, `1`, …, `6`, which runs once round the solid torus. -/
def ringCore : Finset (Finset (Fin 7)) := univ.image fun i => {i, i + 1}

/-- Three discs that form a meridian disc of the solid torus: it separates the vertices `1`, `2`,
`3` from the vertices `4`, `5`, `6`. -/
def meridianDisc : List (Finset (Fin 7) × Fin 7) :=
  [({3, 4, 5, 6}, 0), ({2, 3, 4, 5}, 4), ({1, 2, 3, 4}, 3)]

theorem isMinimalVertexSolution_meridianDisc :
    IsMinimalVertexSolution (hakenCone solidTorus) (discVector solidTorus meridianDisc) :=
  isMinimalVertexSolution_of_isChain card_ringTets (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Nine discs that form a meridian disc of the solid torus and run round it more than once.  Two of
them, a square and a triangle, lie in the same tetrahedron `{0, 1, 5, 6}`. -/
def windingDisc : List (Finset (Fin 7) × Fin 7) :=
  [({0, 4, 5, 6}, 0), ({0, 1, 5, 6}, 4), ({0, 1, 2, 6}, 4), ({0, 1, 2, 3}, 2), ({1, 2, 3, 4}, 1),
    ({2, 3, 4, 5}, 6), ({3, 4, 5, 6}, 2), ({0, 4, 5, 6}, 2), ({0, 1, 5, 6}, 2)]

theorem isMinimalVertexSolution_windingDisc :
    IsMinimalVertexSolution (hakenCone solidTorus) (discVector solidTorus windingDisc) :=
  isMinimalVertexSolution_of_isChain card_ringTets (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Eleven discs in the solid torus that satisfy the matching equations.  Two of them are squares of
different types in the same tetrahedron `{0, 1, 5, 6}`, which cross each other. -/
def crossingDisc : List (Finset (Fin 7) × Fin 7) :=
  [({0, 4, 5, 6}, 0), ({0, 1, 5, 6}, 4), ({0, 1, 2, 6}, 4), ({0, 1, 2, 3}, 2), ({1, 2, 3, 4}, 1),
    ({2, 3, 4, 5}, 6), ({3, 4, 5, 6}, 2), ({0, 4, 5, 6}, 5), ({0, 1, 5, 6}, 5), ({0, 1, 2, 6}, 0),
    ({0, 1, 2, 3}, 0)]

theorem isMinimalVertexSolution_crossingDisc :
    IsMinimalVertexSolution (hakenCone solidTorus) (discVector solidTorus crossingDisc) :=
  isMinimalVertexSolution_of_isChain card_ringTets (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end Published3.NormalSurface
