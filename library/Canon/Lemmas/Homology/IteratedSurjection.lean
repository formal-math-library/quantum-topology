/-
The iterated homology of two endomorphisms along a surjection with an acyclic kernel.
-/
import Canon.Lemmas.Homology.Iterated
import Mathlib.Tactic.Abel

/-!
# Iterated homology along a surjection

Let `π : V → V'` be a surjective linear map that intertwines two endomorphisms `D`, `E` of `V`
with two endomorphisms `D'`, `E'` of `V'` and carries two pieces `P₀`, `P` of `V` onto the
pieces of `V'`.  If the kernel of `π` is acyclic for `D`, on the whole module and on the two
pieces, then `π` induces an isomorphism of the iterated homologies.

## Main statement

* `nonempty_iterHomology_linearEquiv_of_surjective`: the statement with acyclicity on a piece
  given as: a `D`-boundary of an element of the piece that lies in the kernel of `π` is the
  `D`-boundary of an element of the kernel in the piece.
-/

universe u v v'

variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V] [Module R V] {V' : Type v'}
  [AddCommGroup V'] [Module R V']

/-- A surjection that intertwines the two pairs of endomorphisms and carries the pieces onto the
pieces induces an isomorphism of the iterated homologies, when `D` squares to zero, `E`
preserves the cycles of `D`, `E` maps `P₀` into `P`, and the kernel of the surjection is acyclic
for `D`: on the whole module (`hK`) and on the two pieces (`hKP₀`, `hKP`). -/
theorem nonempty_iterHomology_linearEquiv_of_surjective (D E : V →ₗ[R] V) (D' E' : V' →ₗ[R] V')
    (P₀ P : Submodule R V) (P₀' P' : Submodule R V') (π : V →ₗ[R] V')
    (hπ : Function.Surjective π) (hD : ∀ v, π (D v) = D' (π v)) (hE : ∀ v, π (E v) = E' (π v))
    (hDD : ∀ v, D (D v) = 0) (hDE : ∀ v, D v = 0 → D (E v) = 0)
    (hP₀ : P₀.map π = P₀') (hP : P.map π = P') (hEP : ∀ v ∈ P₀, E v ∈ P)
    (hK : ∀ z ∈ LinearMap.ker π ⊓ LinearMap.ker D, ∃ k ∈ LinearMap.ker π, D k = z)
    (hKP₀ : ∀ v ∈ P₀, D v ∈ LinearMap.ker π → ∃ k ∈ LinearMap.ker π ⊓ P₀, D k = D v)
    (hKP : ∀ v ∈ P, D v ∈ LinearMap.ker π → ∃ k ∈ LinearMap.ker π ⊓ P, D k = D v) :
    Nonempty (iterHomology D E P₀ P ≃ₗ[R] iterHomology D' E' P₀' P') := by
  subst hP₀ hP
  have hmap : ∀ v ∈ iterCycles D E P, π v ∈ iterCycles D' E' (P.map π) := by
    intro v hv
    obtain ⟨hvP, hDv, u, hu⟩ := mem_iterCycles.1 hv
    refine mem_iterCycles.2 ⟨Submodule.mem_map_of_mem hvP, ?_, π u, ?_⟩
    · rw [← hD, hDv, map_zero]
    · rw [← hD, hu, hE]
  let f : ↥(iterCycles D E P) →ₗ[R] ↥(iterCycles D' E' (P.map π)) :=
    (π.comp (iterCycles D E P).subtype).codRestrict _ fun v => hmap v v.2
  let B := (iterBoundaries D E P₀ P).submoduleOf (iterCycles D E P)
  let B' := (iterBoundaries D' E' (P₀.map π) (P.map π)).submoduleOf (iterCycles D' E' (P.map π))
  -- a cycle of `D'` in the image of a piece lifts to a cycle of `D` in the piece
  have hlift : ∀ (Q : Submodule R V),
      (∀ v ∈ Q, D v ∈ LinearMap.ker π → ∃ k ∈ LinearMap.ker π ⊓ Q, D k = D v) →
      ∀ w ∈ Q.map π, D' w = 0 → ∃ v ∈ Q, D v = 0 ∧ π v = w := by
    intro Q hQ w hw hDw
    obtain ⟨v₀, hv₀, rfl⟩ := hw
    have h₁ : D v₀ ∈ LinearMap.ker π := LinearMap.mem_ker.2 (by rw [hD, hDw])
    obtain ⟨k, ⟨hkπ, hkQ⟩, hk⟩ := hQ v₀ hv₀ h₁
    refine ⟨v₀ - k, Q.sub_mem hv₀ hkQ, ?_, ?_⟩
    · rw [map_sub, hk, sub_self]
    · rw [map_sub, LinearMap.mem_ker.1 hkπ, sub_zero]
  -- a cycle is a boundary exactly when its image is one
  have hB : B = B'.comap f := by
    ext ⟨v, hv⟩
    show v ∈ iterBoundaries D E P₀ P ↔ π v ∈ iterBoundaries D' E' (P₀.map π) (P.map π)
    obtain ⟨hvP, hDv, u, hu⟩ := mem_iterCycles.1 hv
    constructor
    · intro h
      obtain ⟨a, b, ha, hb, hDb, rfl⟩ := mem_iterBoundaries.1 h
      refine mem_iterBoundaries.2 ⟨π a, π b, ?_, Submodule.mem_map_of_mem hb, ?_, ?_⟩
      · rw [← hD]
        exact Submodule.mem_map_of_mem ha
      · rw [← hD, hDb, map_zero]
      · rw [map_add, hD, hE]
    · intro h
      obtain ⟨a, b, -, hb, hDb, hab⟩ := mem_iterBoundaries.1 h
      obtain ⟨b', hb', hDb', rfl⟩ := hlift P₀ hKP₀ b hb hDb
      obtain ⟨a', rfl⟩ := hπ a
      have hz : v - D a' - E b' ∈ LinearMap.ker π ⊓ LinearMap.ker D := by
        refine ⟨LinearMap.mem_ker.2 ?_, LinearMap.mem_ker.2 ?_⟩
        · rw [map_sub, map_sub, hab, hD, hE]
          abel
        · rw [map_sub, map_sub, hDv, hDD, hDE b' hDb']
          abel
      obtain ⟨k, -, hk⟩ := hK _ hz
      refine mem_iterBoundaries.2 ⟨a' + k, b', ?_, hb', hDb', ?_⟩
      · have : D (a' + k) = v - E b' := by
          rw [map_add, hk]
          abel
        rw [this]
        exact P.sub_mem hvP (hEP b' hb')
      · rw [map_add, hk]
        abel
  -- every cycle of the target comes from a cycle of the source
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨hwP, hDw, y, hy⟩ := mem_iterCycles.1 hw
    obtain ⟨v, hvP, hDv, rfl⟩ := hlift P hKP w hwP hDw
    obtain ⟨y', rfl⟩ := hπ y
    have hz : E v - D y' ∈ LinearMap.ker π ⊓ LinearMap.ker D := by
      refine ⟨LinearMap.mem_ker.2 ?_, LinearMap.mem_ker.2 ?_⟩
      · rw [map_sub, hE, hD, hy, sub_self]
      · rw [map_sub, hDE v hDv, hDD, sub_zero]
    obtain ⟨k, -, hk⟩ := hK _ hz
    refine ⟨⟨v, mem_iterCycles.2 ⟨hvP, hDv, y' + k, ?_⟩⟩, rfl⟩
    rw [map_add, hk]
    abel
  refine ⟨LinearEquiv.ofBijective (Submodule.mapQ B B' f hB.le) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective B x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero, hB]
    exact hx
  · intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective B' y
    obtain ⟨v, rfl⟩ := hsurj w
    exact ⟨Submodule.Quotient.mk v, rfl⟩
