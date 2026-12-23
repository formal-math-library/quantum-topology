/-
The slopes at a node of a tree of pieces whose group acts on a leaf order.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.ClosedSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeOrder
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSides
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSlopes

/-!
# Slopes at a node from an action on a leaf order

The fundamental group of a graph manifold with a taut foliation acts on the leaves in the universal
cover.  At a node the slopes of the three tori fit together if the group of the node keeps a line,
or if its fibre alternates.

## Main definitions

* `GraphManifold.IsTautAction`: the properties of such an action.

## Main results

* `GraphManifold.IsNodeGroup.isCoherent`: the slopes at a node fit together.
-/

open Function Set FurtherProofs.GraphManifold.LeafOrder
open scoped OnePoint

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {L : Type u} [PartialOrder L] {G : Type u} [Group G] {ρ : G →* (L ≃o L)}

variable (ρ) in
/-- The properties of the action of the fundamental group of a graph manifold on the leaves of a
taut foliation in the universal cover: every leaf is moved upwards, no leaf is fixed by two
independent elements of a torus, the group has no torsion, and a node with an alternating fibre has
at most one torus that carries no solid torus; the others belong to exceptional fibres of order
two. -/
structure IsTautAction : Prop where
  exists_lt : ∀ x, ∃ g, x < ρ g x
  exists_ne : ∀ f : Lattice →* G, Injective f → ∀ x, ∃ v, ρ (f v) x ≠ x
  eq_one_of_pow : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1
  eq_solid : ∀ (A : Fin 3 → Gluing) (t : Fin 3 → Code) (p : PantsGroup →* G),
    IsNodeGroup A (fun i => some (t i)) G p → IsReducedAt A (fun i => some (t i)) →
      Alternates (ρ (p (1, .ofAdd 1))) → ∀ i, t i ≠ .solid → ∀ j ≠ i,
        t j = .solid ∧ |(A j).1 0 0| = 2

/-- A torus of the group acts without common fixed leaf. -/
theorem IsTautAction.exists_comp_ne (hρ : IsTautAction ρ) {ψ : Lattice →* G} (hψ : Injective ψ) :
    ∀ i : Lattice →* Lattice, Injective i → ∀ x, ∃ v, ρ.comp ψ (i v) x ≠ x :=
  fun i hi => hρ.exists_ne (ψ.comp i) (hψ.comp hi)

variable {A : Fin 3 → Gluing} {t : Fin 3 → Code} {p : PantsGroup →* G} {σ : Fin 3 → OnePoint ℝ}

/-- The fibre in the coordinates of a torus. -/
theorem comp_peripheral_fibre (p : PantsGroup →* G) (i : Fin 3) :
    p.comp (peripheral i) (.ofAdd ![0, 1]) = p (1, .ofAdd 1) := by
  simp [peripheral]

/-- The tori of a reduced node are incompressible, apart from those that are filled. -/
theorem IsNodeGroup.injective_of_ne_solid {c : Fin 3 → Option Code} (h : IsNodeGroup A c G p)
    (hA : IsReducedAt A c) {i : Fin 3} (hi : c i ≠ some .solid) :
    Injective (p.comp (peripheral i)) :=
  h.injective hA (fun i s hs h0 _ _ _ hf => hf.injective (hA i s hs).1 h0) i hi

/-- The meridian of a solid torus is trivial. -/
theorem IsNodeGroup.apply_meridian {c : Fin 3 → Option Code} (h : IsNodeGroup A c G p) {i : Fin 3}
    (hi : c i = some .solid) : p (peripheral i (A i).meridian) = 1 := by
  obtain ⟨S, _, f, k, -, hS, hk, -⟩ := h
  obtain ⟨e, he⟩ := hS i _ hi
  have h2 := DFunLike.congr_fun (hk i (by simp [hi])) (.ofAdd ![1, 0])
  simp only [MonoidHom.comp_apply] at h2 ⊢
  rw [Gluing.meridian, ← h2, he]
  simp

/-- No leaf is fixed by the group of a node. -/
theorem IsNodeGroup.exists_apply_ne (h : IsNodeGroup A (fun i => some (t i)) G p)
    (hA : IsReducedAt A (fun i => some (t i))) (hρ : IsTautAction ρ) (x : L) :
    ∃ g, ρ (p g) x ≠ x := by
  by_cases hF : ∃ i, t i ≠ .solid
  · obtain ⟨i, hi⟩ := hF
    obtain ⟨v, hv⟩ := hρ.exists_ne _ (h.injective_of_ne_solid hA (i := i) (by simpa)) x
    exact ⟨_, hv⟩
  · push Not at hF
    have hp : Surjective p := h.induction (motive := fun _ _ p => Surjective p)
      (fun _ _ _ h => h.surjective) fun i s' hi hs' =>
        absurd (Option.some.inj hi.symm |>.trans (hF i)) hs'
    obtain ⟨g, hg⟩ := hρ.exists_lt x
    obtain ⟨y, rfl⟩ := hp g
    exact ⟨y, hg.ne'⟩

/-- The fibre is not trivial. -/
theorem IsNodeGroup.apply_fibre_ne_one [Nonempty L] (h : IsNodeGroup A (fun i => some (t i)) G p)
    (hA : IsReducedAt A (fun i => some (t i))) (hρ : IsTautAction ρ) : p (1, .ofAdd 1) ≠ 1 := by
  intro h0
  by_cases hF : ∃ i, t i ≠ .solid
  · obtain ⟨i, hi⟩ := hF
    have h1 : p.comp (peripheral i) (.ofAdd ![0, 1]) = p.comp (peripheral i) 1 := by
      rw [comp_peripheral_fibre, h0, map_one]
    simpa using congrFun (congrArg Multiplicative.toAdd
      (h.injective_of_ne_solid hA (by simpa) h1)) 1
  push Not at hF
  have h1 : p.ker = ⊤ := eq_top_of_mem h0 fun i _ => ⟨0, by
    have h2 := h.apply_meridian (i := i) (congrArg some (hF i))
    rw [← MonoidHom.comp_apply, map_eq_zpow_mul_zpow, comp_peripheral_fibre, h0, one_zpow,
      mul_one] at h2
    refine hρ.eq_one_of_pow _ _ (Int.natAbs_ne_zero.2 fun h3 => ?_) (pow_natAbs_eq_one.2 h2)
    simpa [h3] using (hA.isExceptional i (congrArg some (hF i))).2⟩
  obtain ⟨g, hg⟩ := h.exists_apply_ne hA hρ (Classical.arbitrary L)
  have h2 : p g = 1 := MonoidHom.mem_ker.1 (h1 ▸ Subgroup.mem_top g)
  rw [h2, map_one] at hg
  exact hg rfl

/-- **The slopes fit together at a node** that keeps a line or has an alternating fibre. -/
theorem IsNodeGroup.isCoherent [IsLeafOrder L] [Nonempty L]
    (h : IsNodeGroup A (fun i => some (t i)) G p)
    (hA : IsReducedAt A (fun i => some (t i))) (hρ : IsTautAction ρ)
    (hJ : Alternates (ρ (p (1, .ofAdd 1))) ∨ ∃ J : Set L, IsLine J ∧
      ∀ g x, ρ (p g) x ∈ J ↔ x ∈ J)
    (hσ : ∀ i, t i = .solid → IsOnLine (A i).meridian (σ i))
    (hσ' : ∀ i, t i ≠ .solid → IsLeafSlope (ρ.comp (p.comp (peripheral i))) (σ i)) :
    IsCoherent (solidSlots fun i => some (t i)) σ := by
  have hF : ∀ j ∈ solidSlots fun i => some (t i), ∃ v : Lattice, v.toAdd 0 ≠ 0 ∧
      ρ.comp p (peripheral j v) = 1 ∧ IsOnLine v (σ j) := fun j hj => by
    have hj' : t j = .solid := Option.some.inj hj
    refine ⟨(A j).meridian, fun h0 => ?_, ?_, hσ j hj'⟩
    · simpa [h0] using (hA.isExceptional j hj).2
    · rw [MonoidHom.comp_apply, h.apply_meridian hj, map_one]
  rcases hJ with hJ | ⟨J, hJ, hJ'⟩
  · exact isCoherent_of_alternates hJ hF fun j hj => hσ' j fun h => hj (congrArg some h)
  · exact isCoherent_of_isLine hJ hJ' (fun x _ => h.exists_apply_ne hA hρ x) hF fun j hj =>
      ⟨hσ' j fun h => hj (congrArg some h), fun i hi =>
        hρ.exists_ne ((p.comp (peripheral j)).comp i) ((h.injective_of_ne_solid hA hj).comp hi)⟩

/-- Slopes that fit together where two are the fibre, or one is free.  The number `n i` is that of
the vertical places behind the torus `i`. -/
theorem exists_isCoherent_of_infty {E : Fin 3 → Set (OnePoint ℝ)} (F : Set (Fin 3))
    (hE : ∀ i, (E i).Nonempty) {n : Fin 3 → ℕ} (h1 : ∀ i, 1 ≤ n i → ∞ ∈ E i)
    (h2 : ∀ i, 2 ≤ n i → E i = univ) (h : 2 ≤ n 0 + n 1 + n 2) :
    ∃ σ, (∀ i, σ i ∈ E i) ∧ IsCoherent F σ := by
  choose σ hσ using hE
  by_cases h0 : ∃ i, 2 ≤ n i
  · obtain ⟨i, hi⟩ := h0
    have h3 := (isCoherent_neg_add (Equiv.swap 0 i ⁻¹' F) (σ (Equiv.swap 0 i 1))
      (σ (Equiv.swap 0 i 2))).comp_perm (Equiv.swap 0 i)
    rw [← preimage_comp, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, preimage_id] at h3
    refine ⟨_, fun j => ?_, h3⟩
    rcases eq_or_ne j i with rfl | hji
    · exact h2 j hi ▸ mem_univ _
    · convert hσ j
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hji
  · push Not at h0
    obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i ≠ j ∧ 1 ≤ n i ∧ 1 ≤ n j := by
      have h3 := h0 0
      have h4 := h0 1
      have h5 := h0 2
      by_cases h6 : 1 ≤ n 0
      · by_cases h7 : 1 ≤ n 1
        · exact ⟨0, 1, by decide, h6, h7⟩
        · exact ⟨0, 2, by decide, h6, by omega⟩
      · exact ⟨1, 2, by decide, by omega, by omega⟩
    refine ⟨update (update σ i ∞) j ∞, fun k => ?_, Or.inl ⟨i, j, hij, ?_, update_self ..⟩⟩
    · rcases eq_or_ne k j with rfl | hkj
      · rw [update_self]
        exact h1 k hj
      rw [update_of_ne hkj]
      rcases eq_or_ne k i with rfl | hki
      · rw [update_self]
        exact h1 k hi
      · rw [update_of_ne hki]
        exact hσ k
    · rw [update_of_ne hij, update_self]

end FurtherProofs.GraphManifold
