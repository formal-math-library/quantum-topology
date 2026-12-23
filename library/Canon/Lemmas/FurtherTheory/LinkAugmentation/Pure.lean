import Canon.Lemmas.FurtherTheory.LinkAugmentation.Components

/-!
# The augmentation variety of the closure of a pure braid

Each strand of a pure braid is a component of its own, with self-writhe zero, so that the longitude
on it is its `λ`.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- No letter crosses a strand with itself. -/
theorem selfWrithe_one (w : List (Fin (n - 1) × Bool)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    selfWrithe 1 w τ i = 0 := by
  induction w generalizing τ with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨k, b⟩ := g
    rw [selfWrithe, ih, if_neg, zero_add]
    rw [Equiv.Perm.sameCycle_one, Equiv.Perm.sameCycle_one]
    rintro ⟨h, h'⟩
    have := τ.injective (h.symm.trans h')
    simp [letterFst, letterSnd, Fin.ext_iff] at this

/-- The longitudes of a pure braid. -/
theorem linkLongitude_of_toPerm_eq_one
    (hw : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) = 1)
    (lam μ : Fin n → Rˣ) (Q : Rˣ) : linkLongitude w lam μ Q = lam := by
  funext i
  simp [linkLongitude, firstStrands_of_toPerm_eq_one hw, SameComponent, hw, selfWrithe_one,
    Equiv.Perm.sameCycle_one]

/-- The equations for the closure of a pure braid, each strand having its own variables. -/
theorem augments_pure_iff
    (hw : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) = 1)
    {lam μ : Fin n → Rˣ} {Q : Rˣ} {a : {q : Fin n × Fin n // q.1 ≠ q.2} → R} :
    Augments w lam μ Q a ↔ AugmentsWith w lam μ Q a := by
  rw [Augments, linkLongitude_of_toPerm_eq_one hw, comp_firstStrand fun i => by rw [hw]; rfl]

/-- The points of the augmentation variety of the closure of a pure braid. -/
theorem mem_augmentationSet_pure_iff
    (hw : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) = 1)
    (lam μ : Fin n → ℂ) (Q : ℂ) :
    Fin.append (Fin.append μ lam) ![Q] ∈ augmentationSet n w (n + n + 1) ↔
      ∃ (l m : Fin n → ℂˣ) (q : ℂˣ), (∀ i, lam i = l i) ∧ (∀ i, μ i = m i) ∧ Q = q ∧
        ∃ a, Augments w l m q a := by
  rw [mem_augmentationSet_iff (by omega), firstStrands_of_toPerm_eq_one hw]
  refine exists_congr fun l => exists_congr fun m => exists_congr fun q => ?_
  rw [hasAugmentation_iff, List.ofFn_fin_append, List.ofFn_fin_append, ← List.ofFn_eq_map,
    ← List.ofFn_eq_map]
  constructor
  · rintro ⟨-, he, h⟩
    obtain ⟨h₁, h₂⟩ := List.append_inj he (by simp)
    obtain ⟨h₃, h₄⟩ := List.append_inj h₁ (by simp)
    exact ⟨congrFun (List.ofFn_injective h₄), congrFun (List.ofFn_injective h₃),
      by simpa using h₂, h⟩
  · rintro ⟨h₁, h₂, rfl, h⟩
    refine ⟨fun i j hij => ?_, ?_, h⟩
    · rw [SameComponent, hw, Equiv.Perm.sameCycle_one] at hij
      subst hij
      exact ⟨rfl, rfl⟩
    · rw [funext h₁, funext h₂]
      simp

end FurtherTheory.LinkAugmentation
