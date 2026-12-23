/-
Two borders joined to one: empty borders and reversed equations.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.Framing

/-!
# Joined borders

The unknowns and equations of a border followed by those of another one form a border.  An empty
border adds nothing, and an equation that is reversed in one of the two is reversed in both
together.

## Main results

* `SingularInstanton.Border.append_of_level_zero`,
  `SingularInstanton.Border.append_of_level_zero_left`: empty borders.
* `SingularInstanton.Border.append_negRow`, `SingularInstanton.Border.negRow_append`: reversed
  equations.
-/

noncomputable section

namespace SingularInstanton.Border

variable {U T : Type*}

/-- A border without unknowns and equations adds nothing to another one. -/
theorem append_of_level_zero (b : Border U T) {c : Border U T} (hc : c.m = 0 ∧ c.n = 0) :
    b.append c = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := c
  obtain ⟨rfl, rfl⟩ : m' = 0 ∧ n' = 0 := hc
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · exact Fin.append_right_nil ψ ψ' rfl
  · exact funext fun u => Fin.append_right_nil (Q u) (Q' u) rfl
  · have h : ∀ (i : Fin (n + 0)) (j : Fin (m + 0)),
        (Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i :
          ℝ) = M i j := fun i j => by
      refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
      refine Fin.addCases (fun j => ?_) (fun j => j.elim0) j
      rw [Fin.addCases_left, Fin.addCases_left]
      rfl
    exact Matrix.ext h

/-- A border without unknowns and equations adds nothing in front of another one. -/
theorem append_of_level_zero_left {b : Border U T} (hb : b.m = 0 ∧ b.n = 0) (c : Border U T) :
    b.append c = c := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := c
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := hb
  have key : ∀ {a c : ℕ} (ha : m' = a) (hc : n' = c) (φ : Fin a → T) (R : U → Fin c → ℝ)
      (L : Matrix (Fin c) (Fin a) ℝ), (∀ j, φ (Fin.cast ha j) = ψ' j) →
      (∀ u i, R u (Fin.cast hc i) = Q' u i) → (∀ i j, L (Fin.cast hc i) (Fin.cast ha j) = M' i j) →
      (⟨a, c, φ, R, L⟩ : Border U T) = ⟨m', n', ψ', Q', M'⟩ := by
    intro a c ha hc φ R L hφ hR hL
    subst ha hc
    obtain rfl : φ = ψ' := funext hφ
    obtain rfl : R = Q' := funext fun u => funext fun i => hR u i
    obtain rfl : L = M' := Matrix.ext hL
    rfl
  have hcast : ∀ (k : ℕ) (j : Fin k), Fin.cast (zero_add k).symm j = Fin.natAdd 0 j :=
    fun k j => Fin.ext (by simp)
  refine key (zero_add m').symm (zero_add n').symm _ _ _ (fun j => ?_) (fun u i => ?_) fun i j => ?_
  · rw [hcast, Fin.append_right]
  · exact (congrArg (Fin.append (Q u) (Q' u)) (hcast _ i)).trans (Fin.append_right _ _ i)
  · simp only [Matrix.of_apply, hcast, Fin.addCases_right]

/-- Reversing an equation of the second of two borders reverses it in the two together. -/
theorem append_negRow (f b : Border U T) (i : Fin b.n) :
    f.append (b.negRow i) = (f.append b).negRow (Fin.natAdd f.n i) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := f
  change Fin n at i
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ ?_)))))
  · funext u k
    change Fin (n' + n) at k
    change Fin.append (Q' u) (Function.update (Q u) i (-Q u i)) k =
      Function.update (Fin.append (Q' u) (Q u)) (Fin.natAdd n' i)
        (-Fin.append (Q' u) (Q u) (Fin.natAdd n' i)) k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left, Fin.append_left]
    · rcases eq_or_ne k i with rfl | hk
      · simp
      · rw [Function.update_of_ne (by simpa using hk), Fin.append_right, Fin.append_right,
          Function.update_of_ne hk]
  · have key : ∀ (k : Fin (n' + n)) (l : Fin (m' + m)),
        (Fin.addCases (fun i₁ => Fin.addCases (M' i₁) 0 l)
          (fun i₂ => Fin.addCases 0 (M.updateRow i (-M i) i₂) l) k : ℝ) =
        if k = Fin.natAdd n' i then
          -(Fin.addCases (fun i₁ => Fin.addCases (M' i₁) 0 l) (fun i₂ => Fin.addCases 0 (M i₂) l)
            (Fin.natAdd n' i) : ℝ)
        else Fin.addCases (fun i₁ => Fin.addCases (M' i₁) 0 l)
          (fun i₂ => Fin.addCases 0 (M i₂) l) k := fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [if_neg (by simp [Fin.ext_iff]; omega)]
        simp
      · by_cases hk : k = i
        · subst hk
          refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp
        · simp [hk]
    refine Matrix.ext fun k l => ?_
    refine Eq.trans ?_ (Matrix.updateRow_apply (i := Fin.natAdd n' i) (i' := k) (j := l)).symm
    exact key k l

/-- A border with a reversed equation followed by another is the joined border with that equation
reversed. -/
theorem negRow_append (b c : Border U T) (i : Fin b.n) :
    ∃ k : Fin (b.append c).n, (b.negRow i).append c = (b.append c).negRow k := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := c
  change Fin n at i
  refine ⟨Fin.castAdd n' i, ?_⟩
  have h1 : (fun u => Fin.append (Function.update (Q u) i (-Q u i)) (Q' u)) = fun u =>
      Function.update (Fin.append (Q u) (Q' u)) (Fin.castAdd n' i)
        (-Fin.append (Q u) (Q' u) (Fin.castAdd n' i)) := by
    funext u k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · by_cases hk : k = i
      · subst hk; simp
      · have : Fin.castAdd n' k ≠ Fin.castAdd n' i := fun h => hk (Fin.castAdd_injective _ _ h)
        simp [Function.update_of_ne this, Function.update_of_ne hk]
    · have : Fin.natAdd n k ≠ Fin.castAdd n' i := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [Function.update_of_ne this]
  let B : Matrix (Fin (n + n')) (Fin (m + m')) ℝ := Matrix.of fun i j =>
    Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i
  have h2 : (Matrix.of fun (k : Fin (n + n')) j =>
      Fin.addCases (fun i₁ => Fin.addCases ((M.updateRow i (-M i)) i₁) 0 j)
        (fun i₂ => Fin.addCases 0 (M' i₂) j) k) =
      B.updateRow (Fin.castAdd n' i) (-B (Fin.castAdd n' i)) := by
    ext k l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · by_cases hk : k = i
      · subst hk
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [B]
      · have : Fin.castAdd n' k ≠ Fin.castAdd n' i := fun h => hk (Fin.castAdd_injective _ _ h)
        simp [B, Matrix.updateRow_ne this, Matrix.updateRow_ne hk]
    · have : Fin.natAdd n k ≠ Fin.castAdd n' i := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [B, Matrix.updateRow_ne this]
  exact congrArg₂ (fun q z => (⟨m + m', n + n', Fin.append ψ ψ', q, z⟩ : Border U T)) h1 h2

end SingularInstanton.Border
