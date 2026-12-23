/-
Relabelling the marked circle in the cube of resolutions.
-/
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# Relabelling the marked circle

In the cube of resolutions with the multiplication and comultiplication of `ℤ[x]/(x²)`, fix a
point `pt` of the diagram; in every smoothing it lies on one circle, the marked circle.  If every
edge of the cube is a merge or a split, then changing the label of the marked circle from `1` to
`x` in two enhanced states, both with the marked circle labelled `1`, does not change their
incidence number (`KhovanovB.CubeCommutes.cubeIncidence_update_marked`,
`KhovanovB.PlanarCube.incidence_update_marked`).  This is multiplication by `x` at the marked
point: it identifies the quotient of the complex by the span of the states whose marked circle is
labelled `x` with this span, a subcomplex.
-/

namespace KhovanovB

namespace CubeCommutes

section Local

variable {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]

/-- Along a merge or a split, the coefficient of the edge map between two labellings which give
the label `1` to the circles through a point `pt` is not changed when both of these circles are
relabelled `x`: `x · b = x` exactly when `1 · b = 1`, and `x ⊗ b` occurs in `Δ x` exactly when
`1 ⊗ b` occurs in `Δ 1`. -/
theorem edgeCoeff_update_marked {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (pt : X) {ℓ : A → Bool} {ℓ' : B → Bool} (hℓ : ℓ (f pt) = false) (hℓ' : ℓ' (g pt) = false) :
    edgeCoeff f g p q mulCoeff comulCoeff (Function.update ℓ (f pt) true)
        (Function.update ℓ' (g pt) true) =
      edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' := by
  have K : ∀ z, f z ≠ f p → f z ≠ f q → (g z = g pt ↔ f z = f pt) := by
    intro z hzp hzq
    rcases h with R | R
    · rw [R.2.2 z pt]
      constructor
      · rintro (h1 | ⟨h1, -⟩)
        · exact h1
        · rcases h1 with h1 | h1
          · exact absurd h1 hzp
          · exact absurd h1 hzq
      · exact fun h1 => Or.inl h1
    · rw [R.2.2 z pt]
      constructor
      · exact fun h1 => Or.inl h1
      · rintro (h1 | ⟨h1, -⟩)
        · exact h1
        · rcases h1 with h1 | h1
          · exact absurd (R.of_fine_eq h1) hzp
          · exact absurd (R.of_fine_eq h1) hzq
  have hcond : (∀ z : X, f z ≠ f p → f z ≠ f q →
      Function.update ℓ' (g pt) true (g z) = Function.update ℓ (f pt) true (f z)) ↔
      ∀ z : X, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) := by
    refine forall_congr' fun z => imp_congr_right fun hzp => imp_congr_right fun hzq => ?_
    by_cases hz : f z = f pt
    · have hz' : g z = g pt := (K z hzp hzq).2 hz
      rw [hz, hz', Function.update_self, Function.update_self, hℓ, hℓ']
      exact iff_of_true rfl rfl
    · have hz' : g z ≠ g pt := fun h1 => hz ((K z hzp hzq).1 h1)
      rw [Function.update_of_ne hz, Function.update_of_ne hz']
  unfold edgeCoeff
  by_cases hc : ∀ z : X, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)
  · rw [if_pos (hcond.2 hc), if_pos hc]
    by_cases he : f p = f q
    · rw [if_pos he, if_pos he]
      have R := h.split he
      by_cases hpt : f pt = f p
      · have e1 : ℓ (f p) = false := by rw [← hpt]; exact hℓ
        rcases (R.coarse_eq_iff pt).1 hpt with h1 | h1
        · have e2 : ℓ' (g p) = false := by rw [← h1]; exact hℓ'
          rw [hpt, h1, Function.update_self, Function.update_self,
            Function.update_of_ne (Ne.symm R.1), e1, e2]
          cases ℓ' (g q) <;> rfl
        · have e2 : ℓ' (g q) = false := by rw [← h1]; exact hℓ'
          rw [hpt, h1, Function.update_self, Function.update_self,
            Function.update_of_ne R.1, e1, e2]
          cases ℓ' (g p) <;> rfl
      · have h1 : g p ≠ g pt := fun h2 => hpt ((R.coarse_eq_iff pt).2 (Or.inl h2.symm))
        have h2 : g q ≠ g pt := fun h2 => hpt ((R.coarse_eq_iff pt).2 (Or.inr h2.symm))
        rw [Function.update_of_ne (Ne.symm hpt), Function.update_of_ne h1,
          Function.update_of_ne h2]
    · rw [if_neg he, if_neg he]
      have R := h.merge he
      by_cases hpt : f pt = f p
      · have e1 : ℓ (f p) = false := by rw [← hpt]; exact hℓ
        have h1 : g pt = g p := (R.coarse_eq_iff pt).2 (Or.inl hpt)
        have e2 : ℓ' (g p) = false := by rw [← h1]; exact hℓ'
        rw [hpt, h1, Function.update_self, Function.update_self,
          Function.update_of_ne (Ne.symm he), e1, e2]
        cases ℓ (f q) <;> rfl
      · by_cases hpt' : f pt = f q
        · have e1 : ℓ (f q) = false := by rw [← hpt']; exact hℓ
          have h1 : g pt = g p := (R.coarse_eq_iff pt).2 (Or.inr hpt')
          have e2 : ℓ' (g p) = false := by rw [← h1]; exact hℓ'
          rw [hpt', h1, Function.update_self, Function.update_self,
            Function.update_of_ne he, e1, e2]
          cases ℓ (f p) <;> rfl
        · have h1 : g p ≠ g pt := fun h2 =>
            ((R.coarse_eq_iff pt).1 h2.symm).elim hpt hpt'
          rw [Function.update_of_ne (Ne.symm hpt), Function.update_of_ne (Ne.symm hpt'),
            Function.update_of_ne h1]
  · rw [if_neg (fun h1 => hc (hcond.1 h1)), if_neg hc]

end Local

section Global

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)]

/-- **Multiplication by `x` at the marked point.**  Under the merge-or-split hypothesis, the
incidence number of two enhanced states whose circles through the point `pt` are labelled `1` is
not changed when both of these circles are relabelled `x`. -/
theorem cubeIncidence_update_marked (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (pt : X) (y z : Σ s : Fin n → Bool, Circ s → Bool) (hy : y.2 (circleOf y.1 pt) = false)
    (hz : z.2 (circleOf z.1 pt) = false) :
    cubeIncidence circleOf p q mulCoeff comulCoeff
        ⟨y.1, Function.update y.2 (circleOf y.1 pt) true⟩
        ⟨z.1, Function.update z.2 (circleOf z.1 pt) true⟩ =
      cubeIncidence circleOf p q mulCoeff comulCoeff y z := by
  rw [cubeIncidence_eq, cubeIncidence_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  unfold edgeEntry
  by_cases h : y.1 c = false ∧ z.1 = Function.update y.1 c true
  · rw [if_pos h, if_pos h]
    exact edgeCoeff_update_marked (hMS y.1 z.1 c h.1 h.2) pt hy hz
  · rw [if_neg h, if_neg h]

end Global

end CubeCommutes

namespace PlanarCube

open CubeCommutes

/-- For a planar code, the incidence number of two enhanced states whose circles through the arc
`pt` are labelled `1` is not changed when both of these circles are relabelled `x`. -/
theorem incidence_update_marked {D : Diagram.PD} (h : D.IsPlanar) (pt : D.Edge)
    (y z : Σ s : D.State, D.Circle s → Bool) (hy : y.2 (D.circleOf y.1 pt) = false)
    (hz : z.2 (D.circleOf z.1 pt) = false) :
    incidence D ⟨y.1, Function.update y.2 (D.circleOf y.1 pt) true⟩
        ⟨z.1, Function.update z.2 (D.circleOf z.1 pt) true⟩ = incidence D y z :=
  cubeIncidence_update_marked D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    (mergeOrSplit_of_forall D.circleOf _ _ fun s c hs => h.circleOf_merge_or_split s c hs)
    pt y z hy hz

end PlanarCube

end KhovanovB
