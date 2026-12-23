import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Deformations of paths in the punctured plane

Two paths in the plane without the origin that are deformed into each other with fixed ends have
logarithms with the same end.
-/

open Set unitInterval

namespace Published3

/-- If paths in the plane without the origin are deformed with fixed ends from `exp ∘ a` into
`exp ∘ b`, and `a` and `b` have the same start, then they have the same end. -/
theorem log_end_eq {A : ℝ → ℝ → ℂ} (hA : Continuous fun p : ℝ × ℝ => A p.1 p.2)
    (h0 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A v t ≠ 0)
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, A v 0 = A 0 0) (he : ∀ v ∈ Icc (0 : ℝ) 1, A v 1 = A 0 1)
    {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hAa : ∀ t ∈ Icc (0 : ℝ) 1, A 0 t = Complex.exp (a t))
    (hAb : ∀ t ∈ Icc (0 : ℝ) 1, A 1 t = Complex.exp (b t)) (hab : a 0 = b 0) : a 1 = b 1 := by
  let B : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨A p.1 p.2, h0 _ p.1.2 _ p.2.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let β : I → C(I, {z : ℂ // z ≠ 0}) := fun v =>
    B.comp ((ContinuousMap.const I v).prodMk (ContinuousMap.id I))
  have hB : ∀ v t : I, t = 0 ∨ t = 1 → B (v, t) = B (0, t) := by
    rintro v t (rfl | rfl)
    · exact Subtype.ext (hs v v.2)
    · exact Subtype.ext (he v v.2)
  have hrel : (β 0).HomotopicRel (β 1) {0, 1} :=
    ⟨{ toFun := fun p => B p
       continuous_toFun := B.continuous
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := fun v t ht => hB v t ht }⟩
  have cov := Complex.isCoveringMap_exp
  have hβ : ∀ v : I, v = 0 ∨ v = 1 → β v 0 = (⟨Complex.exp (a 0), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) := fun v _ =>
    (hB v 0 (Or.inl rfl)).trans (Subtype.ext (hAa 0 ⟨le_rfl, zero_le_one⟩))
  have l0 : (fun t : I => a t) = cov.liftPath (β 0) (a 0) (hβ 0 (Or.inl rfl)) :=
    (cov.eq_liftPath_iff (hβ 0 (Or.inl rfl))).2
      ⟨by fun_prop, funext fun t => Subtype.ext (hAa t t.2).symm, rfl⟩
  have l1 : (fun t : I => b t) = cov.liftPath (β 1) (a 0) (hβ 1 (Or.inr rfl)) :=
    (cov.eq_liftPath_iff (hβ 1 (Or.inr rfl))).2
      ⟨by fun_prop, funext fun t => Subtype.ext (hAb t t.2).symm, hab.symm⟩
  have h := cov.liftPath_apply_one_eq_of_homotopicRel hrel (a 0) (hβ 0 (Or.inl rfl))
    (hβ 1 (Or.inr rfl))
  rw [← congrFun l0 1, ← congrFun l1 1] at h
  exact h

end Published3
