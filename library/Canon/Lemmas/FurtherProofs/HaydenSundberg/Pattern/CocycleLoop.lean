/-
Values of a cocycle on closed curves.
-/
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Values of a cocycle on closed curves

A multiplicative homotopy invariant function on the paths inside a set has on a closed curve a value
that depends, up to conjugation, only on the free homotopy class of the curve.  It gives a
homomorphism of the fundamental group of every space over the set.

## Main results

* `VanKampen.IsCocycleOn.isConj_segOn_of_family`: the values on freely homotopic curves.
* `VanKampen.IsCocycleOn.exists_monoidHom_isConj`: the homomorphism.
-/

noncomputable section

open Set unitInterval FundamentalGroup
open Path.Homotopic.Quotient renaming mk → qmk

namespace VanKampen

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group H] {U : Set X}
  {Ψ : ∀ a b : X, Path a b → H}

/-- **Free homotopy.**  The values on the closed curves of a family are conjugate, wherever the
periods begin. -/
theorem IsCocycleOn.isConj_segOn_of_family (hΨ : IsCocycleOn U Ψ) {G : ℝ × ℝ → X}
    (hG : Continuous G) {P : ℝ} (hper : ∀ u t, G (u, t + P) = G (u, t)) (hU : ∀ p, G p ∈ U)
    (u v a b : ℝ) : IsConj (segOn Ψ (fun t => G (u, t)) a (a + P))
      (segOn Ψ (fun t => G (v, t)) b (b + P)) := by
  have hGU : MapsTo G univ U := fun p _ => hU p
  let d : ℝ → ℝ → ℝ × ℝ := fun s t => (u + t * (v - u), a + s + t * (b - a))
  let e : ℝ → ℝ × ℝ := fun t => (u + t * (v - u), a + t * (b - a + P))
  have e1 : segOn Ψ (fun t => G (u, t)) a (a + P) * segOn Ψ (fun t => G (d P t)) 0 1 =
      segOn Ψ (fun t => G (e t)) 0 1 :=
    hΨ.segOn_comp_mul_segOn_comp convex_univ hG.continuousOn hGU
      (c₁ := fun t => (u, t)) (by fun_prop) (by fun_prop) (by fun_prop) (fun _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (by simp [d]) (by simp [e]) (by simp [d, e]; ring)
  have e2 : segOn Ψ (fun t => G (d 0 t)) 0 1 * segOn Ψ (fun t => G (v, t)) b (b + P) =
      segOn Ψ (fun t => G (e t)) 0 1 :=
    hΨ.segOn_comp_mul_segOn_comp convex_univ hG.continuousOn hGU
      (c₂ := fun t => (v, t)) (by fun_prop) (by fun_prop) (by fun_prop) (fun _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (by simp [d]) (by simp [d, e]) (by simp [e]; ring)
  have e3 : (fun t => G (d P t)) = fun t => G (d 0 t) := funext fun t =>
    (congrArg G (Prod.ext rfl (by simp only [d]; ring)) :
      G (d P t) = G ((d 0 t).1, (d 0 t).2 + P)).trans (hper _ _)
  rw [e3, ← e2] at e1
  exact (isConj_iff.2 ⟨segOn Ψ (fun t => G (d 0 t)) 0 1, mul_inv_eq_iff_eq_mul.2 e1.symm⟩).symm

/-- **The homomorphism of a cocycle** over a space with a map to the set: the class of a loop goes
to the inverse of the value on its image. -/
theorem IsCocycleOn.exists_monoidHom_isConj (hΨ : IsCocycleOn U Ψ) (f : C(Y, X))
    (hf : ∀ y, f y ∈ U) (y : Y) : ∃ φ : FundamentalGroup Y y →* H,
      (∀ l : Path y y, φ (fromPath (qmk l)) = (Ψ _ _ (l.map f.continuous))⁻¹) ∧
      ∀ (γ : C(Circle, Y)) g, RepresentsLoop g γ →
        IsConj (φ g) (segOn Ψ (fun s => f (γ (Circle.exp s))) 0 (2 * Real.pi))⁻¹ := by
  have hsub : ∀ {a b : Y} (p q : Path a b), p.Homotopic q →
      Ψ _ _ (p.map f.continuous) = Ψ _ _ (q.map f.continuous) := fun p q h =>
    hΨ.2 _ _ (fun t => hf _) (fun t => hf _) (Path.Homotopic.of_forall_eq
      (p' := p.map (f.continuous.subtype_mk hf)) (q' := q.map (f.continuous.subtype_mk hf))
      (fun t => rfl) (fun t => rfl) (h.map ⟨_, f.continuous.subtype_mk hf⟩))
  obtain ⟨φ, hφ⟩ := exists_monoidHom_of_mul (fun a b p => Ψ _ _ (p.map f.continuous))
    (fun p q => hΨ.map_trans f hf p q) hsub y
  refine ⟨φ, hφ, fun γ g hg => ?_⟩
  obtain ⟨q, hq⟩ := hg
  induction g using Quotient.inductionOn with | _ l =>
  have h1 : (q.symm.trans (l.trans q)).Homotopic (circleLoop γ) := Quotient.exact hq
  have h2 := hsub _ _ h1
  have h3 : Ψ _ _ ((circleLoop γ).map f.continuous) =
      segOn Ψ (fun s => f (γ (Circle.exp s))) 0 (2 * Real.pi) := by
    rw [segOn_eq Ψ (by fun_prop)]
    refine congr_of_forall_eq Ψ _ _ fun t => ?_
    show f (γ (Circle.exp (2 * Real.pi * t))) = f (γ (Circle.exp (0 + t * (2 * Real.pi - 0))))
    rw [zero_add, sub_zero, mul_comm]
  have h4 : Ψ _ _ (q.symm.map f.continuous) * Ψ _ _ (q.map f.continuous) = 1 := by
    rw [← hΨ.map_trans f hf, hsub _ (Path.refl _) ⟨(Path.Homotopy.reflSymmTrans q).symm⟩]
    exact hΨ.of_forall_eq_const (hf (γ 1)) _ fun t => rfl
  rw [hΨ.map_trans f hf, hΨ.map_trans f hf, h3, eq_inv_of_mul_eq_one_left h4] at h2
  refine isConj_iff.2 ⟨(Ψ _ _ (q.map f.continuous))⁻¹, ?_⟩
  rw [show φ ⟦l⟧ = _ from hφ l, ← h2]
  group

end VanKampen

end
