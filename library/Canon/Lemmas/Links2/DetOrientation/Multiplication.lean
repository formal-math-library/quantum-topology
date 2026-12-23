import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# The multiplications of the line as a family of operators

The multiplications `u ↦ a u` of the line have a framing in common: one unknown and one equation are
added so that the extended map is `(u, p) ↦ (a u + p, u)`.  Its inverse depends continuously on `a`.

This file contains lemmas and auxiliary definitions only.
-/

open Set SingularInstanton

namespace Published2.DetOrientation

/-- The border whose extended map of the multiplication by `a` is `(u, p) ↦ (a u + p, u)`. -/
def graphFraming : Border ℝ ℝ := ⟨1, 1, fun _ => 1, fun u _ => u, 0⟩

/-- The multiplications are linear. -/
theorem isLinearOn_mul (a : ℝ) : IsLinearOn (fun u : ℝ => a * u) univ univ :=
  .univ ⟨fun u v => mul_add a u v, fun c u => mul_left_comm a c u⟩

private theorem extend_eq_iff (a f : ℝ) (y : Fin 1 → ℝ) (x : ℝ × (Fin 1 → ℝ)) :
    Border.extend (fun u => a * u) (fun _ : Fin 1 => (1 : ℝ)) (fun u _ => u) 0 x = (f, y) ↔
      x = (y 0, fun _ => f - a * y 0) := by
  constructor
  · intro hx
    have h1 : a * x.1 + x.2 0 = f := by simpa [Border.extend] using congrArg Prod.fst hx
    have h2 : x.1 = y 0 := by simpa [Border.extend] using congrFun (congrArg Prod.snd hx) 0
    refine Prod.ext h2 (funext fun j => ?_)
    rw [Subsingleton.elim j 0, ← h1, h2]
    ring
  · rintro rfl
    refine Prod.ext (by simp [Border.extend]) (funext fun i => ?_)
    simp [Border.extend, Subsingleton.elim i 0]

/-- The border frames every multiplication. -/
theorem isFraming_graphFraming (a : ℝ) :
    graphFraming.IsFraming (fun u => a * u) univ univ {q | IsLinearMap ℝ q} := by
  rw [graphFraming, Border.isFraming_mk_iff]
  exact ⟨fun _ => trivial, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun f _ y => ⟨(y 0, fun _ => f - a * y 0),
      ⟨trivial, (extend_eq_iff a f y _).2 rfl⟩, fun x hx => (extend_eq_iff a f y x).1 hx.2⟩⟩

/-- The solutions of the extended equations depend continuously on the factor. -/
theorem continuousOn_solve_graphFraming (V : Set ℝ) (f : ℝ) (y : Fin graphFraming.n → ℝ) :
    ContinuousOn (fun a => (Border.solve (fun u => a * u) univ graphFraming.ψ graphFraming.Q
      graphFraming.M (f, y)).2) V ∧ ∀ φ ∈ {q : ℝ → ℝ | IsLinearMap ℝ q}, ContinuousOn (fun a =>
        φ (Border.solve (fun u => a * u) univ graphFraming.ψ graphFraming.Q graphFraming.M
          (f, y)).1) V := by
  have h : ∀ (y : Fin 1 → ℝ) (a : ℝ), Border.solve (fun u => a * u) univ graphFraming.ψ
      graphFraming.Q graphFraming.M (f, y) = (y 0, fun _ => f - a * y 0) := fun y a =>
    Border.solve_eq ((isFraming_graphFraming a).2.2.2.2 f trivial y)
      ⟨trivial, (extend_eq_iff a f y _).2 rfl⟩
  simp only [h y]
  exact ⟨by fun_prop, fun _ _ => continuousOn_const⟩

end Published2.DetOrientation
