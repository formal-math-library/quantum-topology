/-
The plane diagrams of period one of the proofs are the official plane diagrams.
-/
import Canon.Diagram.Plane
import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram

/-!
# Plane diagrams of period one and of period `2π`

The proofs use plane diagrams `Canon.PlaneDiagram`, families of closed curves of period one in
`ℝ × ℝ` whose number is part of the data.  The official plane diagrams
`Diagram.PlaneDiagram n` are families of `n` closed curves of period `2π` in the Euclidean plane.
The two notions agree: the change of parameter `t ↦ 2πt`, with the coordinates of the plane, is a
bijection between them which keeps the branches passing over.

## Main definitions

* `Published2.Links.PlaneDiagram.toPeriodOne`, `Published2.Links.PlaneDiagram.ofPeriodOne`: the two
  changes of parameter.
* `Published2.Links.PlaneDiagram.equiv`: the bijection.
-/

noncomputable section

open scoped ContDiff Real

namespace Published2.Links.PlaneDiagram

/-- The pair of coordinates of a point of the Euclidean plane. -/
def planeCoord : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The coordinates of a point of the plane. -/
@[simp] theorem planeCoord_apply (x : EuclideanSpace ℝ (Fin 2)) : planeCoord x = (x 0, x 1) := rfl

/-- The point of the plane with given coordinates. -/
@[simp] theorem planeCoord_symm_apply (x : ℝ × ℝ) : planeCoord.symm x = !₂[x.1, x.2] := rfl

/-- The cross product of two vectors in coordinates is their determinant. -/
theorem planeCross_planeCoord (u v : EuclideanSpace ℝ (Fin 2)) :
    Canon.Link.planeCross (planeCoord u) (planeCoord v) = Diagram.planeDet u v := rfl

/-- Transversal vectors of the plane are those with non-zero determinant. -/
theorem linearIndependent_iff_planeCross (u v : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ ![u, v] ↔ Canon.Link.planeCross (planeCoord u) (planeCoord v) ≠ 0 := by
  rw [planeCross_planeCoord, LinearIndependent.pair_iff]
  constructor
  · intro h h0
    have h1 := h (v 1) (-u 1) (by
      ext k
      fin_cases k
      · simp only [Diagram.planeDet] at h0
        simp
        linarith
      · simp
        ring)
    have h2 := h (v 0) (-u 0) (by
      ext k
      fin_cases k
      · simp
        ring
      · simp only [Diagram.planeDet] at h0
        simp
        linarith)
    have hu : u = 0 := by
      ext k
      fin_cases k
      · simpa using h2.2
      · simpa using h1.2
    exact one_ne_zero (h 1 0 (by simp [hu])).1
  · intro h a b hab
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hab
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
    simp only [Diagram.planeDet] at h
    exact ⟨(mul_eq_zero.1 (by linear_combination v 1 * h0 - v 0 * h1 :
        a * (u 0 * v 1 - u 1 * v 0) = 0)).resolve_right h,
      (mul_eq_zero.1 (by linear_combination -u 1 * h0 + u 0 * h1 :
        b * (u 0 * v 1 - u 1 * v 0) = 0)).resolve_right h⟩

/-- Parameters of period one name the same point of the numbered circles exactly when their
multiples by `2π` do. -/
theorem sameParam_iff {n : ℕ} {i j : Fin n} {s t : ℝ} :
    Canon.SameParam (i, s) (j, t) ↔ Diagram.SameParam i j (2 * π * s) (2 * π * t) := by
  refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩
  · change t = s + k at hk
    subst hk
    push_cast
    ring
  · change t = s + ((-k : ℤ) : ℝ)
    refine mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_
    push_cast
    linear_combination -hk

/-- Parameters of period `2π` name the same point of the numbered circles exactly when their
quotients by `2π` do. -/
theorem sameParam_inv_iff {n : ℕ} {i j : Fin n} {s t : ℝ} :
    Canon.SameParam (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) ↔ Diagram.SameParam i j s t := by
  rw [sameParam_iff, mul_inv_cancel_left₀ (by positivity), mul_inv_cancel_left₀ (by positivity)]

/-- A linear change of coordinates carries the velocity of a curve along. -/
theorem deriv_equiv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (f : ℝ → E) (t : ℝ) :
    deriv (fun u => e (f u)) t = e (deriv f t) :=
  DFunLike.congr_fun (e.comp_fderiv (f := f) (x := t)) 1

/-- The velocity of a plane curve of period `2π` read with period one in coordinates. -/
theorem deriv_planeCoord_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (t : ℝ) :
    deriv (fun u => planeCoord (γ (2 * π * u))) t =
      (2 * π) • planeCoord (deriv γ (2 * π * t)) := by
  rw [← map_smul, ← deriv_comp_mul_left (2 * π) γ t]
  exact deriv_equiv_comp planeCoord _ t

/-- The velocity of a plane curve of period one read with period `2π` in the Euclidean plane. -/
theorem deriv_planeCoord_symm_comp {γ : ℝ → ℝ × ℝ} (t : ℝ) :
    deriv (fun u => planeCoord.symm (γ ((2 * π)⁻¹ * u))) t =
      (2 * π)⁻¹ • planeCoord.symm (deriv γ ((2 * π)⁻¹ * t)) := by
  rw [← map_smul, ← deriv_comp_mul_left (2 * π)⁻¹ γ t]
  exact deriv_equiv_comp planeCoord.symm _ t

/-- An official plane diagram, read with period one in the coordinates of the plane. -/
def toPeriodOne {n : ℕ} (D : Diagram.PlaneDiagram n) : Canon.PlaneDiagram where
  numComponents := n
  curve i t := planeCoord (D i (2 * π * t))
  IsOver i t := D.IsOver i (2 * π * t)
  smooth i := planeCoord.contDiff.comp ((D.contDiff i).comp (contDiff_const.mul contDiff_id))
  periodic i t := by
    change planeCoord (D i (2 * π * (t + 1))) = _
    rw [mul_add, mul_one, D.periodic i]
  deriv_ne_zero i t := by
    rw [deriv_planeCoord_comp]
    exact smul_ne_zero (by positivity) (planeCoord.map_ne_zero_iff.2 (D.deriv_ne_zero i _))
  no_triple p q r h h' := by
    have h₁ := planeCoord.injective h
    have h₂ := planeCoord.injective h'
    rcases D.no_triple h₁ (h₁.symm.trans h₂) with h | h | h
    · exact .inl (sameParam_iff.2 h)
    · exact .inr (.inr (sameParam_iff.2 h))
    · exact .inr (.inl (sameParam_iff.2 h))
  transverse p q h hne := by
    rw [deriv_planeCoord_comp, deriv_planeCoord_comp, ← map_smul, ← map_smul,
      ← linearIndependent_iff_planeCross]
    have h₁ := D.transversal (planeCoord.injective h) fun h' => hne (sameParam_iff.2 h')
    rw [LinearIndependent.pair_iff] at h₁ ⊢
    intro a b hab
    have h₂ := h₁ (a * (2 * π)) (b * (2 * π)) (by rwa [mul_smul a, mul_smul b])
    have hp : 2 * π ≠ 0 := by positivity
    exact ⟨(mul_eq_zero.1 h₂.1).resolve_right hp, (mul_eq_zero.1 h₂.2).resolve_right hp⟩
  over_iff p q h hne :=
    D.isOver_xor (planeCoord.injective h) fun h' => hne (sameParam_iff.2 h')
  over_double p h := by
    obtain ⟨j, t, h₁, h₂⟩ := D.isOver_crossing h
    have ht : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
    refine ⟨(j, (2 * π)⁻¹ * t), ?_, fun h' => h₂ ?_⟩
    · rw [ht, h₁]
    · have h₃ := sameParam_iff.1 h'
      rwa [ht] at h₃

/-- A plane diagram of period one of the proofs, read with period `2π` in the Euclidean plane. -/
def ofPeriodOne (D : Canon.PlaneDiagram) : Diagram.PlaneDiagram D.numComponents where
  toFun i t := planeCoord.symm (D.curve i ((2 * π)⁻¹ * t))
  IsOver i t := D.IsOver i ((2 * π)⁻¹ * t)
  contDiff' i := planeCoord.symm.contDiff.comp
    ((D.smooth i).comp (contDiff_const.mul contDiff_id))
  periodic' i t := by
    change planeCoord.symm (D.curve i ((2 * π)⁻¹ * (t + 2 * π))) = _
    rw [mul_add, inv_mul_cancel₀ (by positivity), D.periodic i]
  deriv_ne_zero' i t := by
    rw [deriv_planeCoord_symm_comp]
    exact smul_ne_zero (by positivity) (planeCoord.symm.map_ne_zero_iff.2 (D.deriv_ne_zero i _))
  transversal' i j s t h hne := by
    rw [deriv_planeCoord_symm_comp, deriv_planeCoord_symm_comp, ← map_smul, ← map_smul,
      linearIndependent_iff_planeCross, planeCoord.apply_symm_apply, planeCoord.apply_symm_apply]
    have h₁ := D.transverse (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) (planeCoord.symm.injective h)
      fun h' => hne (sameParam_inv_iff.1 h')
    refine fun h₂ => h₁ ?_
    simp only [Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₂ ⊢
    refine (mul_eq_zero.1 (?_ : (2 * π)⁻¹ * (2 * π)⁻¹ * _ = 0)).resolve_left (by positivity)
    linear_combination h₂
  no_triple' i j k s t u h h' := by
    have h₁ := planeCoord.symm.injective h
    have h₂ := planeCoord.symm.injective h'
    rcases D.no_triple (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) (k, (2 * π)⁻¹ * u) h₁
      (h₁.trans h₂) with h | h | h
    · exact .inl (sameParam_inv_iff.1 h)
    · exact .inr (.inr (sameParam_inv_iff.1 h))
    · exact .inr (.inl (sameParam_inv_iff.1 h))
  isOver_periodic' i t := by
    refine D.isOver_congr (p := (i, (2 * π)⁻¹ * (t + 2 * π))) (q := (i, (2 * π)⁻¹ * t))
      ⟨rfl, -1, ?_⟩
    change (2 * π)⁻¹ * t = (2 * π)⁻¹ * (t + 2 * π) + ((-1 : ℤ) : ℝ)
    rw [mul_add, inv_mul_cancel₀ (by positivity)]
    push_cast
    ring
  isOver_crossing' i s h := by
    obtain ⟨q, h₁, h₂⟩ := D.over_double (i, (2 * π)⁻¹ * s) h
    have hq : (2 * π)⁻¹ * (2 * π * q.2) = q.2 := inv_mul_cancel_left₀ (by positivity) _
    refine ⟨q.1, 2 * π * q.2, ?_, fun h' => h₂ ?_⟩
    · rw [hq]
      exact congrArg planeCoord.symm h₁
    · have h₃ := sameParam_inv_iff.2 h'
      rwa [hq] at h₃
  isOver_xor' i j s t h hne := D.over_iff (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t)
    (planeCoord.symm.injective h) fun h' => hne (sameParam_inv_iff.1 h')

/-- Two diagrams of period one with the same number of curves, the same curves and the same over
branches are equal. -/
theorem periodOne_ext {n : ℕ} {D : Canon.PlaneDiagram} (h : D.numComponents = n)
    {D' : Canon.PlaneDiagram} (h' : D'.numComponents = n)
    (hc : ∀ (i : Fin n) t, D.curve (i.cast h.symm) t = D'.curve (i.cast h'.symm) t)
    (ho : ∀ (i : Fin n) t, D.IsOver (i.cast h.symm) t ↔ D'.IsOver (i.cast h'.symm) t) :
    D = D' := by
  obtain ⟨m, c, o, _⟩ := D
  obtain ⟨m', c', o', _⟩ := D'
  change m = n at h
  change m' = n at h'
  subst h
  subst h'
  obtain rfl : c = c' := funext fun i => funext fun t => hc i t
  obtain rfl : o = o' := funext fun i => funext fun t => propext (ho i t)
  rfl

/-- Reading a diagram of period one with period `2π` and back gives the diagram. -/
theorem toPeriodOne_ofPeriodOne (D : Canon.PlaneDiagram) : toPeriodOne (ofPeriodOne D) = D := by
  have ht : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity)
  refine periodOne_ext (D := toPeriodOne (ofPeriodOne D)) (D' := D) rfl rfl (fun i t => ?_)
    fun i t => ?_
  · change planeCoord (planeCoord.symm (D.curve i ((2 * π)⁻¹ * (2 * π * t)))) = D.curve i t
    rw [ht, planeCoord.apply_symm_apply]
  · change D.IsOver i ((2 * π)⁻¹ * (2 * π * t)) ↔ D.IsOver i t
    rw [ht]

/-- Reading an official diagram with period one and back gives the diagram. -/
theorem ofPeriodOne_toPeriodOne {n : ℕ} (D : Diagram.PlaneDiagram n) :
    ofPeriodOne (toPeriodOne D) = D := by
  have ht : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  refine Diagram.PlaneDiagram.ext (fun (i : Fin n) t => ?_) fun (i : Fin n) t => ?_
  · change planeCoord.symm (planeCoord (D i (2 * π * ((2 * π)⁻¹ * t)))) = D i t
    rw [ht, planeCoord.symm_apply_apply]
  · change D.IsOver i (2 * π * ((2 * π)⁻¹ * t)) ↔ D.IsOver i t
    rw [ht]

/-- **The plane diagrams of the proofs are the official plane diagrams.**  A plane diagram of
period one in `ℝ × ℝ`, with its number of curves, is the same as an official plane diagram, of
period `2π` in the Euclidean plane; the change of parameter `t ↦ 2πt` keeps the curves and the
branches that pass over. -/
def equiv : (Σ n, Diagram.PlaneDiagram n) ≃ Canon.PlaneDiagram where
  toFun D := toPeriodOne D.2
  invFun D := ⟨D.numComponents, ofPeriodOne D⟩
  left_inv D := Sigma.ext rfl (heq_of_eq (ofPeriodOne_toPeriodOne D.2))
  right_inv := toPeriodOne_ofPeriodOne

end Published2.Links.PlaneDiagram
