import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# Deformations of fully balanced shapes

On a triangulation with as many edges as tetrahedra the deformations of the fully balanced shapes
are too many to be isotropic for the symplectic form of the angles, even where a linear form
vanishes.

## Main definitions

* `FurtherProofs.CassonInequality.balancedSpace`: the deformations.
* `FurtherProofs.CassonInequality.angleForm`: the symplectic form.

## Main results

* `FurtherProofs.CassonInequality.exists_angleForm_ne_zero`
-/

noncomputable section

open Finset QuantumTeichmuller TuraevViro
open QuantumTeichmuller.OrderedTriangulation

namespace FurtherProofs.CassonInequality

variable (X : OrderedTriangulation)

open Classical in
/-- The sums around the edges of numbers at the dihedral angles. -/
def edgeWeight : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] X.Edge → ℝ where
  toFun δ e := ∑ x : X.Tet × TetEdge, if X.edge x.1 x.2 = e then δ x.1 x.2.parameterIndex else 0
  map_add' δ δ' := by
    ext e
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  map_smul' r δ := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp

/-- The deformations of the fully balanced shapes: the numbers at the dihedral angles with sum zero
on every tetrahedron and around every edge. -/
def balancedSpace : Submodule ℝ (X.Tet → Fin 3 → ℝ) where
  carrier := {δ | (∀ t, ∑ j, δ t j = 0) ∧ edgeWeight X δ = 0}
  add_mem' h h' := ⟨fun t => by simp [sum_add_distrib, h.1 t, h'.1 t], by rw [map_add, h.2, h'.2,
    add_zero]⟩
  zero_mem' := ⟨fun t => by simp, map_zero _⟩
  smul_mem' r δ h := ⟨fun t => by simp [← mul_sum, h.1 t], by rw [map_smul, h.2, smul_zero]⟩

/-- The symplectic form of the angles. -/
def angleForm (δ δ' : X.Tet → Fin 3 → ℝ) : ℝ :=
  ∑ t, ((X.sign t : ℤ) : ℝ) * (δ t 2 * δ' t 0 - δ t 0 * δ' t 2)

variable {X}

/-- The sums around all edges count every angle twice. -/
theorem sum_edgeWeight (δ : X.Tet → Fin 3 → ℝ) :
    ∑ e, edgeWeight X δ e = 2 * ∑ t, ∑ j, δ t j := by
  classical
  have hc : ∀ j : Fin 3, #{s : TetEdge | s.parameterIndex = j} = 2 := by decide
  have h : ∀ f : Fin 3 → ℝ, ∑ s : TetEdge, f s.parameterIndex = 2 * ∑ j, f j := fun f => by
    rw [← sum_fiberwise (s := univ) (g := TetEdge.parameterIndex), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, hc, nsmul_eq_mul]
    norm_num
  simp only [edgeWeight, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun t _ => h _

/-- A triangulation with a fully balanced shape has as many edges as tetrahedra. -/
theorem card_edge_eq {α : X.Shape} (hα : α.IsFullyBalanced) :
    Fintype.card X.Edge = Fintype.card X.Tet := by
  have h := sum_edgeWeight α.angle
  have h' : ∀ e, edgeWeight X α.angle e = 2 * Real.pi := fun e => (hα e).2
  simp only [h', α.sum_angle, sum_const, card_univ, nsmul_eq_mul] at h
  have : (Fintype.card X.Edge : ℝ) = Fintype.card X.Tet := by
    have := Real.pi_pos
    field_simp at h
    nlinarith
  exact_mod_cast this

/-- Shapes near a fully balanced one, on a line of balanced deformations. -/
theorem exists_isFullyBalanced_add {α : X.Shape} (hα : α.IsFullyBalanced)
    {δ : X.Tet → Fin 3 → ℝ} (hδ : δ ∈ balancedSpace X) : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| < r →
      ∃ β : X.Shape, β.IsFullyBalanced ∧ β.angle = α.angle + s • δ := by
  obtain ⟨r, hr, h⟩ : ∃ r > 0, ∀ s : ℝ, dist s 0 < r → ∀ t j, 0 < α.angle t j + s * δ t j := by
    refine Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 fun t => Filter.eventually_all.2
      fun j => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_)
    simpa using α.angle_pos t j
  refine ⟨r, hr, fun s hs => ⟨⟨α.angle + s • δ,
    fun t j => by simpa using h s (by simpa using hs) t j, fun t => ?_⟩,
    fun e => ⟨(hα e).1, ?_⟩, rfl⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hδ.1 t,
      α.sum_angle, mul_zero, add_zero]
  · have h1 : edgeWeight X (α.angle + s • δ) = edgeWeight X α.angle := by
      rw [map_add, map_smul, hδ.2, smul_zero, add_zero]
    exact (congrFun h1 e).trans (hα e).2

/-- **The symplectic form does not vanish** between the balanced deformations and those on which a
linear form vanishes. -/
theorem exists_angleForm_ne_zero (hcard : Fintype.card X.Edge = Fintype.card X.Tet)
    [Nonempty X.Tet] (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    ∃ δ ∈ balancedSpace X, ∃ δ' ∈ balancedSpace X, l δ = 0 ∧ angleForm X δ δ' ≠ 0 := by
  classical
  obtain ⟨e₀⟩ : Nonempty X.Edge := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
  let A : (X.Tet × Fin 2 → ℝ) →ₗ[ℝ] (X.Tet → Fin 3 → ℝ) :=
    { toFun v t := ![v (t, 0), -v (t, 0) - v (t, 1), v (t, 1)]
      map_add' v w := by ext t j; fin_cases j <;> simp; ring
      map_smul' r v := by ext t j; fin_cases j <;> simp; ring }
  let R : (X.Tet × Fin 2 → ℝ) →ₗ[ℝ] (X.Tet → Fin 3 → ℝ) :=
    A ∘ₗ LinearMap.pi fun x : X.Tet × Fin 2 => ((X.sign x.1 : ℤ) : ℝ) •
      (if x.2 = 0 then LinearMap.proj (x.1, 1) else -LinearMap.proj (x.1, 0))
  let E : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ({e // e ≠ e₀} → ℝ) :=
    LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ edgeWeight X
  have hE : ∀ δ, (∀ t, ∑ j, δ t j = 0) → E δ = 0 → δ ∈ balancedSpace X := fun δ h0 h => by
    have h1 : ∀ e ≠ e₀, edgeWeight X δ e = 0 := fun e he => congrFun h ⟨e, he⟩
    refine ⟨h0, funext fun e => ?_⟩
    rcases eq_or_ne e e₀ with rfl | he
    · have h2 := sum_edgeWeight δ
      simp only [h0, sum_const_zero, mul_zero] at h2
      rwa [sum_eq_single e (fun e' _ he' => h1 e' he') (by simp)] at h2
    · exact h1 e he
  have hA : ∀ v t, ∑ j, A v t j = 0 := fun v t => by
    simp [A, Fin.sum_univ_three]
    ring
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := ((E ∘ₗ A).prod (E ∘ₗ R)).prod (l ∘ₗ A)) (by
      simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
        Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_prod, Fintype.card_fin, hcard]
      have : 0 < Fintype.card X.Tet := Fintype.card_pos
      omega))
  rw [LinearMap.mem_ker] at hv
  have h1 : E (A v) = 0 := congrArg (fun x => x.1.1) hv
  have h2 : E (R v) = 0 := congrArg (fun x => x.1.2) hv
  have h3 : l (A v) = 0 := congrArg (fun x => x.2) hv
  refine ⟨A v, hE _ (hA v) h1, R v, hE _ (hA _) h2, h3, ?_⟩
  have hpos : angleForm X (A v) (R v) = ∑ t, (v (t, 0) ^ 2 + v (t, 1) ^ 2) := by
    refine sum_congr rfl fun t _ => ?_
    rcases Int.units_eq_one_or (X.sign t) with e | e <;> simp [A, R, e] <;> ring
  rw [hpos]
  intro h
  have h4 : ∀ t, v (t, 0) = 0 ∧ v (t, 1) = 0 := fun t => by
    obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
      ((sum_eq_zero_iff_of_nonneg fun t _ => by positivity).1 h t (mem_univ _))
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h5, pow_eq_zero_iff two_ne_zero |>.1 h6⟩
  refine hv0 (funext fun ⟨t, j⟩ => ?_)
  fin_cases j
  exacts [(h4 t).1, (h4 t).2]

end FurtherProofs.CassonInequality

end
