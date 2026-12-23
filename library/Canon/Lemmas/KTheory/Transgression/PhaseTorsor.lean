/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.Descent
import Canon.Lemmas.KTheory.Transgression.PhasePotential

/-!
# Cocycles that bound over a bundle of frames

A three-cocycle of the base of a bundle of frames whose pull-back bounds a cochain of the bundle is
a coboundary when that cochain changes along the fibres by the coboundary of a cochain that vanishes
on the loops of scalars.

## Main results

* `Supplements.IsFrameBundle.mem_singularCoboundaries`: the cocycle bounds.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial SingularCochain SingularSimplex

noncomputable section

namespace Supplements

/-- The interval as the simplex of dimension one. -/
def intervalSimplex : C(unitInterval, stdSimplex ℝ (Fin 2)) :=
  ⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩

/-- The start of the interval. -/
theorem intervalSimplex_zero : intervalSimplex 0 = stdSimplex.vertex 0 := by
  change stdSimplexHomeomorphUnitInterval.symm 0 = _
  rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]

/-- The end of the interval. -/
theorem intervalSimplex_one : intervalSimplex 1 = stdSimplex.vertex 1 := by
  change stdSimplexHomeomorphUnitInterval.symm 1 = _
  rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]

/-- The simplex of a map as that of a map of the unit interval. -/
theorem ofMap_eq_arc {X : Type} [TopologicalSpace X] (σ : C(stdSimplex ℝ (Fin 2), X)) :
    ofMap σ = arc (σ.comp intervalSimplex) := by
  refine (ofPath_edgePath (ofMap σ)).symm.trans ((arc_toContinuousMap _).symm.trans ?_)
  refine congrArg arc (ContinuousMap.ext fun t => ?_)
  exact congrArg (fun k => k (stdSimplexHomeomorphUnitInterval.symm t)) (toMap_ofMap σ)

/-- An affine map at a vertex. -/
theorem affine_vertex {n : ℕ} (s : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    affine s (stdSimplex.vertex k) = s k := by
  rw [affine_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun i _ hi => by simp [hi]]
  simp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q Y : Type}
  [TopologicalSpace Q] [TopologicalSpace Y] {q : C(Q, Y)}
  {a : C(Q × StrongUnitary H, Q)} {β : singularCochain Q ℤ 2}
  {α : singularCochain (Q × StrongUnitary H) ℤ 1}

/-- The potential of the cochain on the simplices of dimension one. -/
theorem IsPhaseCochain.exists_edgePotential [Nontrivial H] [PathConnectedSpace (StrongUnitary H)]
    (hα : IsPhaseCochain a β α) (ha : IsFrameAction a) :
    ∃ E : Q × StrongUnitary H × StrongUnitary H × ℝ → ℤ, (∀ x w, E (x, 1, w, 0) = 0) ∧
      (∀ x u v s s', scalar H s = scalar H s' → E (x, u, v, s) = E (x, u, v, s')) ∧
      ∀ (x y : C(stdSimplex ℝ (Fin 2), Q)) (u v : C(stdSimplex ℝ (Fin 2), StrongUnitary H))
        (s : C(stdSimplex ℝ (Fin 2), ℝ)), a.comp (x.prodMk u) = y →
        α (ofMap (x.prodMk u)) + α (ofMap (y.prodMk v)) -
            α (ofMap (x.prodMk (scalars H s * (u * v)))) =
          E (x (stdSimplex.vertex 1), u (stdSimplex.vertex 1), v (stdSimplex.vertex 1),
              s (stdSimplex.vertex 1)) -
            E (x (stdSimplex.vertex 0), u (stdSimplex.vertex 0), v (stdSimplex.vertex 0),
              s (stdSimplex.vertex 0)) := by
  obtain ⟨E, hE₀, hE₁, hE⟩ := hα.exists_potential ha
  refine ⟨E, hE₀, fun x u v s s' hs => ?_, ?_⟩
  · have hp : Function.Periodic (fun t => E (x, u, v, t)) 1 := hE₁ x u v
    obtain ⟨n, hn⟩ := exists_int_of_scalar_mul_eq (congrArg (· * (1 : StrongUnitary H)) hs)
    have := hp.int_mul n s'
    rw [mul_one, hn, add_sub_cancel] at this
    exact this
  · rintro x y u v s rfl
    have e₁ := hE (x.comp intervalSimplex) (u.comp intervalSimplex) (v.comp intervalSimplex)
      (s.comp intervalSimplex)
    simp only [ContinuousMap.comp_apply, intervalSimplex_zero, intervalSimplex_one] at e₁
    rw [← e₁, ofMap_eq_arc, ofMap_eq_arc, ofMap_eq_arc]
    rfl

/-- The operators between the points of a fibre can be chosen, and two lifts of a simplex differ by
a family with the chosen values at the vertices. -/
theorem IsFrameBundle.exists_choice (h : IsFrameBundle q a) :
    ∃ c : Q → Q → StrongUnitary H, (∀ x y, q x = q y → a (x, c x y) = y) ∧
      (∀ x y z, q x = q y → q y = q z → ∃ s, c x z = scalar H s * (c x y * c y z)) ∧
      ∀ (n : ℕ) (x y : C(stdSimplex ℝ (Fin (n + 1)), Q)), q.comp x = q.comp y →
        ∃ u : C(stdSimplex ℝ (Fin (n + 1)), StrongUnitary H), a.comp (x.prodMk u) = y ∧
          ∀ k, u (stdSimplex.vertex k) = c (x (stdSimplex.vertex k)) (y (stdSimplex.vertex k)) := by
  have hc : ∀ x y, ∃ g, q x = q y → a (x, g) = y := fun x y => by
    by_cases hxy : q x = q y
    · exact (h.exists_operator hxy).imp fun _ hg _ => hg
    · exact ⟨1, fun h => absurd h hxy⟩
  choose c hc using hc
  refine ⟨c, hc, fun x y z hxy hyz => h.exists_scalar_mul_eq (x := x) ?_, fun n x y hxy => ?_⟩
  · rw [← h.act_mul, hc x y hxy, hc y z hyz, hc x z (hxy.trans hyz)]
  · obtain ⟨u, hu⟩ := h.exists_act hxy
    have hu : ∀ p, a (x p, u p) = y p := fun p => congrArg (fun f => f p) hu
    choose s hs using fun k => h.exists_scalar_mul_eq (x := x (stdSimplex.vertex k))
      (u := c (x (stdSimplex.vertex k)) (y (stdSimplex.vertex k))) (v := u (stdSimplex.vertex k))
      ((hc _ _ (congrArg (fun f => f (stdSimplex.vertex k)) hxy)).trans (hu _).symm)
    refine ⟨scalars H (affine s) * u, ContinuousMap.ext fun p => ?_, fun k => ?_⟩
    · change a (x p, scalar H (affine s p) * u p) = y p
      rw [← h.act_mul, ← hu]
      exact congrArg (fun z => a (z, u p)) (h.act_phase _ _)
    · change scalar H (affine s (stdSimplex.vertex k)) * _ = _
      rw [affine_vertex, hs]

/-- The cochain has one value on two families that compare the same lifts and agree at the
vertices. -/
theorem IsPhaseCochain.map_eq_of_vertex [Nontrivial H] [PathConnectedSpace (StrongUnitary H)]
    (hα : IsPhaseCochain a β α) (h : IsFrameBundle q a) {x y : C(stdSimplex ℝ (Fin 2), Q)}
    {u v : C(stdSimplex ℝ (Fin 2), StrongUnitary H)} (hu : a.comp (x.prodMk u) = y)
    (hv : a.comp (x.prodMk v) = y) (huv : ∀ k, u (stdSimplex.vertex k) = v (stdSimplex.vertex k)) :
    α (ofMap (x.prodMk u)) = α (ofMap (x.prodMk v)) := by
  obtain ⟨E, hE₀, hE₁, hE⟩ := hα.exists_edgePotential h.toIsFrameAction
  obtain ⟨s, rfl⟩ := h.exists_scalars (hu.trans hv.symm)
  have hs : ∀ k, scalar H (s (stdSimplex.vertex k)) = scalar H 0 := fun k => by
    have e₁ : scalar H (s (stdSimplex.vertex k)) * v (stdSimplex.vertex k) =
      v (stdSimplex.vertex k) := huv k
    rwa [mul_eq_right, ← scalar_zero] at e₁
  have e₁ := hE x x 1 v s (ContinuousMap.ext fun t => h.act_one (x t))
  have e₂ : α (ofMap (x.prodMk 1)) = 0 := by
    rw [ofMap_eq_arc]
    exact hα.map_one (x.comp intervalSimplex)
  rw [hE₁ _ _ _ _ _ (hs 1), hE₁ _ _ _ _ _ (hs 0), ContinuousMap.one_apply,
    ContinuousMap.one_apply, hE₀, hE₀, e₂, one_mul, zero_add, sub_zero] at e₁
  exact (sub_eq_zero.1 e₁).symm

/-- **The cocycle identity** of a potential of the cochain. -/
theorem IsFrameAction.potential_cocycle [PathConnectedSpace (StrongUnitary H)] (h : IsFrameAction a)
    {E : Q × StrongUnitary H × StrongUnitary H × ℝ → ℤ} (hE₀ : ∀ x w, E (x, 1, w, 0) = 0)
    (hE : ∀ (x y : C(stdSimplex ℝ (Fin 2), Q)) (u v : C(stdSimplex ℝ (Fin 2), StrongUnitary H))
      (s : C(stdSimplex ℝ (Fin 2), ℝ)), a.comp (x.prodMk u) = y →
      α (ofMap (x.prodMk u)) + α (ofMap (y.prodMk v)) -
          α (ofMap (x.prodMk (scalars H s * (u * v)))) =
        E (x (stdSimplex.vertex 1), u (stdSimplex.vertex 1), v (stdSimplex.vertex 1),
            s (stdSimplex.vertex 1)) -
          E (x (stdSimplex.vertex 0), u (stdSimplex.vertex 0), v (stdSimplex.vertex 0),
            s (stdSimplex.vertex 0)))
    (x : Q) (u v t : StrongUnitary H) {s₀ s₁ s₂ s₃ : ℝ} (hs : s₁ + s₃ = s₂ + s₀) :
    E (a (x, u), v, t, s₀) - E (x, scalar H s₃ * (u * v), t, s₁) +
      E (x, u, scalar H s₀ * (v * t), s₂) - E (x, u, v, s₃) = 0 := by
  have hp : ∀ g, ∃ p : C(stdSimplex ℝ (Fin 2), StrongUnitary H),
      p (stdSimplex.vertex 0) = 1 ∧ p (stdSimplex.vertex 1) = g := fun g => by
    let γ := PathConnectedSpace.somePath 1 g
    refine ⟨γ.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,
      stdSimplexHomeomorphUnitInterval.continuous⟩, ?_, ?_⟩
    · exact (congrArg γ stdSimplexHomeomorphUnitInterval_zero).trans γ.source
    · exact (congrArg γ stdSimplexHomeomorphUnitInterval_one).trans γ.target
  obtain ⟨u, hu₀, rfl⟩ := hp u
  obtain ⟨v, hv₀, rfl⟩ := hp v
  obtain ⟨t, ht₀, rfl⟩ := hp t
  let r : ℝ → C(stdSimplex ℝ (Fin 2), ℝ) := fun s => affine ![0, s]
  have hr₀ : ∀ s, r s (stdSimplex.vertex 0) = 0 := fun s => affine_vertex _ 0
  have hr₁ : ∀ s, r s (stdSimplex.vertex 1) = s := fun s => affine_vertex _ 1
  have hr : ∀ s s', r s + r s' = r (s + s') := fun s s' => ContinuousMap.ext fun p => by
    simp only [r, ContinuousMap.add_apply, affine_pair, smul_zero, zero_add, smul_add]
  let x₁ : C(stdSimplex ℝ (Fin 2), Q) := a.comp ((ContinuousMap.const _ x).prodMk u)
  let x₂ : C(stdSimplex ℝ (Fin 2), Q) := a.comp (x₁.prodMk v)
  have e₃ := hE (.const _ x) x₁ u v (r s₃) rfl
  have e₁ := hE (.const _ x) x₂ (scalars H (r s₃) * (u * v)) t (r s₁) (ContinuousMap.ext fun p => by
    change a (x, scalar H (r s₃ p) * (u p * v p)) = a (a (x, u p), v p)
    rw [h.act_mul, ← h.act_mul x (scalar H _)]
    exact congrArg (fun z => a (z, u p * v p)) (h.act_phase _ _))
  have e₀ := hE x₁ x₂ v t (r s₀) rfl
  have e₂ := hE (.const _ x) x₁ u (scalars H (r s₀) * (v * t)) (r s₂) rfl
  have e₄ : scalars H (r s₁) * (scalars H (r s₃) * (u * v) * t) =
      scalars H (r s₂) * (u * (scalars H (r s₀) * (v * t))) := by
    rw [← mul_assoc u, mul_scalars, mul_assoc (scalars H (r s₃)), ← mul_assoc, ← scalars_add, hr,
      hs, ← hr, scalars_add]
    simp only [mul_assoc]
  have e₅ : ∀ (s : C(stdSimplex ℝ (Fin 2), ℝ)) p, scalars H s p = scalar H (s p) :=
    fun _ _ => rfl
  simp only [ContinuousMap.const_apply, ContinuousMap.mul_apply, e₅, hr₀, hr₁, hu₀, hv₀, ht₀,
    scalar_zero, mul_one, hE₀, sub_zero] at e₀ e₁ e₂ e₃
  rw [e₄] at e₁
  have e₆ : x₁ (stdSimplex.vertex 1) = a (x, u (stdSimplex.vertex 1)) := rfl
  rw [← e₆, ← e₀, ← e₁, ← e₂, ← e₃]
  ring

/-- **The cocycle bounds.** -/
theorem IsFrameBundle.mem_singularCoboundaries [Nontrivial H]
    [PathConnectedSpace (StrongUnitary H)] (h : IsFrameBundle q a) {ω : singularCochain Y ℤ 3}
    (hβ : singularCoboundary ℤ Q ℤ 2 β = singularCochainMap ℤ ℤ 3 q ω)
    (hα : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α =
      singularCochainMap ℤ ℤ 2 a β - singularCochainMap ℤ ℤ 2 .fst β)
    (h₀ : ∀ x : Q, α (ofPath ((Path.refl x).prod (StrongUnitary.scalarLoop H))) = 0) :
    ω ∈ singularCoboundariesB ℤ Y ℤ 3 := by
  obtain ⟨α, hα⟩ := h.exists_isPhaseCochain hα h₀
  obtain ⟨E, hE₀, hE₁, hE⟩ := hα.exists_edgePotential h.toIsFrameAction
  obtain ⟨c, hc, hθ, hL⟩ := h.exists_choice
  choose! θ hθ using hθ
  choose! L hL hLv using hL
  refine mem_singularCoboundaries_of_descent h.exists_lift hβ
    (fun x y => α (ofMap (x.prodMk (L 1 x y)))) (fun x y z => E (x, c x y, c y z, θ x y z))
    (fun x y hxy => ?_) (fun x y z hxy hyz => ?_) fun x y z w hxy hyz hzw => ?_
  · have e₁ := congrFun hα.coboundary (ofMap (x.prodMk (L 2 x y)))
    change _ = β (ofMap (a.comp (x.prodMk (L 2 x y)))) - β (ofMap x) at e₁
    rw [hL 2 x y hxy] at e₁
    have e₂ : singularCoboundary ℤ (Q × StrongUnitary H) ℤ 1 α (ofMap (x.prodMk (L 2 x y))) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • α (ofMap ((x.prodMk (L 2 x y)).comp (simplexFace i))) := rfl
    refine e₁.symm.trans (e₂.trans (Finset.sum_congr rfl fun i _ => ?_))
    have hi : q.comp (x.comp (simplexFace i)) = q.comp (y.comp (simplexFace i)) :=
      congrArg (fun k => k.comp (simplexFace i)) hxy
    refine congrArg (fun k => (-1 : ℤ) ^ (i : ℕ) • k) (hα.map_eq_of_vertex h
      (u := (L 2 x y).comp (simplexFace i))
      (congrArg (fun k => k.comp (simplexFace i)) (hL 2 x y hxy)) (hL 1 _ _ hi) fun k => ?_)
    rw [hLv 1 _ _ hi]
    simp only [ContinuousMap.comp_apply, simplexFace_vertex]
    exact hLv 2 x y hxy _
  · have hp : ∀ p, q (x p) = q (y p) := fun p => congrArg (fun k => k p) hxy
    have hp' : ∀ p, q (y p) = q (z p) := fun p => congrArg (fun k => k p) hyz
    let s : C(stdSimplex ℝ (Fin 2), ℝ) := affine fun k =>
      θ (x (stdSimplex.vertex k)) (y (stdSimplex.vertex k)) (z (stdSimplex.vertex k))
    have e₁ := hE x y (L 1 x y) (L 1 y z) s (hL 1 x y hxy)
    have e₂ : α (ofMap (x.prodMk (L 1 x z))) =
        α (ofMap (x.prodMk (scalars H s * (L 1 x y * L 1 y z)))) := by
      refine hα.map_eq_of_vertex h (hL 1 x z (hxy.trans hyz)) (ContinuousMap.ext fun p => ?_)
        fun k => ?_
      · change a (x p, scalar H (s p) * (L 1 x y p * L 1 y z p)) = z p
        have e₃ : a (x p, scalar H (s p)) = x p := h.act_phase _ _
        have e₄ : a (x p, L 1 x y p) = y p := congrArg (fun k => k p) (hL 1 x y hxy)
        rw [← h.act_mul, e₃, ← h.act_mul, e₄]
        exact congrArg (fun k => k p) (hL 1 y z hyz)
      · rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hLv 1 x y hxy, hLv 1 y z hyz,
          hLv 1 x z (hxy.trans hyz), hθ _ _ _ (hp _) (hp' _)]
        change _ = scalar H (affine _ _) * _
        rw [affine_vertex]
    rw [e₂, e₁]
    simp only [hLv 1 x y hxy, hLv 1 y z hyz, s, affine_vertex]
  · have e₁ := h.potential_cocycle hE₀ hE x (c x y) (c y z) (c z w) (s₀ := θ y z w) (s₁ := θ x z w)
      (s₂ := θ x z w + θ x y z - θ y z w) (s₃ := θ x y z) (by ring)
    rw [hc x y hxy, ← hθ x y z hxy hyz, ← hθ y z w hyz hzw] at e₁
    have e₂ : scalar H (θ x y w) = scalar H (θ x z w + θ x y z - θ y z w) := by
      refine mul_right_cancel (b := c x y * c y w) ((hθ x y w hxy (hyz.trans hzw)).symm.trans ?_)
      rw [hθ x z w (hxy.trans hyz) hzw, hθ x y z hxy hyz, hθ y z w hyz hzw,
        ← mul_assoc (c x y) (scalar H _), mul_scalar, mul_assoc (scalar H (θ y z w)),
        ← mul_assoc (scalar H _) (scalar H (θ y z w)), ← scalar_add, sub_add_cancel, scalar_add]
      simp only [mul_assoc]
    rw [hE₁ _ _ _ _ _ e₂]
    exact e₁

end Supplements
