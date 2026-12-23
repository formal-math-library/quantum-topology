/-
Closed curves that pass a wall once.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CircleEdge

/-!
# Closed curves that pass a wall once

A wall in a space is given by a map to the circle which is zero away from it.  If a twist is trivial
near the wall, up to units at the points, then the passages through the wall, weighted by the units,
form a cocycle.  So a closed curve that passes the wall once does not bound.

## Main results

* `Canon.EdgeTwist.exists_wallCocycle`: the cocycle.
* `Canon.EdgeTwist.boundary_ne_smul_of_wall`: closed curves that do not bound.
-/

open AlgebraicTopology Finsupp Set

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- The number of integers that a lift passes does not depend on the lift. -/
theorem floor_sub_floor_eq {g g' : C(ClosedSimplex 1, ℝ)} (h : ∀ s, (g s : UnitAddCircle) = g' s)
    (s t : ClosedSimplex 1) : ⌊g' s⌋ - ⌊g' t⌋ = ⌊g s⌋ - ⌊g t⌋ := by
  have hc : PreconnectedSpace (ClosedSimplex 1) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h1 := lift_sub_eq_of_coe_eq g.continuous g'.continuous h s t
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1
    (show ((g' s - g s : ℝ) : UnitAddCircle) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_eq_mul, mul_one] at hn
  rw [show g' s = g s + n by linarith, show g' t = g t + n by linarith, Int.floor_add_intCast,
    Int.floor_add_intCast, add_sub_add_right_eq_sub]

/-- **The cocycle of a wall.**  Let a map to the circle be zero on the open set `B`, and let the
twist be trivial on the open set `A`, up to the units `w` at the points.  Where `A` and `B` cover
the space, the passages through the wall are a cocycle. -/
theorem exists_wallCocycle (θ : EdgeTwist X R) (q : C(X, UnitAddCircle)) {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ) (hq : ∀ x ∈ B, q x = 0) (w : X → Rˣ)
    (hw : ∀ σ : SingularSimplex X 1, range σ ⊆ A →
      θ.val σ = w (σ (simplexVertex 0)) * (w (σ (simplexVertex 1)))⁻¹) :
    ∃ φ : SingularSimplex X 1 → R, θ.coboundary 1 φ = 0 ∧
      (∀ σ : SingularSimplex X 1, range σ ⊆ B → φ σ = 0) ∧
      ∀ (σ : SingularSimplex X 1) (g : C(ClosedSimplex 1, ℝ)), range σ ⊆ A →
        (∀ s, (g s : UnitAddCircle) = q (σ s)) →
          φ σ = w (σ (simplexVertex 0)) * (⌊g (simplexVertex 1)⌋ - ⌊g (simplexVertex 0)⌋ : ℤ) := by
  classical
  choose ℓ hℓ using fun σ : SingularSimplex X 1 => exists_lift_simplex q σ
  let φ : SingularSimplex X 1 → R := fun σ => if range σ ⊆ A then
    w (σ (simplexVertex 0)) * (⌊ℓ σ (simplexVertex 1)⌋ - ⌊ℓ σ (simplexVertex 0)⌋ : ℤ) else 0
  have h1 : ∀ (σ : SingularSimplex X 1) (g : C(ClosedSimplex 1, ℝ)), range σ ⊆ A →
      (∀ s, (g s : UnitAddCircle) = q (σ s)) →
        φ σ = w (σ (simplexVertex 0)) * (⌊g (simplexVertex 1)⌋ - ⌊g (simplexVertex 0)⌋ : ℤ) :=
    fun σ g hσ hg => by
      rw [floor_sub_floor_eq fun s => (hℓ σ s).trans (hg s).symm]
      exact if_pos hσ
  have h2 : ∀ σ : SingularSimplex X 1, range σ ⊆ B → φ σ = 0 := fun σ hσ => by
    by_cases h : range σ ⊆ A
    · rw [h1 σ (.const _ 0) h fun s => (hq _ (hσ ⟨s, rfl⟩)).symm]
      simp
    · exact if_neg h
  have h3 : ∀ τ : SingularSimplex X 2, (∃ b : Bool, range τ ⊆ cond b A B) →
      θ.coboundary 1 φ τ = 0 := by
    rintro τ ⟨_ | _, hτ⟩
    · rw [coboundary_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [h2 _ ((range_comp_subset_range _ τ).trans hτ), mul_zero]
    · obtain ⟨g, hg⟩ := exists_lift_simplex q τ
      have hv : ∀ (i : Fin 3) (m : Fin 2),
          stdSimplex.map i.succAbove (simplexVertex m) = simplexVertex (i.succAbove m) := fun i m =>
        stdSimplex.map_vertex _ _
      have hf : ∀ (i : Fin 3) (m : Fin 2), τ.face i (simplexVertex m) =
        τ (simplexVertex (i.succAbove m)) := fun i m => congrArg τ (hv i m)
      have key := fun i : Fin 3 => h1 (τ.face i) (g.comp ⟨stdSimplex.map i.succAbove,
        stdSimplex.continuous_map _⟩) ((range_comp_subset_range _ τ).trans hτ) fun s => hg _
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv, hf] at key
      have hh : ∀ p, θ.height τ p = w (τ (simplexVertex 0)) * (w (τ p))⁻¹ := fun p => by
        refine (hw _ ((range_comp_subset_range _ τ).trans hτ)).trans ?_
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, affineSimplex_vertex,
          affineSimplex_vertex]
        rfl
      rw [coboundary_apply, Fin.sum_univ_three, key, key, key, hh, hh, hh,
        show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
        show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
        show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide]
      have h4 := (w (τ (simplexVertex 1))).inv_mul
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_inv_cancel, Units.val_one]
      push_cast
      linear_combination (w (τ (simplexVertex 0)) : R) *
        (⌊g (simplexVertex 2)⌋ - ⌊g (simplexVertex 1)⌋) * h4
  obtain ⟨ψ, hψ, h⟩ := θ.exists_cocycle_eq_on_small (U := fun b : Bool => cond b A B) (φ := φ)
    (fun b => by cases b; exacts [hB, hA])
    (fun x => (hAB.ge (mem_univ x)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) h3
  exact ⟨ψ, hψ, fun σ hσ => (h σ ⟨false, hσ⟩).trans (h2 σ hσ),
    fun σ g hσ hg => (h σ ⟨true, hσ⟩).trans (h1 σ g hσ hg)⟩

/-- **The value of a cocycle** on a path that is divided in two. -/
theorem apply_segment_add {θ : EdgeTwist X R} {φ : SingularSimplex X 1 → R}
    (hφ : θ.coboundary 1 φ = 0) {n : ℕ} (σ : SingularSimplex X n) (p q r : ClosedSimplex n) :
    φ (σ.comp (affineSimplex ![p, r])) = φ (σ.comp (affineSimplex ![p, q])) +
      θ.segment σ p q * φ (σ.comp (affineSimplex ![q, r])) := by
  have h := congrFun hφ (σ.comp (affineSimplex ![p, q, r]))
  have hf : ∀ i : Fin 3, SingularSimplex.face (σ.comp (affineSimplex ![p, q, r])) i =
      σ.comp (affineSimplex (![p, q, r] ∘ i.succAbove)) := fun i ↦ by
    rw [← affineSimplex_face]; rfl
  have h1 : ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] := by ext i : 1; fin_cases i <;> rfl
  have h2 : ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] := by ext i : 1; fin_cases i <;> rfl
  have h0 : ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] := by ext i : 1; fin_cases i <;> rfl
  have hh : ∀ i : Fin 3, θ.height (σ.comp (affineSimplex ![p, q, r])) (simplexVertex i) =
      θ.segment σ p (![p, q, r] i) := fun i => by
    rw [height, segment_affine, affineSimplex_vertex, affineSimplex_vertex]
    rfl
  rw [coboundary_apply, Fin.sum_univ_three, hf, hf, hf, h0, h1, h2, hh, hh, hh,
    show (0 : Fin 3).succAbove 0 = 1 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, segment_self, Units.val_one,
    Pi.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two] at h
  linear_combination -h

/-- **A closed curve that passes a wall once** does not bound. -/
theorem boundary_ne_smul_of_wall {θ : EdgeTwist X R} {q : C(X, UnitAddCircle)} {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ) (hq : ∀ x ∈ B, q x = 0) {w : X → Rˣ}
    (hw : ∀ σ : SingularSimplex X 1, range σ ⊆ A →
      θ.val σ = w (σ (simplexVertex 0)) * (w (σ (simplexVertex 1)))⁻¹) {γ : C(Circle, X)}
    {g : C(ℝ, ℝ)} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ Real.pi)
    (h1 : ∀ t, |t| ≤ s → γ (Circle.exp t) ∈ A)
    (h2 : ∀ t, s ≤ t → t ≤ 2 * Real.pi - s → γ (Circle.exp t) ∈ B)
    (hg : ∀ t, |t| ≤ s → (g t : UnitAddCircle) = q (γ (Circle.exp t))) (h3 : ⌊g (-s)⌋ = ⌊g 0⌋)
    (h4 : ⌊g s⌋ = ⌊g 0⌋ + 1) {c : R} (hc : c ≠ 0) (y : TwistedChains X R 2) :
    θ.boundary 1 y ≠ c • pushTwisted R γ 1 (single circleEdge 1) := by
  intro hy
  obtain ⟨φ, hφ, hφB, hφA⟩ := exists_wallCocycle θ q hA hB hAB hq w hw
  have hπ := Real.pi_pos
  -- the two points that divide the curve
  have hp : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * Real.pi → ∃ a : ClosedSimplex 1, 2 * Real.pi * a 1 = t :=
    fun t ht ht' => ⟨⟨![1 - t / (2 * Real.pi), t / (2 * Real.pi)], by
      have h5 : t / (2 * Real.pi) ≤ 1 := (div_le_one₀ (by positivity)).2 ht'
      refine ⟨fun i => ?_, by simp⟩
      fin_cases i
      · exact sub_nonneg.2 h5
      · exact div_nonneg ht (by positivity)⟩, mul_div_cancel₀ t (by positivity)⟩
  obtain ⟨a, ha⟩ := hp s hs (by linarith)
  obtain ⟨b, hb⟩ := hp (2 * Real.pi - s) (by linarith) (by linarith)
  have h01 : ∀ t : ClosedSimplex 1, t 0 = 1 - t 1 ∧ 0 ≤ t 0 ∧ 0 ≤ t 1 := fun t => by
    have h5 := t.2.2
    rw [Fin.sum_univ_two] at h5
    exact ⟨eq_sub_of_add_eq h5, t.2.1 0, t.2.1 1⟩
  have hl : ∀ p p' t : ClosedSimplex 1,
      (affineSimplex ![p, p'] t) 1 = (1 - t 1) * p 1 + t 1 * p' 1 := fun p p' t => by
    rw [← (h01 t).1]
    have h5 := congrFun (coe_affineSimplex ![p, p'] t) 1
    simpa [Fin.sum_univ_two] using h5
  let σ : SingularSimplex X 1 := γ.comp circleEdge
  have hσ : σ.comp (affineSimplex ![simplexVertex 0, simplexVertex 1]) = σ := by
    rw [show ![simplexVertex 0, simplexVertex 1] = (simplexVertex : Fin 2 → ClosedSimplex 1) from
      funext fun i => by fin_cases i <;> rfl]
    exact ContinuousMap.ext fun t => congrArg σ (affineSimplex_simplexVertex t)
  have hc1 : Continuous fun t : ClosedSimplex 1 => t 1 :=
    (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
  have hv0 : 2 * Real.pi * (simplexVertex 0 : ClosedSimplex 1) 1 = 0 := by simp [simplexVertex]
  have hv1 : 2 * Real.pi * (simplexVertex 1 : ClosedSimplex 1) 1 = 2 * Real.pi := by
    simp [simplexVertex]
  -- the parts near the wall
  have key : ∀ (n : ℤ) (p p' : ClosedSimplex 1), |2 * Real.pi * p 1 - n * (2 * Real.pi)| ≤ s →
      |2 * Real.pi * p' 1 - n * (2 * Real.pi)| ≤ s → φ (σ.comp (affineSimplex ![p, p'])) = w (σ p) *
        (⌊g (2 * Real.pi * p' 1 - n * (2 * Real.pi))⌋ -
          ⌊g (2 * Real.pi * p 1 - n * (2 * Real.pi))⌋ : ℤ) := fun n p p' h h' => by
    let x : ClosedSimplex 1 → ℝ := fun t => (1 - t 1) * (2 * Real.pi * p 1 - n * (2 * Real.pi)) +
      t 1 * (2 * Real.pi * p' 1 - n * (2 * Real.pi))
    have hxc : Continuous x :=
      ((continuous_const.sub hc1).mul continuous_const).add (hc1.mul continuous_const)
    have hx : ∀ t, |x t| ≤ s := fun t => by
      obtain ⟨h0, h0', h1'⟩ := h01 t
      rw [h0] at h0'
      rw [abs_le] at h h' ⊢
      constructor <;> nlinarith
    have he : ∀ t, σ (affineSimplex ![p, p'] t) = γ (Circle.exp (x t)) := fun t => by
      refine congrArg γ ?_
      show Circle.exp (2 * Real.pi * (affineSimplex ![p, p'] t) 1) = _
      rw [hl, ← Circle.periodic_exp.int_mul n (x t)]
      congr 1
      ring
    refine (hφA _ ⟨fun t => g (x t), by fun_prop⟩ ?_ fun t => ?_).trans ?_
    · rintro _ ⟨t, rfl⟩
      exact (he t).symm ▸ h1 _ (hx t)
    · exact (hg _ (hx t)).trans (congrArg q (he t).symm)
    · have h0 : (simplexVertex 0 : ClosedSimplex 1) 1 = 0 := by simp [simplexVertex]
      have h1 : (simplexVertex 1 : ClosedSimplex 1) 1 = 1 := by simp [simplexVertex]
      rw [ContinuousMap.comp_apply, affineSimplex_vertex]
      simp [x, h0, h1]
  have h5 := apply_segment_add hφ σ (simplexVertex 0) a (simplexVertex 1)
  have h6 := apply_segment_add hφ σ a b (simplexVertex 1)
  have h7 := key 0 (simplexVertex 0) a (by simpa [hv0] using hs) (by simp [ha, abs_of_nonneg hs])
  have h8 := hφB (σ.comp (affineSimplex ![a, b])) (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨h0, h0', h1'⟩ := h01 t
    rw [h0] at h0'
    refine h2 (2 * Real.pi * (affineSimplex ![a, b] t) 1) ?_ ?_ <;> rw [hl] <;> nlinarith)
  have h9 := key 1 b (simplexVertex 1) (by simp [hb, abs_of_nonneg hs]) (by simpa [hv1] using hs)
  rw [h6, h8, h9, h7, hσ] at h5
  have h10 : φ (γ.comp circleEdge) = w (σ (simplexVertex 0)) := by
    simpa [hv0, hv1, ha, hb, h3, h4] using h5
  have h11 := congrArg (linearCombination R φ) hy
  rw [linearCombination_boundary, hφ, linearCombination_zero, LinearMap.zero_apply, map_smul,
    pushTwisted_single, linearCombination_single, one_smul, smul_eq_mul, h10] at h11
  exact hc ((Units.mul_left_eq_zero _).1 h11.symm)

end Canon.EdgeTwist
