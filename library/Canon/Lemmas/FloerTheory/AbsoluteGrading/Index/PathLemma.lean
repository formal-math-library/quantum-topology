/-
The boundary of a Whitney triangle against a path.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleSelfIncidence
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Chain

/-!
# The boundary of a triangle against a path

The glued difference of a point of the disc and a point of a path is a function on the product of
the disc and the parameters.  So the pair increments of the three edges of a Whitney triangle with
a path together are, up to `2 π i`, the windings of the triangle about the two ends of the path,
that at the start less that at the end.

## Main results

* `FloerTheory.AbsoluteGrading.boundary_pairIncrement_eq`: the identity.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The three edges against a path**: their pair increments with it add up to the difference of
the windings of the triangle about its ends. -/
theorem boundary_pairIncrement_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {δ : ℝ → S} (hδ : Continuous δ)
    (h₀ : δ 0 ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (h₁ : δ 1 ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (hvert : ∀ p, p ∈ points x ∨ p ∈ points y ∨ p ∈ points v → ∀ t, p ≠ δ t) {n₀ n₁ : ℤ}
    (hn₀ : HasWindingAt (δ 0) u n₀) (hn₁ : HasWindingAt (δ 1) u n₁) :
    (∑ k, pairIncrement (a k ∘ Circle.exp) δ (va k (-(π / 2))) (va k (π / 2)) 0 1) +
        (∑ k, pairIncrement (c k ∘ Circle.exp) δ (vc k (π / 2)) (vc k π) 0 1) +
        ∑ k, pairIncrement (b k ∘ Circle.exp) δ (vb k π) (vb k (3 * π / 2)) 0 1 =
      ((n₀ - n₁ : ℤ) : ℂ) * (2 * π * Complex.I) := by
  set f := diskExtension u with hfdef
  have hf : ContinuousOn f (closedBall (0 : ℂ) 1) := MultiplicityUnique.continuousOn_diskExtension u
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  rw [← hfdef] at hfx hfy hfv
  set e : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with he
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, Complex.norm_exp_ofReal_mul_I]
  have hec : Continuous e := by fun_prop
  have het₀ : e (-(π / 2)) = -Complex.I := exp_neg_pi_div_two_mul_I
  have het₁ : e (π / 2) = Complex.I := exp_pi_div_two_mul_I'
  have het₂ : e π = -1 := Complex.exp_pi_mul_I
  have het₃ : e (3 * π / 2) = -Complex.I := exp_three_pi_div_two_mul_I
  obtain ⟨G, hGc, hG⟩ := exists_isGlued_resultant
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    (fun z hz t ht => ((convex_closedBall (0 : ℂ) 1).prod
      (convex_Icc (-1 : ℝ) 1)).smul_mem_of_zero_mem
      (show (0 : ℂ × ℝ) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_closedBall_self zero_le_one, show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num⟩) hz ht)
    (f := fun w : ℂ × ℝ => f w.1) (g := fun w : ℂ × ℝ => single (δ w.2))
    (hf.comp continuous_fst.continuousOn fun _ h => h.1)
    (IND.continuous_single (hδ.comp continuous_snd)).continuousOn
  have hD1 : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hI : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  set T : ℝ × ℝ → ℂ := fun p => G (e p.1, p.2) with hT
  -- the windings at the two ends
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ U → ∀ n : ℤ, HasWindingAt (δ t) u n →
      increment (fun r => T (r, t)) (-(π / 2)) (π / 2) + increment (fun r => T (r, t)) (π / 2) π +
        increment (fun r => T (r, t)) π (3 * π / 2) = (n : ℂ) * (2 * π * Complex.I) := by
    intro t ht htU n hn
    have hne : ∀ z : ℂ, ‖z‖ = 1 → G (z, t) ≠ 0 := fun z hz => by
      refine glued_resultant_ne_zero hG ⟨hD1 z hz, hI ht⟩ fun p hp r hr => ?_
      rw [mem_points_single.1 hr]
      exact fun h => htU (h ▸ mem_circles_of_triangle hu hz hp)
    have hw : HasWinding (fun z => G (z, t)) n :=
      (hasWindingAt_iff_of_isGlued ((hG.comp (h := fun z : ℂ => (z, t)) (K' := closedBall 0 1)
        (by fun_prop) fun z hz => ⟨hz, hI ht⟩).congr (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ => rfl) fun _ _ => rfl)).1 hn
    have hc' : Continuous fun r => T (r, t) :=
      hGc.comp_continuous (by fun_prop) fun r => ⟨hD1 _ (hen r), hI ht⟩
    have hπ := Real.pi_pos
    rw [increment_add (p := -(π / 2)) (q := 3 * π / 2) hc'.continuousOn (fun r _ => hne _ (hen r))
        ⟨le_rfl, by linarith⟩ ⟨neg_le_self (div_nonneg hπ.le zero_le_two), by linarith⟩
            ⟨by linarith, by linarith⟩,
      increment_add (p := -(π / 2)) (q := 3 * π / 2) hc'.continuousOn (fun r _ => hne _ (hen r))
        ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩]
    exact increment_circle hw
      (hGc.comp (by fun_prop) fun z hz => ⟨sphere_subset_closedBall hz, hI ht⟩)
  -- one edge
  have hbox : ∀ {e₁ : Fin d → Circle → S} {p r : ℝ} {w₁ : Fin d → ℝ → ℝ}
      {A B : SymmetricProductSpace S d},
      IsCurveFamily e₁ → (∀ k, range (e₁ k) ⊆ U) → p ≤ r → IsBoundaryLift e₁ u p r w₁ →
      f (e p) = A → f (e r) = B → (∀ o ∈ points A, ∀ t, o ≠ δ t) →
      (∀ o ∈ points B, ∀ t, o ≠ δ t) →
      rectIncrement T p r 0 1 = ∑ k, pairIncrement (e₁ k ∘ Circle.exp) δ (w₁ k p) (w₁ k r) 0 1 := by
    intro e₁ p r w₁ A B he₁ hsub hpr hw₁ hA hB hAδ hBδ
    set α : Fin d → ℝ → ℝ := fun k => IccExtend hpr fun x : Icc p r => w₁ k x
    have hαc : ∀ k, Continuous (α k) := fun k => (hw₁.1 k).domRestrict.Icc_extend'
    have hαe : ∀ k, ∀ t ∈ Icc p r, α k t = w₁ k t := fun k t ht => IccExtend_of_mem _ _ ht
    have hγc : ∀ k, Continuous (e₁ k ∘ Circle.exp) := fun k =>
      (he₁.continuous k).comp Circle.exp.continuous
    have hpts : ∀ k, ∀ t ∈ Icc p r, e₁ k (Circle.exp (α k t)) ∈ points (f (e t)) := fun k t ht => by
      rw [hαe k t ht]
      show _ ∈ points (diskExtension u (Complex.exp (t * Complex.I)))
      rw [← hw₁.2 t ht]
      exact mem_points_mk.2 ⟨k, rfl⟩
    have hhor : ∀ k t, (e₁ k ∘ Circle.exp) t ≠ δ 0 ∧ (e₁ k ∘ Circle.exp) t ≠ δ 1 := fun k t =>
      ⟨fun h => h₀ (h ▸ hsub k (mem_range_self _)), fun h => h₁ (h ▸ hsub k (mem_range_self _))⟩
    have hver : ∀ k t, (e₁ k ∘ Circle.exp) (α k p) ≠ δ t ∧ (e₁ k ∘ Circle.exp) (α k r) ≠ δ t :=
      fun k t => ⟨hAδ _ (hA ▸ hpts k p (left_mem_Icc.2 hpr)) t,
        hBδ _ (hB ▸ hpts k r (right_mem_Icc.2 hpr)) t⟩
    rw [rectIncrement_pairs (T := T) (P := fun k => (e₁ k ∘ Circle.exp) ∘ α k) (Q := fun _ : Fin 1 => δ)
      (f := fun z => f (e z.1)) (g := fun z => single (δ z.2))
      (fun k => (hγc k).comp (hαc k)) (fun _ => hδ) hpr zero_le_one ?_ ?_ (fun _ _ => rfl)
      ((hG.comp (h := fun z : ℝ × ℝ => (e z.1, z.2)) (by fun_prop)
        fun z hz => ⟨hD1 _ (hen _), hI hz.2⟩).congr
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have h := pairIncrement_comp (γ := e₁ k ∘ Circle.exp) (a := p) (b := r) (c := 0) (d' := 1)
        (hγc k) hδ (hαc k) (β := id) continuous_id (hhor k) (hver k)
      simpa only [id, Function.comp_id, hαe k p (left_mem_Icc.2 hpr),
        hαe k r (right_mem_Icc.2 hpr)] using h
    · rintro k - ⟨t, t'⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
      exacts [(hhor k _).1, (hhor k _).2, (hver k _).1, (hver k _).2]
    · intro z hz
      show f (e z.1) = mk fun k => e₁ k (Circle.exp (α k z.1))
      simp only [hαe _ _ hz.1]
      exact (hw₁.2 _ hz.1).symm
  have hπ := Real.pi_pos
  have hX : ∀ o ∈ points x, ∀ t, o ≠ δ t := fun o ho => hvert o (Or.inl ho)
  have hY : ∀ o ∈ points y, ∀ t, o ≠ δ t := fun o ho => hvert o (Or.inr (Or.inl ho))
  have hV : ∀ o ∈ points v, ∀ t, o ≠ δ t := fun o ho => hvert o (Or.inr (Or.inr ho))
  rw [← hbox ha (fun k => (subset_iUnion (fun k => range (a k)) k).trans subset_union_left)
      (neg_le_self (div_nonneg hπ.le zero_le_two)) hva ((congrArg f het₀).trans hfx)
          ((congrArg f het₁).trans hfv) hX hV,
    ← hbox hc (fun k => (subset_iUnion (fun k => range (c k)) k).trans
        (subset_union_right.trans subset_union_right))
      (half_le_self hπ.le) hvc ((congrArg f het₁).trans hfv) ((congrArg f het₂).trans hfy) hV hY,
    ← hbox hb (fun k => (subset_iUnion (fun k => range (b k)) k).trans
        (subset_union_left.trans subset_union_right))
      (by linarith) hvb ((congrArg f het₂).trans hfy) ((congrArg f het₃).trans hfx) hY hX]
  have e₁ := hend 0 (left_mem_Icc.2 zero_le_one) h₀ n₀ hn₀
  have e₂ := hend 1 (right_mem_Icc.2 zero_le_one) h₁ n₁ hn₁
  have hclose : increment (fun t => T (3 * π / 2, t)) 0 1 =
      increment (fun t => T (-(π / 2), t)) 0 1 := by simp only [hT, het₀, het₃]
  simp only [rectIncrement]
  push_cast
  linear_combination e₁ - e₂ + hclose

end FloerTheory.AbsoluteGrading
