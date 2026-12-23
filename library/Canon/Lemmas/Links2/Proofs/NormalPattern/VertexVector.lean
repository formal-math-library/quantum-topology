import Canon.Lemmas.Links2.Proofs.NormalPattern.Coordinates
import Canon.Lemmas.NormalSurface.DiscCut
import Canon.Published2.NormalSurface.VertexSolution

/-!
# Vertex vectors are vertex solutions

The proofs on normal patterns call numbers of discs a vertex vector when each integral solution of
the matching equations that vanishes where they do is proportional to them. These are the vertex
solutions of the cone of the nonnegative solutions of the matching equations.

## Main results

* `Published2.Links.NormalPattern.isVertexSolution_solutionCone_iff`
* `Published2.Links.NormalPattern.isVertexSolution_normalCone_iff`
-/

open Finset Canon.TetraComplex

namespace Published2.Links.NormalPattern

section Cone

variable {κ ι : Type*} [Fintype ι] (A : κ → ι → ℤ)

/-- The cone of the nonnegative real solutions of the homogeneous linear equations with the integral
coefficients `A`. -/
def solutionCone : PointedCone ℝ (ι → ℝ) where
  carrier := {x | (∀ i, 0 ≤ x i) ∧ ∀ k, ∑ i, A k i * x i = 0}
  add_mem' := fun {x y} hx hy => ⟨fun i => add_nonneg (hx.1 i) (hy.1 i), fun k => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hx.2 k, hy.2 k, add_zero]⟩
  zero_mem' := ⟨fun _ => le_rfl, fun k => by simp⟩
  smul_mem' := fun c {x} hx => ⟨fun i => mul_nonneg c.2 (hx.1 i), fun k => by
    have h : ∀ i, (A k i : ℝ) * (c • x) i = c.1 * (A k i * x i) := fun i => by
      change (A k i : ℝ) * (c.1 * x i) = _
      ring
    simp only [h, ← mul_sum, hx.2 k, mul_zero]⟩

variable {A}

/-- The vertex solutions of such a cone are its nonzero integral points `v` such that each integral
solution of the equations that vanishes where `v` does is proportional to `v`. -/
theorem isVertexSolution_solutionCone_iff {v : ι → ℤ} :
    NormalSurface.IsVertexSolution (solutionCone A) v ↔
      v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧ (∀ k, ∑ i, A k i * v i = 0) ∧
      ∀ w : ι → ℤ, (∀ k, ∑ i, A k i * w i = 0) → (∀ i, v i = 0 → w i = 0) →
        ∀ i j, w i * v j = w j * v i := by
  have hmem : ∀ u : ι → ℤ, (fun i => (u i : ℝ)) ∈ solutionCone A ↔
      (∀ i, 0 ≤ u i) ∧ ∀ k, ∑ i, A k i * u i = 0 := fun u => by
    refine and_congr (forall_congr' fun i => Int.cast_nonneg_iff) (forall_congr' fun k => ?_)
    rw [← Int.cast_inj (α := ℝ), Int.cast_zero, Int.cast_sum]
    simp only [Int.cast_mul]
  constructor
  · rintro ⟨h0, hface⟩
    obtain ⟨hv, hA⟩ := (hmem v).1 (hface.le (Submodule.subset_span (Set.mem_singleton _)))
    refine ⟨h0, hv, hA, fun w hw hs i j => ?_⟩
    have hle : ∀ i, |w i| ≤ (∑ j, |w j|) * v i := fun i => by
      obtain hi | hi := (hv i).eq_or_lt
      · simp [hs i hi.symm, ← hi]
      · exact (single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
          (le_mul_of_one_le_right (sum_nonneg fun _ _ => abs_nonneg _) hi)
    have hp := (hmem fun i => (∑ j, |w j|) * v i + w i).2
      ⟨fun i => by linarith [hle i, neg_abs_le (w i)], fun k => by
        simp only [mul_add, mul_left_comm _ (∑ j, |w j|), sum_add_distrib, ← mul_sum, hA k, hw k,
          mul_zero, add_zero]⟩
    have hm := (hmem fun i => (∑ j, |w j|) * v i - w i).2
      ⟨fun i => by linarith [hle i, le_abs_self (w i)], fun k => by
        simp only [mul_sub, mul_left_comm _ (∑ j, |w j|), sum_sub_distrib, ← mul_sum, hA k, hw k,
          mul_zero, sub_zero]⟩
    obtain ⟨c, -, hc⟩ := _root_.NormalSurface.mem_hull_singleton.1 (hface.mem_of_add_mem_left hp hm
      (_root_.NormalSurface.mem_hull_singleton.2 ⟨2 * (∑ j, |w j| : ℤ), by positivity, by
        ext i; simp; ring⟩))
    have hw' : ∀ i, (w i : ℝ) = (c - (∑ j, |w j| : ℤ)) * v i := fun i => by
      have := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul] at this
      linarith
    have : (w i : ℝ) * v j = w j * v i := by
      rw [hw' i, hw' j]
      ring
    exact_mod_cast this
  · rintro ⟨h0, hv, hA, h⟩
    refine ⟨h0, Submodule.span_le.2 (Set.singleton_subset_iff.2 ((hmem v).2 ⟨hv, hA⟩)), ?_⟩
    intro x y a hx hy ha hxy
    obtain ⟨c, -, hc⟩ := _root_.NormalSurface.mem_hull_singleton.1 hxy
    have hs : ∀ i, v i = 0 → x i = 0 := fun i hi => by
      have h₁ := congrFun hc i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, Int.cast_zero, mul_zero] at h₁
      have h₂ := mul_nonneg ha.le (hx.1 i)
      exact (mul_eq_zero.1 (by linarith [hy.1 i] : a * x i = 0)).resolve_left ha.ne'
    have hφ : ∀ (φ : Module.Dual ℚ ℝ) (m : ℤ) (r : ℝ), φ (m * r) = m * φ r := fun φ m r => by
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have hprop : ∀ i j, x i * v j = x j * v i := fun i j => by
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
      intro φ
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
        fun i => φ (x i)
      choose w hw using hb
      have hb0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)
      have hw' : ∀ i, (w i : ℚ) = b * φ (x i) := fun i => by
        simpa [Submonoid.smul_def, zsmul_eq_mul] using hw i
      have key := h w (fun k => by
        have h₁ := congrArg φ (hx.2 k)
        rw [map_sum, map_zero] at h₁
        have : ((∑ i, A k i * w i : ℤ) : ℚ) = b * ∑ i, φ (A k i * x i) := by
          rw [Int.cast_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [Int.cast_mul, hw', hφ]
          ring
        rw [h₁, mul_zero] at this
        exact_mod_cast this) (fun i hi => by
          have : (w i : ℚ) = 0 := by rw [hw', hs i hi, map_zero, mul_zero]
          exact_mod_cast this) i j
      have key' : (w i : ℚ) * v j = w j * v i := by exact_mod_cast key
      rw [hw', hw'] at key'
      rw [map_sub, mul_comm (x i), mul_comm (x j), hφ, hφ, sub_eq_zero]
      exact mul_left_cancel₀ hb0 (by linarith)
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 h0
    have hj' : (0 : ℝ) < v j := Int.cast_pos.2 ((hv j).lt_of_ne' hj)
    refine _root_.NormalSurface.mem_hull_singleton.2 ⟨x j / v j, div_nonneg (hx.1 j) hj'.le, ?_⟩
    ext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj'.ne']
    exact hprop i j

end Cone

variable {V : Type*} [LinearOrder V] (K : Canon.TetraComplex V)

/-- The pairs of a tetrahedron of the complex and a disc type in it. -/
abbrev discs : Finset (Σ _ : Finset V, Finset V) :=
  K.tets.sigma NormalSurface.discTypes

/-- The corners of the triangles that lie in two tetrahedra, where a matching equation holds. -/
abbrev Matching : Type _ :=
  {e : (Finset V × Finset V) × Finset V × V // e.1.1 ∈ K.tets ∧ e.1.2 ∈ K.tets ∧
    e.2.1.card = 3 ∧ e.2.1 ⊆ e.1.1 ∧ e.2.1 ⊆ e.1.2 ∧ e.2.2 ∈ e.2.1}

/-- The normal cone of a complex of tetrahedra: the nonnegative solutions of its matching
equations. -/
noncomputable def normalCone : PointedCone ℝ (discs K → ℝ) :=
  solutionCone fun (e : Matching K) i =>
    NormalSurface.matchingCoefficient e.1.1.1 e.1.1.2 e.1.2.1 e.1.2.2 i.1.1 i.1.2

variable {K}

/-- A matching equation says that the discs of both tetrahedra leave equally many arcs. -/
theorem sum_matchingCoefficient_eq_zero_iff (e : Matching K) (x : Finset V → Finset V → ℤ) :
    ∑ i : discs K, NormalSurface.matchingCoefficient e.1.1.1 e.1.1.2 e.1.2.1 e.1.2.2 i.1.1 i.1.2 *
      x i.1.1 i.1.2 = 0 ↔
      arcTotal x e.1.1.1 e.1.2.1 e.1.2.2 = arcTotal x e.1.1.2 e.1.2.1 e.1.2.2 := by
  obtain ⟨⟨⟨s, t⟩, F, a⟩, hs, ht, -, -, -, ha⟩ := e
  have h : ∀ r, ∑ P ∈ NormalSurface.discTypes r,
      NormalSurface.matchingCoefficient s t F a r P * x r P =
        ((if r = s then 1 else 0) - if r = t then 1 else 0) *
          NormalSurface.cornerArcs (x r) r F a := fun r => by
    rw [NormalSurface.cornerArcs, mul_sum, sum_filter]
    refine sum_congr rfl fun P hP => ?_
    simp only [NormalSurface.matchingCoefficient, NormalSurface.cornerArcs, sum_filter]
    rw [sum_eq_single P (fun Q _ hQ => by simp [hQ]) fun h => absurd hP h]
    split_ifs <;> simp
  rw [sum_coe_sort (discs K) fun i =>
      NormalSurface.matchingCoefficient s t F a i.1 i.2 * x i.1 i.2, sum_sigma,
    arcTotal_eq x s ha, arcTotal_eq x t ha,
    ← sub_eq_zero (a := NormalSurface.cornerArcs (x s) s F a)]
  simp only [h, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', hs, ht, if_true]

/-- **Vertex vectors are vertex solutions.** The numbers `v` of discs in the tetrahedra are a vertex
solution of the normal cone exactly when they are not all zero, satisfy the matching equations and
are a vertex vector in the sense of the proofs. -/
theorem isVertexSolution_normalCone_iff (v : Finset V → Finset V → ℕ) :
    NormalSurface.IsVertexSolution (normalCone K) (fun i => (v i.1.1 i.1.2 : ℤ)) ↔
      (∃ s ∈ K.tets, ∃ P ∈ discParts s, v s P ≠ 0) ∧
      (∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s → F ⊆ t → ∀ a ∈ F,
        arcCount v s F a = arcCount v t F a) ∧ K.IsVertexVector v := by
  have hall : ∀ x : Finset V → Finset V → ℤ, (∀ e : Matching K, ∑ i : discs K,
      NormalSurface.matchingCoefficient e.1.1.1 e.1.1.2 e.1.2.1 e.1.2.2 i.1.1 i.1.2 *
        x i.1.1 i.1.2 = 0) ↔
      ∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s → F ⊆ t → ∀ a ∈ F,
        arcTotal x s F a = arcTotal x t F a := fun x => by
    simp only [sum_matchingCoefficient_eq_zero_iff]
    exact ⟨fun h s hs t ht F h3 hFs hFt a ha => h ⟨⟨⟨s, t⟩, F, a⟩, hs, ht, h3, hFs, hFt, ha⟩,
      fun h e => h _ e.2.1 _ e.2.2.1 _ e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 _ e.2.2.2.2.2.2⟩
  rw [normalCone, isVertexSolution_solutionCone_iff]
  refine and_congr ?_ ((and_iff_right fun _ => Nat.cast_nonneg _).trans (and_congr ?_ ?_))
  · rw [Function.ne_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1.1, (mem_sigma.1 i.2).1, i.1.2, (mem_sigma.1 i.2).2,
      Nat.cast_ne_zero.1 hi⟩, fun ⟨s, hs, P, hP, h⟩ => ⟨⟨⟨s, P⟩, mem_sigma.2 ⟨hs, hP⟩⟩,
        Nat.cast_ne_zero.2 h⟩⟩
  · refine (hall fun s P => v s P).trans ?_
    simp only [arcTotal, arcCount, ← Nat.cast_sum, Nat.cast_inj]
  · constructor
    · intro h x hx hm s hs U hU t ht W hW
      exact h (fun i => x i.1.1 i.1.2) ((hall x).2 hm) (fun i hi => hx _ (mem_sigma.1 i.2).1 _
        (mem_sigma.1 i.2).2 (Nat.cast_eq_zero.1 hi)) ⟨⟨s, U⟩, mem_sigma.2 ⟨hs, hU⟩⟩
          ⟨⟨t, W⟩, mem_sigma.2 ⟨ht, hW⟩⟩
    · intro h w hw hs i j
      let x : Finset V → Finset V → ℤ := fun s U => if h : ⟨s, U⟩ ∈ discs K then w ⟨_, h⟩ else 0
      have hx : ∀ i : discs K, x i.1.1 i.1.2 = w i := fun i => dif_pos i.2
      have := h x (fun s hs' U hU h0 => (hx ⟨⟨s, U⟩, mem_sigma.2 ⟨hs', hU⟩⟩).trans
        (hs _ (Nat.cast_eq_zero.2 h0))) ((hall x).1 (by simpa only [hx] using hw))
        i.1.1 (mem_sigma.1 i.2).1 i.1.2 (mem_sigma.1 i.2).2
        j.1.1 (mem_sigma.1 j.2).1 j.1.2 (mem_sigma.1 j.2).2
      rwa [hx, hx] at this

end Published2.Links.NormalPattern
