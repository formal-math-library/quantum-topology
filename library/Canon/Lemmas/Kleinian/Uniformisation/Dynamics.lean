/-
Convergence dynamics of sequences of Möbius transformations.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.SphereAction
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Topology.Sequences

/-!
# Convergence dynamics

A sequence of matrices of `SL(2, ℂ)` which leaves every compact set has a subsequence which
collapses: there are points `a` and `b` of the sphere at infinity such that the Möbius
transformations tend to `a` locally uniformly off `b`, and carry every point of hyperbolic space
to `a`.  If the transformations preserve an open set with at least two points outside, then
neither `a` nor `b` lies in it; so compact subsets of invariant open sets are squeezed to a common
point.

## Main results

* `Kleinian.Uniformisation.exists_collapsesTo`: the convergence property.
* `Kleinian.Uniformisation.CollapsesTo.repelling_notMem`, `attracting_notMem`: the collapse points
  lie outside invariant open sets.
* `Kleinian.Uniformisation.tendsto_of_compact`: compact subsets of two invariant open sets are
  squeezed to the same point.
* `Kleinian.Uniformisation.frequently_orbit_iff`: the accumulation points of an orbit in
  hyperbolic space are the points outside the invariant open sets.
-/

open Filter Topology Set OnePoint Hyperbolic
open scoped MatrixGroups

namespace OnePoint

/-- The neighbourhoods of a point of the one-point compactification of a proper normed space are
countably generated. -/
theorem isCountablyGenerated_nhds {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (x : OnePoint E) : (𝓝 x).IsCountablyGenerated := by
  induction x using OnePoint.rec with
  | infty =>
    have : (coclosedCompact E).IsCountablyGenerated := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
      infer_instance
    rw [nhds_infty_eq]
    infer_instance
  | coe z =>
    rw [nhds_coe_eq]
    infer_instance

end OnePoint

namespace Kleinian.Uniformisation

/-- The point of the sphere with homogeneous coordinates `(u : v)`. -/
noncomputable def spherePoint (u v : ℂ) : OnePoint ℂ :=
  if v = 0 then ∞ else ((u / v : ℂ) : OnePoint ℂ)

/-- Proportional pairs give the same point. -/
theorem spherePoint_eq {u v u' v' : ℂ} (h : v = 0 → u ≠ 0) (h' : v' = 0 → u' ≠ 0)
    (he : u * v' = u' * v) : spherePoint u v = spherePoint u' v' := by
  rcases eq_or_ne v 0 with rfl | hv <;> rcases eq_or_ne v' 0 with rfl | hv'
  · simp [spherePoint]
  · exact absurd ((mul_eq_zero.1 (he.trans (mul_zero u'))).resolve_right hv') (h rfl)
  · exact absurd ((mul_eq_zero.1 (he.symm.trans (mul_zero u))).resolve_right hv) (h' rfl)
  · rw [spherePoint, spherePoint, if_neg hv, if_neg hv']
    exact congrArg _ (by rw [div_eq_div_iff hv hv']; exact he)

/-- A nonzero singular matrix has one image point and one point where it is undefined. -/
theorem exists_points_of_det_eq_zero {A : Fin 2 → Fin 2 → ℂ} (hA : A ≠ 0)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0) :
    ∃ a b : OnePoint ℂ,
      (∀ u v : ℂ, (A 1 0 * u + A 1 1 * v = 0 → A 0 0 * u + A 0 1 * v ≠ 0) →
        spherePoint (A 0 0 * u + A 0 1 * v) (A 1 0 * u + A 1 1 * v) = a) ∧
      ∀ u v : ℂ, (v = 0 → u ≠ 0) → A 1 0 * u + A 1 1 * v = 0 → A 0 0 * u + A 0 1 * v = 0 →
        spherePoint u v = b := by
  refine ⟨if A 0 0 = 0 ∧ A 1 0 = 0 then spherePoint (A 0 1) (A 1 1)
      else spherePoint (A 0 0) (A 1 0),
    if A 0 0 = 0 ∧ A 0 1 = 0 then spherePoint (-A 1 1) (A 1 0)
      else spherePoint (-A 0 1) (A 0 0), fun u v h => ?_, fun u v h h1 h0 => ?_⟩
  · by_cases hc : A 0 0 = 0 ∧ A 1 0 = 0
    · rw [if_pos hc]
      refine spherePoint_eq h (fun h1 h0 => hA ?_) (by rw [hc.1, hc.2]; ring)
      funext i j
      fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2, h0, h1]
    · rw [if_neg hc]
      exact spherePoint_eq h (fun h1 h0 => hc ⟨h0, h1⟩) (by linear_combination (-v) * hdet)
  · by_cases hc : A 0 0 = 0 ∧ A 0 1 = 0
    · rw [if_pos hc]
      refine spherePoint_eq h (fun h10 h11 => hA ?_) (by linear_combination h1)
      funext i j
      fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2, h10, neg_eq_zero.1 h11]
    · rw [if_neg hc]
      exact spherePoint_eq h (fun h00 h01 => hc ⟨h00, neg_eq_zero.1 h01⟩)
        (by linear_combination h0)

/-- The Möbius transformations of `g n` tend to `a` locally uniformly off `b`. -/
def CollapsesTo (g : ℕ → SL(2, ℂ)) (a b : OnePoint ℂ) : Prop :=
  ∀ x ≠ b, Tendsto (fun q : ℕ × OnePoint ℂ => moebiusAtInfinity (g q.1) q.2) (atTop ×ˢ 𝓝 x) (𝓝 a)

/-- The value of a Möbius transformation in homogeneous coordinates. -/
theorem moebiusAtInfinity_coe (g : SL(2, ℂ)) (z : ℂ) :
    moebiusAtInfinity g (z : OnePoint ℂ) =
      spherePoint (g 0 0 * z + g 0 1) (g 1 0 * z + g 1 1) := by
  rw [moebiusAtInfinity, gl_smul_coe_eq_ite]
  rfl

/-- Near a point where the limit of the rescaled matrices is defined, the transformations converge
to the image point of the limit. -/
theorem tendsto_moebiusAtInfinity_coe {g : ℕ → SL(2, ℂ)} {s : ℕ → ℝ} {N : Fin 2 → Fin 2 → ℂ}
    (hs : Tendsto s atTop atTop) (hN : ∀ i j, Tendsto (fun n => g n i j / s n) atTop (𝓝 (N i j)))
    {z : ℂ} (hz : N 1 0 * z + N 1 1 = 0 → N 0 0 * z + N 0 1 ≠ 0) :
    Tendsto (fun q : ℕ × OnePoint ℂ => moebiusAtInfinity (g q.1) q.2)
      (atTop ×ˢ 𝓝 (z : OnePoint ℂ))
      (𝓝 (spherePoint (N 0 0 * z + N 0 1) (N 1 0 * z + N 1 1))) := by
  rw [nhds_coe_eq, prod_map_right, tendsto_map'_iff]
  have hN' : ∀ i j, Tendsto (fun q : ℕ × ℂ => g q.1 i j / s q.1) (atTop ×ˢ 𝓝 z) (𝓝 (N i j)) :=
    fun i j => (hN i j).comp tendsto_fst
  have hsnd : Tendsto (fun q : ℕ × ℂ => q.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have key := tendsto_ite_div (((hN' 0 0).mul hsnd).add (hN' 0 1))
    (((hN' 1 0).mul hsnd).add (hN' 1 1)) hz
  refine key.congr' ?_
  filter_upwards [(hs.comp tendsto_fst).eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  have hq' : (s q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  simp only [Function.comp_apply, Prod.map, id, moebiusAtInfinity_coe]
  rw [show g q.1 0 0 / (s q.1 : ℂ) * q.2 + g q.1 0 1 / (s q.1 : ℂ) =
      (g q.1 0 0 * q.2 + g q.1 0 1) / (s q.1 : ℂ) by ring,
    show g q.1 1 0 / (s q.1 : ℂ) * q.2 + g q.1 1 1 / (s q.1 : ℂ) =
      (g q.1 1 0 * q.2 + g q.1 1 1) / (s q.1 : ℂ) by ring,
    div_div_div_cancel_right₀ hq']
  simp [spherePoint, hq']

/-- The matrix of the inversion `z ↦ -1 / z`. -/
def flipMatrix : SL(2, ℂ) :=
  ⟨!![0, -1; 1, 0], by simp⟩

/-- The inversion exchanges `0` and `∞`. -/
theorem moebiusAtInfinity_flipMatrix :
    moebiusAtInfinity flipMatrix ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      moebiusAtInfinity flipMatrix⁻¹ (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  have h : moebiusAtInfinity flipMatrix ((0 : ℂ) : OnePoint ℂ) = ∞ := by
    rw [moebiusAtInfinity_coe, show flipMatrix 1 0 = 1 from rfl, show flipMatrix 1 1 = 0 from rfl]
    simp [spherePoint]
  refine ⟨h, ?_⟩
  rw [← h, moebiusAtInfinity, moebiusAtInfinity, ← mul_smul, ← map_mul, inv_mul_cancel, map_one,
    one_smul]

/-- The entries of a product with the inversion on the right. -/
theorem mul_flipMatrix_apply (g : SL(2, ℂ)) :
    (g * flipMatrix) 0 0 = g 0 1 ∧ (g * flipMatrix) 0 1 = -g 0 0 ∧
      (g * flipMatrix) 1 0 = g 1 1 ∧ (g * flipMatrix) 1 1 = -g 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [flipMatrix]

/-- The entries of a product with the inverse of the inversion on the left. -/
theorem flipMatrix_inv_mul_apply (g : SL(2, ℂ)) :
    (flipMatrix⁻¹ * g) 0 0 = g 1 0 ∧ (flipMatrix⁻¹ * g) 0 1 = g 1 1 ∧
      (flipMatrix⁻¹ * g) 1 0 = -g 0 0 ∧ (flipMatrix⁻¹ * g) 1 1 = -g 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] <;>
    simp [flipMatrix]

/-- The images of a point of hyperbolic space tend to the image point of the limit, when that is
a point of the plane. -/
theorem tendsto_smul_idealNhds_coe {g : ℕ → SL(2, ℂ)} {s : ℕ → ℝ} {N : Fin 2 → Fin 2 → ℂ}
    (hs : Tendsto s atTop atTop) (hN : ∀ i j, Tendsto (fun n => g n i j / s n) atTop (𝓝 (N i j)))
    (hN0 : N ≠ 0) {α : ℂ} (h0 : N 0 0 = α * N 1 0) (h1 : N 0 1 = α * N 1 1)
    (p : UpperHalfSpace) :
    Tendsto (fun n => g n • p) atTop (idealNhds (α : OnePoint ℂ)) := by
  rw [tendsto_idealNhds_coe_iff]
  set P : ℕ → ℂ := fun n => g n 0 0 / s n * p.z + g n 0 1 / s n with hP
  set Q : ℕ → ℂ := fun n => g n 1 0 / s n * p.z + g n 1 1 / s n with hQ
  set R := fun n => Complex.normSq (Q n) + Complex.normSq (g n 1 0 / s n) * p.t ^ 2 with hR
  set v := N 1 0 * p.z + N 1 1 with hv
  set D := Complex.normSq v + Complex.normSq (N 1 0) * p.t ^ 2 with hD
  have hD0 : 0 < D := by
    by_cases hc : N 1 0 = 0
    · refine add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 fun h => hN0 ?_)
        (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
      rw [hv, hc, zero_mul, zero_add] at h
      funext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, hc, h]
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (mul_pos (Complex.normSq_pos.2 hc) (pow_pos p.t_pos 2))
  have hQlim : Tendsto Q atTop (𝓝 v) := ((hN 1 0).mul_const p.z).add (hN 1 1)
  have hPlim : Tendsto P atTop (𝓝 (α * v)) := by
    have : α * v = N 0 0 * p.z + N 0 1 := by rw [h0, h1, hv]; ring
    rw [this]
    exact ((hN 0 0).mul_const p.z).add (hN 0 1)
  have hRlim : Tendsto R atTop (𝓝 D) :=
    ((Complex.continuous_normSq.tendsto _).comp hQlim).add
      (((Complex.continuous_normSq.tendsto _).comp (hN 1 0)).mul_const _)
  have hz : Tendsto (fun n => (P n * (starRingEnd ℂ) (Q n) +
      g n 0 0 / s n * (starRingEnd ℂ) (g n 1 0 / s n) * (p.t : ℂ) ^ 2) / ((R n : ℝ) : ℂ))
      atTop (𝓝 α) := by
    have h := (((hPlim.mul ((Complex.continuous_conj.tendsto _).comp hQlim)).add
      (((hN 0 0).mul ((Complex.continuous_conj.tendsto _).comp (hN 1 0))).mul_const ((p.t : ℂ) ^ 2)))).div
      ((Complex.continuous_ofReal.tendsto _).comp hRlim) (Complex.ofReal_ne_zero.2 hD0.ne')
    have heq : α = (α * v * (starRingEnd ℂ) v +
        N 0 0 * (starRingEnd ℂ) (N 1 0) * (p.t : ℂ) ^ 2) / ((D : ℝ) : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 hD0.ne'), h0, hD]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      ring
    rw [heq]
    exact h
  have ht : Tendsto (fun n => p.t / R n / s n ^ 2) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := p.t)).div hRlim hD0.ne').mul
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hs)))
    simpa only [mul_zero, Function.comp_apply, Pi.div_apply, ← div_eq_mul_inv] using h
  refine (hz.prodMk_nhds ht).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  have hs' : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hPn : P n = (g n 0 0 * p.z + g n 0 1) / s n := by rw [hP]; ring
  have hQn : Q n = (g n 1 0 * p.z + g n 1 1) / s n := by rw [hQ]; ring
  have hRn : R n = UpperHalfSpace.denom (g n) p / s n ^ 2 := by
    simp only [hR, hQn, Complex.normSq_div, Complex.normSq_ofReal, UpperHalfSpace.denom]
    ring
  refine Prod.ext ?_ ?_
  · have hden := Complex.ofReal_ne_zero.2 (UpperHalfSpace.denom_pos (g n) p).ne'
    rw [UpperHalfSpace.smul_z, hPn, hQn, hRn, map_div₀, map_div₀, Complex.conj_ofReal]
    push_cast
    field_simp
  · rw [UpperHalfSpace.smul_t, hRn, div_div, div_mul_cancel₀ _ (pow_ne_zero _ hn.ne')]

/-- A singular limit matrix gives a collapse of the transformations on the sphere and on
hyperbolic space. -/
theorem collapsesTo_of_tendsto {g : ℕ → SL(2, ℂ)} {s : ℕ → ℝ} {N : Fin 2 → Fin 2 → ℂ}
    (hs : Tendsto s atTop atTop) (hN : ∀ i j, Tendsto (fun n => g n i j / s n) atTop (𝓝 (N i j)))
    (hN0 : N ≠ 0) (hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0) :
    ∃ a b, CollapsesTo g a b ∧
      ∀ p : UpperHalfSpace, Tendsto (fun n => g n • p) atTop (idealNhds a) := by
  obtain ⟨a, b, ha, hb⟩ := exists_points_of_det_eq_zero hN0 hdet
  refine ⟨a, b, fun x hx => ?_, fun p => ?_⟩
  · induction x using OnePoint.rec with
    | coe z =>
      have hz : N 1 0 * z + N 1 1 = 0 → N 0 0 * z + N 0 1 ≠ 0 := fun h1 h0 => hx (by
        rw [← hb z 1 (by simp) (by simpa using h1) (by simpa using h0)]; simp [spherePoint])
      have := tendsto_moebiusAtInfinity_coe hs hN hz
      rwa [show spherePoint (N 0 0 * z + N 0 1) (N 1 0 * z + N 1 1) = a by
        simpa using ha z 1 (by simpa using hz)] at this
    | infty =>
      have h10 : N 1 0 = 0 → N 0 0 ≠ 0 := fun h1 h0 => hx (by
        rw [← hb 1 0 (by simp) (by simp [h1]) (by simp [h0])]; simp [spherePoint])
      have hg' : ∀ i j, Tendsto (fun n => (g n * flipMatrix) i j / s n) atTop
          (𝓝 (![![N 0 1, -N 0 0], ![N 1 1, -N 1 0]] i j)) := by
        intro i j
        fin_cases i <;> fin_cases j
        · simpa [mul_flipMatrix_apply] using hN 0 1
        · simpa [mul_flipMatrix_apply, neg_div] using (hN 0 0).neg
        · simpa [mul_flipMatrix_apply] using hN 1 1
        · simpa [mul_flipMatrix_apply, neg_div] using (hN 1 0).neg
      have hJ : Tendsto (fun q : ℕ × OnePoint ℂ => (q.1, moebiusAtInfinity flipMatrix⁻¹ q.2))
          (atTop ×ˢ 𝓝 ∞) (atTop ×ˢ 𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
        refine tendsto_fst.prodMk (Tendsto.comp ?_ tendsto_snd)
        have := (OnePoint.continuous_gl_smul
          (Matrix.SpecialLinearGroup.toGL flipMatrix⁻¹)).tendsto (∞ : OnePoint ℂ)
        rw [← moebiusAtInfinity, moebiusAtInfinity_flipMatrix.2] at this
        exact this
      have := (tendsto_moebiusAtInfinity_coe hs hg' (z := 0)
        (by simpa using fun h => h10 h)).comp hJ
      rw [show spherePoint (![![N 0 1, -N 0 0], ![N 1 1, -N 1 0]] 0 0 * 0 +
          ![![N 0 1, -N 0 0], ![N 1 1, -N 1 0]] 0 1)
          (![![N 0 1, -N 0 0], ![N 1 1, -N 1 0]] 1 0 * 0 +
          ![![N 0 1, -N 0 0], ![N 1 1, -N 1 0]] 1 1) = a by
        rw [← ha 1 0 (by simpa using h10)]
        exact spherePoint_eq (by simpa using h10) (by simpa using h10) (by simp)] at this
      refine this.congr fun q => ?_
      simp only [Function.comp_apply, moebiusAtInfinity, map_mul, map_inv, mul_smul, smul_inv_smul]
  · by_cases hrow : N 1 0 = 0 ∧ N 1 1 = 0
    · -- the image point is `∞`; turn it to `0` by the inversion
      have htop : N 0 0 ≠ 0 ∨ N 0 1 ≠ 0 := by
        by_contra! h
        exact hN0 (by funext i j; fin_cases i <;> fin_cases j <;> simp [hrow.1, hrow.2, h.1, h.2])
      have ha' : a = ∞ := by
        rcases htop with h | h
        · rw [← ha 1 0 (by simpa using fun _ => h)]; simp [spherePoint, hrow.1]
        · rw [← ha 0 1 (by simpa using fun _ => h)]; simp [spherePoint, hrow.2]
      set M : Fin 2 → Fin 2 → ℂ := ![![N 1 0, N 1 1], ![-N 0 0, -N 0 1]] with hM
      have hg' : ∀ i j, Tendsto (fun n => (flipMatrix⁻¹ * g n) i j / s n) atTop (𝓝 (M i j)) := by
        intro i j
        fin_cases i <;> fin_cases j
        · simpa [hM, flipMatrix_inv_mul_apply] using hN 1 0
        · simpa [hM, flipMatrix_inv_mul_apply] using hN 1 1
        · simpa [hM, flipMatrix_inv_mul_apply, neg_div] using (hN 0 0).neg
        · simpa [hM, flipMatrix_inv_mul_apply, neg_div] using (hN 0 1).neg
      have hM0 : M ≠ 0 := fun h => by
        rcases htop with h' | h'
        · exact h' (by simpa [hM] using congrFun (congrFun h 1) 0)
        · exact h' (by simpa [hM] using congrFun (congrFun h 1) 1)
      have := (tendsto_smul_idealNhds flipMatrix ((0 : ℂ) : OnePoint ℂ)).comp
        (tendsto_smul_idealNhds_coe hs hg' hM0 (α := 0) (by simp [hM, hrow.1])
          (by simp [hM, hrow.2]) p)
      rw [← moebiusAtInfinity, moebiusAtInfinity_flipMatrix.1, ← ha'] at this
      refine this.congr fun n => ?_
      rw [Function.comp_apply, ← mul_smul, mul_inv_cancel_left]
    · obtain ⟨u, v, hv⟩ : ∃ u v : ℂ, N 1 0 * u + N 1 1 * v ≠ 0 := by
        by_contra! h
        exact hrow ⟨by simpa using h 1 0, by simpa using h 0 1⟩
      obtain ⟨α, hα⟩ : ∃ α : ℂ, a = α :=
        ⟨_, by rw [← ha u v fun h => absurd h hv, spherePoint, if_neg hv]⟩
      have hcol : ∀ u v : ℂ, N 0 0 * u + N 0 1 * v = α * (N 1 0 * u + N 1 1 * v) := by
        intro u v
        rcases eq_or_ne (N 1 0 * u + N 1 1 * v) 0 with h | h
        · rw [h, mul_zero]
          by_contra h0
          have := ha u v fun _ => h0
          rw [hα, spherePoint, if_pos h] at this
          exact infty_ne_coe _ this
        · have := ha u v fun h' => absurd h' h
          rw [hα, spherePoint, if_neg h] at this
          rw [← coe_injective this, div_mul_cancel₀ _ h]
      rw [hα]
      exact tendsto_smul_idealNhds_coe hs hN hN0 (by simpa using hcol 1 0)
        (by simpa using hcol 0 1) p

/-- **The convergence property**: a sequence in `SL(2, ℂ)` leaving every compact set has a
subsequence which collapses on the sphere and on hyperbolic space. -/
theorem exists_collapsesTo {g : ℕ → SL(2, ℂ)} (hg : Tendsto g atTop (cocompact SL(2, ℂ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a b, CollapsesTo (g ∘ φ) a b ∧
      ∀ p : UpperHalfSpace, Tendsto (fun n => g (φ n) • p) atTop (idealNhds a) := by
  set E : SL(2, ℂ) → Fin 2 → Fin 2 → ℂ := fun h i j => h i j
  have hE : IsClosedEmbedding E := by
    refine IsClosed.isClosedEmbedding_subtypeVal ?_
    exact isClosed_eq continuous_id.matrix_det continuous_const
  set s : ℕ → ℝ := fun n => ‖E (g n)‖ with hs
  have hst : Tendsto s atTop atTop :=
    tendsto_norm_cocompact_atTop.comp (hE.tendsto_cocompact.comp hg)
  have hmem : ∀ n, (s n)⁻¹ • E (g n) ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℂ) 1 := fun n => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hs, norm_norm]
    exact inv_mul_le_one
  obtain ⟨N, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
  have hs' : Tendsto (s ∘ φ) atTop atTop := hst.comp hφ.tendsto_atTop
  have hN : ∀ i j, Tendsto (fun n => (g ∘ φ) n i j / (((s ∘ φ) n : ℝ) : ℂ)) atTop (𝓝 (N i j)) :=
    fun i j => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j).congr fun n => by
      simp [E, div_eq_inv_mul]
  have hN0 : N ≠ 0 := by
    have h1 : ‖N‖ = 1 := tendsto_nhds_unique ((continuous_norm.tendsto _).comp hlim)
      (tendsto_const_nhds.congr' ?_)
    · rintro rfl
      simp at h1
    filter_upwards [hs'.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    simp only [Function.comp_apply] at hn ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.le]
    exact (inv_mul_cancel₀ hn.ne').symm
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
    refine tendsto_nhds_unique (((hN 0 0).mul (hN 1 1)).sub ((hN 0 1).mul (hN 1 0))) ?_
    have h := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hs'))
    rw [Complex.ofReal_zero] at h
    refine h.congr fun n => ?_
    have hd : g (φ n) 0 0 * g (φ n) 1 1 - g (φ n) 0 1 * g (φ n) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact (g (φ n)).det_coe
    simp only [Function.comp_apply]
    push_cast
    linear_combination (-((s (φ n) : ℂ) ^ 2)⁻¹) * hd
  exact ⟨φ, hφ, collapsesTo_of_tendsto hs' hN hN0 hdet⟩

variable {g : ℕ → SL(2, ℂ)} {a b : OnePoint ℂ} {W : Set (OnePoint ℂ)}

/-- Eventually a collapsing sequence carries a compact set which misses the repelling point into a
given neighbourhood of the attracting one. -/
theorem CollapsesTo.eventually_forall_mem (h : CollapsesTo g a b) {K : Set (OnePoint ℂ)}
    (hK : IsCompact K) (hb : b ∉ K) {U : Set (OnePoint ℂ)} (hU : U ∈ 𝓝 a) :
    ∀ᶠ n in atTop, ∀ x ∈ K, moebiusAtInfinity (g n) x ∈ U := by
  refine hK.induction_on (p := fun K' => ∀ᶠ n in atTop, ∀ x ∈ K', moebiusAtInfinity (g n) x ∈ U)
    (by simp) (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x))
    fun x hx => ?_
  have hne : x ≠ b := fun e => hb (e ▸ hx)
  have hev : ∀ᶠ q : ℕ × OnePoint ℂ in atTop ×ˢ 𝓝 x, moebiusAtInfinity (g q.1) q.2 ∈ U :=
    (h x hne).eventually_mem hU
  obtain ⟨P, hP, Q, hQ, hsub⟩ := eventually_prod_iff.1 hev
  exact ⟨{y | Q y}, mem_nhdsWithin_of_mem_nhds hQ, hP.mono fun n hn y hy => hsub hn hy⟩

/-- The images of points of a compact set which misses the repelling point converge to the
attracting one. -/
theorem CollapsesTo.tendsto (h : CollapsesTo g a b) {K : Set (OnePoint ℂ)} (hK : IsCompact K)
    (hb : b ∉ K) {x : ℕ → OnePoint ℂ} (hx : ∀ᶠ n in atTop, x n ∈ K) :
    Tendsto (fun n => moebiusAtInfinity (g n) (x n)) atTop (𝓝 a) :=
  fun _ hU => (h.eventually_forall_mem hK hb hU).mp (hx.mono fun _ hn h => h _ hn)

/-- The images of a point other than the repelling one converge to the attracting one. -/
theorem CollapsesTo.tendsto_apply (h : CollapsesTo g a b) {x : OnePoint ℂ} (hx : x ≠ b) :
    Tendsto (fun n => moebiusAtInfinity (g n) x) atTop (𝓝 a) :=
  h.tendsto isCompact_singleton (fun e => hx (mem_singleton_iff.1 e).symm)
    (Eventually.of_forall fun _ => mem_singleton x)

/-- The attracting point of a sequence preserving an open set with two points outside is outside
too. -/
theorem CollapsesTo.attracting_notMem (h : CollapsesTo g a b) (hW : IsOpen W)
    (hout : Wᶜ.Nontrivial) (hinv : ∀ n x, moebiusAtInfinity (g n) x ∈ W ↔ x ∈ W) : a ∉ W := by
  intro ha
  obtain ⟨y, hy, hyb⟩ := hout.exists_ne b
  obtain ⟨n, hn⟩ := ((h.tendsto_apply hyb).eventually_mem (hW.mem_nhds ha)).exists
  exact hy ((hinv n y).1 hn)

/-- The repelling point of a sequence preserving an open set with two points outside is outside
too. -/
theorem CollapsesTo.repelling_notMem (h : CollapsesTo g a b) (hW : IsOpen W)
    (hout : Wᶜ.Nontrivial) (hinv : ∀ n x, moebiusAtInfinity (g n) x ∈ W ↔ x ∈ W) : b ∉ W := by
  intro hb
  obtain ⟨y, hy, hya⟩ := hout.exists_ne a
  have hU : ({y}ᶜ : Set (OnePoint ℂ)) ∈ 𝓝 a := isOpen_compl_singleton.mem_nhds hya.symm
  obtain ⟨n, hn⟩ := (h.eventually_forall_mem hW.isClosed_compl.isCompact (fun h => h hb) hU).exists
  have hpre : moebiusAtInfinity (g n) ((Matrix.SpecialLinearGroup.toGL (g n))⁻¹ • y) = y :=
    smul_inv_smul _ _
  refine hn _ (fun hmem => hy ?_) hpre
  have := (hinv n _).2 hmem
  rwa [hpre] at this

/-- Points of compact subsets of two invariant open sets are squeezed together: if the images of
the one sequence converge, then so do those of the other, to the same point. -/
theorem tendsto_of_compact {g : ℕ → SL(2, ℂ)} (hg : Tendsto g atTop (cocompact SL(2, ℂ)))
    {W₁ W₂ K₁ K₂ : Set (OnePoint ℂ)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hout₁ : W₁ᶜ.Nontrivial) (hout₂ : W₂ᶜ.Nontrivial)
    (hinv₁ : ∀ n x, moebiusAtInfinity (g n) x ∈ W₁ ↔ x ∈ W₁)
    (hinv₂ : ∀ n x, moebiusAtInfinity (g n) x ∈ W₂ ↔ x ∈ W₂)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hsub₁ : K₁ ⊆ W₁) (hsub₂ : K₂ ⊆ W₂)
    {k₁ k₂ : ℕ → OnePoint ℂ} (hk₁ : ∀ n, k₁ n ∈ K₁) (hk₂ : ∀ n, k₂ n ∈ K₂) {x : OnePoint ℂ}
    (hx : Tendsto (fun n => moebiusAtInfinity (g n) (k₁ n)) atTop (𝓝 x)) :
    Tendsto (fun n => moebiusAtInfinity (g n) (k₂ n)) atTop (𝓝 x) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, a, b, hab, -⟩ := exists_collapsesTo (hg.comp hns)
  have h1 := hab.repelling_notMem hW₁ hout₁ fun n => hinv₁ _
  have h2 := hab.repelling_notMem hW₂ hout₂ fun n => hinv₂ _
  have hlim : Tendsto (fun n => moebiusAtInfinity (g (ns (φ n))) (k₁ (ns (φ n)))) atTop (𝓝 a) :=
    hab.tendsto hK₁ (fun h => h1 (hsub₁ h)) (Eventually.of_forall fun n => hk₁ _)
  have hax : a = x :=
    tendsto_nhds_unique hlim (hx.comp (hns.comp hφ.tendsto_atTop))
  exact ⟨φ, hax ▸ hab.tendsto hK₂ (fun h => h2 (hsub₂ h)) (Eventually.of_forall fun n => hk₂ _)⟩

/-- A sequence in a discrete group has a constant subsequence or leaves every compact set. -/
theorem exists_mem_forall_eq_or_tendsto {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    {g : ℕ → SL(2, ℂ)} (hg : ∀ n, g n ∈ Γ) :
    (∃ γ ∈ Γ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, g (φ n) = γ) ∨
      Tendsto g atTop (cocompact SL(2, ℂ)) := by
  by_cases h : Tendsto g atTop (cocompact SL(2, ℂ))
  · exact Or.inr h
  left
  rw [(hasBasis_cocompact).tendsto_right_iff] at h
  push Not at h
  obtain ⟨K, hK, hfr⟩ := h
  have hfin : (K ∩ (Γ : Set SL(2, ℂ))).Finite :=
    (hK.inter_right Γ.isClosed_of_discrete).finite (IsDiscrete.mono ⟨‹_›⟩ inter_subset_right)
  have hfr' : ∃ᶠ n in atTop, ∃ γ ∈ hfin.toFinset, g n = γ :=
    hfr.mono fun n hn => ⟨g n, hfin.mem_toFinset.2 ⟨by simpa using hn, hg n⟩, rfl⟩
  obtain ⟨γ, hγ, hγ'⟩ : ∃ γ ∈ hfin.toFinset, ∃ᶠ n in atTop, g n = γ := by
    by_contra! h
    refine hfr' ((hfin.toFinset.eventually_all.2 fun γ hγ => h γ hγ).mono fun n hn => ?_)
    rintro ⟨γ, hγ, he⟩
    exact hn γ hγ he
  obtain ⟨φ, hφ, hφγ⟩ := extraction_of_frequently_atTop hγ'
  exact ⟨γ, (hfin.mem_toFinset.1 hγ).2, φ, hφ, hφγ⟩

/-- **Accumulation of an orbit**: for a discrete group with an invariant open set `W` in which a
compact set meets every orbit, and another invariant open set, whose union has for complement
exactly the frontier of `W`, an orbit in hyperbolic space accumulates exactly at that frontier. -/
theorem frequently_orbit_iff {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    {W₁ W₂ K : Set (OnePoint ℂ)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hout₁ : W₁ᶜ.Nontrivial) (hout₂ : W₂ᶜ.Nontrivial)
    (hinv₁ : ∀ γ ∈ Γ, ∀ x, moebiusAtInfinity γ x ∈ W₁ ↔ x ∈ W₁)
    (hinv₂ : ∀ γ ∈ Γ, ∀ x, moebiusAtInfinity γ x ∈ W₂ ↔ x ∈ W₂)
    (hfront : (W₁ ∪ W₂)ᶜ = frontier W₁) (hK : IsCompact K) (hKW : K ⊆ W₁)
    (hcover : ∀ w ∈ W₁, ∃ γ ∈ Γ, ∃ k ∈ K, moebiusAtInfinity γ k = w)
    (p : UpperHalfSpace) (x : OnePoint ℂ) :
    (∃ᶠ q in idealNhds x, ∃ γ ∈ Γ, γ • p = q) ↔ x ∈ frontier W₁ := by
  have hcgd : ∀ y : OnePoint ℂ, (idealNhds y).IsCountablyGenerated := fun y => by
    have := OnePoint.isCountablyGenerated_nhds (y.map fun b : ℂ => ((b, 0) : ℂ × ℝ))
    exact Filter.comap.isCountablyGenerated _ _
  constructor
  · intro hfr
    have := hcgd x
    obtain ⟨q, hq, hqΓ⟩ := exists_seq_forall_of_frequently hfr
    choose g hgΓ hgq using hqΓ
    have hgx : Tendsto (fun n => g n • p) atTop (idealNhds x) :=
      hq.congr fun n => (hgq n).symm
    rcases exists_mem_forall_eq_or_tendsto hgΓ with ⟨γ, -, φ, hφ, hγ⟩ | hg
    · have hconst : Tendsto (fun _ : ℕ => γ • p) atTop (idealNhds x) :=
        (hgx.comp hφ.tendsto_atTop).congr fun n => by rw [Function.comp_apply, hγ n]
      exfalso
      induction x using OnePoint.rec with
      | infty =>
        rw [tendsto_idealNhds_infty_iff] at hconst
        obtain ⟨n, hn⟩ :=
          (hconst.eventually_mem (isCompact_singleton (x := ((γ • p).z, (γ • p).t))).compl_mem_cocompact).exists
        exact hn rfl
      | coe z =>
        rw [tendsto_idealNhds_coe_iff] at hconst
        have := tendsto_nhds_unique tendsto_const_nhds hconst
        exact (γ • p).t_pos.ne' (congrArg Prod.snd this)
    · obtain ⟨φ, hφ, a, b, hab, hH⟩ := exists_collapsesTo hg
      have hax : a = x := eq_of_tendsto_idealNhds (hH p) (hgx.comp hφ.tendsto_atTop)
      rw [← hfront, ← hax]
      exact fun h => h.elim
        (hab.attracting_notMem hW₁ hout₁ fun n => hinv₁ _ (hgΓ _))
        (hab.attracting_notMem hW₂ hout₂ fun n => hinv₂ _ (hgΓ _))
  · intro hx
    have := OnePoint.isCountablyGenerated_nhds x
    have hne : (𝓝[W₁] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hx)
    obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[W₁] x)
    obtain ⟨hwx, hwW⟩ := tendsto_nhdsWithin_iff.1 hw
    obtain ⟨N, hN⟩ := eventually_atTop.1 hwW
    choose g hgΓ k hk hgk using fun n => hcover (w (n + N)) (hN _ (Nat.le_add_left N n))
    have hgx : Tendsto (fun n => moebiusAtInfinity (g n) (k n)) atTop (𝓝 x) :=
      (hwx.comp (tendsto_add_atTop_nat N)).congr fun n => (hgk n).symm
    rcases exists_mem_forall_eq_or_tendsto hgΓ with ⟨γ, hγΓ, φ, hφ, hγ⟩ | hg
    · exfalso
      have hmem : x ∈ moebiusAtInfinity γ '' K := by
        have hc : IsClosed (moebiusAtInfinity γ '' K) :=
          (hK.image (OnePoint.continuous_gl_smul _)).isClosed
        exact hc.mem_of_tendsto (hgx.comp hφ.tendsto_atTop) (Eventually.of_forall fun n =>
          ⟨k (φ n), hk _, by rw [Function.comp_apply, hγ n]⟩)
      obtain ⟨y, hy, rfl⟩ := hmem
      exact hx.2 (hW₁.interior_eq.symm ▸ (hinv₁ γ hγΓ y).2 (hKW hy))
    · obtain ⟨φ, hφ, a, b, hab, hH⟩ := exists_collapsesTo hg
      have hb := hab.repelling_notMem hW₁ hout₁ fun n => hinv₁ _ (hgΓ _)
      have hax : a = x := tendsto_nhds_unique
        (hab.tendsto hK (fun h => hb (hKW h)) (Eventually.of_forall fun n => hk (φ n)))
        (hgx.comp hφ.tendsto_atTop)
      rw [← hax]
      exact (hH p).frequently (Eventually.of_forall fun n => ⟨_, hgΓ (φ n), rfl⟩).frequently

end Kleinian.Uniformisation
