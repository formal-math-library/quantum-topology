/-
A neck with a new time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Stretched necks

The coordinates of a neck of finite length may be changed such that its length is infinite and given
slices are as far apart as we like.

## Main results

* `FurtherProofs.PropertyP.IsCylinderMap.comp_time`: coordinates with another time.
* `FurtherProofs.PropertyP.IsCylinderMap.comp_sigmoid`: infinite length.
* `FurtherProofs.PropertyP.IsCylinderMap.exists_stretched`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {S : Set ℝ} {Φ : ℝ × N → M}

namespace IsCylinderMap

variable (h : IsCylinderMap I J G S Φ) (hS : IsOpen S)
include h hS

/-- The differential of the coordinates with another time. -/
theorem hasMFDerivAt_comp_time {θ : ℝ → ℝ} {c : ℝ} {p : ℝ × N} (hθ : HasDerivAt θ c p.1)
    (hp : θ p.1 ∈ S) : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) I (fun p : ℝ × N => Φ (θ p.1, p.2)) p
      ((mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (θ p.1, p.2)).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ c).prodMap (ContinuousLinearMap.id ℝ E'))) := by
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (Prod.map θ (id : N → N)) p
      ((ContinuousLinearMap.toSpanSingleton ℝ c).prodMap (ContinuousLinearMap.id ℝ E')) := by
    have h3 := hθ.hasFDerivAt.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := J) p.2)
    rw [hθ.hasFDerivAt.hasMFDerivAt.mfderiv, mfderiv_id] at h3
    exact h3
  exact ((h.contMDiffAt hS (p := (θ p.1, p.2)) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p h2

/-- **The coordinates with another time.** -/
theorem comp_time {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, deriv θ t ≠ 0)
    (hinj : Injective θ) : IsCylinderMap I J G {t | θ t ∈ S} fun p => Φ (θ p.1, p.2) where
  contMDiffOn := h.contMDiffOn.comp
    ((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hp => hp
  bijective_mfderiv p hp := by
    rw [(h.hasMFDerivAt_comp_time hS ((hθ.differentiable (by simp)) p.1).hasDerivAt hp).mfderiv]
    have h1 : Bijective fun a : ℝ => a • deriv θ p.1 :=
      ⟨fun a b hab => mul_right_cancel₀ (hθ' p.1) hab,
        fun a => ⟨a / deriv θ p.1, div_mul_cancel₀ a (hθ' p.1)⟩⟩
    exact (h.bijective_mfderiv (θ p.1, p.2) hp).comp (h1.prodMap (bijective_id (α := E')))
  injOn p hp p' hp' hpp' := by
    have h1 := h.injOn hp hp' hpp'
    exact Prod.ext (hinj (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  smul g t y ht := h.smul g (θ t) y ht

variable [IsManifold I ∞ M] {f : Fin 3 → (y : N) → TangentSpace J y}
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  (hpos : ∀ p : ℝ × N, p.1 ∈ S → 0 < (Matrix.of fun i k =>
    he.coeff k (Φ p) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p))).det)
  (hS1 : Ioo 0 1 ⊆ S)
include hpos hS1

/-- **Necks of infinite length.** -/
theorem comp_sigmoid {C : ℝ} (hC0 : 0 < C) :
    IsCylinderMap I J G univ (fun p => Φ (Real.sigmoid (p.1 / C), p.2)) ∧
      ∀ p : ℝ × N, 0 < (Matrix.of fun i k => he.coeff k (Φ (Real.sigmoid (p.1 / C), p.2))
        (mfderiv (𝓘(ℝ, ℝ).prod J) I (fun p : ℝ × N => Φ (Real.sigmoid (p.1 / C), p.2)) p
          (cylinderFrame f i p))).det := by
  set θ : ℝ → ℝ := fun t => Real.sigmoid (t / C) with hθ
  have hθs : ContDiff ℝ ∞ θ := (contDiff_sigmoid.of_le le_top).comp (contDiff_id.div_const C)
  have hθd : ∀ t, HasDerivAt θ (θ t * (1 - θ t) * (1 / C)) t := fun t =>
    HasDerivAt.comp (h₂ := Real.sigmoid) t (Real.hasDerivAt_sigmoid (t / C))
      ((hasDerivAt_id t).div_const C)
  have hθm : ∀ t, θ t ∈ Ioo (0 : ℝ) 1 := fun t => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hθp : ∀ t, 0 < θ t * (1 - θ t) * (1 / C) := fun t =>
    mul_pos (mul_pos (hθm t).1 (sub_pos.2 (hθm t).2)) (one_div_pos.2 hC0)
  refine ⟨(h.comp_time hS hθs (fun t => ?_) fun s t hst => ?_).mono fun t _ => hS1 (hθm t),
    fun p => ?_⟩
  · rw [(hθd t).deriv]
    exact (hθp t).ne'
  · exact (div_left_inj' hC0.ne').1 (Real.sigmoid_injective hst)
  · have h1 : (Matrix.of fun i k => he.coeff k (Φ (θ p.1, p.2)) (mfderiv (𝓘(ℝ, ℝ).prod J) I
        (fun p => Φ (θ p.1, p.2)) p (cylinderFrame f i p))) =
        Matrix.of fun i k => (Fin.cons (θ p.1 * (1 - θ p.1) * (1 / C)) fun _ => 1 : Fin 4 → ℝ) i *
          (Matrix.of fun i k => he.coeff k (Φ (θ p.1, p.2)) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ
            (θ p.1, p.2) (cylinderFrame f i (θ p.1, p.2)))) i k := by
      ext i k
      have h2 : ((ContinuousLinearMap.toSpanSingleton ℝ (θ p.1 * (1 - θ p.1) * (1 / C))).prodMap
          (ContinuousLinearMap.id ℝ E')) (cylinderFrame f i p) =
          (Fin.cons (θ p.1 * (1 - θ p.1) * (1 / C)) fun _ => 1 : Fin 4 → ℝ) i •
            (cylinderFrame f i (θ p.1, p.2) : ℝ × E') := by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact Prod.ext (mul_comm _ _) (smul_zero _).symm
        · exact Prod.ext ((zero_mul _).trans (mul_zero _).symm) (one_smul ℝ _).symm
      rw [Matrix.of_apply, (h.hasMFDerivAt_comp_time hS (hθd p.1) (hS1 (hθm p.1))).mfderiv]
      refine (congrArg (fun v => he.coeff k (Φ (θ p.1, p.2)) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ
        (θ p.1, p.2) v)) h2).trans ?_
      rw [map_smul, map_smul]
      rfl
    show 0 < (Matrix.of fun i k => he.coeff k (Φ (θ p.1, p.2)) (mfderiv (𝓘(ℝ, ℝ).prod J) I
        (fun p => Φ (θ p.1, p.2)) p (cylinderFrame f i p))).det
    rw [h1, Matrix.det_mul_column, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one]
    exact mul_pos (hθp p.1) (hpos _ (hS1 (hθm p.1)))

/-- **Stretched necks.**  The slices at given times are far apart for another time. -/
theorem exists_stretched {m : ℕ} {u : ℕ → ℝ} (hu : ∀ i < m, u i ∈ Ioo (0 : ℝ) 1)
    (hu' : ∀ i j, i < j → j < m → u i < u j) (L : ℝ) :
    ∃ (Ψ : ℝ × N → M) (T : ℕ → ℝ), IsCylinderMap I J G univ Ψ ∧
      (∀ p : ℝ × N, 0 < (Matrix.of fun i k =>
        he.coeff k (Ψ p) (mfderiv (𝓘(ℝ, ℝ).prod J) I Ψ p (cylinderFrame f i p))).det) ∧
      (∀ p, ∃ t ∈ Ioo (0 : ℝ) 1, Ψ p = Φ (t, p.2)) ∧
      (∀ i < m, ∀ y, Ψ (T i, y) = Φ (u i, y)) ∧ ∀ i j, i < j → j < m → T i + L ≤ T j := by
  have hT : ∀ i, ∃ t, i < m → Real.sigmoid t = u i := fun i => by
    by_cases hi : i < m
    · obtain ⟨t, ht⟩ := Real.range_sigmoid.superset (hu i hi)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose T hT using hT
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ, (∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i < j →
      C * T i + L ≤ C * T j) ∧ 0 < C := by
    refine (((Filter.eventually_all_finset _).2 fun i hi => (Filter.eventually_all_finset _).2
      fun j hj => ?_).and (Filter.eventually_gt_atTop (0 : ℝ))).exists
    by_cases hij : i < j
    · have h1 : 0 < T j - T i := sub_pos.2 (Real.sigmoid_strictMono.lt_iff_lt.1 (by
        rw [hT i (Finset.mem_range.1 hi), hT j (Finset.mem_range.1 hj)]
        exact hu' i j hij (Finset.mem_range.1 hj)))
      filter_upwards [(Filter.tendsto_id.atTop_mul_const h1).eventually_ge_atTop L] with C hC _
      rw [id, mul_sub] at hC
      linarith
    · exact .of_forall fun C h => absurd h hij
  obtain ⟨h1, h2⟩ := h.comp_sigmoid hS he hpos hS1 hC0
  refine ⟨_, fun i => C * T i, h1, h2, fun p => ⟨_, ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
    rfl⟩, fun i hi y => ?_, fun i j hij hj => hC i (Finset.mem_range.2 (hij.trans hj)) j
      (Finset.mem_range.2 hj) hij⟩
  show Φ (Real.sigmoid (C * T i / C), y) = _
  rw [mul_div_cancel_left₀ _ hC0.ne', hT i hi]

end IsCylinderMap

end FurtherProofs.PropertyP
