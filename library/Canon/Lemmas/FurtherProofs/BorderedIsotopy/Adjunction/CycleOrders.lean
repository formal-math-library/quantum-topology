/-
The order of the discriminant of a twisted curve over a point of the open strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.CycleOrders
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.BranchModel

/-!
# The discriminant of a twisted curve over a branch value

The differences of the surface projections of two sheets of a twisted curve have the orders of the
differences of the moving map.  So over `c + η ^ M` the discriminant of the tuple has order `M`
times a number that exceeds the missing preimages by an even number, which is zero exactly when the
preimages have different values and the moving map is immersed at the branch points.

## Main results

* `BorderedFloer.Isotopy.Adjunction.exists_pair_order`: two sheets.
* `BorderedFloer.Isotopy.Adjunction.exists_discr_order`: all pairs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.IND
  CauchyTransform BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.Adjunction

open Strips Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {c : ℂ} {r : ℝ} {K : ℕ} {q : Fin K → X} {n : Fin K → ℕ}
  {Φ : Fin K → OpenPartialHomeomorph X ℂ}
  (hs : IsCycleSystem H.1 J Pm Pp E (H.moving Pm Pp u v) v c r q n Φ)
include hs

/-- On the sheets the moving map is the twist of the surface projection. -/
theorem moving_sheet (a : Σ j, Fin (n j)) {η : ℂ} (hη : ‖η‖ < min r 1) :
    H.moving Pm Pp u v (sheet n Φ a η) = H.twist (c + η ^ commonPower n) (u (sheet n Φ a η)) := by
  obtain ⟨-, h1, h2⟩ := hs.sheet_spec a hη
  rw [TwistedDiagram.moving_of_notMem fun hh => h1 (Or.inl hh), h2]

/-- At the centres it is the twist over the point. -/
theorem moving_centre (j : Fin K) : H.moving Pm Pp u v (q j) = H.twist c (u (q j)) := by
  obtain ⟨h1, h2⟩ := hs.value j _ (hs.centre j).1
  rw [TwistedDiagram.moving_of_notMem fun hh => h1 (Or.inl hh), h2, (hs.centre j).2,
    zero_pow (hs.pos j).ne', add_zero]

/-- Two preimages have one value exactly when they have one under the moving map. -/
theorem moving_centre_eq_iff (i j : Fin K) :
    H.moving Pm Pp u v (q i) = H.moving Pm Pp u v (q j) ↔ u (q i) = u (q j) := by
  rw [moving_centre hs, moving_centre hs]
  exact (Function.LeftInverse.injective (H.twist.inv_toFun c)).eq_iff

/-- Two different sheets do not agree near the centre. -/
theorem not_eventuallyEq (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {a b : Σ j, Fin (n j)}
    (hne : a ≠ b) :
    ¬ (fun η => u (sheet n Φ a η)) =ᶠ[𝓝 0] fun η => u (sheet n Φ b η) := fun heq => by
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (heq.and
    ((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
      (eventually_lt_nhds (lt_min hs.r_pos one_pos))))
  have hmem : ∀ t ∈ Ioo (0 : ℝ) ε, u (sheet n Φ a t) = u (sheet n Φ b t) ∧ ‖(t : ℂ)‖ < min r 1 :=
    fun t ht => hε' (by simpa [abs_of_pos ht.1] using ht.2)
  refine ((Ioo_infinite hε).image (f := fun t : ℝ => (sheet n Φ a t, sheet n Φ b t)) ?_)
    (h.simple.subset ?_)
  · intro t ht t' ht' e
    obtain ⟨-, -, hv⟩ := hs.sheet_spec a (hmem t ht).2
    obtain ⟨-, -, hv'⟩ := hs.sheet_spec a (hmem t' ht').2
    rw [show sheet n Φ a t = sheet n Φ a t' from congrArg Prod.fst e, hv'] at hv
    have h1 : t' ^ commonPower n = t ^ commonPower n := by exact_mod_cast add_left_cancel hv
    exact ((pow_left_inj₀ ht'.1.le ht.1.le (hs.mul_cofactor a.1).1.ne').1 h1).symm
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨-, hna, hva⟩ := hs.sheet_spec a (hmem t ht).2
    obtain ⟨-, hnb, hvb⟩ := hs.sheet_spec b (hmem t ht).2
    exact ⟨fun e => hne (hs.sheet_injective (hmem t ht).2 (by exact_mod_cast ht.1.ne') e), hna, hnb,
      (hmem t ht).1, hva.trans hvb.symm⟩

/-- The moving map takes different values on them too. -/
theorem not_eventuallyEq_moving (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {a b : Σ j, Fin (n j)}
    (hne : a ≠ b) : ¬ (fun η => H.moving Pm Pp u v (sheet n Φ a η)) =ᶠ[𝓝 0]
      fun η => H.moving Pm Pp u v (sheet n Φ b η) := fun heq => by
  refine not_eventuallyEq hs h hne ?_
  filter_upwards [heq, (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
    (eventually_lt_nhds (lt_min hs.r_pos one_pos))] with η hη hη'
  rw [moving_sheet hs a hη', moving_sheet hs b hη'] at hη
  exact Function.LeftInverse.injective (H.twist.inv_toFun _) hη

/-- **Orders of differences of sheets** are those of the moving map. -/
theorem hasOrder_sheets (hu : Continuous u) {a b : Σ j, Fin (n j)} (h0 : u (q a.1) = u (q b.1))
    {m : ℤ} (h : HasOrder (fun η => chartAt ℂ (H.moving Pm Pp u v (q a.1))
        (H.moving Pm Pp u v (sheet n Φ b η)) - chartAt ℂ (H.moving Pm Pp u v (q a.1))
          (H.moving Pm Pp u v (sheet n Φ a η))) 0 m)
    {φ : OpenPartialHomeomorph H.Surface ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface)
    (hsrc : u (q a.1) ∈ φ.source) :
    HasOrder (fun η => φ (u (sheet n Φ b η)) - φ (u (sheet n Φ a η))) 0 m := by
  have hr : ∀ᶠ η in 𝓝 (0 : ℂ), ‖η‖ < min r 1 :=
    (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
      (eventually_lt_nhds (lt_min hs.r_pos one_pos))
  have hc : ∀ a, ∀ᶠ η in 𝓝 (0 : ℂ), ContinuousAt (fun η => u (sheet n Φ a η)) η := fun a =>
    hr.mono fun η hη => hu.continuousAt.comp (continuousAt_sheet hs a hη)
  have hW : c + (0 : ℂ) ^ commonPower n = c := by
    rw [zero_pow (hs.mul_cofactor a.1).1.ne', add_zero]
  refine Twist.hasOrder_difference (T := H.twist) (W := fun η => c + η ^ commonPower n)
    (ψ := chartAt ℂ (H.moving Pm Pp u v (q a.1))) (IsManifold.chart_mem_maximalAtlas _) hφ
    (h.congr ?_) (by fun_prop) (hc a) (hc b) (by rw [hs.sheet_zero, hs.sheet_zero, h0]) ?_
    (by rwa [hs.sheet_zero])
  · filter_upwards [nhdsWithin_le_nhds hr] with η hη
    rw [moving_sheet hs a hη, moving_sheet hs b hη]
  · rw [hW, hs.sheet_zero, ← moving_centre hs]
    exact mem_chart_source ℂ _

variable (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
  {φ : OpenPartialHomeomorph H.Surface ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface)
  (hsrc : ∀ j, u (q j) ∈ φ.source)
include hsrc h

/-- Near the centre the sheets are continuous into the chart. -/
theorem eventually_chart (a : Σ j, Fin (n j)) :
    ∀ᶠ η in 𝓝 (0 : ℂ), ContinuousAt (fun η => u (sheet n Φ a η)) η ∧
      u (sheet n Φ a η) ∈ φ.source := by
  have hc : ∀ᶠ η in 𝓝 (0 : ℂ), ContinuousAt (fun η => u (sheet n Φ a η)) η :=
    ((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
      (eventually_lt_nhds (lt_min hs.r_pos one_pos))).mono fun η hη =>
        h.continuous.1.continuousAt.comp (continuousAt_sheet hs a hη)
  exact hc.and (hc.self_of_nhds.eventually_mem (φ.open_source.mem_nhds
    (by rw [hs.sheet_zero]; exact hsrc _)))

include hφ

/-- **Two sheets.** -/
theorem exists_pair_order {a b : Σ j, Fin (n j)} (hne : a ≠ b) :
    ∃ m : ℕ, HasOrder (fun η => φ (u (sheet n Φ b η)) - φ (u (sheet n Φ a η))) 0 m ∧
      (u (q a.1) = u (q b.1) ↔ 0 < m) := by
  by_cases he : u (q a.1) = u (q b.1)
  · have he' := (moving_centre_eq_iff hs a.1 b.1).2 he
    obtain ⟨m, hm, hord, -⟩ := exists_hasOrder_difference (hs.isSurfaceCurveOn_sheet a)
      (hs.isSurfaceCurveOn_sheet b) (mem_ball_self (lt_min hs.r_pos one_pos))
      (by simp only [hs.sheet_zero, he']) (not_eventuallyEq_moving hs h hne)
    exact ⟨m, hasOrder_sheets hs h.continuous.1 he (hord _ (IsManifold.chart_mem_maximalAtlas _)
      (by rw [hs.sheet_zero]; exact mem_chart_source ℂ _)) hφ (hsrc _), iff_of_true he hm⟩
  · refine ⟨0, ?_, iff_of_false he (lt_irrefl 0)⟩
    refine hasOrder_zero_of_ne ?_ ?_
    · filter_upwards [eventually_chart hs h hsrc a, eventually_chart hs h hsrc b] with η ha hb
      exact ((φ.continuousAt hb.2).comp (f := fun η => u (sheet n Φ b η)) hb.1).sub
        ((φ.continuousAt ha.2).comp (f := fun η => u (sheet n Φ a η)) ha.1)
    · simp only [hs.sheet_zero]
      exact fun e => he (φ.injOn (hsrc _) (hsrc _) (sub_eq_zero.1 e).symm)

/-- Two sheets of one cycle. -/
theorem exists_cycle_order {j : Fin K} {i i' : Fin (n j)} (hne : i ≠ i') :
    ∃ m : ℕ, HasOrder (fun η => φ (u (sheet n Φ ⟨j, i'⟩ η)) - φ (u (sheet n Φ ⟨j, i⟩ η))) 0
        ((commonPower n / n j * m : ℕ) : ℤ) ∧ 0 < m ∧
      (m = 1 ↔ fderiv ℝ (chartAt ℂ (H.moving Pm Pp u v (q j)) ∘ H.moving Pm Pp u v ∘
        (Φ j).symm) 0 1 ≠ 0) := by
  set U : ℂ → H.Surface := H.moving Pm Pp u v ∘ (Φ j).symm
  set ξ := Complex.exp (2 * Real.pi * Complex.I / n j)
  have hroot := Complex.isPrimitiveRoot_exp (n j) (hs.pos j).ne'
  set d := commonPower n / n j
  obtain ⟨-, hd0, -⟩ := hs.mul_cofactor j
  have hU0 : U 0 = H.moving Pm Pp u v (q j) := by
    rw [← (hs.centre j).2]
    exact congrArg (H.moving Pm Pp u v) ((Φ j).left_inv (hs.centre j).1)
  have hr := hs.r_pos
  have hrot : ∀ l : Fin (n j),
      IsSurfaceCurveOn J (fun θ => U (ξ ^ (l : ℕ) * θ)) (fun θ => c + θ ^ n j) (ball 0 r) := by
    intro l
    have hc := (hs.curve j).comp_holomorphic isOpen_ball
      (φ := fun θ : ℂ => ξ ^ (l : ℕ) * θ) (t := ball 0 r) (by fun_prop) fun θ hθ => by
        rw [mem_ball_zero_iff] at hθ ⊢
        rwa [norm_mul, norm_exp_root, one_mul]
    rwa [show ((fun z => c + z ^ n j) ∘ fun θ : ℂ => ξ ^ (l : ℕ) * θ) = fun θ => c + θ ^ n j from
      funext fun θ => by
        simp only [Function.comp_apply]
        rw [mul_pow, pow_right_comm, hroot.pow_eq_one, one_pow, one_mul]] at hc
  have hT : Tendsto (fun η : ℂ => η ^ d) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (show d ≠ 0 from hd0.ne')] using (continuous_pow d).tendsto (0 : ℂ)
  have hne' : ¬ (fun θ => U (ξ ^ (i : ℕ) * θ)) =ᶠ[𝓝 0] fun θ => U (ξ ^ (i' : ℕ) * θ) := fun e =>
    not_eventuallyEq_moving hs h (a := ⟨j, i⟩) (b := ⟨j, i'⟩) (fun e' => hne (by simpa using e'))
      (e.comp_tendsto hT)
  obtain ⟨m, hm, hord, htwo⟩ := exists_hasOrder_difference (hrot i) (hrot i')
    (mem_ball_self hr) (by simp) hne'
  refine ⟨m, ?_, hm, ?_⟩
  · have hpow : HasOrder (fun η : ℂ => η ^ d - 0) 0 d :=
      (hasOrder_sub_pow 0 d).congr (Eventually.of_forall fun η => by simp)
    have := (hord _ (IsManifold.chart_mem_maximalAtlas (H.moving Pm Pp u v (q j)))
      (by rw [mul_zero, hU0]; exact mem_chart_source ℂ _)).comp hpow
        (hT.mono_left nhdsWithin_le_nhds)
    rw [mul_comm, ← Nat.cast_mul] at this
    exact hasOrder_sheets hs h.continuous.1 (a := ⟨j, i⟩) (b := ⟨j, i'⟩) rfl this hφ (hsrc j)
  · by_cases himm : fderiv ℝ (chartAt ℂ (H.moving Pm Pp u v (q j)) ∘ U) 0 1 = 0
    · refine iff_of_false ?_ (not_not.2 himm)
      have h0 : ∀ l : Fin (n j), fderiv ℝ (chartAt ℂ ((fun θ => U (ξ ^ (l : ℕ) * θ)) 0) ∘
          fun θ => U (ξ ^ (l : ℕ) * θ)) 0 1 = 0 := by
        intro l
        have hz := hasFDerivAt_chart_zero (hs.curve j) (mem_ball_self hr)
          (show fderiv ℝ (chartAt ℂ (U 0) ∘ U) 0 1 = 0 by rw [hU0]; exact himm)
        simp only [mul_zero]
        have hcomp := (show HasFDerivAt (chartAt ℂ (U 0) ∘ U) (0 : ℂ →L[ℝ] ℂ)
          (ξ ^ (l : ℕ) * 0) by rwa [mul_zero]).comp 0
            ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_smul (ξ ^ (l : ℕ)))
        rw [ContinuousLinearMap.zero_comp] at hcomp
        have hcomp' : HasFDerivAt (chartAt ℂ (U 0) ∘ fun θ => U (ξ ^ (l : ℕ) * θ))
            (0 : ℂ →L[ℝ] ℂ) 0 := hcomp
        rw [hcomp'.fderiv]
        rfl
      have := htwo (h0 i) (h0 i')
      omega
    · refine iff_of_true ?_ himm
      have h1 := hasOrder_rotated (hs.curve j) (mem_ball_self hr)
        (show fderiv ℝ (chartAt ℂ (U 0) ∘ U) 0 1 ≠ 0 by rw [hU0]; exact himm)
        (fun e : ξ ^ (i' : ℕ) = ξ ^ (i : ℕ) => hne (Fin.ext (hroot.pow_inj i'.2 i.2 e)).symm)
      have h2 := hord (chartAt ℂ (U 0)) (IsManifold.chart_mem_maximalAtlas _)
        (by rw [mul_zero]; exact mem_chart_source ℂ _)
      exact_mod_cast h2.unique h1

/-- **The order of the discriminant.** -/
theorem exists_discr_order (e : Fin H.genus ≃ Σ j, Fin (n j)) :
    ∃ δ : ℕ, HasOrder (fun η => discr φ (SymmetricProductSpace.mk fun i => u (sheet n Φ (e i) η))) 0
        ((commonPower n * (∑ j, (n j - 1) + 2 * δ) : ℕ) : ℤ) ∧
      (δ = 0 ↔ Function.Injective (u ∘ q) ∧ IsImmersedCycles (H.moving Pm Pp u v) q n Φ) := by
  classical
  set M := commonPower n
  set T : (Σ j, Fin (n j)) → ℂ → ℂ := fun a η => φ (u (sheet n Φ a η))
  choose! f hf hf0 using fun a b (hab : a ≠ b) =>
    exists_pair_order hs h hφ hsrc (a := a) (b := b) hab
  set g : (Σ j, Fin (n j)) → (Σ j, Fin (n j)) → ℕ := fun a b => if a = b then 0 else f a b
  have hg : ∀ {a b}, a ≠ b → HasOrder (fun η => T b η - T a η) 0 (g a b) := fun {a b} hab => by
    simp only [g, if_neg hab]
    exact hf a b hab
  have hgsymm : ∀ a b, g a b = g b a := fun a b => by
    rcases eq_or_ne a b with rfl | hab
    · rfl
    have := ((hg hab.symm).const_mul (neg_ne_zero.2 one_ne_zero)).congr
      (F := fun η => T b η - T a η) (Eventually.of_forall fun η => by ring)
    exact_mod_cast (hg hab).unique this
  have hM : 0 < M := Finset.prod_pos fun i _ => hs.pos i
  have hrotT : ∀ j i η, T ⟨j, i⟩ (0 + Complex.exp (2 * Real.pi * Complex.I / M) * (η - 0)) =
    T ⟨j, finRotate (n j) i⟩ η := fun j i η => by
    simp only [T, M, zero_add, sub_zero, hs.sheet_rotate j i η]
  -- one cycle
  set B : Fin K → Fin K → ℕ := fun j j' => ∑ i, ∑ i', g ⟨j, i⟩ ⟨j', i'⟩ with hB
  have hcyc : ∀ j, ∃ δ : ℕ, B j j = M * (n j - 1 + 2 * δ) ∧
      (δ = 0 ↔ (2 ≤ n j → fderiv ℝ (chartAt ℂ (H.moving Pm Pp u v (q j)) ∘ H.moving Pm Pp u v ∘
        (Φ j).symm) 0 1 ≠ 0)) := by
    intro j
    obtain ⟨-, hd0, hd⟩ := hs.mul_cofactor j
    set gj : Fin (n j) → Fin (n j) → ℕ := fun i i' => g ⟨j, i⟩ ⟨j, i'⟩
    have hsig : ∀ {i i' : Fin (n j)}, i ≠ i' → (⟨j, i⟩ : Σ j, Fin (n j)) ≠ ⟨j, i'⟩ :=
      fun hii e => hii (by simpa using e)
    choose! μ hμ hμ0 hμ1 using fun i i' (hii : i ≠ i') =>
      exists_cycle_order hs h hφ hsrc (j := j) (i := i) (i' := i') hii
    have hgμ : ∀ i i', i ≠ i' → gj i i' = M / n j * μ i i' := fun i i' hii => by
      exact_mod_cast (hg (hsig hii)).unique (hμ i i' hii)
    have hV := hasOrder_prod Finset.univ (a := (0 : ℂ))
      (G := fun i η => ∏ i' ∈ Finset.Ioi i, (T ⟨j, i'⟩ η - T ⟨j, i⟩ η))
      (m := fun i => ∑ i' ∈ Finset.Ioi i, (gj i i' : ℤ)) fun i _ =>
        hasOrder_prod _ fun i' hi' => hg (hsig (Finset.mem_Ioi.1 hi').ne)
    obtain ⟨s, hs2, hpar⟩ := hV.exists_rotation hM (n j - 1) (Eventually.of_forall fun η => by
      simp only [hrotT]
      rw [← Matrix.det_vandermonde, ← Matrix.det_vandermonde,
        show Matrix.vandermonde (fun i => T ⟨j, finRotate (n j) i⟩ η) =
          (Matrix.vandermonde fun i => T ⟨j, i⟩ η).submatrix (finRotate (n j)) id from rfl,
        Matrix.det_permute, sign_finRotate]
      push_cast
      rfl)
    have hsym : B j j = 2 * ∑ i, ∑ i' ∈ Finset.Ioi i, gj i i' :=
      sum_sum_symm gj (fun i => if_pos rfl) fun i i' => hgsymm _ _
    have hBs : (B j j : ℤ) = M * s := by
      rw [hsym, ← hs2]
      push_cast
      rfl
    -- the excess of every pair
    set ε : Fin (n j) → Fin (n j) → ℕ := fun i i' => if i = i' then 0 else μ i i' - 1
    have hsum : B j j = M * (n j - 1) + M / n j * ∑ i, ∑ i', ε i i' := by
      have hrow : ∀ i, ∑ i', gj i i' = M / n j * (n j - 1) + M / n j * ∑ i', ε i i' := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (ε i)
          (Finset.mem_univ i), show gj i i = 0 from if_pos rfl, show ε i i = 0 from if_pos rfl,
          zero_add, zero_add, ← mul_add,
          show n j - 1 = ∑ i' ∈ Finset.univ.erase i, 1 by simp [Finset.card_erase_of_mem],
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' hi' => ?_
        have hii := (Finset.mem_erase.1 hi').1.symm
        rw [hgμ i i' hii, show ε i i' = μ i i' - 1 from if_neg hii,
          Nat.add_sub_cancel' (hμ0 i i' hii)]
      show ∑ i, ∑ i', gj i i' = _
      simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc, hd]
    obtain ⟨N, hN⟩ := hpar
    have hge : M * (n j - 1) ≤ B j j := hsum ▸ Nat.le_add_right _ _
    have hs0 : ((n j - 1 : ℕ) : ℤ) ≤ s := by
      refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hM : (0 : ℤ) < M)
      rw [← hBs]
      exact_mod_cast hge
    refine ⟨N.toNat, ?_, ?_⟩
    · have hN0 : 0 ≤ N := by omega
      have : (B j j : ℤ) = ((M * (n j - 1 + 2 * N.toNat) : ℕ) : ℤ) := by
        rw [hBs, show s = ((n j - 1 : ℕ) : ℤ) + 2 * N by omega]
        push_cast
        rw [Int.toNat_of_nonneg hN0]
      exact_mod_cast this
    · have hiff : N.toNat = 0 ↔ ∀ i i', ε i i' = 0 := by
        have hN0 : 0 ≤ N := by omega
        have e1 : (M * (n j - 1) + M / n j * ∑ i, ∑ i', ε i i' : ℕ) =
            (M : ℤ) * ((n j - 1 : ℕ) + 2 * N) := by
          rw [← hsum, hBs, show s = ((n j - 1 : ℕ) : ℤ) + 2 * N by omega]
        push_cast at e1
        constructor
        · intro h0
          have hN' : N = 0 := by omega
          rw [hN', mul_zero, add_zero, add_eq_left, mul_eq_zero] at e1
          rcases e1 with h1 | h1
          · exact absurd h1 (by exact_mod_cast hd0.ne')
          · have h2 : ∑ i, ∑ i', ε i i' = 0 := by exact_mod_cast h1
            intro i i'
            simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left] at h2
            exact h2 i i'
        · intro h0
          have h2 : (((∑ i, ∑ i', ε i i') : ℕ) : ℤ) = 0 := by simp [h0]
          push_cast at h2
          rw [h2, mul_zero, add_zero] at e1
          have : (M : ℤ) * (2 * N) = 0 := by linear_combination -e1
          rcases mul_eq_zero.1 this with h3 | h3 <;> omega
      rw [hiff]
      refine ⟨fun h0 hn2 => ?_, fun himm i i' => ?_⟩
      · have hii : (⟨0, by omega⟩ : Fin (n j)) ≠ ⟨1, by omega⟩ := by simp
        refine (hμ1 _ _ hii).1 ?_
        have h1 := h0 ⟨0, by omega⟩ ⟨1, by omega⟩
        simp only [ε, if_neg hii] at h1
        have := hμ0 _ _ hii
        omega
      · by_cases hii : i = i'
        · exact if_pos hii
        · have hn2 : 2 ≤ n j := by
            by_contra hlt
            exact hii (Fin.ext (by omega))
          simp only [ε, if_neg hii, (hμ1 i i' hii).2 (himm hn2)]
  choose δc hδ hδ0 using hcyc
  -- two cycles
  have hcross : ∀ j j', j ≠ j' → ∃ r : ℕ, B j j' = M * r ∧ (r = 0 ↔ u (q j) ≠ u (q j')) := by
    intro j j' hjj
    have hsig : ∀ (i : Fin (n j)) (i' : Fin (n j')), (⟨j, i⟩ : Σ j, Fin (n j)) ≠ ⟨j', i'⟩ :=
      fun i i' e => hjj (congrArg Sigma.fst e)
    have hR := hasOrder_prod Finset.univ (a := (0 : ℂ))
      (G := fun i η => ∏ i' : Fin (n j'), (T ⟨j', i'⟩ η - T ⟨j, i⟩ η))
      (m := fun i => ∑ i', (g ⟨j, i⟩ ⟨j', i'⟩ : ℤ)) fun i _ =>
        hasOrder_prod _ fun i' _ => hg (hsig i i')
    obtain ⟨s, hs2, ⟨N, hN⟩⟩ := hR.exists_rotation hM 0 (Eventually.of_forall fun η => by
      simp only [hrotT, pow_zero, one_mul]
      rw [← Equiv.prod_comp (finRotate (n j))
        (fun i => ∏ i' : Fin (n j'), (T ⟨j', i'⟩ η - T ⟨j, i⟩ η))]
      exact Finset.prod_congr rfl fun i _ => Equiv.prod_comp (finRotate (n j'))
        (fun i' => T ⟨j', i'⟩ η - T ⟨j, finRotate (n j) i⟩ η))
    have hBN : (B j j' : ℤ) = M * N := by
      simp only [Nat.cast_zero, sub_zero] at hN
      rw [hN] at hs2
      push_cast [hB]
      linarith
    have hN0 : 0 ≤ N := nonneg_of_mul_nonneg_right (hBN ▸ Int.natCast_nonneg _)
      (Nat.cast_pos.2 hM)
    refine ⟨N.toNat, ?_, ?_⟩
    · have : (B j j' : ℤ) = ((M * N.toNat : ℕ) : ℤ) := by
        rw [hBN, Nat.cast_mul, Int.toNat_of_nonneg hN0]
      exact_mod_cast this
    · have hz : N.toNat = 0 ↔ B j j' = 0 := by
        constructor
        · intro h0
          have hN' : N = 0 := by omega
          rw [hN', mul_zero] at hBN
          exact_mod_cast hBN
        · intro h0
          rw [h0, Nat.cast_zero] at hBN
          rcases mul_eq_zero.1 hBN.symm with h1 | h1 <;> omega
      rw [hz]
      simp only [hB, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
      refine ⟨fun h0 he => ?_, fun he i i' => ?_⟩
      · have := h0 ⟨0, hs.pos j⟩ ⟨0, hs.pos j'⟩
        simp only [g, if_neg (hsig _ _)] at this
        exact ((hf0 _ _ (hsig _ _)).1 he).ne' this
      · simp only [g, if_neg (hsig _ _)]
        exact Nat.eq_zero_of_not_pos fun hp => he ((hf0 _ _ (hsig _ _)).2 hp)
  choose! R hR hR0 using hcross
  set R' : Fin K → Fin K → ℕ := fun j j' => if j = j' then 0 else R j j'
  have hR'symm : ∀ j j', R' j j' = R' j' j := by
    intro j j'
    rcases eq_or_ne j j' with rfl | hjj
    · rfl
    simp only [R', if_neg hjj, if_neg hjj.symm]
    refine mul_left_cancel₀ hM.ne' ?_
    rw [← hR j j' hjj, ← hR j' j hjj.symm]
    simp only [hB]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => hgsymm _ _
  refine ⟨∑ j, δc j + ∑ j, ∑ j' ∈ Finset.Ioi j, R' j j', ?_, ?_⟩
  · have hD := hasOrder_prod Finset.univ (a := (0 : ℂ))
      (G := fun i η => ∏ i' ∈ Finset.univ.erase i, (T (e i') η - T (e i) η))
      (m := fun i => ∑ i' ∈ Finset.univ.erase i, (g (e i) (e i') : ℤ)) fun i _ =>
        hasOrder_prod _ fun i' hi' => hg (e.injective.ne (Finset.mem_erase.1 hi').1.symm)
    have htot : ∑ i, ∑ i' ∈ Finset.univ.erase i, g (e i) (e i') =
        M * (∑ j, (n j - 1) + 2 * (∑ j, δc j + ∑ j, ∑ j' ∈ Finset.Ioi j, R' j j')) := by
      have h1 : ∀ i, ∑ i' ∈ Finset.univ.erase i, g (e i) (e i') = ∑ b, g (e i) b := fun i => by
        rw [← Equiv.sum_comp e (g (e i)), Finset.sum_erase]
        exact if_pos rfl
      simp only [h1]
      rw [Equiv.sum_comp e (fun a => ∑ b, g a b), Fintype.sum_sigma]
      have h2 : ∀ j, ∑ i, ∑ b, g ⟨j, i⟩ b = ∑ j', B j j' := fun j => by
        simp only [hB, Fintype.sum_sigma]
        exact Finset.sum_comm
      have h3 : ∀ j j', B j j' =
          (if j = j' then M * (n j - 1 + 2 * δc j) else 0) + M * R' j j' := by
        intro j j'
        rcases eq_or_ne j j' with rfl | hjj
        · simp [R', hδ j]
        · simp [R', hjj, hR j j' hjj]
      simp only [h2, h3, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum]
      rw [sum_sum_symm R' (fun j => if_pos rfl) hR'symm]
      ring
    rw [← htot]
    push_cast
    refine hD.congr (Eventually.of_forall fun η => ?_)
    rw [discr, offDiagProd_mk]
  · simp only [Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
      Finset.mem_Ioi]
    constructor
    · rintro ⟨hc0, hr0⟩
      refine ⟨fun j j' he => by_contra fun hjj => ?_, fun j hj => (hδ0 j).1 (hc0 j) hj⟩
      have hz : R' j j' = 0 := by
        rcases lt_or_gt_of_ne hjj with hlt | hlt
        · exact hr0 j j' hlt
        · rw [hR'symm]
          exact hr0 j' j hlt
      simp only [R', if_neg hjj] at hz
      exact (hR0 j j' hjj).1 hz he
    · rintro ⟨hinj, himm⟩
      refine ⟨fun j => (hδ0 j).2 (himm j), fun j j' hlt => ?_⟩
      simp only [R', if_neg hlt.ne]
      exact (hR0 j j' hlt.ne).2 fun he => hlt.ne (hinj he)

end BorderedFloer.Isotopy.Adjunction
