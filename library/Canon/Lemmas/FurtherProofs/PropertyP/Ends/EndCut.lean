/-
Connections on a framed four-manifold made flat far out on the torus ends.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndNear

/-!
# Cutting connections at torus ends

A connection whose curvature is small on a part of the torus ends is made flat behind this part.
The new curvature is bounded by the old one.

## Main results

* `FurtherProofs.PropertyP.curv_add_smul`: the curvature between two connections.
* `FurtherProofs.PropertyP.IsTorusTime.exists_cut`: the cut connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Gauge.CurvatureEstimates Gauge.RadialGauge FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The curvature between two connections.** -/
theorem curv_add_smul {θ β : Fin 4 → Space 4 → ℍ[ℝ]} {χ : Space 4 → ℝ} {y : Space 4}
    (hθ : ∀ i, DifferentiableAt ℝ (θ i) y) (hβ : ∀ i, DifferentiableAt ℝ (β i) y)
    (hχ : DifferentiableAt ℝ χ y) (i j : Fin 4) :
    curv quaternionBracket (fun i z => θ i z + χ z • β i z) i j y =
      (1 - χ y) • curv quaternionBracket θ i j y +
        χ y • curv quaternionBracket (fun i z => θ i z + β i z) i j y +
        (pd i χ y • β j y - pd j χ y • β i y) - (χ y * (1 - χ y)) • ⁅β i y, β j y⁆ := by
  have h1 : ∀ k l, pd k (fun z => θ l z + χ z • β l z) y =
      pd k (θ l) y + (χ y • pd k (β l) y + pd k χ y • β l y) := fun k l => by
    have h := ((hθ l).hasFDerivAt.add (hχ.hasFDerivAt.smul (hβ l).hasFDerivAt)).fderiv
    exact (DFunLike.congr_fun h (basisVec k)).trans (by simp [pd])
  have h2 : ∀ k l, pd k (fun z => θ l z + β l z) y = pd k (θ l) y + pd k (β l) y := fun k l => by
    have h := ((hθ l).hasFDerivAt.add (hβ l).hasFDerivAt).fderiv
    exact (DFunLike.congr_fun h (basisVec k)).trans (by simp [pd])
  simp only [curv, h1, h2, quaternionBracket_apply, Ring.lie_def, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm]
  module

/-- A change of the time which does not go beyond `c + 2`. -/
def stopTime (c t : ℝ) : ℝ := t - (t - (c + 1)) * Real.smoothTransition (t - (c + 1))

/-- It is smooth. -/
theorem contDiff_stopTime (c : ℝ) : ContDiff ℝ ∞ (stopTime c) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t - (c + 1) := contDiff_id.sub contDiff_const
  exact contDiff_id.sub (h.mul (Real.smoothTransition.contDiff.comp h))

/-- It does not change the time before `c + 1`. -/
theorem stopTime_of_le {c t : ℝ} (h : t ≤ c + 1) : stopTime c t = t := by
  rw [stopTime, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

/-- It stops before `c + 2`. -/
theorem mapsTo_stopTime (c : ℝ) : MapsTo (stopTime c) (Ioi (c - 1)) (Ioo (c - 1) (c + 2)) :=
  fun t ht => by
    rcases le_or_gt t (c + 1) with h | h
    · rw [stopTime_of_le h]
      exact ⟨ht, by linarith⟩
    · have h0 := Real.smoothTransition.nonneg (t - (c + 1))
      have h1 := Real.smoothTransition.le_one (t - (c + 1))
      have h2 : 0 < t - (c + 1) := sub_pos.2 h
      rcases le_or_gt 1 (t - (c + 1)) with h3 | h3
      · rw [stopTime, Real.smoothTransition.one_of_one_le h3]
        constructor <;> linarith
      · rw [stopTime]
        constructor <;> nlinarith

/-- A profile which falls from one to zero between the times `c + 1 / 3` and `c + 2 / 3`. -/
def cutProfile (c : ℝ) (y : Space 4) : ℝ := 1 - Real.smoothTransition (3 * (y 0 - c) - 1)

/-- It is smooth. -/
theorem contDiff_cutProfile (c : ℝ) : ContDiff ℝ ∞ (cutProfile c) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    ((EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).contDiff.sub contDiff_const)).sub contDiff_const))

/-- Its derivatives are bounded. -/
theorem abs_pd_cutProfile_le (c : ℝ) (i : Fin 4) (y : Space 4) : |pd i (cutProfile c) y| ≤ 6 := by
  have h1 : HasFDerivAt (fun z : Space 4 => 3 * (z 0 - c) - 1)
      ((3 : ℝ) • (EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ)) y :=
    (((EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).hasFDerivAt.sub_const c).const_mul 3).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (3 * (y 0 - c) - 1))
      (3 * (y 0 - c) - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h3 : HasFDerivAt (fun z : Space 4 => 1 - Real.smoothTransition (3 * (z 0 - c) - 1)) _ y :=
    (h2.comp_hasFDerivAt (h₂ := Real.smoothTransition) y h1).const_sub 1
  have h4 : pd i (cutProfile c) y =
      -(deriv Real.smoothTransition (3 * (y 0 - c) - 1) * (3 * (basisVec i : Space 4) 0)) :=
    (DFunLike.congr_fun h3.fderiv (basisVec i)).trans (by simp)
  have h5 : |(basisVec i : Space 4) 0| ≤ 1 := by
    rcases eq_or_ne (0 : Fin 4) i with h | h <;> simp [h]
  have h6 := Real.deriv_smoothTransition_le_two (3 * (y 0 - c) - 1)
  have h7 : 0 ≤ deriv Real.smoothTransition (3 * (y 0 - c) - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rw [h4, abs_neg, abs_mul, abs_mul, abs_of_nonneg h7, abs_of_pos three_pos]
  nlinarith [abs_nonneg ((basisVec i : Space 4) 0)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Cutting in the coordinates.** -/
theorem TorusEnd.IsSignedGauge.exists_cut {Φ : TorusEnd e G} {σ : Fin 3 ⊕ G → ℤˣ} {c δ : ℝ}
    {u : Space 4 → ℍ[ℝ]} (hu : Φ.IsSignedGauge q σ (Ioo (c - 1) (c + 2)) u) (hq : ∀ g, q g ≠ 0)
    {a : Fin 4 → Space 4 → ℍ[ℝ]} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab (Ioi (c - 1))))
    (haJ : ∀ i, Φ.IsTwistedOn q (Ioi (c - 1)) (a i))
    (hre : ∀ i, ∀ y ∈ slab (Ioi (c - 1)), (a i y).re = 0)
    (hδ : ∀ y ∈ slab (Ioo (c - 1) (c + 2)), ∀ i, ‖transformed u (a i) (basisVec i) y‖ ≤ δ) :
    ∃ b : Fin 4 → Space 4 → ℍ[ℝ], (∀ i, ContDiffOn ℝ ∞ (b i) (slab (Ioi (c - 1)))) ∧
      (∀ i, Φ.IsTwistedOn q (Ioi (c - 1)) (b i)) ∧
      (∀ i, ∀ y ∈ slab (Ioi (c - 1)), (b i y).re = 0) ∧
      (∀ i, ∀ y : Space 4, y 0 ≤ c + 1 / 3 → b i y = a i y) ∧
      (∀ y : Space 4, c + 2 / 3 < y 0 → ∀ i j, curv quaternionBracket b i j y = 0) ∧
      ∀ y : Space 4, c - 1 < y 0 → y 0 < c + 1 → ∀ i j, ‖curv quaternionBracket b i j y‖ ≤
        ‖curv quaternionBracket a i j y‖ + 12 * δ + 2 * δ ^ 2 := by
  set v : Space 4 → ℍ[ℝ] := fun y => u (y + (stopTime c (y 0) - y 0) • basisVec 0) with hv
  have hvJ : Φ.IsSignedGauge q σ (Ioi (c - 1)) v :=
    hu.comp_time (contDiff_stopTime c) (mapsTo_stopTime c)
  have hS := isOpen_slab (isOpen_Ioi (a := c - 1))
  have hθ := fun i => contDiffOn_flatForm hS hvJ.contDiffOn hvJ.norm_eq_one i
  have hθJ := fun i => hvJ.isTwistedOn_flatForm isOpen_Ioi hq i
  have hχs := contDiff_cutProfile c
  have hχa : ∀ y s : Space 4, s 0 = 0 → cutProfile c (y + s) = cutProfile c y := fun y s hs => by
    simp [cutProfile, hs]
  refine ⟨fun i z => flatForm v i z + cutProfile c z • (a i z - flatForm v i z), fun i =>
    (hθ i).add (hχs.contDiffOn.smul ((ha i).sub (hθ i))), fun i => ⟨fun y hy n => ?_,
      fun g y hy => ?_⟩, fun i y hy => ?_, fun i y hy => ?_, fun y hy i j => ?_,
      fun y hy hy' i j => ?_⟩
  · dsimp only
    rw [hχa _ _ (torusPoint_apply_zero _), (hθJ i).isSlicePeriodic y hy n,
      (haJ i).isSlicePeriodic y hy n]
  · dsimp only
    rw [hχa _ _ (torusPoint_apply_zero _), (hθJ i).add_step g y hy, (haJ i).add_step g y hy]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
  · simp [hre i y hy, re_flatForm hS hvJ.contDiffOn hvJ.norm_eq_one i hy]
  · have h1 : cutProfile c y = 1 := by
      rw [cutProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    simp [h1]
  · have hy1 : y ∈ slab (Ioi (c - 1)) := by
      show c - 1 < y 0
      linarith
    have h1 : cutProfile c =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_slab isOpen_Ioi).mem_nhds (show y ∈ slab (Ioi (c + 2 / 3)) from hy)]
        with z hz
      have hz' : c + 2 / 3 < z 0 := hz
      rw [cutProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    have h2 : ∀ k, pd k (cutProfile c) y = 0 := fun k => by
      rw [pd, h1.fderiv_eq]
      simp
    rw [curv_add_smul (fun i => differentiableAt_of_contDiffOn hS (hθ i) hy1)
      (fun i => differentiableAt_of_contDiffOn hS ((ha i).sub (hθ i)) hy1)
      (hχs.differentiable (by simp) y), h2, h2, h1.eq_of_nhds,
      curv_flatForm hS hvJ.contDiffOn hvJ.norm_eq_one i j hy1]
    simp
  · have hy1 : y ∈ slab (Ioi (c - 1)) := hy
    have hyJ : y ∈ slab (Ioo (c - 1) (c + 2)) := ⟨hy, by linarith⟩
    have hSJ := isOpen_slab (isOpen_Ioo (a := c - 1) (b := c + 2))
    have hvu : v =ᶠ[𝓝 y] u := by
      filter_upwards [(isOpen_slab isOpen_Iio).mem_nhds (show y ∈ slab (Iio (c + 1)) from hy')]
        with z hz
      have hz' : z 0 < c + 1 := hz
      rw [hv]
      simp [stopTime_of_le hz'.le]
    have hβ : ∀ k, ‖a k y - flatForm v k y‖ ≤ δ := fun k => by
      have hu1 := hu.norm_eq_one y hyJ
      have hu0 : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
      have h1 : HasFDerivAt (fun z => (u z)⁻¹) _ y := (hasFDerivAt_inv' (𝕜 := ℝ) hu0).comp y
        (differentiableAt_of_contDiffOn hSJ hu.contDiffOn hyJ).hasFDerivAt
      have h2 : (fun z => (v z)⁻¹) =ᶠ[𝓝 y] fun z => (u z)⁻¹ := hvu.fun_comp Inv.inv
      have h3 : a k y - flatForm v k y =
          u y * transformed u (a k) (basisVec k) y * (u y)⁻¹ := by
        rw [flatForm, h2.fderiv_eq, h1.fderiv, hvu.eq_of_nhds, transformed,
          star_eq_inv_of_norm hu1]
        simp [mul_add, add_mul, mul_assoc, hu0]
      rw [h3, norm_mul, norm_mul, norm_inv, hu1, inv_one, one_mul, mul_one]
      exact hδ y hyJ k
    have h1 : (fun k z => flatForm v k z + (a k z - flatForm v k z)) = a := by
      funext k z
      abel
    have hχ0 : 0 ≤ cutProfile c y := sub_nonneg.2 (Real.smoothTransition.le_one _)
    have hχ1 : cutProfile c y ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hβ 0)
    rw [curv_add_smul (fun i => differentiableAt_of_contDiffOn hS (hθ i) hy1)
      (fun i => differentiableAt_of_contDiffOn hS ((ha i).sub (hθ i)) hy1)
      (hχs.differentiable (by simp) y), h1,
      curv_flatForm hS hvJ.contDiffOn hvJ.norm_eq_one i j hy1, smul_zero, zero_add]
    have h2 : ‖cutProfile c y • curv quaternionBracket a i j y‖ ≤
        ‖curv quaternionBracket a i j y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hχ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hχ1
    have h3 : ∀ k l, ‖pd k (cutProfile c) y • (a l y - flatForm v l y)‖ ≤ 6 * δ := fun k l => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_pd_cutProfile_le c k y) (hβ l) (norm_nonneg _) (by norm_num)
    have h4 : ‖(cutProfile c y * (1 - cutProfile c y)) •
        ⁅a i y - flatForm v i y, a j y - flatForm v j y⁆‖ ≤ 2 * δ ^ 2 := by
      have h5 : 0 ≤ cutProfile c y * (1 - cutProfile c y) :=
        mul_nonneg hχ0 (sub_nonneg.2 hχ1)
      have h6 : cutProfile c y * (1 - cutProfile c y) ≤ 1 := by nlinarith
      have h7 : ‖⁅a i y - flatForm v i y, a j y - flatForm v j y⁆‖ ≤ 2 * δ ^ 2 := by
        rw [Ring.lie_def]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        nlinarith [mul_le_mul (hβ i) (hβ j) (norm_nonneg _) hδ0]
      rw [norm_smul, Real.norm_of_nonneg h5]
      exact (mul_le_of_le_one_left (norm_nonneg _) h6).trans h7
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) h4)
    linarith [norm_sub_le (pd i (cutProfile c) y • (a j y - flatForm v j y))
      (pd j (cutProfile c) y • (a i y - flatForm v i y)), h3 i j, h3 j i]

/-- **Cutting a connection at the torus ends.**  A connection whose curvature is small on the part
of the ends with times between `c - 1` and `c + 2` is changed behind the time `c` so that it is flat
behind the time `c + 1`. -/
theorem IsTorusTime.exists_cut [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G} (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hq : HasNoInvariants q) :
    ∃ m > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (c ρ : ℝ), IsConnection I q A → 1 ≤ c → ρ ≤ m →
      (∀ x, τ x ∈ Ioo (c - 1) (c + 2) → √(energyDensity he A x) ≤ ρ) →
      ∃ A' : Fin 4 → M → ℍ[ℝ], IsConnection I q A' ∧ (∀ x, τ x ≤ c → ∀ i, A' i x = A i x) ∧
        (∀ x, c ≤ τ x → √(energyDensity he A' x) ≤ C * ρ) ∧
        ∀ x, c + 1 ≤ τ x → energyDensity he A' x = 0 := by
  cases nonempty_fintype κ
  have hq0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one g])
  choose m hm C hC using fun k => (Φ k).exists_isSignedGauge ht hq he
  obtain ⟨m', hm', hmk⟩ := Pi.exists_forall_pos_add_lt hm
  set S : ℝ := ∑ k, |C k|
  have hS0 : 0 ≤ S := by positivity
  set K : ℝ := 2 + 12 * S + 2 * S ^ 2 * m'
  refine ⟨m', hm', 4 * K, fun A c ρ hA hc hρm hρ => ?_⟩
  have hJ0 : Ioo (c - 1) (c + 2) ⊆ Ioi 0 := fun t ht => by
    show 0 < t
    linarith [ht.1]
  have hJ1 : Ioi (c - 1) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith)
  have hρk : ∀ k, ∀ y ∈ slab (Ioo (c - 1) (c + 2)), √(energyDensity he A ((Φ k).coord y)) ≤ ρ :=
    fun k y hy => hρ _ (by rw [h.apply_coord k (hJ0 hy)]; exact hy)
  choose σ u hu hub using fun k => hC k A _ hA isOpen_Ioo ordConnected_Ioo hJ0 fun y hy => by
    have h1 := hρk k y hy
    have h3 := hmk k
    linarith
  have hρ0 : ∀ k : κ, 0 ≤ ρ := fun k => (Real.sqrt_nonneg _).trans (hρk k (c • basisVec 0) (by
    show (c • basisVec 0 : Space 4) 0 ∈ Ioo (c - 1) (c + 2)
    simp))
  have hδ : ∀ k, ∀ y ∈ slab (Ioo (c - 1) (c + 2)), ∀ i,
      ‖transformed (u k) ((Φ k).form he A i) (basisVec i) y‖ ≤ S * ρ := fun k y hy i =>
    (hub k y hy ρ (fun z hz => hρk k z (show z 0 ∈ Ioo (c - 1) (c + 2) from hz ▸ hy)) i).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))) (hρ0 k))
  choose b hb1 hb2 hb3 hb4 hb5 hb6 using fun k => (hu k).exists_cut hq0
    (fun i => ((Φ k).contDiffOn_form (he := he) (fun i => (hA i).1) i).mono fun y hy => hJ1 hy)
    (fun i => ⟨(Φ k).isSlicePeriodic_form hJ1 i,
      fun g y hy => ((Φ k).isTwistedTranslation_form ht hA hJ1 g).apply_add i y hy⟩)
    (fun i y _ => (Φ k).re_form (fun i => (hA i).2.1) i y) (hδ k)
  obtain ⟨B, h1, h2, h3, h4⟩ := h.exists_form ht he (J := fun _ => Ioi (c - 1))
    (fun _ => ⟨isOpen_Ioi, hJ1⟩) hb1 hb2 hb3 (fun i => (hA i).2.2) fun i => (hA i).2.1
  have hmem : ∀ x, c - 1 < τ x → ∃ k, ∃ y ∈ slab (Ioi (c - 1)), y 0 = τ x ∧ (Φ k).coord y = x :=
    fun x hx => by
      obtain ⟨k, y, hy, hyx⟩ := h.exists_coord_eq (x := x) (by linarith)
      exact ⟨k, y, by show c - 1 < y 0; rwa [hy], hy, hyx⟩
  have hB : ∀ x, τ x ≤ c + 1 / 3 → ∀ i, B i x = A i x := fun x hx i => by
    rcases le_or_gt (τ x) (c - 1) with hx' | hx'
    · refine h4 x (fun k ⟨y, hy, hyx⟩ => ?_) i
      rw [← hyx, h.apply_coord k (hJ1 hy)] at hx'
      exact not_lt.2 hx' hy
    · obtain ⟨k, y, hy, hy0, rfl⟩ := hmem x hx'
      rw [(Φ k).apply_coord_eq_sum (he := he) (A := B) (hJ1 hy),
        (Φ k).apply_coord_eq_sum (he := he) (A := A) (hJ1 hy)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(h3 k y hy j).1, hb4 k j y (hy0 ▸ hx)]
  have hBc : IsConnection I q B := fun i => ⟨fun x => by
    rcases lt_or_ge (τ x) (c + 1 / 3) with hx | hx
    · refine ((hA i).1 x).congr_of_eventuallyEq ?_
      filter_upwards [h.contMDiff.continuous.continuousAt.eventually_lt_const hx] with z hz
      exact hB z hz.le i
    · obtain ⟨k, y, hy, -, rfl⟩ := hmem x (by linarith)
      exact (h3 k y hy i).2, h2 i, h1 i⟩
  have hcurv : ∀ k, ∀ y ∈ slab (Ioi (c - 1)), ∀ i j,
      curv quaternionBracket ((Φ k).form he B) i j y = curv quaternionBracket (b k) i j y :=
    fun k y hy i j => by
      have h5 : ∀ i, (Φ k).form he B i =ᶠ[𝓝 y] b k i := fun i =>
        Filter.eventually_of_mem ((isOpen_slab isOpen_Ioi).mem_nhds hy) fun z hz => (h3 k z hz i).1
      simp only [curv, pd, (h5 _).fderiv_eq, (h5 _).eq_of_nhds]
  have hen : ∀ k, ∀ y ∈ slab (Ioi (c - 1)), 2 * energyDensity he B ((Φ k).coord y) =
      ∑ I : Fin 2 → Fin 4, ‖curv quaternionBracket (b k) (I 0) (I 1) y‖ ^ 2 := fun k y hy => by
    rw [← (Φ k).covNormSq_form (fun i => (hBc i).1) (hJ1 hy)]
    exact Finset.sum_congr rfl fun I _ => by rw [← hcurv k y hy]; rfl
  have hflat : ∀ x, c + 1 ≤ τ x → energyDensity he B x = 0 := fun x hx => by
    obtain ⟨k, y, hy, hy0, rfl⟩ := hmem x (by linarith)
    have h5 := hen k y hy
    rw [Finset.sum_eq_zero fun I _ => by
      rw [hb5 k y (by rw [hy0]; linarith), norm_zero, zero_pow two_ne_zero]] at h5
    linarith
  refine ⟨B, hBc, fun x hx i => hB x (by linarith) i, fun x hx => ?_, hflat⟩
  obtain ⟨k, y, hy, hy0, rfl⟩ := hmem x (by linarith)
  have hK0 : 0 ≤ K := by positivity
  have hρ0' := hρ0 k
  rcases le_or_gt (c + 1) (y 0) with hy1 | hy1
  · rw [hflat _ (hy0 ▸ hy1), Real.sqrt_zero]
    positivity
  · have h5 : ∀ i j, ‖curv quaternionBracket (b k) i j y‖ ≤ K * ρ := fun i j => by
      refine (hb6 k y hy hy1 i j).trans ?_
      have h6 := (Φ k).norm_curv_form_le (he := he) hA (hJ1 hy)
        (hρk k y ⟨hy, by linarith⟩) i j
      have h7 : (S * ρ) ^ 2 ≤ S ^ 2 * m' * ρ := by
        rw [mul_pow, mul_assoc, sq ρ]
        gcongr
      have h8 : K * ρ = 2 * ρ + 12 * (S * ρ) + 2 * (S ^ 2 * m' * ρ) := by ring
      linarith
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h6 := hen k y hy
    have h7 : ∑ I : Fin 2 → Fin 4, ‖curv quaternionBracket (b k) (I 0) (I 1) y‖ ^ 2 ≤
        16 * (K * ρ) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ ((K * ρ) ^ 2) fun I _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h5 _ _) 2).trans_eq ?_
      simp
    nlinarith [sq_nonneg (K * ρ)]

end FurtherProofs.PropertyP
