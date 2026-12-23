/-
The comparison maps of two stretched flat covers converge.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Approx
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.HeightLeaf
import Canon.Lemmas.Surface.FlatCover.Stretched

/-!
# The comparison maps converge

Let `Φ` and `Ψ` stretch two irreducible flat covers `D` and `D'` of one space and act in the same
way on the deck transformations.  Once `Φ ∘ Ψ⁻¹` moves all points by a bounded vertical distance of
`D`, the maps `Φ ^ n ∘ Ψ ^ (-n)` converge for this distance, and the limit of the distances of the
images of two points is a pseudo-distance that `Ψ` scales.

* `FurtherTheorems.PseudoAnosov.IsStretchPair`: the situation.
* `FurtherTheorems.PseudoAnosov.comparison`: the maps `Φ ^ n ∘ Ψ ^ (-n)`.
* `FurtherTheorems.PseudoAnosov.limDist`: the limit of the distances.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {Φ Ψ : X ≃ₜ X} {θ : G ≃* G} {c c' K : ℝ}

/-- A sequence with geometrically decreasing steps has a limit, at a geometric rate. -/
theorem exists_tendsto_of_abs_sub_le {a : ℕ → ℝ} {B c : ℝ} (hc : 1 < c)
    (h : ∀ n m, n ≤ m → |a n - a m| ≤ B / c ^ n) :
    ∃ L, Tendsto a atTop (𝓝 L) ∧ ∀ n, |a n - L| ≤ B / c ^ n := by
  have h0 : Tendsto (fun n => B / c ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hc)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ (fun n m hnm => (Real.dist_eq _ _).trans_le (h n m hnm)) h0)
  exact ⟨L, hL, fun n => le_of_tendsto ((tendsto_const_nhds.sub hL).abs)
    (eventually_atTop.2 ⟨n, h n⟩)⟩

/-- Two irreducible flat covers of one space with stretch maps which act in the same way on the
deck transformations. -/
structure IsStretchPair (D D' : FlatCover G X) (Φ Ψ : X ≃ₜ X) (θ : G ≃* G) (c c' : ℝ) : Prop where
  irreducible : D.IsIrreducible
  irreducible' : D'.IsIrreducible
  one_lt : 1 < c
  one_lt' : 1 < c'
  stretch : D.IsStretch Φ θ c
  stretch_symm : D.IsStretch Φ.symm θ.symm c⁻¹
  stretch' : D'.IsStretch Ψ θ c'
  stretch_symm' : D'.IsStretch Ψ.symm θ.symm c'⁻¹

/-- The maps `Φ ^ n ∘ Ψ ^ (-n)`. -/
def comparison (Φ Ψ : X ≃ₜ X) (n : ℕ) (x : X) : X := Φ^[n] (Ψ.symm^[n] x)

/-- The limit of the vertical distances of the images of two points. -/
noncomputable def limDist (D : FlatCover G X) (Φ Ψ : X ≃ₜ X) (x y : X) : ℝ :=
  limUnder atTop fun n => vdist D (comparison Φ Ψ n x) (comparison Φ Ψ n y)

theorem comparison_succ (n : ℕ) (x : X) :
    comparison Φ Ψ (n + 1) x = Φ^[n] (Φ (Ψ.symm (Ψ.symm^[n] x))) := by
  rw [comparison, Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem comparison_succ' (n : ℕ) (x : X) :
    comparison Φ Ψ (n + 1) x = Φ (comparison Φ Ψ n (Ψ.symm x)) := by
  rw [comparison, Function.iterate_succ_apply', Function.iterate_succ_apply]
  rfl

/-- The limit distance is symmetric. -/
theorem limDist_comm (x y : X) : limDist D Φ Ψ x y = limDist D Φ Ψ y x := by
  simp only [limDist, vdist_comm D (comparison Φ Ψ _ x)]

namespace IsStretchPair

variable (h : IsStretchPair D D' Φ Ψ θ c c')
include h

/-- The two covers play the same role. -/
theorem swap : IsStretchPair D' D Ψ Φ θ c' c :=
  ⟨h.irreducible', h.irreducible, h.one_lt', h.one_lt, h.stretch', h.stretch_symm', h.stretch,
    h.stretch_symm⟩

/-- The inverse maps stretch the covers with the foliations exchanged. -/
theorem rotate : IsStretchPair D.rotate D'.rotate Φ.symm Ψ.symm θ.symm c c' where
  irreducible := h.irreducible.rotate
  irreducible' := h.irreducible'.rotate
  one_lt := h.one_lt
  one_lt' := h.one_lt'
  stretch := inv_inv c ▸ h.stretch_symm.rotate
  stretch_symm := h.stretch.rotate
  stretch' := inv_inv c' ▸ h.stretch_symm'.rotate
  stretch_symm' := h.stretch'.rotate

/-- The comparison maps commute with the deck transformations. -/
theorem comparison_smul (n : ℕ) (γ : G) (x : X) :
    comparison Φ Ψ n (γ • x) = γ • comparison Φ Ψ n x := by
  induction n generalizing γ x with
  | zero => rfl
  | succ n ih => rw [comparison_succ', comparison_succ', h.stretch_symm'.1, ih, h.stretch.1,
      MulEquiv.apply_symm_apply]

variable [PreconnectedSpace X]

/-- The powers of the stretch map divide the vertical distance by those of the factor. -/
theorem vdist_iterate (n : ℕ) (x y : X) :
    vdist D (Φ^[n] x) (Φ^[n] y) = vdist D x y / c ^ n := by
  have hc : 0 < c := one_pos.trans h.one_lt
  have h1 : ∀ x y, vdist D (Φ x) (Φ y) = vdist D x y / c := fun x y => by
    refine le_antisymm ((vdist_stretch_le hc h.stretch x y).trans_eq (inv_mul_eq_div _ _)) ?_
    have := vdist_stretch_le (inv_pos.2 hc) h.stretch_symm (Φ x) (Φ y)
    rwa [Φ.symm_apply_apply, Φ.symm_apply_apply, inv_inv, ← div_le_iff₀' hc] at this
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih, pow_succ,
      div_div]

/-- The comparison maps converge at a geometric rate. -/
theorem vdist_comparison_le (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) {n m : ℕ} (hnm : n ≤ m)
    (x : X) : vdist D (comparison Φ Ψ n x) (comparison Φ Ψ m x) ≤ K * (c / (c - 1)) / c ^ n := by
  have hc := h.one_lt
  have hc0 : 0 < c := one_pos.trans hc
  have hc1 : 0 < c - 1 := sub_pos.2 hc
  have hK0 : 0 ≤ K := (vdist_nonneg D _ _).trans (hK x)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k generalizing n with
  | zero => rw [add_zero, vdist_self]; positivity
  | succ k ih =>
    have h1 : vdist D (comparison Φ Ψ n x) (comparison Φ Ψ (n + 1) x) ≤ K / c ^ n := by
      rw [comparison_succ, comparison, h.vdist_iterate, vdist_comm]
      gcongr
      exact hK _
    have h2 := ih (n := n + 1)
    rw [show n + 1 + k = n + (k + 1) by ring] at h2
    refine ((vdist_triangle D _ _ _).trans (add_le_add h1 h2)).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

/-- The distances of the images of two points converge at a geometric rate. -/
theorem limDist_spec (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) (x y : X) :
    Tendsto (fun n => vdist D (comparison Φ Ψ n x) (comparison Φ Ψ n y)) atTop
      (𝓝 (limDist D Φ Ψ x y)) ∧
    ∀ n, |vdist D (comparison Φ Ψ n x) (comparison Φ Ψ n y) - limDist D Φ Ψ x y| ≤
      2 * (K * (c / (c - 1))) / c ^ n := by
  obtain ⟨L, hL, hb⟩ := exists_tendsto_of_abs_sub_le h.one_lt (B := 2 * (K * (c / (c - 1))))
    (a := fun n => vdist D (comparison Φ Ψ n x) (comparison Φ Ψ n y)) fun n m hnm => by
      have h1 := abs_vdist_sub_le D (comparison Φ Ψ n x) (comparison Φ Ψ n y) (comparison Φ Ψ m y)
      have h2 := abs_vdist_sub_le D (comparison Φ Ψ m y) (comparison Φ Ψ n x) (comparison Φ Ψ m x)
      rw [vdist_comm D (comparison Φ Ψ m y), vdist_comm D (comparison Φ Ψ m y)] at h2
      refine (abs_sub_le _ _ _).trans ((add_le_add (h1.trans (h.vdist_comparison_le hK hnm y))
        (h2.trans (h.vdist_comparison_le hK hnm x))).trans_eq ?_)
      ring
  rw [limDist, hL.limUnder_eq]
  exact ⟨hL, hb⟩

theorem limDist_self (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) (x : X) : limDist D Φ Ψ x x = 0 :=
  tendsto_nhds_unique (h.limDist_spec hK x x).1
    (by simp only [vdist_self]; exact tendsto_const_nhds)

theorem limDist_nonneg (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) (x y : X) :
    0 ≤ limDist D Φ Ψ x y :=
  ge_of_tendsto' (h.limDist_spec hK x y).1 fun _ => vdist_nonneg _ _ _

theorem limDist_triangle (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) (x y z : X) :
    limDist D Φ Ψ x z ≤ limDist D Φ Ψ x y + limDist D Φ Ψ y z :=
  le_of_tendsto_of_tendsto' (h.limDist_spec hK x z).1
    ((h.limDist_spec hK x y).1.add (h.limDist_spec hK y z).1) fun _ => vdist_triangle _ _ _ _

theorem limDist_smul [ContinuousConstSMul G X] (γ : G) (x y : X) :
    limDist D Φ Ψ (γ • x) (γ • y) = limDist D Φ Ψ x y := by
  simp only [limDist, h.comparison_smul, vdist_smul]

/-- The inverse of the second map multiplies the limit distance by the factor of the first. -/
theorem limDist_symm_iterate (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) (n : ℕ) (x y : X) :
    limDist D Φ Ψ (Ψ.symm^[n] x) (Ψ.symm^[n] y) = c ^ n * limDist D Φ Ψ x y := by
  have hc0 : 0 < c := one_pos.trans h.one_lt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    refine tendsto_nhds_unique (h.limDist_spec hK _ _).1 ?_
    have := ((h.limDist_spec hK (Ψ.symm^[n] x) (Ψ.symm^[n] y)).1.comp
      (tendsto_add_atTop_nat 1)).const_mul c
    refine this.congr fun m => ?_
    have h1 := h.vdist_iterate 1 (comparison Φ Ψ m (Ψ.symm (Ψ.symm^[n] x)))
      (comparison Φ Ψ m (Ψ.symm (Ψ.symm^[n] y)))
    simp only [Function.comp_apply, comparison_succ', Function.iterate_one, pow_one] at h1 ⊢
    rw [h1, mul_div_cancel₀ _ hc0.ne']

theorem abs_limDist_sub_vdist_le (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) (x y : X) :
    |vdist D x y - limDist D Φ Ψ x y| ≤ 2 * (K * (c / (c - 1))) := by
  simpa [comparison] using (h.limDist_spec hK x y).2 0

/-- The limit distance is continuous. -/
theorem continuous_limDist (hK : ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K) (x : X) :
    Continuous (limDist D Φ Ψ x) := by
  have h0 : Tendsto (fun n => 2 * (K * (c / (c - 1))) / c ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt h.one_lt)
  have hcont : ∀ n, Continuous fun y => vdist D (comparison Φ Ψ n x) (comparison Φ Ψ n y) :=
    fun n => (continuous_vdist D).comp (continuous_const.prodMk
      ((Φ.continuous.iterate n).comp (Ψ.symm.continuous.iterate n)))
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨n, hn⟩ := (h0.eventually_lt_const hε).exists
  exact ⟨_, hcont n, fun y => hεu (by
    rw [dist_comm, Real.dist_eq]
    exact ((h.limDist_spec hK x y).2 n).trans_lt hn)⟩

end IsStretchPair

end FurtherTheorems.PseudoAnosov
