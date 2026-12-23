/-
The limits of the first singular vectors along a flow.
-/
import Canon.Lemmas.FurtherNotions.Anosov.CodedFlow
import Canon.Lemmas.FurtherNotions.Anosov.CompoundGap

/-!
# The limit flag of a representation with singular value gaps

A group acts on a space with a flow, with a compact set whose translates cover the space, and on a
Euclidean space by matrices whose singular values separate exponentially along the flow.  The spans
of the first left singular vectors of the elements that follow a flow line converge.  The limits
depend continuously on the line, do not change along it, are the same for lines that stay close to
each other, and are carried to each other by the matrices.

## Main definitions

* `FurtherNotions.Anosov.GappedFlow Γ X m`: the data.
* `FurtherNotions.Anosov.GappedFlow.rev`: the same data with the flow reversed.
* `FurtherNotions.Anosov.GappedFlow.limProj`: the orthogonal projections to the limits.

## Main results

* `FurtherNotions.Anosov.GappedFlow.exists_norm_limProj_sub_le_of_isCompact`
* `FurtherNotions.Anosov.GappedFlow.limProj_flow`
* `FurtherNotions.Anosov.GappedFlow.one_sub_limProj_mul`
* `FurtherNotions.Anosov.GappedFlow.continuous_limProj`
-/

open Matrix Module FockGoncharov Filter Topology
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov

/-- A flow with matrices whose singular values separate exponentially along it. -/
structure GappedFlow (Γ X : Type*) [Group Γ] [TopologicalSpace X] (m : ℕ) extends
    CodedFlow Γ X m where
  /-- The rate of the separation. -/
  rate : ℝ
  rate_pos : 0 < rate
  exists_ratio_core_le : ∃ C, ∀ x ∈ core, ∀ t, 0 ≤ t → ∀ γ, flow t x ∈ toCocompactFlow.tile γ →
    ∀ p, p + 1 < m → ratio (mat γ) p ≤ C * Real.exp (-rate * t)

section Matrices

variable {m p : ℕ}

theorem topProj_zero (A : GL (Fin m) ℝ) : topProj A 0 = 0 := by
  simp [topProj, coordProj]

theorem topProj_of_le (A : GL (Fin m) ℝ) (hp : m ≤ p) : topProj A p = 1 := by
  have h : coordProj m p = 1 := by
    rw [coordProj, ← diagonal_one]
    congr 1
    ext i
    exact if_pos (i.2.trans_le hp)
  rw [topProj, h, mul_one, Unitary.mul_star_self_of_mem (leftFrame A).2]

/-- Multiplication on the left changes the quotient of two singular values by a bounded factor. -/
theorem ratio_mul_le (B A : GL (Fin m) ℝ) (hp : p < m) :
    ratio (B * A) p ≤ ‖B.val‖ * ‖B⁻¹.val‖ * ratio A p := by
  have h1 : singularValue (B * A).val (p + 1) ≤ ‖B.val‖ * singularValue A.val (p + 1) := by
    rw [Units.val_mul]
    exact singularValue_mul_le' _ _ _
  have h2 : singularValue A.val p ≤ ‖B⁻¹.val‖ * singularValue (B * A).val p := by
    have := singularValue_mul_le' (B * A).val B⁻¹.val p
    rwa [← Units.val_mul, inv_mul_cancel_left] at this
  have h3 : 0 ≤ singularValue A.val (p + 1) := (toEuclideanLin A.val).singularValues_nonneg _
  rw [ratio, ratio, div_le_iff₀ (singularValue_pos _ hp), mul_div_assoc', div_mul_eq_mul_div,
    le_div_iff₀ (singularValue_pos _ hp)]
  calc _ ≤ ‖B.val‖ * singularValue A.val (p + 1) *
        (‖B⁻¹.val‖ * singularValue (B * A).val p) :=
        mul_le_mul h1 h2 (singularValue_pos _ hp).le (by positivity)
    _ = _ := by ring

/-- Multiplication on the right changes the quotient of two singular values by a bounded factor. -/
theorem ratio_mul_le' (A B : GL (Fin m) ℝ) (hp : p < m) :
    ratio (A * B) p ≤ ‖B.val‖ * ‖B⁻¹.val‖ * ratio A p := by
  have h1 : singularValue (A * B).val (p + 1) ≤ singularValue A.val (p + 1) * ‖B.val‖ :=
    singularValue_mul_le _ _ _
  have h2 : singularValue A.val p ≤ singularValue (A * B).val p * ‖B⁻¹.val‖ := by
    have := singularValue_mul_le (A * B).val B⁻¹ p
    rwa [← Units.val_mul, mul_inv_cancel_right] at this
  have h3 : 0 ≤ singularValue A.val (p + 1) := (toEuclideanLin A.val).singularValues_nonneg _
  rw [ratio, ratio, div_le_iff₀ (singularValue_pos _ hp), mul_div_assoc', div_mul_eq_mul_div,
    le_div_iff₀ (singularValue_pos _ hp)]
  calc _ ≤ singularValue A.val (p + 1) * ‖B.val‖ *
        (singularValue (A * B).val p * ‖B⁻¹.val‖) :=
        mul_le_mul h1 h2 (singularValue_pos _ hp).le (by positivity)
    _ = _ := by ring

/-- The gaps of a matrix are those of its inverse in the opposite order. -/
theorem ratio_le_ratio_inv (A : GL (Fin m) ℝ) {k : ℕ} (h : p + k + 2 = m) :
    ratio A p ≤ ratio A⁻¹ k := by
  have h1 := inv_singularValue_le A (k := k + 1) (l := p) (by omega)
  have h2 := singularValue_inv_le A (k := k) (l := p + 1) (by omega)
  have h3 := singularValue_pos A (k := p) (by omega)
  have h4 := singularValue_pos A (k := p + 1) (by omega)
  have h5 := singularValue_pos A⁻¹ (k := k) (by omega)
  rw [ratio, ratio, div_le_div_iff₀ h3 h5]
  exact ((le_inv_mul_iff₀ h4).1 (by rwa [mul_one])).trans ((inv_le_iff_one_le_mul₀ h3).1 h1)

end Matrices

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ} (D : GappedFlow Γ X m)

namespace GappedFlow

/-- The singular values separate exponentially along the flow lines that start in a translate of the
core. -/
theorem exists_ratio_le (δ : Γ) : ∃ C, 0 ≤ C ∧ ∀ x ∈ D.tile δ, ∀ t, 0 ≤ t → ∀ γ,
    D.flow t x ∈ D.tile γ → ∀ p, p + 1 < m → ratio (D.mat γ) p ≤ C * Real.exp (-D.rate * t) := by
  obtain ⟨C, hC⟩ := D.exists_ratio_core_le
  refine ⟨‖(D.mat δ).val‖ * ‖(D.mat δ)⁻¹.val‖ * max C 0, by positivity,
    fun x hx t ht γ hγ p hp => ?_⟩
  have h1 := hC _ hx t ht (δ⁻¹ * γ) (by rwa [← D.symm_flow, D.symm_mem_tile]) p hp
  have h2 := ratio_mul_le (D.mat δ) (D.mat (δ⁻¹ * γ)) (p := p) (by omega)
  rw [← map_mul, mul_inv_cancel_left] at h2
  refine h2.trans ?_
  rw [mul_assoc (_ * _) (max C 0)]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.exp_pos _).le)) (by positivity)

/-- The same data with the flow reversed. -/
def rev : GappedFlow Γ X m where
  toCocompactFlow := D.toCocompactFlow.rev
  mat := D.mat
  rate := D.rate
  rate_pos := D.rate_pos
  exists_ratio_core_le := by
    obtain ⟨C, hC⟩ := D.exists_ratio_core_le
    refine ⟨C, fun x hx t ht γ hγ p hp => ?_⟩
    refine (ratio_le_ratio_inv (D.mat γ) (k := m - (p + 2)) (by omega)).trans ?_
    rw [← map_inv]
    refine hC _ hγ t ht γ⁻¹ ?_ _ (by omega)
    have h : D.flow t ((D.hol γ).symm (D.flow (-t) x)) = (D.hol γ).symm x := by
      rw [← D.symm_flow, ← D.flow.map_add, add_neg_cancel, D.flow.map_zero_apply]
    show D.flow t ((D.hol γ).symm (D.flow (-t) x)) ∈ D.tile γ⁻¹
    rw [h, ← mul_one γ⁻¹, D.symm_mem_tile, D.mem_tile_one]
    exact hx

/-- The elements between the translates that a flow line meets within time `T` are bounded. -/
theorem exists_bound (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ x t t', t ≤ t' → t' ≤ t + T → ∀ γ γ',
    D.flow t x ∈ D.tile γ → D.flow t' x ∈ D.tile γ' →
      ‖(D.mat (γ⁻¹ * γ')).val‖ * ‖(D.mat (γ⁻¹ * γ'))⁻¹.val‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((D.finite_setOf_flow_mem T).image fun γ =>
    ‖(D.mat γ).val‖ * ‖(D.mat γ)⁻¹.val‖).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x t t' h h' γ γ' hγ hγ' => le_max_of_le_left (hM
    ⟨_, ⟨_, hγ, t' - t, ⟨by linarith, by linarith⟩, ?_⟩, rfl⟩)⟩
  rwa [← D.symm_flow, ← D.flow.map_add, sub_add_cancel, D.symm_mem_tile]

/-- The first singular vectors move by little between matrices with large gaps that differ by a
bounded factor. -/
theorem norm_topProj_sub_le {γ γ' : Γ} {M a b : ℝ}
    (hM : ‖(D.mat (γ⁻¹ * γ')).val‖ * ‖(D.mat (γ⁻¹ * γ'))⁻¹.val‖ ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ : ∀ p, p + 1 < m → ratio (D.mat γ) p ≤ a) (hγ' : ∀ p, p + 1 < m → ratio (D.mat γ') p ≤ b)
    (p : ℕ) : ‖topProj (D.mat γ') p - topProj (D.mat γ) p‖ ≤ M * (a + b) := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ _).trans hM
  rcases p with _ | p
  · rw [topProj_zero, topProj_zero, sub_self, norm_zero]
    positivity
  by_cases hp : p + 1 < m
  · have h1 := norm_topProj_sub_topProj_le (D.mat γ) (D.mat (γ⁻¹ * γ')) (p := p) (by omega)
    rw [← map_mul, mul_inv_cancel_left] at h1
    exact h1.trans (mul_le_mul hM (add_le_add (hγ p hp) (hγ' p hp))
      (add_nonneg (ratio_nonneg _ _) (ratio_nonneg _ _)) hM0)
  · rw [topProj_of_le _ (by omega), topProj_of_le _ (by omega), sub_self, norm_zero]
    positivity

/-- The first singular vectors move exponentially little along the flow. -/
theorem exists_norm_topProj_sub_le (T : ℝ) (δ : Γ) : ∃ C, 0 ≤ C ∧ ∀ p, ∀ x ∈ D.tile δ,
    ∀ t t', 0 ≤ t → t ≤ t' → t' ≤ t + T → ∀ γ γ', D.flow t x ∈ D.tile γ →
      D.flow t' x ∈ D.tile γ' →
        ‖topProj (D.mat γ') p - topProj (D.mat γ) p‖ ≤ C * Real.exp (-D.rate * t) := by
  obtain ⟨M, hM0, hM⟩ := D.exists_bound T
  obtain ⟨C, hC0, hC⟩ := D.exists_ratio_le δ
  refine ⟨M * (C + C), by positivity, fun p x hx t t' ht h h' γ γ' hγ hγ' => ?_⟩
  have h4 : Real.exp (-D.rate * t') ≤ Real.exp (-D.rate * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h (neg_nonpos.2 D.rate_pos.le))
  refine (D.norm_topProj_sub_le (hM x t t' h h' γ γ' hγ hγ') (by positivity) (by positivity)
    (hC x hx t ht γ hγ) (fun p hp => (hC x hx t' (ht.trans h) γ' hγ' p hp).trans
      (mul_le_mul_of_nonneg_left h4 hC0)) p).trans_eq (by ring)

/-- Some translate of the core contains the point after time `n`. -/
noncomputable def code (x : X) (n : ℕ) : Γ :=
  (D.exists_mem_tile (D.flow n x)).choose

theorem code_mem (x : X) (n : ℕ) : D.flow n x ∈ D.tile (D.code x n) :=
  (D.exists_mem_tile (D.flow n x)).choose_spec

/-- The limit of the projections to the first `p` singular vectors along the flow. -/
noncomputable def limProj (p : ℕ) (x : X) : Matrix (Fin m) (Fin m) ℝ :=
  limUnder atTop fun n => topProj (D.mat (D.code x n)) p

/-- The projections converge exponentially fast. -/
theorem exists_norm_limProj_sub_le (δ : Γ) : ∃ C, 0 ≤ C ∧ ∀ p, ∀ x ∈ D.tile δ,
    ∀ t, 0 ≤ t → ∀ γ, D.flow t x ∈ D.tile γ →
      ‖D.limProj p x - topProj (D.mat γ) p‖ ≤ C * Real.exp (-D.rate * t) := by
  obtain ⟨C, hC0, hC⟩ := D.exists_norm_topProj_sub_le 1 δ
  set r := Real.exp (-D.rate) with hr
  have hr1 : r < 1 := by simpa [hr] using D.rate_pos
  have hrn : ∀ n : ℕ, Real.exp (-D.rate * n) = r ^ n := fun n => by
    rw [hr, ← Real.exp_nat_mul, mul_comm]
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  refine ⟨C * (1 + 1 / (1 - r)) * Real.exp D.rate, by positivity, fun p x hx t ht γ hγ => ?_⟩
  set P : ℕ → Matrix (Fin m) (Fin m) ℝ := fun n => topProj (D.mat (D.code x n)) p
  have hP : ∀ n, dist (P n) (P (n + 1)) ≤ C * r ^ n := fun n => by
    rw [dist_comm, dist_eq_norm, ← hrn]
    exact hC p x hx n (n + 1 : ℕ) n.cast_nonneg (by simp) (by simp) _ _ (D.code_mem x n)
      (D.code_mem x (n + 1))
  have hlim : Tendsto P atTop (𝓝 (D.limProj p x)) :=
    (cauchySeq_of_le_geometric r C hr1 hP).tendsto_limUnder
  set n := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht
  have hn' : t ≤ n + 1 := (Nat.lt_floor_add_one t).le
  have h1 := dist_le_of_le_geometric_of_tendsto r C hr1 hP hlim n
  have h2 := hC p x hx n t n.cast_nonneg hn hn' _ _ (D.code_mem x n) hγ
  rw [hrn] at h2
  have h3 : r ^ n ≤ Real.exp D.rate * Real.exp (-D.rate * t) := by
    rw [← hrn, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [D.rate_pos])
  rw [← dist_eq_norm, dist_comm] at h2
  rw [← dist_eq_norm]
  calc dist (D.limProj p x) (topProj (D.mat γ) p) ≤ dist (D.limProj p x) (P n) +
        dist (P n) (topProj (D.mat γ) p) := dist_triangle _ _ _
    _ ≤ C * r ^ n / (1 - r) + C * r ^ n := add_le_add (by rwa [dist_comm]) h2
    _ = C * (1 + 1 / (1 - r)) * r ^ n := by ring
    _ ≤ _ := by rw [mul_assoc _ (Real.exp D.rate)]; gcongr

theorem tendsto_exp (C : ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => C * Real.exp (-D.rate * t n)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos D.rate_pos))).comp ht).const_mul C
  rwa [mul_zero] at h

theorem tendsto_exp_mul (C : ℝ) :
    Tendsto (fun n : ℕ => C * Real.exp (-D.rate * n)) atTop (𝓝 0) :=
  D.tendsto_exp C tendsto_natCast_atTop_atTop

/-- The projections along any coding of the flow line converge. -/
theorem tendsto_topProj (p : ℕ) {x : X} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {γ : ℕ → Γ}
    (hγ : ∀ n, D.flow (t n) x ∈ D.tile (γ n)) :
    Tendsto (fun n => topProj (D.mat (γ n)) p) atTop (𝓝 (D.limProj p x)) := by
  obtain ⟨δ, hδ⟩ := D.exists_mem_tile x
  obtain ⟨C, -, hC⟩ := D.exists_norm_limProj_sub_le δ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (D.tendsto_exp C ht)
  filter_upwards [ht.eventually_ge_atTop 0] with n hn
  rw [norm_sub_rev]
  exact hC p x hδ (t n) hn _ (hγ n)

theorem tendsto_topProj_code (p : ℕ) (x : X) :
    Tendsto (fun n => topProj (D.mat (D.code x n)) p) atTop (𝓝 (D.limProj p x)) :=
  D.tendsto_topProj p tendsto_natCast_atTop_atTop (D.code_mem x)

theorem star_limProj (p : ℕ) (x : X) : star (D.limProj p x) = D.limProj p x :=
  tendsto_nhds_unique ((D.tendsto_topProj_code p x).star.congr fun _ => star_topProj _ _)
    (D.tendsto_topProj_code p x)

theorem limProj_mul_limProj {p q : ℕ} (h : p ≤ q) (x : X) :
    D.limProj q x * D.limProj p x = D.limProj p x :=
  tendsto_nhds_unique (((D.tendsto_topProj_code q x).mul (D.tendsto_topProj_code p x)).congr
    fun _ => topProj_mul_topProj _ h) (D.tendsto_topProj_code p x)

theorem trace_limProj {p : ℕ} (hp : p ≤ m) (x : X) : (D.limProj p x).trace = p :=
  tendsto_nhds_unique (((continuous_id.matrix_trace).tendsto _).comp (D.tendsto_topProj_code p x))
    (tendsto_const_nhds.congr fun _ => (trace_topProj _ hp).symm)

theorem limProj_zero (x : X) : D.limProj 0 x = 0 :=
  tendsto_nhds_unique (D.tendsto_topProj_code 0 x)
    (tendsto_const_nhds.congr fun _ => (topProj_zero _).symm)

theorem limProj_of_le {p : ℕ} (hp : m ≤ p) (x : X) : D.limProj p x = 1 :=
  tendsto_nhds_unique (D.tendsto_topProj_code p x)
    (tendsto_const_nhds.congr fun _ => (topProj_of_le _ hp).symm)

/-- The projections converge exponentially fast along all elements that follow the flow line within
a compact set. -/
theorem exists_norm_limProj_sub_le_of_isCompact {K L : Set X} (hK : IsCompact K)
    (hL : IsCompact L) : ∃ C, 0 ≤ C ∧ ∀ p, ∀ x ∈ K, ∀ t, 0 ≤ t → ∀ γ,
      (D.hol γ).symm (D.flow t x) ∈ L →
        ‖D.limProj p x - topProj (D.mat γ) p‖ ≤ C * Real.exp (-D.rate * t) ∧
          ∀ q, q + 1 < m → ratio (D.mat γ) q ≤ C * Real.exp (-D.rate * t) := by
  obtain ⟨s, hs⟩ := D.exists_finset_cover hK
  obtain ⟨u, hu⟩ := D.exists_finset_cover hL
  choose C₁ hC₁ h1 using D.exists_norm_limProj_sub_le
  choose C₂ hC₂ h2 using D.exists_ratio_le
  set M : Γ → ℝ := fun β => ‖(D.mat β).val‖ * ‖(D.mat β)⁻¹.val‖ with hM
  have hM0 : ∀ β, 0 ≤ M β := fun β => by positivity
  set a := ∑ δ ∈ s, C₁ δ
  set b := ∑ δ ∈ s, C₂ δ
  set c := ∑ β ∈ u, M β
  have ha : 0 ≤ a := Finset.sum_nonneg fun δ _ => hC₁ δ
  have hb : 0 ≤ b := Finset.sum_nonneg fun δ _ => hC₂ δ
  have hc : 0 ≤ c := Finset.sum_nonneg fun β _ => hM0 β
  refine ⟨a + c * (c * b + b) + c * b, by positivity, fun p x hx t ht γ hγ => ?_⟩
  obtain ⟨δ, hδ, hxδ⟩ := hs x hx
  obtain ⟨β, hβ, hγβ⟩ := hu _ hγ
  have hγβ' : D.flow t x ∈ D.tile (γ * β) := by
    rw [← D.symm_mem_tile (δ := γ), inv_mul_cancel_left]
    exact hγβ
  have hE := Real.exp_pos (-D.rate * t)
  set E := Real.exp (-D.rate * t)
  have ka : C₁ δ ≤ a := Finset.single_le_sum (fun δ _ => hC₁ δ) hδ
  have kb : C₂ δ ≤ b := Finset.single_le_sum (fun δ _ => hC₂ δ) hδ
  have kc : M β ≤ c := Finset.single_le_sum (fun β _ => hM0 β) hβ
  have hβ' : M β⁻¹ = M β := by simp only [hM, map_inv, _root_.inv_inv, mul_comm]
  have r1 : ∀ q, q + 1 < m → ratio (D.mat (γ * β)) q ≤ b * E := fun q hq =>
    (h2 δ x hxδ t ht _ hγβ' q hq).trans (mul_le_mul_of_nonneg_right kb hE.le)
  have r2 : ∀ q, q + 1 < m → ratio (D.mat γ) q ≤ c * (b * E) := fun q hq => by
    have := ratio_mul_le' (D.mat (γ * β)) (D.mat β⁻¹) (p := q) (by omega)
    rw [← map_mul, mul_inv_cancel_right] at this
    exact this.trans (mul_le_mul (hβ'.trans_le kc) (r1 q hq) (ratio_nonneg _ _) hc)
  have hbE := mul_nonneg hb hE.le
  have h3 := D.norm_topProj_sub_le (γ := γ) (γ' := γ * β) (M := c)
    (by rw [inv_mul_cancel_left]; exact kc) (mul_nonneg hc hbE) hbE r2 r1 p
  have h4 : _ ≤ a * E := (h1 δ p x hxδ t ht _ hγβ').trans (mul_le_mul_of_nonneg_right ka hE.le)
  clear_value a b c E
  refine ⟨?_, fun q hq => (r2 q hq).trans ?_⟩
  · calc _ = ‖(D.limProj p x - topProj (D.mat (γ * β)) p) +
          (topProj (D.mat (γ * β)) p - topProj (D.mat γ) p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ a * E + c * (c * (b * E) + b * E) := (norm_add_le _ _).trans (add_le_add h4 h3)
      _ = (a + c * (c * b + b)) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE.le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE.le

/-- The limits do not change along the flow. -/
theorem limProj_flow (p : ℕ) (s : ℝ) (x : X) : D.limProj p (D.flow s x) = D.limProj p x := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + s) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique (D.tendsto_topProj_code p (D.flow s x)) (D.tendsto_topProj p h1
    fun n => ?_)
  rw [D.flow.map_add]
  exact D.code_mem _ n

/-- The limits are carried to each other by the matrices. -/
theorem one_sub_limProj_mul (p : ℕ) (δ : Γ) (x : X) :
    (1 - D.limProj p (D.hol δ x)) * ((D.mat δ).val * D.limProj p x) = 0 := by
  rcases p with _ | p
  · rw [limProj_zero, limProj_zero, mul_zero, mul_zero]
  by_cases hp : p + 1 < m
  swap
  · rw [limProj_of_le _ (by omega), sub_self, zero_mul]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h1 := D.tendsto_topProj_code (p + 1) x
  have h2 : Tendsto (fun n => topProj (D.mat (δ * D.code x n)) (p + 1)) atTop
      (𝓝 (D.limProj (p + 1) (D.hol δ x))) :=
    D.tendsto_topProj _ tendsto_natCast_atTop_atTop fun n => by
      rw [D.flow_hol, D.hol_mem_tile]
      exact D.code_mem x n
  obtain ⟨δ', hδ'⟩ := D.exists_mem_tile x
  obtain ⟨C, -, hC⟩ := D.exists_ratio_le δ'
  have h3 := (h2.const_sub 1).mul (h1.const_mul (D.mat δ).val)
  refine tendsto_nhds_unique h3 (tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (D.tendsto_exp_mul (‖(D.mat δ).val‖ * C))))
  have h := norm_one_sub_topProj_mul_mul_topProj_le (D.mat δ) (D.mat (D.code x n)) 1 (p := p)
    (by omega)
  rw [mul_one, ← map_mul, inv_one, Units.val_one, norm_one, mul_one, mul_one] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hδ' n n.cast_nonneg _ (D.code_mem x n) p hp) (norm_nonneg _)

/-- The limits depend continuously on the point. -/
theorem continuous_limProj (p : ℕ) : Continuous (D.limProj p) := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ⟩ := D.exists_mem_interior x₀
  obtain ⟨C, -, hC⟩ := D.exists_norm_limProj_sub_le δ
  obtain ⟨n, hn⟩ := ((D.tendsto_exp_mul C).eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨γ, hγ⟩ := D.exists_mem_interior (D.flow n x₀)
  have h1 : ∀ᶠ x in 𝓝 x₀, (D.hol δ).symm x ∈ interior D.core :=
    (D.hol δ).symm.continuous.continuousAt.eventually (isOpen_interior.mem_nhds hδ)
  have h2 : ∀ᶠ x in 𝓝 x₀, (D.hol γ).symm (D.flow n x) ∈ interior D.core :=
    ((D.hol γ).symm.continuous.comp (D.flow.continuous_toFun _)).continuousAt.eventually
      (isOpen_interior.mem_nhds hγ)
  filter_upwards [h1, h2] with x hx hx'
  have a1 := hC p x (interior_subset (s := D.core) hx) n n.cast_nonneg γ
    (interior_subset (s := D.core) hx')
  have a2 := hC p x₀ (interior_subset (s := D.core) hδ) n n.cast_nonneg γ
    (interior_subset (s := D.core) hγ)
  rw [← dist_eq_norm] at a1 a2
  rw [dist_comm] at a2
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end GappedFlow

end FurtherNotions.Anosov
