/-
Bounds for one-forms and their Reeb vectors on closed three-manifolds.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.FirstForm
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.ReebField

/-!
# Reeb fields and cones

Let `l` be a contact form on a closed three-manifold.  The kernel of its differential is a line at
each point, so it is spanned by a smooth field, which can be scaled by a second form.  Lengths are
measured by an immersion `e`: one-forms are bounded by them, and Reeb vectors of forms near to `l`
lie in cones that are a little wider than those of `l`.

## Main results

* `FurtherProofs.TautFoliation.exists_reebField`: the field.
* `FurtherProofs.TautFoliation.exists_coneAt_self`: the Reeb vectors of a contact form lie in its
  own cones.
* `FurtherProofs.TautFoliation.exists_forall_abs_apply_le`: one-forms are bounded.
* `FurtherProofs.TautFoliation.exists_forall_isNear`: Reeb vectors of near forms.
-/

noncomputable section

open Canon Set Filter Topology
open GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A one-form is bounded by the length of the image under an injective linear map nearby. -/
theorem exists_eventually_abs_apply_le {V E Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z] {z : Z}
    {g : Z → V →L[ℝ] E} {a : Z → V [⋀^Fin 1]→L[ℝ] ℝ} (hg : ContinuousAt g z)
    (ha : ContinuousAt a z) (hi : Function.Injective (g z)) :
    ∃ K > 0, ∀ᶠ y in 𝓝 z, ∀ v, |a y ![v]| ≤ K * ‖g y v‖ := by
  obtain ⟨K, hK, h⟩ := (g z).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hi)
  have hK' : (0 : ℝ) < K := hK
  have h₁ : ∀ᶠ y in 𝓝 z, ‖g y - g z‖ < 1 / (2 * K) := by
    have := hg.eventually (Metric.ball_mem_nhds _ (show 0 < 1 / (2 * (K : ℝ)) by positivity))
    simpa [dist_eq_norm] using this
  have h₂ : ∀ᶠ y in 𝓝 z, ‖a y‖ < ‖a z‖ + 1 := ha.norm.eventually_lt_const (lt_add_one _)
  refine ⟨(‖a z‖ + 1) * (2 * K), by positivity, ?_⟩
  filter_upwards [h₁, h₂] with y hy hy' v
  have h₃ : ‖v‖ ≤ K * ‖g z v‖ := by simpa [dist_eq_norm] using h.le_mul_dist v 0
  have h₄ : ‖g z v‖ ≤ ‖g y v‖ + 1 / (2 * K) * ‖v‖ := by
    have h₅ := (g y - g z).le_of_opNorm_le hy.le v
    have h₆ := norm_sub_norm_le (g z v) (g y v)
    rw [norm_sub_rev (g z v)] at h₆
    rw [sub_apply] at h₅
    linarith
  have h₅ : ‖v‖ ≤ 2 * K * ‖g y v‖ := by
    have h₆ := h₃.trans (mul_le_mul_of_nonneg_left h₄ hK'.le)
    have h₇ : (K : ℝ) * (1 / (2 * K) * ‖v‖) = ‖v‖ / 2 := by field_simp
    rw [mul_add, h₇] at h₆
    linarith
  calc |a y ![v]| ≤ ‖a y‖ * ‖v‖ := by simpa using (a y).le_opNorm ![v]
    _ ≤ (‖a z‖ + 1) * (2 * K * ‖g y v‖) := by gcongr
    _ = _ := by ring

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {o : Manifold.Orientation (𝓡 3) M}
  {α l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E} {X : M → Space} {c c' : ℝ}

/-- The kernel of the differential of a contact form is a line. -/
theorem eq_smul_of_mem_reebAt (hl : Manifold3.IsContactForm o l) {x : M} {u v : Space}
    (hu : ∀ w, Manifold.extDeriv (𝓡 3) l x ![u, w] = 0) (hv : v ∈ reebAt l x) :
    u = (l x ![u] / l x ![v]) • v := by
  have h₀ : Manifold.wedgeOneAt (E := Space) (ContinuousLinearMap.mul ℝ ℝ) (l x)
      (Manifold.extDeriv (𝓡 3) l x) ≠ 0 := fun h₀ => by
    obtain ⟨b, hb⟩ := exists_positive_basis o x
    exact (hl.2 x b hb).ne' (DFunLike.congr_fun h₀ _)
  exact eq_smul_of_wedgeOneAt_ne_zero h₀ hu hv.2 hv.1.ne'

variable [CompactSpace M]

section Reeb

variable [T2Space M]

/-- **The Reeb field of a contact form**, scaled to be equal to `X` where the form is vertical. -/
theorem exists_reebField
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hXα : ∀ x, 0 < α x ![X x])
    (hl : Manifold3.IsContactForm o l) (hlα : ∀ x, ∀ v ∈ reebAt l x, 0 < α x ![v]) :
    ∃ Y : M → Space,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, Y x ∈ reebAt l x) ∧ ∀ x ∈ verticalSet X l, Y x = X x := by
  obtain ⟨Z, hZ, h⟩ := exists_field_of_isPositiveAt hl.1.extDeriv hl.2 hl.2
  have hZl (x : M) : Z x ∈ reebAt l x := ⟨(h x).2.1, (h x).1⟩
  have hsmul (m : Space [⋀^Fin 1]→L[ℝ] ℝ) (a : ℝ) (v : Space) : m ![a • v] = a * m ![v] := by
    rw [← oneSlot_apply, map_smul, oneSlot_apply, smul_eq_mul]
  have hsmul' (m : Space [⋀^Fin 2]→L[ℝ] ℝ) (a : ℝ) {v : Space} (hv : ∀ w, m ![v, w] = 0) (w) :
      m ![a • v, w] = 0 := by
    rw [twoForm_swap, ← secondSlot_apply, map_smul, secondSlot_apply, twoForm_swap, hv]
    simp
  refine ⟨fun x => (α x ![X x] / α x ![Z x]) • Z x, ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · exact ((hα.contMDiff_apply_vectorField hX).div₀ (hα.contMDiff_apply_vectorField hZ)
      fun x => (hlα x _ (hZl x)).ne').smul_section hZ
  · exact (mul_pos (div_pos (hXα x) (hlα x _ (hZl x))) (h x).2.1).trans_eq (hsmul (l x) _ _).symm
  · exact hsmul' (Manifold.extDeriv (𝓡 3) l x) _ (h x).1
  · have h₁ := eq_smul_of_mem_reebAt hl hx (hZl x)
    have h₂ : α x ![X x] = l x ![X x] / l x ![Z x] * α x ![Z x] :=
      (congrArg (fun v : Space => α x ![v]) h₁).trans (hsmul (α x) _ _)
    exact (congrArg (· • Z x) ((congrArg (· / α x ![Z x]) h₂).trans
      (mul_div_cancel_right₀ _ (hlα x _ (hZl x)).ne'))).trans h₁.symm

/-- The Reeb vectors of a contact form and a field on which it is positive lie in its cones. -/
theorem exists_coneAt_self (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hl : Manifold3.IsContactForm o l) (hlX : ∀ x, 0 < l x ![X x]) :
    ∃ k > 0, ∀ x, X x ∈ coneAt l e k x ∧ reebAt l x ⊆ coneAt l e k x := by
  obtain ⟨Y, hY, h, -⟩ := exists_reebField hX hl.1 hlX hl fun _ _ hv => hv.1
  obtain ⟨k₁, hk₁, h₁⟩ := exists_mem_coneAt hl.1 he hX hlX
  obtain ⟨k₂, hk₂, h₂⟩ := exists_mem_coneAt hl.1 he hY fun x => (h x).1
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun x => ⟨coneAt_subset (min_le_left _ _) (h₁ x),
    fun v hv => coneAt_subset (min_le_right _ _) ?_⟩⟩
  rw [eq_smul_of_mem_reebAt hl hv.2 (h x)]
  exact smul_mem_coneAt (div_pos hv.1 (h x).1).le (h₂ x)

end Reeb

/-- A one-form on a closed manifold is bounded by the length of the image under an immersion. -/
theorem exists_forall_abs_apply_le (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hα : Manifold.IsSmoothForm (𝓡 3) α) :
    ∃ K > 0, ∀ x (v : Space), |α x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ := by
  suffices h : ∃ K > 0, ∀ x ∈ (univ : Set M), ∀ v : Space,
      |α x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ by simpa using h
  refine isCompact_univ.induction_on (p := fun S : Set M => ∃ K > 0, ∀ x ∈ S, ∀ v : Space,
    |α x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ⟨1, one_pos, by simp⟩
    (fun S T hST ⟨K, hK, h⟩ => ⟨K, hK, fun x hx => h x (hST hx)⟩)
    (fun S T ⟨K, hK, h⟩ ⟨K', hK', h'⟩ => ⟨max K K', lt_max_of_lt_left hK, ?_⟩) fun x₀ _ => ?_
  · rintro x (hx | hx) v
    · exact (h x hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h' x hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let φ := extChartAt (𝓡 3) x₀
  have hT : φ.target ∈ 𝓝 (φ x₀) := extChartAt_target_mem_nhds x₀
  have hf : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ (e ∘ φ.symm) z := fun z hz =>
    (he.contMDiffAt.comp z ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz))).contDiffAt
  have hd : ∀ y ∈ φ.source, ∀ v : Space, differential (𝓡 3) 𝓘(ℝ, E) e y v =
      fderiv ℝ (e ∘ φ.symm) (φ y) (tangentCoordChange (𝓡 3) y x₀ y v) := fun y hy v => by
    have h₁ : HasMFDerivAt 𝓘(ℝ, Space) 𝓘(ℝ, E) (e ∘ φ.symm) (φ y) (fderiv ℝ (e ∘ φ.symm) (φ y)) :=
      ((hf _ (φ.map_source hy)).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h₂ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Space) φ y :=
      (contMDiffAt_extChartAt' (n := ∞) (by simpa [φ] using hy)).mdifferentiableAt (by simp)
    have h₃ := ((h₁.comp y h₂.hasMFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (extChartAt_source_mem_nhds' hy) fun z hz =>
        congrArg e (φ.left_inv hz).symm)).mfderiv
    rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange (by simpa [φ] using hy)] at h₃
    exact DFunLike.congr_fun h₃ v
  obtain ⟨K, hK, h⟩ := exists_eventually_abs_apply_le (z := φ x₀) (g := fderiv ℝ (e ∘ φ.symm))
    (a := Manifold.formInChartB (𝓡 3) x₀ α)
    (((hf _ (mem_of_mem_nhds hT)).fderiv_right (m := 0) (by simp)).continuousAt)
    ((hα x₀).continuousOn.continuousAt hT) fun u v huv => hed x₀ <| by
      have h₁ (u : Space) : mfderiv (𝓡 3) 𝓘(ℝ, E) e x₀ u = fderiv ℝ (e ∘ φ.symm) (φ x₀) u :=
        (hd x₀ (mem_extChartAt_source x₀) u).trans
          (congrArg _ (tangentCoordChange_self (mem_extChartAt_source x₀)))
      exact (h₁ u).trans (huv.trans (h₁ v).symm)
  refine ⟨{y | y ∈ φ.source ∧ ∀ v, |Manifold.formInChartB (𝓡 3) x₀ α (φ y) ![v]| ≤
    K * ‖fderiv ℝ (e ∘ φ.symm) (φ y) v‖}, ?_, K, hK, fun y hy v => ?_⟩
  · rw [nhdsWithin_univ]
    exact inter_mem (extChartAt_source_mem_nhds x₀) ((continuousAt_extChartAt x₀).eventually h)
  · rw [hd y hy.1]
    refine le_trans (le_of_eq ?_) (hy.2 _)
    have h₁ : ∀ z, z = y → α y ![v] = α z fun i => tangentCoordChange (𝓡 3) x₀ z z
        (![tangentCoordChange (𝓡 3) y x₀ y v] i) := by
      rintro _ rfl
      refine congrArg (α _) (funext fun i => ?_)
      fin_cases i
      refine ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy.1⟩,
        mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source _))).symm
    exact congrArg _ (h₁ _ (φ.left_inv hy.1))

/-- The Reeb vectors of forms near to a given one lie in a cone that is a little wider. -/
theorem exists_forall_isNear (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hc : 0 < c) (hcc : c < c') :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ (X : M → Space)
      (l l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), IsNear e ε X l l' →
      (∀ x, X x ∈ coneAt α e c' x) → (∀ x, reebAt l x ⊆ coneAt α e c' x) →
        ∀ x, reebAt l' x ⊆ coneAt α e c x := by
  obtain ⟨K, hK, h⟩ := exists_forall_abs_apply_le he hed hα
  refine ⟨(c' - c) / (c' + K), div_pos (by linarith) (by linarith),
    fun ε hε X l l' hl hX hlα x (v : Space) hv => ?_⟩
  let D : Space →L[ℝ] E := differential (𝓡 3) 𝓘(ℝ, E) e x
  let A : Space →ₗ[ℝ] ℝ := oneSlot (α x)
  have hcone {b : ℝ} {w : Space} : w ∈ coneAt α e b x ↔ b * ‖D w‖ ≤ A w :=
    Iff.of_eq (congrArg (b * ‖D w‖ ≤ ·) (oneSlot_apply (α x) w).symm)
  obtain ⟨a, ha, u, hu, hq⟩ := hl.exists_add x v hv
  obtain ⟨p, hp⟩ : ∃ p : Space, p = a • X x + u := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q : Space, q = v - p := ⟨_, rfl⟩
  have hu' : u ∈ coneAt α e c' x := by
    rcases hu with rfl | hu
    · exact hcone.2 (by simp)
    · exact hlα x hu
  have h₀ : c' * ‖D p‖ ≤ A p :=
    hcone.1 (hp ▸ add_mem_coneAt (by linarith) (smul_mem_coneAt ha (hX x)) hu')
  have hv' : v = p + q := by rw [hq']; abel
  have h₁ : ‖D v‖ ≤ ‖D p‖ + ‖D q‖ := by
    rw [hv', map_add]
    exact norm_add_le _ _
  have h₂ : A v = A p + A q := by rw [hv', map_add]
  have h₃ : ε * (c' + K) ≤ c' - c := (le_div_iff₀ (by linarith)).1 hε.2
  have h₄ : |A q| ≤ K * ‖D q‖ := (congrArg abs (oneSlot_apply (α x) q)).trans_le (h x q)
  have h₅ : ‖D q‖ ≤ ε * ‖D v‖ := by
    rw [hq', hp, ← sub_sub]
    exact hq
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ c' + K by linarith)
  have h₇ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg (D v))
  have h₈ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c' by linarith)
  have h₉ := (abs_le.1 h₄).1
  refine hcone.2 ?_
  rw [h₂]
  linarith

end FurtherProofs.TautFoliation
