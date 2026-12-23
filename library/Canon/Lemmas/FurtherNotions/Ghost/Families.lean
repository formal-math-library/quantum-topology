/-
Families of functions along a path of pointed curves, up to dual polar parts.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyBridge
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionDifference
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionShift
import Canon.Lemmas.FurtherNotions.Ghost.OneCurve

/-!
# Families of functions up to dual polar parts

Polar parts which at one time of a smooth path of pointed curves span all tuples of series up to
functions and power series do so at the nearby times, with coefficients which are smooth in time.
Along a motion with expansions `ℓ` the derivative of such a family of functions `φ` in time, plus
`ℓ` times the derivative of `φ`, is a function.

## Main results

* `FurtherNotions.Ghost.exists_span_families`: moving spaces of functions up to fixed polar parts.
* `FurtherNotions.Ghost.mul_differential_mem_expansions`: motions of a constant path.
* `FurtherNotions.Ghost.exists_polarFamily`: the families of functions on a path of pointed curves.
-/

open Set Filter Topology HahnSeries BordismB FarTopology.ConformalBlocks
open CFT.InsertionData (powerTuples polarMonomial)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Ghost

section Elimination

variable {α β V : Type*} [Fintype β] [AddCommGroup V] [Module ℂ V]

/-- A combination of combinations. -/
theorem sum_sum_mul_smul (s : Finset α) (v : α → ℂ) (B : α → β → ℂ) (x : β → V) :
    ∑ k, (∑ a ∈ s, v a * B a k) • x k = ∑ a ∈ s, v a • ∑ k, B a k • x k := by
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- Combinations of vectors which up to `W` are combinations of `E` and `p`, with the coefficients
of a matrix `1 - η` at `E`. -/
theorem sum_smul_sub_mem {W : Submodule ℂ V} {r : ℕ} {E u : Fin r → V} {p : β → V}
    {η : Fin r → Fin r → ℂ} {α : Fin r → β → ℂ}
    (h : ∀ b, u b - (E b - ∑ a, η b a • E a) - ∑ k, α b k • p k ∈ W) (γ : Fin r → ℂ) :
    ∑ b, γ b • u b - ∑ a, (∑ b, γ b * ((if b = a then 1 else 0) - η b a)) • E a +
      ∑ k, (-∑ b, γ b * α b k) • p k ∈ W := by
  have h1 : ∀ b, ∑ a, ((if b = a then 1 else 0) - η b a) • E a = E b - ∑ a, η b a • E a :=
    fun b => by simp [sub_smul]
  simp only [neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [sum_sum_mul_smul Finset.univ γ α p,
    sum_sum_mul_smul Finset.univ γ (fun b a => (if b = a then 1 else 0) - η b a) E]
  simp only [h1, ← Finset.sum_sub_distrib, ← smul_sub]
  exact Submodule.sum_mem _ fun b _ => W.smul_mem _ (h b)

end Elimination

section Families

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}
  {S : MarkedSurface} {m : ℕ} {X : P → Submodule ℂ (PointIndex S m → LaurentSeries ℂ)}

/-- The determinant of a matrix of functions of class `C^n`. -/
theorem contDiffOn_det {r : ℕ} {A : P → Matrix (Fin r) (Fin r) ℂ}
    (hA : ∀ a b, ContDiffOn ℝ n (fun τ => A τ a b) J) : ContDiffOn ℝ n (fun τ => (A τ).det) J := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun a _ => hA _ _)

/-- The sum of a family of functions times smooth coefficients. -/
theorem sum_funSmul_mem_functionFamilies {α : Type*} {s : Finset α} {b : α → P → ℂ}
    (hb : ∀ a ∈ s, ContDiffOn ℝ n (b a) J) {φ : α → P → PointIndex S m → LaurentSeries ℂ}
    (hφ : ∀ a ∈ s, φ a ∈ functionFamilies n J X) :
    (fun τ => ∑ a ∈ s, b a τ • φ a τ) ∈ functionFamilies n J X := by
  have h : (fun τ => ∑ a ∈ s, b a τ • φ a τ) = ∑ a ∈ s, fun τ => b a τ • φ a τ :=
    funext fun τ => by rw [Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun a ha => ⟨fun i => ((hφ a ha).1 i).funSmul (hb a ha),
    fun τ hτ => Submodule.smul_mem _ _ ((hφ a ha).2 τ hτ)⟩

variable [DecidableEq (PointIndex S m)]

/-- Families of tuples are families of functions up to fixed polar parts and power series. -/
theorem exists_reduction_family {r : ℕ} {E : Fin r → PointIndex S m → LaurentSeries ℂ}
    (hE : ∀ l : PointIndex S m × ℕ, ∃ φ ∈ functionFamilies n J X, ∃ β : P → Fin r → ℂ,
      ContDiffOn ℝ n β J ∧ ∀ τ ∈ J, φ τ - polarMonomial l - ∑ a, β τ a • E a ∈ powerTuples _)
    {y : P → PointIndex S m → LaurentSeries ℂ} (hy : ∀ i, IsSeriesFamily n J fun τ => y τ i) :
    ∃ ψ ∈ functionFamilies n J X, ∃ β : P → Fin r → ℂ, ContDiffOn ℝ n β J ∧
      (∀ τ ∈ J, ψ τ - y τ - ∑ a, β τ a • E a ∈ powerTuples _) ∧
        ∀ τ, y τ ∈ powerTuples _ → β τ = 0 := by
  choose φ hφ β hβ hφβ using hE
  choose N hN using fun i => (hy i).2
  set M : ℕ := Finset.univ.sup fun i => (-(N i)).toNat
  have hM : ∀ τ i, ∀ k : ℤ, k < -(M : ℤ) → (y τ i).coeff k = 0 := fun τ i k hk => hN i τ k (by
    have := Finset.le_sup (f := fun i => (-(N i)).toNat) (Finset.mem_univ i)
    have h : (-(N i)).toNat ≤ M := this
    omega)
  set s : Finset (PointIndex S m × ℕ) := Finset.univ ×ˢ Finset.range M
  have hs : ∀ l ∈ s, ContDiffOn ℝ n (fun τ => (y τ l.1).coeff (-(l.2 + 1 : ℤ))) J :=
    fun l _ => (hy l.1).1 _
  refine ⟨_, sum_funSmul_mem_functionFamilies hs fun l _ => hφ l,
    fun τ => ∑ l ∈ s, (y τ l.1).coeff (-(l.2 + 1 : ℤ)) • β l τ,
    ContDiffOn.sum fun l hl => (hs l hl).smul (hβ l), fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h1 : (∑ l ∈ s, (y τ l.1).coeff (-(l.2 + 1 : ℤ)) • polarMonomial l) - y τ ∈
        powerTuples _ := fun i k hk => by
      obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = -(q + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, coeff_sub, HahnSeries.coeff_sum,
        HahnSeries.coeff_smul, PointedCurve.coeff_polarMonomial, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq']
      split_ifs with h
      · exact sub_self _
      · rw [hM τ i _ (by simp [s] at h; omega), sub_self]
    have h2 := sum_sum_mul_smul s (fun l => (y τ l.1).coeff (-(l.2 + 1 : ℤ))) (fun l => β l τ) E
    have h3 := Submodule.add_mem _ (Submodule.sum_mem _ fun l (_ : l ∈ s) =>
      Submodule.smul_mem _ ((y τ l.1).coeff (-(l.2 + 1 : ℤ))) (hφβ l τ hτ)) h1
    convert h3 using 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, smul_sub, Finset.sum_sub_distrib]
    abel
  · exact Finset.sum_eq_zero fun l _ => by rw [hτ l.1 _ (by omega), zero_smul]

/-- **Polar parts which span at one time span nearby**: near `t` every family of tuples is a family
of functions up to smooth combinations of the polar parts `p` and power series. -/
theorem exists_span_families (hJ : IsOpen J) (hX : HasFunctionFamilies n J X) {t : P} (ht : t ∈ J)
    {g : ℕ} {p : Fin g → PointIndex S m → LaurentSeries ℂ}
    (hp : ∀ y : PointIndex S m → LaurentSeries ℂ, ∃ f ∈ X t, ∃ a : Fin g → ℂ,
      f - y - ∑ k, a k • p k ∈ powerTuples _) :
    ∃ J' ⊆ J, IsOpen J' ∧ t ∈ J' ∧ ∀ y : P → PointIndex S m → LaurentSeries ℂ,
      (∀ i, IsSeriesFamily n J' fun τ => y τ i) → ∃ ψ ∈ functionFamilies n J' X,
        ∃ β : P → Fin g → ℂ, ContDiffOn ℝ n β J' ∧
          ∀ τ ∈ J', ψ τ - y τ - ∑ k, β τ k • p k ∈ powerTuples _ := by
  obtain ⟨r, E, -, hE⟩ := hX.exists_polar
  choose f hf α hα using fun a => hp (E a)
  choose χ hχ hχf using fun a => hX.exists_eq t ht (f a) (hf a)
  set q : Fin r → PointIndex S m → LaurentSeries ℂ := fun a => -(E a) - ∑ k, α a k • p k
  choose ψ hψ η hη hψη hη0 using fun a => exists_reduction_family hE
    (y := fun τ => χ a τ + q a) fun i => ((hχ a).1 i).add (IsSeriesFamily.const _)
  set A : P → Matrix (Fin r) (Fin r) ℂ := fun τ =>
    Matrix.of fun b a => (if b = a then 1 else 0) - η b τ a
  have hA : ∀ b a, ContDiffOn ℝ n (fun τ => A τ b a) J := fun b a =>
    contDiffOn_const.sub (contDiffOn_pi.1 (hη b) a)
  have hAt : (A t).det = 1 := by
    have h : A t = 1 := by
      ext b a
      have h0 := hη0 b t (by
        convert hα b using 1
        simp only [q, hχf]
        abel)
      simp [A, h0, Matrix.one_apply]
    rw [h, Matrix.det_one]
  set J' := J ∩ {τ | (A τ).det ≠ 0}
  have hJ' : J' ⊆ J := inter_subset_left
  have hmono : ∀ φ ∈ functionFamilies n J X, φ ∈ functionFamilies n J' X := fun φ hφ =>
    ⟨fun i => (hφ.1 i).mono hJ', fun τ hτ => hφ.2 τ (hJ' hτ)⟩
  refine ⟨J', hJ', (contDiffOn_det hA).continuousOn.isOpen_inter_preimage hJ isOpen_ne,
    ⟨ht, by simp [hAt]⟩, fun y hy => ?_⟩
  obtain ⟨ψ₀, hψ₀, β₀, hβ₀, hψβ, -⟩ := exists_reduction_family (X := X) (fun l => by
    obtain ⟨φ, hφ, β, hβ, h⟩ := hE l
    exact ⟨φ, hmono φ hφ, β, hβ.mono hJ', fun τ hτ => h τ (hJ' hτ)⟩) hy
  set γ : P → Fin r → ℂ := fun τ b => (A τ).det⁻¹ * (A τ).transpose.cramer (β₀ τ) b
  have hγ : ∀ b, ContDiffOn ℝ n (fun τ => γ τ b) J' := fun b => by
    refine (((contDiffOn_det hA).mono hJ').inv fun τ hτ => hτ.2).mul ?_
    simp only [Matrix.cramer_apply]
    refine contDiffOn_det fun a c => ?_
    simp only [Matrix.updateCol_apply, Matrix.transpose_apply]
    split_ifs
    exacts [contDiffOn_pi.1 hβ₀ a, (hA c a).mono hJ']
  have hγA : ∀ τ ∈ J', ∀ a, ∑ b, γ τ b * A τ b a = β₀ τ a := fun τ hτ a => by
    have h := congrFun (Matrix.mulVec_cramer (A τ).transpose (β₀ τ)) a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.det_transpose,
      Pi.smul_apply, smul_eq_mul] at h
    rw [← mul_right_inj' hτ.2, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : (A τ).det ≠ 0 := hτ.2
    simp only [γ]
    field_simp
  refine ⟨fun τ => ψ₀ τ - ∑ b, γ τ b • (χ b τ - ψ b τ), Submodule.sub_mem _ hψ₀
    (sum_funSmul_mem_functionFamilies (fun b _ => hγ b) fun b _ =>
      hmono _ (Submodule.sub_mem _ (hχ b) (hψ b))),
    fun τ k => -∑ b, γ τ b * α b k, contDiffOn_pi.2 fun k => (ContDiffOn.sum fun b _ =>
      (hγ b).mul contDiffOn_const).neg, fun τ hτ => ?_⟩
  have h1 := sum_smul_sub_mem (W := powerTuples _) (E := E) (p := p) (α := α)
    (u := fun b => χ b τ - ψ b τ) (η := fun b a => η b τ a) (fun b => by
      convert Submodule.neg_mem _ (hψη b τ (hJ' hτ)) using 1
      simp only [q]
      abel) (γ τ)
  have h2 : ∀ a, ∑ b, γ τ b * ((if b = a then 1 else 0) - η b τ a) = β₀ τ a := hγA τ hτ
  simp only [h2] at h1
  convert Submodule.sub_mem _ (hψβ τ hτ) h1 using 1
  beta_reduce
  abel

end Families

variable {S : MarkedSurface} {m : ℕ}

/-- **A motion of a constant path carries functions to functions.** -/
theorem mul_differential_mem_expansions {c : PointedCurve S m} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex S m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion (fun _ => c) t V ℓ) {f : PointIndex S m → LaurentSeries ℂ}
    (hf : f ∈ c.insertion.expansions) :
    ℓ * Connection.differential f ∈ c.insertion.expansions := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have hC := c.complexStructure.hasRegularCharts
  have hs := c.complexStructure.contMDiffOn_chart
  have hVhol : ∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => coordinateDifferential (chartAt ℂ x) y (V y)) x := by
    intro x hx
    have he := chart_mem_atlas ℂ x
    have hxe := mem_chart_source ℂ x
    have hd := PointedCurve.differentiableAt_mfderiv_of_isMotion_const hV.1
      (IsManifold.chart_mem_maximalAtlas x)
      (contMDiffOn_symm_of_bijective (hs _ he) fun y hy =>
        bijective_coordinateDifferential_of_preservesAt
          (c.complexStructure.preservesAt_chart _ he y hy))
      (hs _ he) ((chartAt ℂ x).map_source hxe)
      (by rw [(chartAt ℂ x).left_inv hxe]; exact hx)
    refine ((mdifferentiableAt_iff_differentiableAt.2 hd).comp x
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) he hxe)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hxe] with y hy
    have hgen : ∀ z, z = y → coordinateDifferential (chartAt ℂ x) y (V y) =
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ x) z (V z) : ℂ) := by
      rintro z rfl
      rfl
    exact hgen _ ((chartAt ℂ x).left_inv hy)
  obtain ⟨F, hF, hFe⟩ := hf
  exact (mul_mem_expansions_of_form P
    (isHolomorphicFormOn_coordinateDifferential hC (finite_range P.point).isClosed.isOpen_compl hF)
    (fun i => isFormExpansion_coordinateDifferential hC (P.2 i).1 (zero_mem_coord_target P i) (by
      rw [coord_symm_zero_eq_point P i]
      filter_upwards [eventually_notMem_of_finite (finite_range P.point) (P.point i)] with y hy
      exact hF y hy) (hFe i))
    hVhol fun i => isExpansionAtZero_of_isMotion_const hV i).2.2

/-- **Families of functions with fixed dual polar parts.**  When the polar parts `p` span the tuples
up to functions and power series at the time `t`, they do so at the times near `t`: the function of
the polar monomial `l` and its coefficients at `p` are differentiable at `t`, and every motion
carries the derivative of the function to a function. -/
theorem exists_polarFamily [DecidableEq (PointIndex S m)] {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) {t : ℝ} {g : ℕ}
    {p : Fin g → PointIndex S m → LaurentSeries ℂ}
    (hp : ∀ y : PointIndex S m → LaurentSeries ℂ, ∃ f ∈ (c t).insertion.expansions,
      ∃ a : Fin g → ℂ, f - y - ∑ k, a k • p k ∈ powerTuples _) (l : PointIndex S m × ℕ) :
    ∃ (φ : ℝ → PointIndex S m → LaurentSeries ℂ) (φ' : PointIndex S m → LaurentSeries ℂ)
      (β : ℝ → Fin g → ℂ) (β' : Fin g → ℂ),
      (∀ᶠ τ in 𝓝 t, φ τ ∈ (c τ).insertion.expansions ∧
        φ τ - polarMonomial l - ∑ k, β τ k • p k ∈ powerTuples _) ∧
      (∃ N : ℤ, ∀ τ i, ∀ k < N, (φ τ i).coeff k = 0) ∧
      (∀ i k, HasDerivAt (fun τ => (φ τ i).coeff k) ((φ' i).coeff k) t) ∧
      (∀ k, HasDerivAt (fun τ => β τ k) (β' k) t) ∧
      ∀ V ℓ, PointedCurve.IsMotion c t V ℓ →
        φ' + ℓ * Connection.differential (φ t) ∈ (c t).insertion.expansions := by
  obtain ⟨J, ℓ₀, hJ, ht, hmot, -, hfam⟩ :=
    (PointedCurve.isSmoothFamily_iff_isSmoothPath.2 hc).exists_familyBridge t
  obtain ⟨J', hJJ', hJ', ht', hspan⟩ :=
    exists_span_families hJ (hfam J subset_rfl hJ).1 ht hp
  obtain ⟨φ, hφ, β, hβ, hφβ⟩ := hspan (fun _ => polarMonomial l) fun i => IsSeriesFamily.const _
  choose φ' _ hφ' using fun i => (hφ.1 i).exists_lineDeriv hJ' (by simp) 1
  choose N hN using fun i => (hφ.1 i).2
  have hd : ∀ k, DifferentiableAt ℝ (fun τ => β τ k) t := fun k =>
    ((contDiffOn_pi.1 hβ k).differentiableOn (by simp)).differentiableAt (hJ'.mem_nhds ht')
  refine ⟨φ, fun i => φ' i t, β, fun k => deriv (fun τ => β τ k) t,
    eventually_of_mem (hJ'.mem_nhds ht') fun τ hτ => ⟨hφ.2 τ hτ, hφβ τ hτ⟩, ?_,
    fun i k => hasLineDerivAt_one_iff.1 (hφ' i k t ht'), fun k => (hd k).hasDerivAt,
    fun V ℓ hV => ?_⟩
  · obtain ⟨M, hM⟩ := (finite_range N).bddBelow
    exact ⟨M, fun τ i k hk => hN i τ k (hk.trans_le (hM (mem_range_self i)))⟩
  · obtain ⟨W, hW⟩ := hmot t ht 1
    simp only [smul_eq_mul, mul_one, add_comm t] at hW
    have hW' : PointedCurve.IsMotion c t W (ℓ₀ t 1) := by simpa only [zero_add] using hW.of_shift
    have h1 := ((hfam J' hJJ' hJ').2 1).derivative_mem φ hφ (fun τ i => φ' i τ)
      (fun i k τ hτ => hφ' i k τ hτ) t ht'
    have h2 := mul_differential_mem_expansions (hV.sub hW') (hφ.2 t ht')
    convert Submodule.add_mem _ h1 h2 using 1
    refine funext fun i => ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, sub_mul]
    exact (add_add_sub_cancel _ _ _).symm

end FurtherNotions.Ghost

end
