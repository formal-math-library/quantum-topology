/-
Factors of automorphy for cocompact groups of Moebius transformations, and averages over the group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.OrbitSum

/-!
# Averages for a factor of automorphy

A factor of automorphy with values in an algebra describes a holomorphic bundle over the quotient of
the half-plane by a cocompact group.  Functions with compact support are averaged to automorphic
ones, and `∂̄` of an average is the average of `∂̄` for the factor of forms.

## Main definitions

* `FurtherTheory.Faithful.IsFactor`, `FurtherTheory.Faithful.IsAutomorphic`
* `FurtherTheory.Faithful.average`

## Main results

* `FurtherTheory.Faithful.dzbar_average`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {j : Γ → ℂ → A} {z : ℂ} {L : Set ℂ} {g f : ℂ → A}

/-- A factor of automorphy with values in an algebra. -/
structure IsFactor (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) : Prop where
  one_eq : ∀ z ∈ upperHalfPlaneSet, j 1 z = 1
  mul_eq : ∀ γ δ, ∀ z ∈ upperHalfPlaneSet, j (γ * δ) z = j δ z * j γ (moebius (ι δ) z)

/-- The functions that are compatible with a factor of automorphy. -/
def IsAutomorphic (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (f : ℂ → A) : Prop :=
  ∀ γ, ∀ z ∈ upperHalfPlaneSet, j γ z * f (moebius (ι γ) z) = f z

/-- The average of a function over the group. -/
def average (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (g : ℂ → A) (z : ℂ) : A :=
  ∑ᶠ γ, j γ z * g (moebius (ι γ) z)

/-- The factor of automorphy for the coefficients of `dz̄`. -/
def barFactor (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (γ : Γ) (z : ℂ) : A :=
  conj (deriv (moebius (ι γ)) z) • j γ z

omit [NormedAlgebra ℂ A] in
/-- The average is a finite sum. -/
theorem average_eq_sum {S : Finset Γ} (hS : ∀ γ, moebius (ι γ) z ∈ L → γ ∈ S)
    (hg : Function.support g ⊆ L) :
    average ι j g z = ∑ γ ∈ S, j γ z * g (moebius (ι γ) z) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ => hS γ (hg fun h0 => hγ (by simp only [h0, mul_zero]))

omit [NormedAlgebra ℂ A] in
/-- The average of a sum. -/
theorem average_add (h : IsProperCocompact ι) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (hf : Function.support f ⊆ L) (hg : Function.support g ⊆ L) (hz : z ∈ upperHalfPlaneSet) :
    average ι j (fun w => f w + g w) z = average ι j f z + average ι j g z := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  rw [average_eq_sum hS.self_of_nhds hf, average_eq_sum hS.self_of_nhds hg,
    average_eq_sum hS.self_of_nhds ((Function.support_add f g).trans (union_subset hf hg)),
    ← Finset.sum_add_distrib]
  simp only [mul_add]

omit [NormedAlgebra ℂ A] in
/-- The average of a function with compact support is automorphic. -/
theorem IsFactor.isAutomorphic_average (hj : IsFactor ι j) (h : IsProperCocompact ι)
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) (hg : Function.support g ⊆ L) :
    IsAutomorphic ι j (average ι j g) := fun δ z hz => by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU (moebius_mem (ι δ) hz)
  have hfin : (Function.support fun γ =>
      j γ (moebius (ι δ) z) * g (moebius (ι γ) (moebius (ι δ) z))).Finite :=
    S.finite_toSet.subset fun γ hγ => hS.self_of_nhds γ (hg fun h0 => hγ (by
      simp only [h0, mul_zero]))
  refine ((AddMonoidHom.mulLeft (j δ z)).map_finsum hfin).trans ?_
  refine finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => ?_
  rw [AddMonoidHom.coe_mulLeft, ← mul_assoc, ← hj.mul_eq γ δ z hz, map_mul, moebius_mul _ _ hz]

/-- An automorphic function is the average of its product with a function with translates summing
to one. -/
theorem IsAutomorphic.average_smul (hf : IsAutomorphic ι j f) {χ : ℂ → ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hχ : ∑ᶠ γ, χ (moebius (ι γ) z) = 1) :
    average ι j (fun w => χ w • f w) z = f z := by
  have hfin : (Function.support fun γ => χ (moebius (ι γ) z)).Finite := by
    by_contra hn
    rw [finsum_of_infinite_support hn] at hχ
    exact zero_ne_one hχ
  simp only [average, mul_smul_comm, hf _ z hz]
  rw [← finsum_smul' hfin, hχ, one_smul]

/-- The coefficients of `dz̄` have a factor of automorphy. -/
theorem IsFactor.barFactor (hj : IsFactor ι j) : IsFactor ι (barFactor ι j) where
  one_eq z hz := by
    have h1 : moebius (ι 1) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      rw [map_one, moebius_one hw, id]
    rw [Faithful.barFactor, hj.one_eq z hz, h1.deriv_eq, deriv_id, map_one, one_smul]
  mul_eq γ δ z hz := by
    rw [Faithful.barFactor, Faithful.barFactor, Faithful.barFactor, hj.mul_eq γ δ z hz, map_mul,
      deriv_moebius_mul _ _ hz, map_mul, smul_mul_smul_comm, mul_comm (conj _)]

/-- `∂̄` of a product with a holomorphic first factor. -/
theorem dzbar_mul (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g z) :
    dzbar (fun w => f w * g w) z = f z * dzbar g z := by
  have h1 := (hf.restrictScalars ℝ).hasFDerivAt.mul' hg.hasFDerivAt
  refine (dz_eq_of_hasFDerivAt h1 (a := f z * dz g z + deriv f z * g z) fun v => ?_).2
  have h2 : fderiv ℝ f z v = v • deriv f z := by
    rw [hf.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
      ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  simp [fderiv_apply_eq_dz g, h2, mul_add]
  abel

/-- `∂̄` of a product with a scalar function. -/
theorem dzbar_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {χ : ℂ → ℂ} {v : ℂ → V}
    (hχ : DifferentiableAt ℝ χ z) (hv : DifferentiableAt ℝ v z) :
    dzbar (fun w => χ w • v w) z = dzbar χ z • v z + χ z • dzbar v z := by
  have h1 := hχ.hasFDerivAt.smul hv.hasFDerivAt
  refine (dz_eq_of_hasFDerivAt h1 (a := dz χ z • v z + χ z • dz v z) fun u => ?_).2
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, fderiv_apply_eq_dz χ,
    fderiv_apply_eq_dz v, smul_add, add_smul, smul_smul, smul_eq_mul, mul_comm (χ z)]
  abel

/-- `∂̄` of a combination of functions. -/
theorem dzbar_sum_smul {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {s : Finset κ}
    {c : κ → ℂ} {v : κ → ℂ → V} (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    dzbar (fun w => ∑ i ∈ s, c i • v i w) z = ∑ i ∈ s, c i • dzbar (v i) z := by
  have h1 : ∀ i, fderiv ℝ (fun w => c i • v i w) z = c i • fderiv ℝ (v i) z := fun i =>
    fderiv_fun_const_smul (hv i) (c i)
  have h2 : ∀ i ∈ s, DifferentiableAt ℝ (fun w => c i • v i w) z := fun i _ =>
    (hv i).const_smul (c i)
  rw [dzbar, fderiv_fun_sum h2]
  simp only [h1, dzbar, FunLike.coe_sum, Finset.sum_apply, smul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm I (c i), ← smul_add, smul_comm]

omit [NormedAlgebra ℂ A] in
/-- Near a point the average is a finite sum. -/
theorem exists_average_eventuallyEq (h : IsProperCocompact ι) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) : ∃ S : Finset Γ,
      ∀ (j : Γ → ℂ → A) (g : ℂ → A), Function.support g ⊆ L →
        average ι j g =ᶠ[𝓝 z] fun w => ∑ γ ∈ S, j γ w * g (moebius (ι γ) w) := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  exact ⟨S, fun j g hg => hS.mono fun w hw => average_eq_sum hw hg⟩

/-- Averages of smooth functions with compact support are smooth. -/
theorem contDiffOn_average (h : IsProperCocompact ι) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hg : Function.support g ⊆ L)
    (hj : ∀ γ, ContDiffOn ℝ ∞ (j γ) upperHalfPlaneSet) (hgs : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (average ι j g) upperHalfPlaneSet := fun z hz => by
  obtain ⟨S, hS⟩ := exists_average_eventuallyEq (A := A) h hL hLU hz
  refine (ContDiffAt.congr_of_eventuallyEq ?_ (hS j g hg)).contDiffWithinAt
  have hn := isOpen_upperHalfPlaneSet.mem_nhds hz
  exact ContDiffAt.sum fun γ _ => ((hj γ).contDiffAt hn).mul
    (hgs.contDiffAt.comp z ((contDiffOn_moebius _).contDiffAt hn))

/-- A holomorphic factor and the factor for the coefficients of `dz̄` are smooth. -/
theorem contDiffOn_barFactor [CompleteSpace A] {γ : Γ}
    (hj : DifferentiableOn ℂ (j γ) upperHalfPlaneSet) :
    ContDiffOn ℝ ∞ (j γ) upperHalfPlaneSet ∧
      ContDiffOn ℝ ∞ (barFactor ι j γ) upperHalfPlaneSet := by
  have h1 : ContDiffOn ℝ ∞ (j γ) upperHalfPlaneSet :=
    (hj.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (deriv (moebius (ι γ))) upperHalfPlaneSet :=
    (((differentiableOn_halfPlane_moebius _).deriv isOpen_upperHalfPlaneSet).contDiffOn
      isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  exact ⟨h1, (conjCLE.contDiff.comp_contDiffOn h2).smul h1⟩

/-- **`∂̄` of an average** is the average of `∂̄` for the factor of the coefficients of `dz̄`. -/
theorem dzbar_average (h : IsProperCocompact ι) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (hg : tsupport g ⊆ L) (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) (hgs : ∀ γ, DifferentiableAt ℝ g (moebius (ι γ) z)) :
    dzbar (average ι j g) z = average ι (barFactor ι j) (dzbar g) z := by
  obtain ⟨S, hS⟩ := exists_average_eventuallyEq (A := A) h hL hLU hz
  have hsub : Function.support (dzbar g) ⊆ L := fun w hw => hg (by_contra fun hn =>
    hw (dz_of_notMem_tsupport hn).2)
  rw [(dz_congr (hS j g ((subset_tsupport g).trans hg))).2, (hS _ _ hsub).self_of_nhds]
  have hn := isOpen_upperHalfPlaneSet.mem_nhds hz
  have hd : ∀ γ, DifferentiableAt ℝ (fun w => g (moebius (ι γ) w)) z := fun γ =>
    (hgs γ).comp z ((differentiableAt_moebius _ hz).restrictScalars ℝ)
  have hjz : ∀ γ, DifferentiableAt ℂ (j γ) z := fun γ => (hj γ).differentiableAt hn
  have h1 : ∀ γ, dzbar (fun w => j γ w * g (moebius (ι γ) w)) z =
      barFactor ι j γ z * dzbar g (moebius (ι γ) z) := fun γ => by
    rw [dzbar_mul (hjz γ) (hd γ), barFactor, smul_mul_assoc, ← mul_smul_comm]
    exact congrArg _ (dz_comp (hgs _) (differentiableAt_moebius (ι γ) hz)).2
  have h2 : ∀ γ ∈ S, DifferentiableAt ℝ (fun w => j γ w * g (moebius (ι γ) w)) z := fun γ _ =>
    ((hjz γ).restrictScalars ℝ).mul (hd γ)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun γ _ => h1 γ)
  rw [dzbar, fderiv_fun_sum h2]
  simp only [dzbar, FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

end FurtherTheory.Faithful

end
