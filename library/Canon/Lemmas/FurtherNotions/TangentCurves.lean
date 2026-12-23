/-
Smooth curves of irreducible representations with a given tangent cocycle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Relator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curves with a given tangent cocycle

Near an irreducible representation the relator is straightened by a chart, so the line through a
tangent cocycle is carried to a curve of representations.  A bounded change of the time makes it
one for all times.

## Main result

* `FurtherNotions.exists_velocityCocycle_eq`: every tangent cocycle is the velocity of a smooth curve.
-/

open Filter Topology Matrix FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherNotions

variable {g n : ℕ} {d : ZMod n}

/-- The generators of an irreducible representation are irreducible: the central generator acts by
a scalar. -/
theorem isIrreducible_generators (ρ : IrreducibleRep g n d) :
    FlatConnection.IsIrreducible fun x : Fin g × Fin 2 => ρ.1.1 (some x) := by
  refine ⟨ρ.2.1, fun W hW => ρ.2.2 W fun o v hv => ?_⟩
  rcases o with _ | x
  · rw [ρ.1.2.2]
    change (Complex.exp _ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v ∈ W
    rw [smul_mulVec, one_mulVec]
    exact W.smul_mem _ hv
  · exact hW x v hv

/-- An irreducible family with the value of a representation at the relator is one. -/
theorem exists_rep_of_lift_eq (ρ : IrreducibleRep g n d) {b : Tuple g n} (hb : IsIrreducible b)
    (h : FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift (fun x => ρ.1.1 (some x)) (FreeGroup.mk (surfaceWord g))) :
    ∃ ρ' : IrreducibleRep g n d, ∀ x, ρ'.1.1 (some x) = b x := by
  let v : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ :=
    fun o => o.elim (specialUnitaryCentre n d).1 b
  have hsome : ∀ (u : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ) w,
      FreeGroup.lift u (FreeGroup.map some w) = FreeGroup.lift (fun x => u (some x)) w := by
    intro u w
    rw [← MonoidHom.comp_apply]
    exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun x => by simp) w
  have hv : v ∈ centralHolonomyVariety g _ (specialUnitaryCentre n d) := by
    refine ⟨fun r hr => ?_, rfl⟩
    rcases hr with rfl | ⟨x, rfl⟩
    · have h1 := ρ.1.2.1 _ (Set.mem_insert _ _)
      rw [map_mul, map_inv, FreeGroup.lift_apply_of, hsome, mul_inv_eq_one] at h1 ⊢
      exact h.trans (h1.trans ρ.1.2.2)
    · have hc : v none * v (some x) = v (some x) * v none :=
        (Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 _).symm
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hc]
      group
  exact ⟨⟨⟨v, hv⟩, hb.1, fun W hW => hb.2 W fun x => hW (some x)⟩, fun x => rfl⟩

/-- A chart carries the line through a vector of its second factor to a smooth curve; a bounded
change of the time keeps the curve in a given neighbourhood. -/
theorem exists_smoothCurve_of_chart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Submodule ℝ F} {B : Submodule ℝ E}
    {e : OpenPartialHomeomorph E (A × B)} (h0 : 0 ∈ e.source) (he0 : e 0 = 0)
    (hs : ContDiffOn ℝ ∞ e.symm e.target)
    (hd : HasFDerivAt (fun w => e.symm (0, w)) B.subtypeL 0) {P : E → Prop} (hP : ∀ᶠ X in 𝓝 0, P X)
    (v : B) :
    ∃ X : ℝ → E, ContDiff ℝ ∞ X ∧ X 0 = 0 ∧ HasDerivAt X v.1 0 ∧
      ∀ t, X t ∈ e.source ∧ (e (X t)).1 = 0 ∧ P (X t) := by
  let p : ℝ → A × B := fun s => (0, s • v)
  have hp : ContDiff ℝ ∞ p := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have hp0 : p 0 = 0 := by simp [p]
  have h0t : p 0 ∈ e.target := by rw [hp0, ← he0]; exact e.map_source h0
  have hs0 : e.symm (p 0) = 0 := by rw [hp0, ← he0, e.left_inv h0]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ e.target ∧ P (e.symm (p s)) := by
    refine (hp.continuous.continuousAt.eventually (e.open_target.mem_nhds h0t)).and ?_
    have h1 : Tendsto (fun s => e.symm (p s)) (𝓝 0) (𝓝 0) := by
      have h2 := (e.continuousAt_symm h0t).tendsto.comp hp.continuous.continuousAt
      rwa [hs0] at h2
    exact h1.eventually hP
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let σ : ℝ → ℝ := fun t => ε / 2 * Real.sin (t / (ε / 2))
  have hσ : ∀ t, dist (σ t) 0 < ε := fun t => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hε)]
    exact (mul_le_of_le_one_right (half_pos hε).le (Real.abs_sin_le_one _)).trans_lt
      (half_lt_self hε)
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _))
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσd : HasDerivAt σ 1 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const (ε / 2)).sin).const_mul (ε / 2)
    refine h.congr_deriv ?_
    simp only [id, zero_div, Real.cos_zero, one_mul]
    exact mul_one_div_cancel (half_pos hε).ne'
  refine ⟨fun t => e.symm (p (σ t)), hs.comp_contDiff (hp.comp hσs) fun t => (hball (hσ t)).1,
    by simp only [hσ0, hs0], ?_, fun t => ⟨e.map_target (hball (hσ t)).1, ?_, (hball (hσ t)).2⟩⟩
  · have h1 : HasDerivAt (fun t => σ t • v) ((1 : ℝ) • v) 0 := hσd.smul_const v
    have h2 := hd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp [hσ0])
    rwa [one_smul] at h2
  · simp only [e.right_inv (hball (hσ t)).1, p]

/-- **Every tangent cocycle is the velocity of a smooth curve of irreducible representations.** -/
theorem exists_velocityCocycle_eq (ρ : IrreducibleRep g n d) (c : ρ.tangentCocycles) :
    ∃ (γ : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (h : γ 0 = ρ),
      hγ.velocityCocycle h = c := by
  set a : Tuple g n := fun x => ρ.1.1 (some x) with ha
  have hirr : FlatConnection.IsIrreducible a := isIrreducible_generators ρ
  obtain ⟨e, h0, he0, -, het, hlev, hed⟩ :=
    exists_relatorChart ((isIrreducible_iff hirr.1 a).1 hirr)
  let u : FreeGroup (Fin g × Fin 2) → suAlgebra n := fun w => ⟨c.1 w, c.2.1 w⟩
  let v : LinearMap.ker (relatorMap a) := ⟨fun x => u (FreeGroup.of x),
    (relatorMap_apply (a := a) (u := u) fun w w' => Subtype.ext (c.2.2.1 w w')).trans
      (Subtype.ext c.2.2.2)⟩
  have hev : ∀ᶠ X in 𝓝 (0 : Fin g × Fin 2 → suAlgebra n),
      FlatConnection.IsIrreducible (moved a X) := by
    have h1 : Continuous fun X : Fin g × Fin 2 → suAlgebra n => moved a X :=
      continuous_pi fun x => continuous_induced_rng.2 (contDiff_moved a x).continuous
    refine (h1.tendsto' 0 a (moved_zero a)).eventually ?_
    exact eventually_isIrreducible hirr
  obtain ⟨X, hX, hX0, hXd, hXm⟩ := exists_smoothCurve_of_chart h0 he0 het hed hev v
  choose γ hγ using fun t => exists_rep_of_lift_eq ρ (hXm t).2.2
    ((hlev _ (hXm t).1).2 (hXm t).2.1)
  have hval : ∀ t x, (γ t).holonomy (FreeGroup.of x) = (moved a (X t) x).1 := fun t x => by
    rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, hγ]
  have hsm : IsSmoothRepCurve γ := fun x i j => by
    simp only [hval]
    exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp
      ((contDiff_moved a x).comp hX)
  have hγ0 : γ 0 = ρ := by
    refine Subtype.ext (Subtype.ext (funext fun o => ?_))
    rcases o with _ | x
    · exact (γ 0).1.2.2.trans ρ.1.2.2.symm
    · rw [hγ, hX0, moved_zero]
  refine ⟨γ, hsm, hγ0, tangentCocycles_ext fun x => ?_⟩
  have h1 : HasDerivAt (fun t => (moved a (X t) x).1) (c.1 (FreeGroup.of x) * (a x).1) 0 := by
    have h2 := ((contDiff_moved a x).differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hXd hX0.symm
    rwa [hasFDerivAt_moved] at h2
  have h3 : ∀ i j, deriv (fun t => (moved a (X t) x).1 i j) 0 =
      (c.1 (FreeGroup.of x) * (a x).1) i j := fun i j =>
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      h1).deriv
  change (Matrix.of fun i j => deriv (fun t => (γ t).holonomy (FreeGroup.of x) i j) 0) *
    star ((γ 0).holonomy (FreeGroup.of x)) = _
  simp only [hval, h3, hX0, moved_zero]
  exact (mul_assoc _ _ _).trans ((congrArg _ (su_mul_star (a x))).trans (mul_one _))

end FurtherNotions
