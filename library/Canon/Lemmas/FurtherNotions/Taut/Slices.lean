import Canon.Lemmas.Topology.Pseudogroup.Leaves
import Canon.Lemmas.Topology.Pseudogroup.RootFoliation
import Canon.Lemmas.Topology.Pseudogroup.Taut
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Transversals of the slices of a product

A curve of `L × C` is transverse to the slices `L × {c}` where its second component has a
non-zero velocity.  So a vertical line crosses all horizontal planes of space transversally, and in
the product of the plane with two circles every leaf meets a closed transversal.
-/

namespace FurtherNotions

open Topology Topology.Pseudogroup Set Filter
open scoped Manifold ContDiff

variable {E L C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace L]
  [TopologicalSpace C] [ChartedSpace E L] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C]
  [T2Space L] [T2Space C] [SecondCountableTopology L] [SecondCountableTopology C]

/-- Where the second component of a curve has a non-zero velocity, the velocity of the curve is not
tangent to the slice. -/
theorem velocity_notMem_range_slices [IsManifold 𝓘(ℝ, E) 1 L] [IsManifold (𝓡 1) 1 C]
    {γ : ℝ → L × C} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod (𝓡 1)) γ t)
    (hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => (γ s).2) t (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0)
    {φ : OpenPartialHomeomorph (L × C) (E × EuclideanSpace ℝ (Fin 1))}
    (hφ : φ ∈ (productFoliation E (EuclideanSpace ℝ (Fin 1)) L C).charts)
    (hC1 : IsLeafwiseC1Chart (𝓘(ℝ, E).prod (𝓡 1)) φ) (ht : γ t ∈ φ.source) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod (𝓡 1)) γ t (1 : ℝ) : E × EuclideanSpace ℝ (Fin 1)) ∉
      range fun v : E => (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod (𝓡 1))
        (fun u => φ.symm (u, (φ (γ t)).2)) (φ (γ t)).1 v : E × EuclideanSpace ℝ (Fin 1)) := by
  rintro ⟨v, hv'⟩
  set q := φ (γ t) with hq
  set P := fun u : E => φ.symm (u, q.2) with hP
  have hqt : q ∈ φ.target := φ.map_source ht
  have hPq : P q.1 = γ t := φ.left_inv ht
  obtain ⟨k, hk, he⟩ := eventually_snd_eq_productFoliation hφ ht
  have hcont : ContinuousAt P q.1 := (φ.continuousAt_symm hqt).comp
    (f := fun u => (u, q.2)) (continuous_id.prodMk continuous_const).continuousAt
  have htgt : ∀ᶠ u in 𝓝 q.1, (u, q.2) ∈ φ.target :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (φ.open_target.mem_nhds hqt)
  -- the second component is constant along the plaque
  have hconst : (fun u => (P u).2) =ᶠ[𝓝 q.1] fun _ => (γ t).2 := by
    have hcont' : Tendsto P (𝓝 q.1) (𝓝 (γ t)) := hPq ▸ hcont.tendsto
    filter_upwards [hcont'.eventually he, htgt] with u hu hu'
    refine k.injOn hu.1 hk ?_
    rw [← hu.2, ← he.self_of_nhds.2, φ.right_inv hu']
  have h1 := mfderiv_comp_apply q.1
    (mdifferentiableAt_snd (I := 𝓘(ℝ, E)) (I' := 𝓡 1) (x := P q.1)) (hC1.1 q hqt).1 v
  have h2 : (mfderiv 𝓘(ℝ, E) (𝓡 1) (Prod.snd ∘ P) q.1 v : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [show Prod.snd ∘ P = fun u => (P u).2 from rfl, hconst.mfderiv_eq, mfderiv_const]
    rfl
  have h3 := mfderiv_comp_apply t
    (mdifferentiableAt_snd (I := 𝓘(ℝ, E)) (I' := 𝓡 1) (x := γ t)) hγ (1 : ℝ)
  refine hv (h3.trans ?_)
  rw [mfderiv_snd] at h1 ⊢
  exact (congrArg Prod.snd hv').symm.trans (h1.symm.trans h2)

variable (E L C) in
/-- The slices of a product have a continuous field of tangent planes. -/
theorem hasContinuousTangentField_slices [IsManifold 𝓘(ℝ, E) 1 L] [IsManifold (𝓡 1) 1 C] :
    HasContinuousTangentField (𝓘(ℝ, E).prod (𝓡 1))
      (productFoliation E (EuclideanSpace ℝ (Fin 1)) L C) := fun x =>
  ⟨_, prod_mem_charts_productFoliation (chartAt _ x.1) (chartAt _ x.2),
    ⟨mem_chart_source _ _, mem_chart_source _ _⟩,
    isLeafwiseC1Chart_of_contMDiffOn
      ((contMDiffOn_chart.comp contMDiff_fst.contMDiffOn fun _ h => h.1).prodMk_space
        (contMDiffOn_chart.comp contMDiff_snd.contMDiffOn fun _ h => h.2))
      ((contMDiffOn_chart_symm.comp contDiff_fst.contMDiff.contMDiffOn fun _ h => h.1).prodMk
        (contMDiffOn_chart_symm.comp contDiff_snd.contMDiff.contMDiffOn fun _ h => h.2))⟩

omit [T2Space C] [SecondCountableTopology C] in
/-- The curve once around the circle has a non-zero velocity, also when the circle is sent to a
one-dimensional manifold from which it can be read back. -/
theorem velocity_comp_circleExp_ne_zero {f : Circle → C} {g : C → Circle}
    (hf : ContMDiff (𝓡 1) (𝓡 1) 1 f) (hg : ContMDiff (𝓡 1) (𝓡 1) 1 g) (hgf : ∀ z, g (f z) = z)
    (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => f (Circle.exp (2 * Real.pi * s))) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 fun z : C => (g z : ℂ) := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hg
  intro h
  have h1 := mfderiv_comp_apply t (hcoe.mdifferentiableAt one_ne_zero)
    ((hf.comp hexp).mdifferentiableAt one_ne_zero) (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) t := by
    have h3 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (h3.ofReal_comp.mul_const Complex.I).cexp
  have h4 : (fun z : C => (g z : ℂ)) ∘ (f ∘ fun s : ℝ => Circle.exp (2 * Real.pi * s)) =
      fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) :=
    funext fun s => by
      simp only [Function.comp_apply, hgf, Circle.coe_exp]
  rw [h4, mfderiv_eq_fderiv] at h1
  have h5 := ((fderiv_apply_one_eq_deriv (𝕜 := ℝ) (x := t)).trans h2.deriv).symm.trans
    (h1.trans ((congrArg _ h).trans (map_zero _)))
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne') Complex.I_ne_zero) h5

/-- In the product of the plane with two circles every leaf meets a continuously differentiable
closed transversal. -/
theorem exists_isC1ClosedTransversal_two_circles
    (p : EuclideanSpace ℝ (Fin 2) × (Circle ⊕ Circle)) :
    ∃ γ, IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1)) (productFoliation (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) γ ∧
      ∃ t, γ t ∈ leaf (productFoliation (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) p := by
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have key : ∀ (f : Circle → Circle ⊕ Circle) (g : Circle ⊕ Circle → Circle),
      ContMDiff (𝓡 1) (𝓡 1) 1 f → ContMDiff (𝓡 1) (𝓡 1) 1 g → (∀ z, g (f z) = z) →
      ∀ z, p.2 = f z → ∃ γ, IsC1ClosedTransversal ((𝓡 2).prod (𝓡 1))
        (productFoliation (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) γ ∧
        ∃ t, γ t ∈ leaf (productFoliation (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2)) (Circle ⊕ Circle)) p := by
    intro f g hf hg hgf z hz
    have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1)) 1
        fun s : ℝ => (p.1, f (Circle.exp (2 * Real.pi * s))) :=
      contMDiff_const.prodMk (hf.comp hexp)
    refine ⟨_, ⟨hasContinuousTangentField_slices _ _ _, hγ, fun s => ?_, fun t φ hφ hC1 ht => ?_⟩,
      Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
    · simp only
      rw [mul_add, mul_one, Circle.periodic_exp]
    · exact velocity_notMem_range_slices (hγ.mdifferentiableAt one_ne_zero)
        (velocity_comp_circleExp_ne_zero hf hg hgf t) hφ hC1 ht
    · rw [leaf_productFoliation, mem_ofPred_eq, hz, mul_div_cancel₀ _ Real.two_pi_pos.ne',
        Circle.exp_arg]
  rcases hp : p.2 with z | z
  · exact key Sum.inl (Sum.elim id id) ContMDiff.inl (contMDiff_id.sumElim contMDiff_id)
      (fun _ => rfl) z hp
  · exact key Sum.inr (Sum.elim id id) ContMDiff.inr (contMDiff_id.sumElim contMDiff_id)
      (fun _ => rfl) z hp

end FurtherNotions
