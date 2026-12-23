/-
Lagrangian submanifolds with finite first homology have gradings.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases

/-!
# Gradings of Lagrangian submanifolds with finite first homology

A map to the circle from a space with finite first homology lifts to the real numbers.  So the
squared phases of a connected Lagrangian submanifold with finite first homology have a lift.

## Main results

* `FurtherNotions.KahlerFloer.exists_lift_of_finite_homology`: lifts of maps to the circle.
* `FurtherNotions.KahlerFloer.exists_isGrading_of_finite_homology`: gradings.
-/

open AlgebraicTopology EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov SeidelSmith Set
open Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.KahlerFloer

/-- A map to the circle from a connected space with finite first homology has a lift to the real
numbers. -/
theorem exists_lift_of_finite_homology {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))] (f : C(X, Circle)) :
    ∃ θ : C(X, ℝ), ∀ x, Circle.exp (2 * Real.pi * θ x) = f x := by
  have hc (a : X) : ContinuousAt (fun y => Complex.arg (f y / f a : Circle)) a := by
    refine ContinuousAt.comp (g := Complex.arg) ?_
      (f := fun y => ((f y / f a : Circle) : ℂ)) (by fun_prop)
    rw [div_self', Circle.coe_one]
    exact Complex.continuousAt_arg Complex.one_mem_slitPlane
  have h0 (a : X) : Complex.arg (f a / f a : Circle) = 0 := by
    rw [div_self', Circle.coe_one, Complex.arg_one]
  have hs (a : X) : ∀ᶠ y in 𝓝 a, |Complex.arg (f y / f a : Circle)| < Real.pi / 2 := by
    refine (hc a).abs.eventually_lt continuousAt_const ?_
    rw [h0, abs_zero]
    positivity
  have hφ : IsLocalCocycle fun a y => Multiplicative.ofAdd (Complex.arg (f y / f a : Circle)) :=
    { self := fun a => by simp
      trans := fun a => by
        filter_upwards [hs a] with b hb
        filter_upwards [hs b] with z hz
        have h1 : ((f z / f a : Circle) : ℂ) = (f b / f a : Circle) * (f z / f b : Circle) := by
          rw [← Circle.coe_mul, div_mul_div_comm, mul_comm (f b), mul_div_mul_right_eq_div]
        rw [← ofAdd_add, h1, (Complex.arg_mul_eq_add_arg_iff (Circle.coe_ne_zero _)
          (Circle.coe_ne_zero _)).2]
        rw [abs_lt] at hb hz
        constructor <;> linarith }
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨g, hg⟩ := hφ.exists_potential x₀ (FundamentalGroup.eq_one_of_finite_homology x₀ _)
  let G : X → ℝ := fun x => Multiplicative.toAdd (g x)
  have hG (a : X) : ∀ᶠ y in 𝓝 a, G y = G a + Complex.arg (f y / f a : Circle) :=
    (hg a).mono fun y hy => by simp [G, hy]
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun a =>
    (continuousAt_const.add (hc a)).congr ((hG a).mono fun y hy => hy.symm)
  have hloc : IsLocallyConstant fun y => Circle.exp (G y) / f y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
      filter_upwards [hG a] with y hy
      rw [hy, Circle.exp_add, Circle.exp_arg, mul_div_assoc, div_div_cancel_left, div_eq_mul_inv]
  obtain ⟨t, ht⟩ := Circle.exp_surjective (Circle.exp (G x₀) / f x₀)
  refine ⟨⟨fun x => (G x - t) / (2 * Real.pi), by fun_prop⟩, fun x => ?_⟩
  have h1 := hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀)
  change Circle.exp (2 * Real.pi * ((G x - t) / (2 * Real.pi))) = f x
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_sub, ht, ← h1, div_div_cancel]

/-- **A connected Lagrangian submanifold with finite first homology has a grading.** -/
theorem exists_isGrading_of_finite_homology {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} (hι : IsKahlerEmbedding (d := d) ι)
    (hη : IsVolumeFormOn (range ι) η) {L : Set E} (hLι : L ⊆ range ι)
    (hL : HigherBord.IsSubmanifold d L)
    (hω : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0)
    [PathConnectedSpace L] [LocallyPathConnectedSpace L]
    [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of L))] : ∃ θ, IsGrading η L θ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hT {y v : E} (hv : v ∈ tangent L y) : v ∈ tangent (range ι) y :=
    Submodule.span_mono (tangentConeAt_mono hLι) hv
  obtain ⟨f, hf⟩ := exists_continuousMap_phase_tangent hL
    (hη.1.mono fun p hp => ⟨hLι hp.1, fun i => hT (hp.2 i)⟩) fun y hy v hv hvL => by
    obtain ⟨z, rfl⟩ := hLι hy
    obtain ⟨w, hw, hw0⟩ := hη.2 _ (mem_range_self z)
    have hi : Function.Injective (complexDifferential hι z) :=
      injective_mfderiv_of_isKahlerEmbedding hι z
    have hr {v : E} (hv : v ∈ tangent (range ι) (ι z)) :
        v ∈ LinearMap.range (complexDifferential hι z) := (mem_tangent_range_iff hι).1 hv
    exact apply_ne_zero_of_isotropic (by rw [LinearMap.finrank_range_of_inj hi]; simp)
      (fun i => hr (hw i)) hw0 hv (fun i => hr (hT (hvL i))) fun i j =>
        hω _ hy _ (hvL i) _ (hvL j)
  obtain ⟨θ, hθ⟩ := exists_lift_of_finite_homology f
  classical
  have h1 (y : L) : (if h : (y : E) ∈ L then θ ⟨y, h⟩ else 0) = θ y := dif_pos y.2
  refine ⟨fun y => if h : y ∈ L then θ ⟨y, h⟩ else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact θ.continuous.congr fun y => (h1 y).symm
  · have h2 := hf ⟨y, hy⟩
    rw [← hθ, ← h1] at h2
    exact h2

end FurtherNotions.KahlerFloer
