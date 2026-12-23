/-
The trajectories of the flat three-torus without perturbation.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.GaugeAnalysis.TorusTurn
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian
import Canon.Lemmas.InstantonFloer.Admissible.TorusData

/-!
# Trajectories on the flat three-torus

On the flat three-torus without perturbation the linearised equation of each path of connections
commutes with the complex structure of a constant field, so its index is even.  Hence there are no
trajectories of odd index.

## Main results

* `FurtherNotions.InstantonFloer.even_of_hasIndex_torus`: **every path of connections has even index**.
* `FurtherNotions.InstantonFloer.trajectories_torus_eq_empty`: no trajectories have odd index.
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb InstantonFloer.Admissible
open GaugeAnalysis (chartKernel decayingSections agreeOnCharts_iff_sub)

noncomputable section

namespace FurtherNotions.InstantonFloer

section Algebra

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A complement of an invariant subspace of a complex vector space has even real dimension. -/
theorem even_of_complement {C : Submodule ℝ X} (J : X →ₗ[ℝ] X) (hJ2 : ∀ u, J (J u) = -u)
    (hC : ∀ u ∈ C, J u ∈ C) {R : Submodule ℝ C} (hR : ∀ y ∈ R, J.restrict hC y ∈ R) {m : ℕ}
    (z : Fin m → C) (h : ∀ y : C, ∃! c : Fin m → ℝ, y - ∑ j, c j • z j ∈ R) : Even m := by
  let f : (Fin m → ℝ) →ₗ[ℝ] C ⧸ R := R.mkQ.comp (Fintype.linearCombination ℝ z)
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun c hc => ?_, fun q => ?_⟩
    · have hc' : ∑ j, c j • z j ∈ R := by
        simpa [f, Fintype.linearCombination_apply] using (Submodule.Quotient.mk_eq_zero R).1 hc
      obtain ⟨c₀, -, huniq⟩ := h (∑ j, c j • z j)
      exact (huniq c (by simp)).trans (huniq 0 (by simpa using hc')).symm
    · obtain ⟨y, rfl⟩ := R.mkQ_surjective q
      obtain ⟨c, hc, -⟩ := h y
      exact ⟨c, ((Submodule.Quotient.eq R).2
        (by simpa [Fintype.linearCombination_apply] using R.neg_mem hc)).trans rfl⟩
  let φ := LinearEquiv.ofBijective f hf
  have := φ.finiteDimensional
  have h1 := GaugeAnalysis.TorusParity.even_finrank (Submodule.mapQ R R (J.restrict hC) hR) fun q => by
    obtain ⟨y, rfl⟩ := R.mkQ_surjective q
    exact congrArg R.mkQ (Subtype.ext (hJ2 y.1) : J.restrict hC (J.restrict hC y) = -y)
  rwa [← φ.finrank_eq, finrank_fin_fun] at h1

/-- An operator which commutes with a complex structure, up to a subspace that counts as zero, has
kernel and cokernel of even dimension. -/
theorem even_and_even {C N : Submodule ℝ X} {D : X → X}
    (hD : ∀ v ∈ C, ∀ v' ∈ C, ∀ a : ℝ, D (v + a • v') - (D v + a • D v') ∈ N)
    (J : X →ₗ[ℝ] X) (hJ2 : ∀ u, J (J u) = -u) (hC : ∀ u ∈ C, J u ∈ C) (hN : ∀ u ∈ N, J u ∈ N)
    (hc : ∀ u, D (J u) = J (D u)) {k m : ℕ} {v : Fin k → X} {z : Fin m → X}
    (hli : LinearIndependent ℝ v) (hker : ∀ j, v j ∈ C ∧ D (v j) ∈ N)
    (hspan : ∀ u ∈ C, D u ∈ N → u ∈ Submodule.span ℝ (range v)) (hz : ∀ j, z j ∈ C)
    (hex : ∀ y ∈ C, ∃! c : Fin m → ℝ, ∃ u ∈ C, D u + ∑ j, c j • z j - y ∈ N) :
    Even k ∧ Even m := by
  constructor
  · have hS : ∀ u ∈ Submodule.span ℝ (range v), J u ∈ Submodule.span ℝ (range v) :=
      Submodule.span_le (p := (Submodule.span ℝ (range v)).comap J).2 <|
        range_subset_iff.2 fun j => hspan _ (hC _ (hker j).1) (by
          rw [hc]
          exact hN _ (hker j).2)
    have := FiniteDimensional.span_of_finite ℝ (finite_range v)
    have h1 := GaugeAnalysis.TorusParity.even_finrank (J.restrict hS) fun u => Subtype.ext (hJ2 u.1)
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at h1
  · have h0 : D 0 ∈ N := by simpa using hD 0 C.zero_mem 0 C.zero_mem 1
    let R : Submodule ℝ C :=
      { carrier := {y | ∃ u ∈ C, D u - y ∈ N}
        zero_mem' := ⟨0, C.zero_mem, by simpa using h0⟩
        add_mem' := by
          rintro y y' ⟨u, hu, huy⟩ ⟨u', hu', huy'⟩
          refine ⟨u + (1 : ℝ) • u', C.add_mem hu (C.smul_mem 1 hu'), ?_⟩
          convert N.add_mem (hD u hu u' hu' 1) (N.add_mem huy huy') using 1
          simp only [Submodule.coe_add, one_smul]
          abel
        smul_mem' := by
          rintro a y ⟨u, hu, huy⟩
          refine ⟨0 + a • u, C.add_mem C.zero_mem (C.smul_mem a hu), ?_⟩
          convert N.add_mem (hD 0 C.zero_mem u hu a) (N.add_mem h0 (N.smul_mem a huy)) using 1
          rw [Submodule.coe_smul, smul_sub]
          abel }
    refine even_of_complement J hJ2 hC (R := R) ?_ (fun j => ⟨z j, hz j⟩) fun y => ?_
    · rintro y ⟨u, hu, huy⟩
      refine ⟨J u, hC u hu, ?_⟩
      rw [hc]
      simpa using hN _ huy
    · refine (existsUnique_congr fun c => exists_congr fun u => and_congr_right fun _ => ?_).1
        (hex y.1 y.2)
      rw [Submodule.coe_sub, Submodule.coe_sum]
      simp [sub_sub_eq_add_sub]

end Algebra

section Torus

open InstantonFloer.Admissible.TorusModel InstantonWeb.FlatModel GaugeAnalysis.TorusParity

variable {w : Set Torus} {P : BifoldBundle atlas} (L : SpinLift P (univ \ (∅ ∪ w)))

/-- The complex structure preserves the decaying sections over the cylinder. -/
theorem turn_mem_cylinderSections {u : ℝ → FramePair atlas} (hu : u ∈ cylinderSections P) :
    turn u ∈ cylinderSections P := by
  obtain ⟨hform, hsm, δ, hδ, hdec⟩ := hu
  refine ⟨fun t => isForm_pairI (hform t), fun i => ?_, δ, hδ, fun i C hC hCi k => ?_⟩
  · simp only [turn_apply, pairI_axisField]
    refine ⟨((hsm i).2 0).neg, fun μ => ?_⟩
    fin_cases μ
    · exact (hsm i).1
    · exact ((hsm i).2 2).neg
    · exact (hsm i).2 1
  · obtain ⟨c, hc⟩ := hdec i C hC hCi k
    refine ⟨c, fun t ht x hx => ?_⟩
    simp only [turn_apply, pairI_axisField]
    refine ⟨?_, fun μ => ?_⟩
    · simpa [norm_iteratedFDeriv_neg] using (hc t ht x hx).2 0
    fin_cases μ
    · simpa using (hc t ht x hx).1
    · simpa [norm_iteratedFDeriv_neg] using (hc t ht x hx).2 2
    · simpa using (hc t ht x hx).2 1

/-- The complex structure commutes with the linearised operator of each path. -/
theorem linearizedOperator_turn (B : ℝ → FrameOneForm atlas) (u : ℝ → FramePair atlas) :
    linearizedOperator metric ([] : Perturbation atlas univ w) L B (turn u) =
      turn (linearizedOperator metric ([] : Perturbation atlas univ w) L B u) := by
  funext t
  simp only [linearizedOperator, turn_apply, pairI_add, extendedHessian_pairI]
  refine congrArg (· + _) ?_
  simp only [pairI_axisField]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp
  · fin_cases μ <;> simp

/-- **Every path of connections of the flat torus has even index.** -/
theorem even_of_hasIndex_torus {B : ℝ → FrameOneForm atlas} {n : ℤ}
    (h : HasIndex metric ([] : Perturbation atlas univ w) L B n) : Even n := by
  obtain ⟨k, m, v, z, rfl, hli, hker, hspan, hz, hex⟩ := h
  have hJ0 : ∀ u ∈ chartKernel atlas, turn u ∈ chartKernel atlas := fun u hu t i x hx => by
    obtain ⟨h1, h2⟩ := hu t i x hx
    simp only [turn_apply, pairI_axisField]
    refine ⟨by simpa using congrFun h2 0, funext fun μ => ?_⟩
    fin_cases μ
    · simpa using h1
    · simpa using congrFun h2 2
    · simpa using congrFun h2 1
  obtain ⟨hk, hm⟩ := even_and_even (C := decayingSections P) (N := chartKernel atlas)
    (D := linearizedOperator metric ([] : Perturbation atlas univ w) L B)
    (fun v hv v' hv' a => agreeOnCharts_iff_sub.1
      (GaugeAnalysis.linearizedOperator_nil_add_smul metric L B hv hv' a))
    turn turn_turn (fun _ => turn_mem_cylinderSections) hJ0 (linearizedOperator_turn L B) hli
    (fun j => hker j) hspan hz fun y hy => by
      have h := hex y hy
      simp only [agreeOnCharts_iff_sub] at h
      exact h
  exact ((Int.even_coe_nat k).2 hk).sub ((Int.even_coe_nat m).2 hm)

variable {h : IsGoodUpTo metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle) 5}
  (d : OrientationData (data h))

/-- There are no trajectories of odd index on the flat torus. -/
theorem trajectories_torus_eq_empty (x y) {k : ℤ} (hk : Odd k) : d.trajectories x y k = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, h⟩ =>
    Int.not_even_iff_odd.2 hk (even_of_hasIndex_torus _ h)

end Torus

end FurtherNotions.InstantonFloer
