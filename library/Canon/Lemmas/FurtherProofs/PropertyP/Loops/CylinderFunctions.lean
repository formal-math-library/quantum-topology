/-
Combinations of cylinder functions and the perturbations which they give.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FiniteData
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TrajectoryQuantum
import Canon.Lemmas.InstantonFloer.PerturbationSeries

/-!
# Combinations of cylinder functions

A finite combination of cylinder functions on a closed three-manifold is an element of a space of
holonomy perturbations.  As the gradient of a function of connections is unique, every gradient of
the combination is that of the perturbation.

## Main definitions

* `FurtherProofs.PropertyP.cylinderFunctions f`: the combinations of cylinder functions.

## Main results

* `FurtherProofs.PropertyP.isGradient_unique`: there is one gradient at most.
* `FurtherProofs.PropertyP.exists_gradient_eq`: the perturbation of a combination.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory FarTopology.InstantonClosed InstantonFloer.Closed

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} (f : OrientedFrame o)

/-- The functions which are, at all connections, finite combinations of cylinder functions. -/
def cylinderFunctions : Submodule ℝ (Form N → ℝ) :=
  (Submodule.span ℝ (range fun (D : CylinderData N) (A : {A : Form N // IsConnection A}) =>
    D.eval f A)).comap (LinearMap.funLeft ℝ ℝ Subtype.val)

variable {f} {F : Form N → ℝ}

theorem mem_cylinderFunctions : F ∈ cylinderFunctions f ↔ ∃ c : CylinderData N →₀ ℝ,
    ∀ A, IsConnection A → F A = ∑ D ∈ c.support, c D * D.eval f A := by
  refine Finsupp.mem_span_range_iff_exists_finsupp.trans (exists_congr fun c =>
    ⟨fun h A hA => ?_, fun h => funext fun A => ?_⟩)
  · have h1 := congrFun h ⟨A, hA⟩
    rw [Finsupp.sum, Finset.sum_apply] at h1
    exact h1.symm
  · rw [Finsupp.sum, Finset.sum_apply]
    exact (h A A.2).symm

theorem eval_mem_cylinderFunctions (D : CylinderData N) : D.eval f ∈ cylinderFunctions f :=
  Submodule.subset_span ⟨D, rfl⟩

/-- Only the values at connections matter. -/
theorem mem_cylinderFunctions_of_eq {F' : Form N → ℝ} (hF : F ∈ cylinderFunctions f)
    (h : ∀ A, IsConnection A → F' A = F A) : F' ∈ cylinderFunctions f := by
  obtain ⟨c, hc⟩ := mem_cylinderFunctions.1 hF
  exact mem_cylinderFunctions.2 ⟨c, fun A hA => (h A hA).trans (hc A hA)⟩

variable [MeasurableSpace N] [BorelSpace N]

/-- The gradient depends only on the values at connections. -/
theorem isGradient_congr {F' : Form N → ℝ} {A ν : Form N} (hA : IsConnection A)
    (h : ∀ A, IsConnection A → F A = F' A) (hF : IsGradient f F A ν) : IsGradient f F' A ν :=
  ⟨hF.1, fun b hb hc => by
    simpa only [fun s : ℝ => h (A + s • b) (hA.add (hb.smul s))] using hF.2 b hb hc⟩

theorem isGradient_zero {A : Form N} : IsGradient f 0 A 0 :=
  ⟨fun _ => ⟨contMDiff_const, fun _ => rfl⟩, fun b _ _ => by
    simpa [l2Inner] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩

theorem isGradient_smul {A ν : Form N} (c : ℝ) (h : IsGradient f F A ν) :
    IsGradient f (c • F) A (c • ν) :=
  ⟨h.1.smul c, fun b hb hc => ((h.2 b hb hc).const_mul c).congr_deriv (by
    simp [l2Inner, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul])⟩

variable [CompactSpace N]

theorem isGradient_add {F' : Form N → ℝ} {A ν ν' : Form N} (h : IsGradient f F A ν)
    (h' : IsGradient f F' A ν') : IsGradient f (F + F') A (ν + ν') :=
  ⟨h.1.add h'.1, fun b hb hc => ((h.2 b hb hc).add (h'.2 b hb hc)).congr_deriv (by
    simp only [l2Inner, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
    exact (integral_add (integrable_inner_forms f (fun a => (h.1 a).1.continuous)
      fun a => (hb a).1.continuous) (integrable_inner_forms f (fun a => (h'.1 a).1.continuous)
        fun a => (hb a).1.continuous)).symm)⟩

/-- **There is one gradient at most.** -/
theorem isGradient_unique {A ν ν' : Form N} (h : IsGradient f F A ν) (h' : IsGradient f F A ν') :
    ν = ν' := by
  have hc : ∀ {b : Form N}, IsConnection b → ∀ a, Continuous (b a) :=
    fun hb a => (hb a).1.continuous
  have h1 : IsConnection (ν + (-1 : ℝ) • ν') := h.1.add (h'.1.smul (-1))
  have h2 := (h.2 _ h1 fun _ => .of_compactSpace _).unique (h'.2 _ h1 fun _ => .of_compactSpace _)
  have h3 : l2Inner f (ν + (-1 : ℝ) • ν') (ν + (-1 : ℝ) • ν') = 0 := by
    rw [← sub_eq_zero.2 h2, l2Inner, l2Inner, l2Inner,
      ← integral_sub (integrable_inner_forms f (hc h.1) (hc h1))
        (integrable_inner_forms f (hc h'.1) (hc h1))]
    simp only [← Finset.sum_sub_distrib, ← inner_sub_left]
    simp [sub_eq_add_neg]
  have h4 := eq_zero_of_l2Inner_self_eq_zero (hc h1) h3
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h4

variable [T2Space N]

/-- **The perturbation of a combination** of cylinder functions. -/
theorem exists_gradient_eq (hF : F ∈ cylinderFunctions f) :
    ∃ (P : PerturbationFamily f) (π : P.Element), ∀ A ν, IsConnection A → IsGradient f F A ν →
      P.gradient π A = ν := by
  classical
  obtain ⟨c, hc⟩ := mem_cylinderFunctions.1 hF
  set m := c.support.card
  set e := c.support.equivFin
  obtain ⟨P, hP⟩ := exists_perturbationSpace_data f fun j => (e.symm j : CylinderData N)
  set p : ℕ → ℝ := fun i => if h : i < m then c (e.symm ⟨i, h⟩) else 0
  have hp : ∀ i ∉ Finset.range m, p i = 0 := fun i hi => dif_neg (by simpa using hi)
  let π : P.Element := ⟨p, summable_of_ne_finset_zero (s := Finset.range m) fun i hi => by
    rw [hp i hi, abs_zero, mul_zero]⟩
  refine ⟨P.toPerturbationFamily, π, fun A ν hA hν => isGradient_unique
    (P.isGradient_gradient π hA) (isGradient_congr hA (fun B hB => ?_) hν)⟩
  rw [hc B hB, PerturbationFamily.eval, tsum_eq_sum (s := Finset.range m) fun i hi => by
    rw [show π.1 i = 0 from hp i hi, zero_mul], Finset.sum_range]
  rw [← Finset.sum_coe_sort, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hP, show π.1 j = c (e.symm j) from dif_pos j.2]

end FurtherProofs.PropertyP
