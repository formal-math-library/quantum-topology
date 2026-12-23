/-
Harmonic forms with values in a flat bundle over a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.AntiSelfDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ParallelPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PrimitiveAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# The index for flat bundles

Let `F` be a bundle without curvature over a closed four-manifold `M`, and let `f : X → M` be an
open map from a simply connected space whose fibres are the orbits of one map `r`.  If every closed
one-form is exact as soon as it is exact over the range of `f`, then the index of the deformation
operator is not positive.  A harmonic form has a primitive along `f` with any value at one point,
and the change of the primitive along `r` gives at most as many conditions as there are values.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.index_imaginaryForms_nonpos_of_monodromy`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A space has at most the dimension of a space `W` of values if the pairs on which a function with
these values vanishes have the first part zero and the second part in `W`. -/
private theorem finrank_le_of_pairs {K Q : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q]
    [Module ℝ Q] [FiniteDimensional ℝ K] [FiniteDimensional ℝ Q] (Ψ : K × Q →ₗ[ℝ] Q)
    {W : Submodule ℝ Q} (h : ∀ p, Ψ p = 0 → p.1 = 0 ∧ p.2 ∈ W) : finrank ℝ K ≤ finrank ℝ W := by
  have h1 := Ψ.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le Ψ.range
  rw [finrank_prod] at h1
  have h3 : finrank ℝ Ψ.ker ≤ finrank ℝ W := by
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict W
      (LinearMap.snd ℝ K Q ∘ₗ Ψ.ker.subtype) fun p => (h p.1 p.2).2)
        ((injective_iff_map_eq_zero _).2 fun p hp => Subtype.ext (Prod.ext (h p.1 p.2).1 ?_))
    exact congrArg Subtype.val hp
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- An exact one-form without divergence vanishes. -/
theorem MetricBundle.eq_zero_of_divergence_eq_zero {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {s : M → V} (hs : F.IsSmooth s) (h : ∀ x, F.divergence (F.gradient s) x = 0) :
    F.gradient s = 0 := by
  have h1 := isSmooth_gradient hs
  have h2 := F.integral_inner_divergence hs h1 (.inl (.of_compactSpace _))
  simp only [h, inner_zero_right, integral_zero, zero_eq_neg, real_inner_self_eq_norm_sq] at h2
  have h3 : Continuous fun x => ‖F.gradient s x‖ ^ 2 := h1.continuous_norm.pow 2
  have h4 := (h3.ae_eq_iff_eq T.volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => by positivity)
      (h3.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h2)
  exact funext fun x => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h4 x))

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {X : Type*} [TopologicalSpace X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {f : X → M} {r : X → X}

/-- **The index for a flat bundle** over a closed four-manifold. -/
theorem QuaternionBundle.index_imaginaryForms_nonpos_of_monodromy (hE : finrank ℝ E = 4)
    (h0 : ∀ i j x, F.curvatureMap i j x = 0) (hf : Continuous f) (hfo : IsOpenMap f)
    (hr : Continuous r) (hfr : f ∘ r = f)
    (hfib : ∀ u : X → ℍ[ℝ], u ∘ r = u → ∀ x z, f x = f z → u x = u z) (x₀ : X)
    (hext : ∀ (a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (s : M → ℍ[ℝ]), F.forms.IsSmooth a →
      (∀ i j x, F.extDeriv a i j x = 0) →
        (∀ x, F.IsSmoothAt s (f x) ∧ F.gradient s (f x) = a (f x)) →
          ∃ σ, F.IsSmooth σ ∧ F.gradient σ = a ∧ σ (f x₀) = s (f x₀)) :
    (F.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index ≤ 0 := by
  set K := (F.imaginaryForms.diracOperator imaginarySymbol 0).ker
  have hK : FiniteDimensional ℝ K := (F.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
    isDiracSymbol_imaginarySymbol 0).1.finite_ker
  set P := F.parallelSections ⊓ Submodule.pi univ fun _ : M => imaginary
  have hP := F.finite_parallelSections
  -- the harmonic forms and their primitives
  choose w hw hw1 hw2 using fun J : K => exists_isJet_of_mem_ker hE h0 J.2
  let a (J : K) (y : M) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := toForm (w J y)
  have ha (J : K) : F.IsConnection (a J) := isConnection_toForm (hw J).isSmooth
  choose u hu hu0 using fun p : K × imaginary => MetricBundle.exists_isPrimitiveAlong (ha p.1).1 hf
    (fun _ => .of_forall fun y i j => h0 i j y) (fun _ => .of_forall fun y i j => hw2 p.1 i j y) x₀
      (p.2 : ℍ[ℝ])
  have hwadd (J J' : K) : w (J + J') = fun y => w J y + w J' y :=
    (hw (J + J')).section_eq ((hw J).add (hw J'))
  have hwsmul (c : ℝ) (J : K) : w (c • J) = fun y => c • w J y :=
    (hw (c • J)).section_eq ((hw J).smul c)
  have hadd (p p' : K × imaginary) : u (p + p') = fun x => u p x + u p' x := by
    have h1 := (hu p).add (hu p')
    have h2 : (fun y => a p.1 y + a p'.1 y) = a (p + p').1 := funext fun y => by
      simp [a, hwadd]
    rw [h2] at h1
    exact (hu (p + p')).ext h1 hf (x := x₀) (by simp [hu0])
  have hsmul (c : ℝ) (p : K × imaginary) : u (c • p) = fun x => c • u p x := by
    have h1 := (hu p).const_smul c
    have h2 : (fun y => c • a p.1 y) = a (c • p).1 := funext fun y => by
      simp [a, hwsmul]
    rw [h2] at h1
    exact (hu (c • p)).ext h1 hf (x := x₀) (by simp [hu0])
  have huim (p : K × imaginary) : (fun x => (u p x).im) = u p := by
    refine MetricBundle.IsPrimitiveAlong.ext (F := F.toMetricBundle) (a := a p.1) (fun x => ?_)
      (hu p) hf (x := x₀) ?_
    · obtain ⟨s, hs, hus⟩ := hu p x
      refine ⟨fun y => (s y).im, hs.mono fun y hy => ⟨?_, PiLp.ext fun i => ?_⟩,
        hus.mono fun z hz => congrArg Quaternion.im hz⟩
      · exact F.isParallel_im.isSmoothAt hy.1
      · refine (F.isParallel_im.deriv hy.1.isDiffAt i).trans ((congrArg Quaternion.im
          (congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v i) hy.2)).trans ?_)
        exact PropertyP.eq_im ((ha p.1).2 y i)
    · rw [hu0]
      exact PropertyP.eq_im p.2.2
  have hure (p : K × imaginary) (x : X) : (u p x).re = 0 := by
    rw [← congrFun (huim p) x]
    rfl
  -- the change of the primitives along `r`
  let Ψ : K × imaginary →ₗ[ℝ] imaginary :=
    { toFun := fun p => ⟨u p (r x₀) - u p x₀, by
        show (u p (r x₀) - u p x₀).re = 0
        rw [Quaternion.re_sub, hure, hure, sub_zero]⟩
      map_add' := fun p p' => Subtype.ext (by simp [hadd, add_sub_add_comm])
      map_smul' := fun c p => Subtype.ext (by simp [hsmul, smul_sub]) }
  let ev : P →ₗ[ℝ] imaginary :=
    { toFun := fun σ => ⟨σ.1 (f x₀), σ.2.2 (f x₀) (mem_univ _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine index_imaginaryForms_nonpos ((finrank_le_of_pairs Ψ (W := ev.range) fun p hp => ?_).trans
    ev.finrank_range_le)
  -- without a change they descend to the manifold
  have h1 : u p ∘ r = u p := by
    have h1 := (hu p).comp hr
    rw [hfr] at h1
    exact h1.ext (hu p) hf (sub_eq_zero.1 (congrArg Subtype.val hp))
  obtain ⟨s, hs, hsu⟩ := (hu p).exists_section hfo (hfib (u p) h1)
  obtain ⟨σ, hσ, hσa, hσ0⟩ := hext (a p.1) s (ha p.1).1 (hw2 p.1) hs
  have h2 : a p.1 = 0 := by
    rw [← hσa]
    exact MetricBundle.eq_zero_of_divergence_eq_zero hσ fun x => hσa ▸ hw1 p.1 x
  refine ⟨?_, ⟨fun x => (σ x).im, F.isParallel_im.mem_parallelSections ⟨hσ, hσa.trans h2⟩,
    fun x _ => rfl⟩, Subtype.ext ?_⟩
  · have h3 : w p.1 = 0 := funext fun y => toForm.injective <|
      (congrFun h2 y).trans (map_zero toForm).symm
    have h4 := hw p.1
    rw [h3] at h4
    exact Subtype.ext (Subtype.ext (h4.eq MetricBundle.IsJet.zero))
  · show (σ (f x₀)).im = p.2
    rw [hσ0, hsu, hu0]
    exact PropertyP.eq_im p.2.2

end FurtherProofs.InstantonKnot
