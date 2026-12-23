/-
Paths that join two singular connections, over the orbifold of a link with an arc.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitOperators
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# The terms along a path that joins two connections

A path that joins two singular connections is one over the orbifold.  The parts of order zero of the
extended Hessians along it are continuous, and do not depend on the time outside a compact set.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.AreJoinedTerms`: the terms along the path.

## Main results

* `FurtherProofs.Orbifold.IsSphere.toForm_endPath`: the path over the orbifold.
* `FurtherProofs.Orbifold.SliceTerm.exists_areJoinedTerms`: the terms along the path.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter UniformSpace SingularInstanton
open FurtherProofs.InstantonKnot (readForm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

theorem endTransition_mem (t : ℝ) : endTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem endTransition_eq_one {t : ℝ} (ht : t ≤ -1) : endTransition t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem endTransition_eq_zero {t : ℝ} (ht : 0 ≤ t) : endTransition t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

section Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- `K` are the terms along the path that joins the connection `B` to the connection `A`. -/
structure SliceTerm.AreJoinedTerms (S : SliceTerm F) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (K : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)) : Prop where
  isConnectionPath : F.IsConnectionPath fun t => A + endTransition t • (B - A)
  apply_eq (t : ℝ) : K t = S.limitTerm (isConnectionPath.isConnection t)
  apply_of_le {t : ℝ} : t ≤ -1 → K t = S.limitTerm hB
  apply_of_ge {t : ℝ} : 0 ≤ t → K t = S.limitTerm hA

/-- **The terms along a path** that joins the connection `B` to the connection `A`. -/
theorem SliceTerm.exists_areJoinedTerms (S : SliceTerm F) (hA : F.IsConnection A)
    (hB : F.IsConnection B) : ∃ K, S.AreJoinedTerms hA hB K := by
  have hc := isConnectionPath_line hA hB contDiff_endTransition
  obtain ⟨b, hb⟩ := S.exists_limitTerm_line hA hB contDiff_endTransition.continuous
    endTransition_mem hc.isConnection
  have h1 {C C' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hC : F.IsConnection C)
      (hC' : F.IsConnection C') (e : C = C') : S.limitTerm hC = S.limitTerm hC' := by
    subst e
    rfl
  refine ⟨b, hc, hb, fun {t} ht => (hb t).trans (h1 _ _ ?_), fun {t} ht => (hb t).trans (h1 _ _ ?_)⟩
  · rw [endTransition_eq_one ht, one_smul, add_sub_cancel]
  · rw [endTransition_eq_zero ht, zero_smul, add_zero]

section Limits

variable {S : SliceTerm F} {hA : F.IsConnection A} {hB : F.IsConnection B}
  {K : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
    Completion (SmoothSection F.imaginaryPairs)} (h : S.AreJoinedTerms hA hB K)
include h

theorem SliceTerm.AreJoinedTerms.tendsto_atBot : Tendsto K atBot (𝓝 (S.limitTerm hB)) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot (-1)).mono fun _ ht => (h.apply_of_le ht).symm)

theorem SliceTerm.AreJoinedTerms.tendsto_atTop : Tendsto K atTop (𝓝 (S.limitTerm hA)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ht => (h.apply_of_ge ht).symm)

end Limits

end Terms

namespace IsSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  {V : Set ℍ[ℝ]} {G R : Gram} {A₀ θ β b : Form} {F : QuaternionBundle T} {r : X → ℍ[ℝ]}
  {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The one-form over the orbifold which is a given one over `V`. -/
theorem toForm_eq (h : IsSphere V G A₀ R F r) (ha : F.IsConnection a)
    (e : ∀ x, r x ∈ V → a x = readForm R r b x) : toForm V R r F b = a := by
  have h1 := h.toSection_eq (f := fun x => WithLp.toLp 2 (0, a x)) (u := (0, b))
    (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ha.1⟩) fun x hx =>
      congrArg (fun c => WithLp.toLp 2 ((0 : ℍ[ℝ]), c)) (e x hx)
  exact funext fun x => congrArg WithLp.snd (congrFun h1 x)

variable [CompactSpace (OrbifoldSpace.Cover I X)] (h : IsSphere V G A₀ R F r)
  (hθ : θ ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀)

include h hθ hβ

/-- **The path that joins two connections** over the orbifold. -/
theorem toForm_endPath (s : ℝ → ℝ) (t : ℝ) : toForm V R r F (endPath θ β s t - A₀) =
    toForm V R r F (β - A₀) +
      s t • (toForm V R r F (θ - A₀) - toForm V R r F (β - A₀)) := by
  have h1 := h.isConnection_toForm hθ
  have h2 := h.isConnection_toForm hβ
  refine h.toForm_eq (h2.add ((h1.sub h2).const_smul _)) fun x hx => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, toForm_apply _ hx]
  refine PiLp.ext fun i => ?_
  simp [readForm, endPath, Fin.sum_univ_three]
  module

/-- The connections of the path are singular connections. -/
theorem endPath_mem (s : ℝ → ℝ) (t : ℝ) : endPath θ β s t ∈ configurationSpace V G A₀ := by
  have h1 := h.isConnection_toForm hθ
  have h2 := h.isConnection_toForm hβ
  have h3 := h2.add ((h1.sub h2).const_smul (s t))
  refine h.isOrbifoldSmooth_of_isSmooth (f := fun x => WithLp.toLp 2 (0,
      (toForm V R r F (β - A₀) + s t • (toForm V R r F (θ - A₀) -
        toForm V R r F (β - A₀))) x))
    (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, h3.1⟩) hβ.1 (fun i => ?_)
    (fun q hq => ⟨rfl, fun i => ?_⟩) fun x hx => ?_
  · refine ((hβ.2.1 i).add (((hθ.2.1 i).sub (hβ.2.1 i)).const_smul (s t))).congr
      fun q _ => ?_
    simp only [endPath, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module
  · have e : (endPath θ β s t - A₀) i q = (1 - s t) • (β i q - A₀ i q) +
        s t • (θ i q - A₀ i q) := by
      simp only [endPath, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      module
    have h4 : (θ i q - A₀ i q).re = 0 := (hθ.2.2.1 q hq).2 i
    have h5 : (β i q - A₀ i q).re = 0 := (hβ.2.2.1 q hq).2 i
    change ((endPath θ β s t - A₀) i q).re = 0
    rw [e, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, h4, h5]
    simp
  · rw [← h.toForm_endPath hθ hβ, toForm_apply _ hx]
    rfl

end IsSphere

end FurtherProofs.Orbifold
