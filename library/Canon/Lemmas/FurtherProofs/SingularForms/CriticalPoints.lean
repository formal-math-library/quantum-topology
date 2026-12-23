/-
Critical points of the perturbed Chern-Simons function of singular connections, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.SingularForms.Curvature
import Canon.Lemmas.FurtherProofs.SingularForms.SphereHessian

/-!
# Critical points over the three-sphere as an orbifold

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The curvature
of a singular connection, and the gradient of the perturbed Chern-Simons function, are those of the
connection over the orbifold.  So the critical points are the same.

## Main results

* `FurtherProofs.Orbifold.IsSphere.curvature_toForm`: curvatures.
* `FurtherProofs.Orbifold.IsSphere.gradient_toForm`: the gradient of the perturbed Chern-Simons
  function.
* `FurtherProofs.Orbifold.IsSphere.isCritical_toForm_iff`: critical points.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Manifold Filter
open FurtherProofs.InstantonKnot (readForm readPair)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ B : Form} {R : Gram} {r : X → ℍ[ℝ]} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x : X}
  [MeasurableSpace E] [BorelSpace E]

/-- The Gram matrices have positive determinant. -/
theorem det_gram_pos (h : IsSphere V G A₀ R F r) {q : ℍ[ℝ]} (hq : q ∈ V) : 0 < (G q).det := by
  rw [← Real.sqrt_pos, h.isReading.sqrt_det hq]
  exact inv_pos.2 (h.isReading.det_pos hq)

/-- The star of the star of a one-form. -/
theorem starTwo_starOne (h : IsSphere V G A₀ R F r) (b : Form) {q : ℍ[ℝ]} (hq : q ∈ V)
    (i : Fin 3) : starTwo G (starOne G b) i q = b i q := by
  have hG := h.det_gram_pos hq
  rw [← sum_smul_sum_smul (Matrix.mul_nonsing_inv _ hG.ne'.isUnit) fun i => b i q]
  simp only [starTwo, starOne, smul_comm _ (√(G q).det), ← Finset.smul_sum]
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 hG).ne']

/-- The star of the star of a two-form. -/
theorem starOne_starTwo (h : IsSphere V G A₀ R F r) (β : Form) {q : ℍ[ℝ]} (hq : q ∈ V)
    (i : Fin 3) : starOne G (starTwo G β) i q = β i q := by
  have hG := h.det_gram_pos hq
  rw [← sum_smul_sum_smul (Matrix.nonsing_inv_mul _ hG.ne'.isUnit) fun i => β i q]
  simp only [starTwo, starOne, smul_comm _ (√(G q).det)⁻¹, ← Finset.smul_sum]
  rw [inv_smul_smul₀ (Real.sqrt_pos.2 hG).ne']

variable [I.Boundaryless]

/-- **The curvature** of a connection over the complement of the link and the arc. -/
theorem curvature_toForm (h : IsSphere V G A₀ R F r) (hB : B ∈ configurationSpace V G A₀)
    (hx : r x ∈ V) (i : Fin 3) : F.curvature (toForm V R r F (B - A₀)) (i + 1) (i + 2) x =
      readForm R r (starTwo G (curvatureForm B)) x i := by
  have hx' : r (proj (lift x : Cover I X)) ∈ V := by rwa [proj_lift]
  have h1 : toForm V R r F (B - A₀) ∘ proj =ᶠ[𝓝 (lift x : Cover I X)]
      readForm R (r ∘ proj) (B - A₀) := by
    filter_upwards [h.isThin.isClosed.isOpen_compl.mem_nhds (not_not.2 hx')] with z hz
      using toForm_apply _ (not_not.1 hz)
  refine (InstantonKnot.QuaternionBundle.curvature_congr h1 _ _).trans
    ((h.isReading.curvature_readForm h.smoothOn hB.2.1 hx' i).trans ?_)
  rw [add_sub_cancel]
  exact congrArg (fun y => readForm R r (starTwo G (curvatureForm B)) y i) (proj_lift x)

/-- One-forms over the orbifold are determined by their values over the complement. -/
theorem form_eq_of_eqOn (h : IsSphere V G A₀ R F r) {a' : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) (ha' : F.forms.IsSmooth a') (e : ∀ x, r x ∈ V → a x = a' x) :
    a = a' :=
  (isOpenQuotientMap_proj I X).surjective.injective_comp_right
    (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense ha ha' h.dense fun y hy => e (proj y) hy)

variable [MeasurableSpace X] [BorelSpace X] {f : Form → ℝ} {S : SliceTerm F}

/-- **The gradient of the perturbed Chern-Simons function** over the complement. -/
theorem gradient_toForm (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hB : B ∈ configurationSpace V G A₀) (hx : r x ∈ V) : S.gradient (toForm V R r F (B - A₀)) x =
      readForm R r (starTwo G fun a q => curvatureForm B a q + variation V f B a q) x := by
  refine PiLp.ext fun i => ?_
  rw [SliceTerm.gradient_apply, h.curvature_toForm hB hx, hS B hB x hx]
  simp only [readForm, starTwo, smul_add, Finset.sum_add_distrib]

/-- **Critical points.** -/
theorem isCritical_toForm_iff [CompactSpace (Cover I X)] (h : IsSphere V G A₀ R F r)
    (hS : IsTermOf V R r G A₀ f S) (hB : B ∈ configurationSpace V G A₀) :
    S.IsCritical (toForm V R r F (B - A₀)) ↔ IsCriticalPoint V f B := by
  have hA := h.isConnection_toForm hB
  let N : Form := fun a q => curvatureForm B a q + variation V f B a q
  have hN {x : X} (hx : r x ∈ V) :
      S.gradient (toForm V R r F (B - A₀)) x = 0 ↔ ∀ i, N i (r x) = 0 := by
    have h1 : S.gradient (toForm V R r F (B - A₀)) x = 0 ↔ readPair R r (0, starTwo G N) x = 0 := by
      rw [h.gradient_toForm hS hB hx]
      exact ⟨fun h0 => congrArg (fun b => WithLp.toLp 2 ((0 : ℍ[ℝ]), b)) h0, congrArg WithLp.snd⟩
    rw [h1, h.readPair_eq_zero_iff hx]
    refine ⟨fun h0 i => ?_, fun h0 => ⟨rfl, fun i => by simp [starTwo, h0]⟩⟩
    have h2 (d : Fin 3) : starTwo G N d (r x) = 0 := h0.2 d
    rw [← h.starOne_starTwo N hx i]
    simp [starOne, h2]
  refine S.isCritical_iff.trans ⟨fun h1 i q hq => ?_, fun h1 => ⟨hA, fun x => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    exact (hN hq).1 (h1.2 x) i
  · exact congrFun (h.form_eq_of_eqOn (S.isConnection_gradient hA).1 MetricBundle.isSmooth_zero
      fun x hx => (hN hx).2 fun i => h1 i _ hx) x

end FurtherProofs.Orbifold.IsSphere
