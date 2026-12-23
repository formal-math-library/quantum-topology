/-
Metrics and orientations on the joint atlas of two atlases of one bifold.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointAtlas
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Lifts

/-!
# Metrics and orientations do not depend on the atlas

Let two atlases be atlases of one bifold.  A metric on one of them gives a metric on the other, for
which the changes of charts between the two are isometries, and the two together are a metric on the
joint atlas.  The joint atlas is oriented if both are, in the same way.

## Main definitions

* `InstantonWeb.BifoldMetric.Agrees`: two metrics on two atlases are one metric of the bifold.
* `InstantonWeb.BifoldMetric.Agrees.joint`: the metric on the joint atlas.

## Main results

* `InstantonWeb.BifoldMetric.exists_agrees`: every metric on one atlas is one on the other.
* `InstantonWeb.BifoldAtlas.isOriented_joint`: orientations.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter GaugeAnalysis

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

namespace BifoldAtlas.IsLift

variable {A : BifoldAtlas n I M S} {i j l : A.Index} {U V : Set (Coord n)}
  {ψ φ : Coord n → Coord n} {r : Coord n}

theorem differentiableAt (hψ : A.IsLift i j U ψ) (hr : r ∈ U) : DifferentiableAt ℝ ψ r :=
  (hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hr)).differentiableAt (by simp)

/-- The Jacobian of a change of charts has an inverse: that of a change of charts back. -/
theorem exists_inverse_jacobian (hψ : A.IsLift i j U ψ) (hr : r ∈ U) :
    ∃ (V : Set (Coord n)) (φ : Coord n → Coord n), A.IsLift j i V φ ∧ ψ r ∈ V ∧ φ (ψ r) = r ∧
      jacobian φ (ψ r) * jacobian ψ r = 1 := by
  obtain ⟨V, φ, hφ, hV, hφr, -, he⟩ := hψ.exists_inverse hr
  refine ⟨V, φ, hφ, hV, hφr, ?_⟩
  rw [← jacobian_comp (hφ.differentiableAt hV) (hψ.differentiableAt hr), ← jacobian_id r]
  ext a b
  rw [jacobian, jacobian, Matrix.of_apply, Matrix.of_apply,
    (show φ ∘ ψ =ᶠ[𝓝 r] id from he).fderiv_eq]

end BifoldAtlas.IsLift

variable {A B : BifoldAtlas n I M S} {h : A.IsJoined B} {h' : B.IsJoined A}

/-- The metrics `g` and `g'` on two atlases of one bifold are the same metric: the changes of charts
from one atlas to the other are isometries. -/
def BifoldMetric.Agrees (h : A.IsJoined B) (h' : B.IsJoined A) (g : BifoldMetric A)
    (g' : BifoldMetric B) : Prop :=
  ∀ i j U ψ, (A.joint B h h').IsLift (Sum.inl i) (Sum.inr j) U ψ → ∀ r ∈ U,
    (jacobian ψ r)ᵀ * g'.gram j (ψ r) * jacobian ψ r = g.gram i r

/-- The changes of charts back are isometries too. -/
theorem BifoldMetric.Agrees.symm {g : BifoldMetric A} {g' : BifoldMetric B}
    (hg : g.Agrees h h' g') (j : B.Index) (i : A.Index) (U : Set (Coord n))
    (ψ : Coord n → Coord n) (hψ : (A.joint B h h').IsLift (Sum.inr j) (Sum.inl i) U ψ)
    (r : Coord n) (hr : r ∈ U) :
    (jacobian ψ r)ᵀ * g.gram i (ψ r) * jacobian ψ r = g'.gram j r := by
  obtain ⟨V, φ, hφ, hV, hφr, he⟩ := hψ.exists_inverse_jacobian hr
  rw [← hg i j V φ hφ _ hV, hφr]
  calc _ = (jacobian φ (ψ r) * jacobian ψ r)ᵀ * g'.gram j r *
        (jacobian φ (ψ r) * jacobian ψ r) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [he, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Two metrics that are the same are a metric on the joint atlas. -/
def BifoldMetric.Agrees.joint {g : BifoldMetric A} {g' : BifoldMetric B} (hg : g.Agrees h h' g') :
    BifoldMetric (A.joint B h h') where
  gram := Sum.elim g.gram g'.gram
  contDiffOn_gram := Sum.rec g.contDiffOn_gram g'.contDiffOn_gram
  posDef_gram := Sum.rec g.posDef_gram g'.posDef_gram
  gram_lift := Sum.rec (fun i => Sum.rec (g.gram_lift i) (hg i))
    fun j => Sum.rec (hg.symm j) (g'.gram_lift j)

/-- The Gram matrices that two changes of charts carry to one point agree. -/
theorem BifoldMetric.gram_eq_of_isLift (g : BifoldMetric A) {j : B.Index} {i i' : A.Index}
    {U U' : Set (Coord n)} {ψ ψ' : Coord n → Coord n}
    (hψ : (A.joint B h h').IsLift (Sum.inr j) (Sum.inl i) U ψ)
    (hψ' : (A.joint B h h').IsLift (Sum.inr j) (Sum.inl i') U' ψ') {r : Coord n} (hr : r ∈ U)
    (hr' : r ∈ U') : (jacobian ψ' r)ᵀ * g.gram i' (ψ' r) * jacobian ψ' r =
      (jacobian ψ r)ᵀ * g.gram i (ψ r) * jacobian ψ r := by
  obtain ⟨V, φ, hφ, hV, hφr, he⟩ := hψ.exists_inverse_jacobian hr
  have hl : A.IsLift i i' (V ∩ φ ⁻¹' U') (ψ' ∘ φ) := hψ'.comp hφ
  have hm : ψ r ∈ V ∩ φ ⁻¹' U' := ⟨hV, by rwa [mem_preimage, hφr]⟩
  rw [← g.gram_lift i i' _ _ hl _ hm, Function.comp_apply, hφr,
    jacobian_comp (by rw [hφr]; exact hψ'.differentiableAt hr') (hφ.differentiableAt hV), hφr]
  calc _ = (jacobian ψ' r * (jacobian φ (ψ r) * jacobian ψ r))ᵀ * g.gram i' (ψ' r) *
        (jacobian ψ' r * (jacobian φ (ψ r) * jacobian ψ r)) := by rw [he, Matrix.mul_one]
    _ = _ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The Jacobian of a change of charts is smooth. -/
theorem BifoldAtlas.IsLift.contDiffOn_jacobian {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hψ : A.IsLift i j U ψ) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun r => jacobian ψ r a b) U :=
  contDiffOn_euclidean.1 ((hψ.2.2.2.1.fderiv_of_isOpen hψ.1 (by simp)).clm_apply contDiffOn_const) a

/-- **A metric does not depend on the atlas**: every metric on an atlas is one on each other atlas
of the bifold. -/
theorem BifoldMetric.exists_agrees (g : BifoldMetric A) (h : A.IsJoined B) (h' : B.IsJoined A) :
    ∃ g' : BifoldMetric B, g.Agrees h h' g' := by
  classical
  have hex : ∀ j, ∀ y ∈ B.domain j, ∃ (i : A.Index) (U : Set (Coord n)) (ψ : Coord n → Coord n),
      (A.joint B h h').IsLift (Sum.inr j) (Sum.inl i) U ψ ∧ y ∈ U := fun j y hy => by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart (B.chart j y)
    obtain ⟨U, ψ, hU, hyU, hUd, -, hm, hψ, hc⟩ := h' j i y hy x hx e.symm
    exact ⟨i, U, ψ, ⟨hU, hUd, hm, hψ, hc⟩, hyU⟩
  choose i U ψ hψ hU using hex
  let G : B.Index → Coord n → Matrix (Fin n) (Fin n) ℝ := fun j y =>
    if hy : y ∈ B.domain j then
      (jacobian (ψ j y hy) y)ᵀ * g.gram (i j y hy) (ψ j y hy y) * jacobian (ψ j y hy) y
    else 0
  have hG : ∀ {j : B.Index} {i' : A.Index} {V : Set (Coord n)} {φ : Coord n → Coord n},
      (A.joint B h h').IsLift (Sum.inr j) (Sum.inl i') V φ → ∀ y ∈ V,
        G j y = (jacobian φ y)ᵀ * g.gram i' (φ y) * jacobian φ y := fun {j i' V φ} hφ y hy => by
    have hyd : y ∈ B.domain j := hφ.2.1 hy
    simp only [G, dif_pos hyd]
    exact g.gram_eq_of_isLift hφ (hψ j y hyd) hy (hU j y hyd)
  refine ⟨⟨G, fun j a b y hy => ?_, fun j y hy => ?_, fun j j' V φ hφ y hy => ?_⟩,
    fun i' j V φ hφ x hx => ?_⟩
  · have hl := hψ j y hy
    have hs : ContDiffOn ℝ ∞ (fun z => ∑ d, (∑ c, jacobian (ψ j y hy) z c a *
        g.gram (i j y hy) (ψ j y hy z) c d) * jacobian (ψ j y hy) z d b) (U j y hy) :=
      ContDiffOn.sum fun d _ => (ContDiffOn.sum fun c _ => (hl.contDiffOn_jacobian c a).mul
        ((g.contDiffOn_gram _ c d).comp hl.2.2.2.1 hl.2.2.1)).mul (hl.contDiffOn_jacobian d b)
    refine ((hs.contDiffAt (hl.1.mem_nhds (hU j y hy))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hl.1.mem_nhds (hU j y hy)] with z hz
    rw [hG hl z hz, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  · have hl := hψ j y hy
    obtain ⟨V, φ, -, -, -, he⟩ := hl.exists_inverse_jacobian (hU j y hy)
    rw [hG hl y (hU j y hy), ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (g.posDef_gram _ _ (hl.2.2.1 (hU j y hy))).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.2 (.of_mul_eq_one_right _ he))
  · have hl := hψ j' (φ y) (hφ.2.2.1 hy)
    have hφ' : (A.joint B h h').IsLift (Sum.inr j) (Sum.inr j') V φ := hφ
    have hc := hl.comp hφ'
    have hy' : φ y ∈ U j' (φ y) (hφ.2.2.1 hy) := hU j' (φ y) (hφ.2.2.1 hy)
    show (jacobian φ y)ᵀ * G j' (φ y) * jacobian φ y = G j y
    rw [hG hl (φ y) hy', hG hc y ⟨hy, hy'⟩,
      jacobian_comp (hl.differentiableAt hy') (hφ.differentiableAt hy), Function.comp_apply]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · obtain ⟨W, θ, hθ, hW, hθx, he⟩ := hφ.exists_inverse_jacobian hx
    show (jacobian φ x)ᵀ * G j (φ x) * jacobian φ x = g.gram i' x
    rw [hG hθ _ hW, hθx]
    calc _ = (jacobian θ (φ x) * jacobian φ x)ᵀ * g.gram i' x *
          (jacobian θ (φ x) * jacobian φ x) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [he, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Orientations of two atlases that agree are an orientation of the joint atlas. -/
theorem BifoldAtlas.isOriented_joint (hA : A.IsOriented) (hB : B.IsOriented)
    (hAB : ∀ i j U ψ, (A.joint B h h').IsLift (Sum.inl i) (Sum.inr j) U ψ → ∀ r ∈ U,
      0 < (jacobian ψ r).det) : (A.joint B h h').IsOriented := by
  rintro (i | i) (j | j) U ψ hψ r hr
  · exact hA i j U ψ hψ r hr
  · exact hAB i j U ψ hψ r hr
  · obtain ⟨V, φ, hφ, hV, -, he⟩ := hψ.exists_inverse_jacobian hr
    have h1 := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact pos_of_mul_pos_right (h1 ▸ one_pos) (hAB j i V φ hφ _ hV).le
  · exact hB i j U ψ hψ r hr

end InstantonWeb
