/-
The perturbation form on the ends of a cobordism and the scale of its linearised operator.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.TopologicalTheories.Excision.EndsFormUnique
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The perturbation form and the scale of the linearised operator

On an end the perturbation form is the self-dual part of `dt ∧ V`, and it carries no function.
The linearised operator is the pair of `-d*` and the linearisation of `F⁺ + V`.

## Main results

* `GaugeAnalysis.ExcisionEndTerms.selfDual_eq_half_on_end`: the components of the self-dual part.
* `GaugeAnalysis.ExcisionEndTerms.endsForm_fst_eq_zero`: no function in the perturbation form.
* `GaugeAnalysis.ExcisionEndTerms.endsPerturbation_eq_selfDual_left`,
  `GaugeAnalysis.ExcisionEndTerms.endsPerturbation_eq_selfDual_right`: the form on the two ends.
* `GaugeAnalysis.ExcisionEndTerms.linearised_snd`: the scale of the linearised operator.
* `GaugeAnalysis.ExcisionEndTerms.hasDerivAt_selfDual_curvature_add_perturb`: it is the derivative of
  the perturbed anti-self-duality equation.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionEndTerms

open scoped Manifold ContDiff
open Set InstantonWeb FarTopology.Excision

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {S : Set M} {S' : Set M'}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃}
  {g₃' : BifoldMetric A₃'} {collar : ℝ × M → W} {collar' : ℝ × M' → W}

/-- On an end the self-dual part of an alternating form without spatial components has half its
components with one time index. -/
theorem selfDual_eq_half_on_end {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) {i : A₃.Index}
    {t : ℝ} (ht : t ∈ T) {x : Coord 3} (hx : x ∈ A₃.domain i) (β : FrameTwoForm A)
    (hβ : ∀ μ ν, β (e.index i) (timeCons t x) ν μ = -β (e.index i) (timeCons t x) μ ν)
    (hs : ∀ j y, ∀ μ ν : Fin 3, β (e.index j) (timeCons t y) μ.succ ν.succ = 0) (μ : Fin 3) :
    selfDual g β (e.index i) (timeCons t x) 0 μ.succ =
      (2 : ℝ)⁻¹ • β (e.index i) (timeCons t x) 0 μ.succ := by
  have h := congrArg (fun q : End3 => (2 : ℝ)⁻¹ • q) (EndOperators.two_selfDual_end e ht hx β hβ μ)
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] at h
  rw [h]
  simp [starTwo, hs, FlatModel.smul_zero_end]

variable (e : CylindricalEnd g g₃ collar (Iio (-1))) (e' : CylindricalEnd g g₃' collar' (Ioi 1))
  (P : BifoldBundle A)

/-- The zero section is a section. -/
theorem isZeroForm_zero : P.IsZeroForm (0 : FrameZeroForm A) :=
  ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp [FlatModel.star_zero_end],
    fun i j U ψ _ r _ _ => by simp⟩

/-- Paths without functions give a pair without a function. -/
theorem endsForm_fst_eq_zero (V : ℝ → FrameOneForm A₃) (V' : ℝ → FrameOneForm A₃') :
    (endsForm e e' P (fun t => ((0 : FrameZeroForm A₃), V t))
      (fun t => ((0 : FrameZeroForm A₃'), V' t))).1 = 0 := by
  unfold endsForm
  split
  · rename_i h
    obtain ⟨h₁, h₂, hd, ho, hl, hr⟩ := h.2.choose_spec.1
    have h0 : IsEndsForm e e' P (fun t => ((0 : FrameZeroForm A₃), V t))
        (fun t => ((0 : FrameZeroForm A₃'), V' t)) ((0 : FrameZeroForm A), h.2.choose.2) :=
      ⟨isZeroForm_zero P, h₂, hd, fun i z hz k k' => ⟨rfl, (ho i z hz k k').2⟩,
        fun i t ht x hx => ⟨rfl, (hl i t ht x hx).2⟩, fun i t ht x hx => ⟨rfl, (hr i t ht x hx).2⟩⟩
    exact congrArg Prod.fst (EndsFormUnique.isEndsForm_unique h.2.choose_spec.1 h0)
  · rfl

variable [Fact A.IsOriented] {e e' P} {V : ℝ → FrameOneForm A₃} {V' : ℝ → FrameOneForm A₃'}
  {v : FrameZeroForm A × FrameTwoForm A} (hee' : Disjoint e.image e'.image)
  (hv : IsEndsForm e e' P (fun t => (0, (2 : ℝ)⁻¹ • V t)) (fun t => (0, (2 : ℝ)⁻¹ • V' t)) v)
include hee' hv

/-- On the end at `-∞` the perturbation form is the self-dual part of `dt ∧ V`. -/
theorem endsPerturbation_eq_selfDual_left {i : A₃.Index} {t : ℝ} (ht : t < -1) {x : Coord 3}
    (hx : x ∈ A₃.domain i) (β : FrameTwoForm A)
    (hβ : ∀ μ ν, β (e.index i) (timeCons t x) ν μ = -β (e.index i) (timeCons t x) μ ν)
    (hs : ∀ j y, ∀ μ ν : Fin 3, β (e.index j) (timeCons t y) μ.succ ν.succ = 0)
    (hV : ∀ μ, β (e.index i) (timeCons t x) 0 μ.succ = V t i x μ) (μ : Fin 3) :
    CobordismData.endsPerturbation e e' P V V' (e.index i) (timeCons t x) 0 μ.succ =
      selfDual g β (e.index i) (timeCons t x) 0 μ.succ := by
  rw [CobordismData.endsPerturbation, EndsFormUnique.endsForm_eq hee' hv,
    selfDual_eq_half_on_end e (show t ∈ Iio (-1) from ht) hx β hβ hs, hV]
  exact congrFun (hv.2.2.2.2.1 i t ht x hx).2 μ

/-- On the end at `+∞` the perturbation form is the self-dual part of `dt ∧ V'`. -/
theorem endsPerturbation_eq_selfDual_right {i : A₃'.Index} {t : ℝ} (ht : 1 < t) {x : Coord 3}
    (hx : x ∈ A₃'.domain i) (β : FrameTwoForm A)
    (hβ : ∀ μ ν, β (e'.index i) (timeCons t x) ν μ = -β (e'.index i) (timeCons t x) μ ν)
    (hs : ∀ j y, ∀ μ ν : Fin 3, β (e'.index j) (timeCons t y) μ.succ ν.succ = 0)
    (hV : ∀ μ, β (e'.index i) (timeCons t x) 0 μ.succ = V' t i x μ) (μ : Fin 3) :
    CobordismData.endsPerturbation e e' P V V' (e'.index i) (timeCons t x) 0 μ.succ =
      selfDual g β (e'.index i) (timeCons t x) 0 μ.succ := by
  rw [CobordismData.endsPerturbation, EndsFormUnique.endsForm_eq hee' hv,
    selfDual_eq_half_on_end e' (show t ∈ Ioi 1 from ht) hx β hβ hs, hV]
  exact congrFun (hv.2.2.2.2.2 i t ht x hx).2 μ

omit hee' hv

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Z] [T2Space Z] [IsManifold (𝓡 4) ∞ Z]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → Z}
  {right : ℝ × L'.Y → Z} {Z₄ w₄ : Set Z} {φ₄ : AddSubgroup (signClasses Z)}
  (X : CobordismData a b left right Z₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

/-- The atlas of a cobordism is oriented. -/
instance : Fact X.atlas.IsOriented := ⟨X.isOriented⟩

/-- On the domains of the charts the 2-form part of the linearised operator on smooth 1-forms is the
linearisation of `F⁺ + V`. -/
theorem linearised_snd {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u) {i : X.atlas.Index}
    {z : Coord 4} (hz : z ∈ X.atlas.domain i) (μ ν : Fin 4) :
    (X.linearised α β c u).2 i z μ ν = selfDual X.metric (covCurl c.form u) i z μ ν +
      deriv (fun s : ℝ => X.perturb α β c (c.form + s • u) i z μ ν) 0 := by
  rw [CobordismData.linearised, extendForms_of_isOneForm hu]
  exact if_pos hz

/-- **The linearised operator is the derivative of the perturbed anti-self-duality equation**: its
2-form part at a smooth 1-form `u` is the velocity of `F⁺ + V` on the line `c + s u`, at the points
where `V` has one. -/
theorem hasDerivAt_selfDual_curvature_add_perturb {u : FrameOneForm X.atlas}
    (hu : c.bundle.IsOneForm u) {i : X.atlas.Index} {z : Coord 4} (hz : z ∈ X.atlas.domain i)
    (μ ν : Fin 4)
    (hV : DifferentiableAt ℝ (fun s : ℝ => X.perturb α β c (c.form + s • u) i z μ ν) 0) :
    HasDerivAt (fun s : ℝ => selfDual X.metric (curvature (c.form + s • u)) i z μ ν +
      X.perturb α β c (c.form + s • u) i z μ ν) ((X.linearised α β c u).2 i z μ ν) 0 := by
  have hd : ∀ {B : FrameOneForm X.atlas},
      (∀ i μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (X.atlas.domain i)) →
      ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) z := fun h μ =>
    ((h i μ).contDiffAt ((X.atlas.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)
  have hc := fun κ l => hasDerivAt_curvature_line (hd c.isConnection.1) (hd hu.1) κ l
  rw [linearised_snd X α β c hu hz]
  refine HasDerivAt.add ?_ hV.hasDerivAt
  unfold selfDual
  exact ((hc μ ν).add ((HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
    HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_sum fun e _ =>
      (hc d e).const_smul (_ : ℝ)).const_smul (_ : ℝ))).const_smul (_ : ℝ)

end GaugeAnalysis.ExcisionEndTerms

end
