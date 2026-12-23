/-
Forms that extend to a face with a given value there.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Polar
import Canon.Lemmas.Manifold.Propagator.ModelSpace
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus

/-!
# Forms with a value on a face

Let `Q` be a map of an open set of a normed space into a manifold, `ℓ` a linear depth and `π` a
projection onto the face `ℓ = 0`.  A form on the manifold has the value `v` on the face when its
pull-back, given at positive depth, extends smoothly to the set and agrees with `v` on the image
of `π` at the face.  Such forms are closed under linear combinations and derivatives, and to
extend is local.

## Main definitions and results

* `Gauge.AxelrodSinger.HasFaceValue`: the notion.
* `Gauge.AxelrodSinger.HasFaceValue.extDeriv`: derivatives.
* `Gauge.AxelrodSinger.hasFaceValue_of_local`: extensions from local ones.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}

variable (J) in
/-- The form `η` pulled back by `Q` extends smoothly from the points of `dom` with positive depth
`ℓ` to all of `dom`, and at depth zero it is `v` on the vectors in the image of `π`. -/
def HasFaceValue (Q : P → X) (dom : Set P) (ℓ : P →L[ℝ] ℝ) (π : P →L[ℝ] P)
    (η : (x : X) → TangentSpace J x [⋀^Fin k]→L[ℝ] ℝ) (v : P → P [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∃ F : P → P [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F dom ∧
    (∀ q ∈ dom, 0 < ℓ q → F q = Manifold.pullback 𝓘(ℝ, P) J Q η q) ∧
    ∀ q ∈ dom, ℓ q = 0 → (F q).compContinuousLinearMap π = (v q).compContinuousLinearMap π

/-- The projection of polar coordinates onto the face. -/
def polarFace : PolarSpace →L[ℝ] PolarSpace :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((0 : PolarSpace →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The depth of polar coordinates. -/
def polarDepth : PolarSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The projection onto the face with the parameter kept. -/
def familyFace : ℝ × PolarSpace →L[ℝ] ℝ × PolarSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap polarFace

/-- The depth of polar coordinates with parameter. -/
def familyDepth : ℝ × PolarSpace →L[ℝ] ℝ :=
  polarDepth.comp (ContinuousLinearMap.snd ℝ ℝ PolarSpace)

@[simp] theorem polarDepth_apply (q : PolarSpace) : polarDepth q = q.2.1 := rfl

@[simp] theorem polarFace_apply (q : PolarSpace) : polarFace q = (q.1, 0, q.2.2) := rfl

@[simp] theorem familyDepth_apply (q : ℝ × PolarSpace) : familyDepth q = q.2.2.1 := rfl

@[simp] theorem familyFace_apply (q : ℝ × PolarSpace) :
    familyFace q = (q.1, q.2.1, 0, q.2.2.2) := rfl

theorem polarFace_of_depth_eq_zero {q : PolarSpace} (h : polarDepth q = 0) :
    polarFace q = q := by
  simp only [polarDepth_apply] at h
  rw [polarFace_apply, ← h]

theorem familyFace_of_depth_eq_zero {q : ℝ × PolarSpace} (h : familyDepth q = 0) :
    familyFace q = q := by
  simp only [familyDepth_apply] at h
  rw [familyFace_apply, ← h]

variable {Q : P → X} {dom : Set P} {ℓ : P →L[ℝ] ℝ} {π : P →L[ℝ] P}
  {η η' : (x : X) → TangentSpace J x [⋀^Fin k]→L[ℝ] ℝ} {v v' : P → P [⋀^Fin k]→L[ℝ] ℝ}

/-- The value matters only on the face. -/
theorem HasFaceValue.congr_value (h : HasFaceValue J Q dom ℓ π η v)
    (he : ∀ q ∈ dom, ℓ q = 0 →
      (v q).compContinuousLinearMap π = (v' q).compContinuousLinearMap π) :
    HasFaceValue J Q dom ℓ π η v' :=
  let ⟨F, hF, hp, hf⟩ := h
  ⟨F, hF, hp, fun q hq h0 => (hf q hq h0).trans (he q hq h0)⟩

/-- The form matters only at the images of positive depth. -/
theorem HasFaceValue.congr (h : HasFaceValue J Q dom ℓ π η v)
    (he : ∀ q ∈ dom, 0 < ℓ q → η' (Q q) = η (Q q)) : HasFaceValue J Q dom ℓ π η' v :=
  let ⟨F, hF, hp, hf⟩ := h
  ⟨F, hF, fun q hq h0 => (hp q hq h0).trans (by
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [pullback_apply, pullback_apply, he q hq h0]), hf⟩

/-- Sums. -/
theorem HasFaceValue.add (h : HasFaceValue J Q dom ℓ π η v)
    (h' : HasFaceValue J Q dom ℓ π η' v') : HasFaceValue J Q dom ℓ π (η + η') (v + v') := by
  obtain ⟨F, hF, hp, hf⟩ := h
  obtain ⟨F', hF', hp', hf'⟩ := h'
  refine ⟨F + F', hF.add hF', fun q hq h0 => ?_, fun q hq h0 => ?_⟩
  · rw [Manifold.pullback_add, Pi.add_apply, hp q hq h0, hp' q hq h0]
    rfl
  · ext w
    exact congrArg₂ (· + ·) (congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A w) (hf q hq h0))
      (congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A w) (hf' q hq h0))

/-- Differences. -/
theorem HasFaceValue.sub (h : HasFaceValue J Q dom ℓ π η v)
    (h' : HasFaceValue J Q dom ℓ π η' v') : HasFaceValue J Q dom ℓ π (η - η') (v - v') := by
  obtain ⟨F, hF, hp, hf⟩ := h
  obtain ⟨F', hF', hp', hf'⟩ := h'
  refine ⟨F - F', hF.sub hF', fun q hq h0 => ?_, fun q hq h0 => ?_⟩
  · refine ContinuousAlternatingMap.ext fun w => ?_
    show F q w - F' q w = _
    rw [hp q hq h0, hp' q hq h0]
    rfl
  · ext w
    exact congrArg₂ (· - ·) (congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A w) (hf q hq h0))
      (congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A w) (hf' q hq h0))

/-- Multiples. -/
theorem HasFaceValue.smul (c : ℝ) (h : HasFaceValue J Q dom ℓ π η v) :
    HasFaceValue J Q dom ℓ π (c • η) (c • v) := by
  obtain ⟨F, hF, hp, hf⟩ := h
  refine ⟨c • F, hF.const_smul c, fun q hq h0 => ?_, fun q hq h0 => ?_⟩
  · rw [Manifold.pullback_smul, Pi.smul_apply, hp q hq h0]
    rfl
  · ext w
    exact congrArg (c * ·) (congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A w) (hf q hq h0))

/-- Multiples by a function of the parameters. -/
theorem HasFaceValue.of_eq_fun_smul {f : P → ℝ} (h : HasFaceValue J Q dom ℓ π η v)
    (hf : ContDiffOn ℝ ∞ f dom) {g : X → ℝ} (hg : ∀ q ∈ dom, 0 < ℓ q → g (Q q) = f q) :
    HasFaceValue J Q dom ℓ π (fun x => g x • η x) (fun q => f q • v q) := by
  obtain ⟨F, hF, hp, hv⟩ := h
  refine ⟨fun q => f q • F q, hf.smul hF, fun q hq h0 => ?_, fun q hq h0 => ?_⟩
  · refine ContinuousAlternatingMap.ext fun w => ?_
    show f q * F q w = g (Q q) * η (Q q) (fun i => mfderiv 𝓘(ℝ, P) J Q q (w i))
    rw [hg q hq h0]
    exact congrArg (f q * ·) ((congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A w) (hp q hq h0)).trans
      (pullback_apply _ _ _ _))
  · ext w
    exact congrArg (f q * ·) (congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A w) (hv q hq h0))

variable [IsManifold J ∞ X] {O : Set X}

/-- A form smooth on an open set that contains the image of the domain. -/
theorem hasFaceValue_of_smooth (hdom : IsOpen dom) (hQ : ∀ q ∈ dom, ContMDiffAt 𝓘(ℝ, P) J ∞ Q q)
    (hη : Manifold.IsSmoothFormOn J O η) (hQO : MapsTo Q dom O) :
    HasFaceValue J Q dom ℓ π η fun q => Manifold.pullback 𝓘(ℝ, P) J Q η q :=
  ⟨fun q => Manifold.pullback 𝓘(ℝ, P) J Q η q,
    contDiffOn_of_isSmoothFormOn (hη.pullback hdom hQ hQO), fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The derivative** has as value the derivative of the value. -/
theorem HasFaceValue.extDeriv (hdom : IsOpen dom) (hQ : ∀ q ∈ dom, 0 < ℓ q →
      ContMDiffAt 𝓘(ℝ, P) J ∞ Q q ∧ Q q ∈ O)
    (hπ : ∀ q, ℓ q = 0 → π q = q) (hπℓ : ∀ q, ℓ (π q) = 0)
    (hη : Manifold.IsSmoothFormOn J O η) (hv : ∀ q ∈ dom, ℓ q = 0 → DifferentiableAt ℝ v q)
    (h : HasFaceValue J Q dom ℓ π η v) :
    HasFaceValue J Q dom ℓ π (Manifold.extDeriv J η) (_root_.extDeriv v) := by
  obtain ⟨F, hF, hp, hf⟩ := h
  refine ⟨_root_.extDeriv F, ?_, fun q hq h0 => ?_, fun q hq h0 => ?_⟩
  · exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ P ℝ).contDiff
      |>.comp_contDiffOn (hF.fderiv_of_isOpen hdom (by simp))
  · set S : Set P := dom ∩ {y | 0 < ℓ y}
    have hS : IsOpen S := hdom.inter (isOpen_lt continuous_const ℓ.continuous)
    rw [← hη.extDeriv_pullback hS (fun y hy => (hQ y hy.1 hy.2).1)
      (fun y hy => (hQ y hy.1 hy.2).2) ⟨hq, h0⟩]
    refine Eq.trans ?_ (congrFun (extDeriv_self (E := P) (fun y =>
      (show P [⋀^Fin k]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, P) J Q η y))) q).symm
    exact Filter.EventuallyEq.extDeriv_eq
      (eventually_of_mem (hS.mem_nhds ⟨hq, h0⟩) fun y hy => hp y hy.1 hy.2)
  · refine extDeriv_compContinuousLinearMap_congr π (hπ q h0)
      ((hF.differentiableOn (by simp)).differentiableAt (hdom.mem_nhds hq)) (hv q hq h0) ?_
    have : ∀ᶠ y in 𝓝 q, π y ∈ dom :=
      π.continuous.continuousAt.preimage_mem_nhds (hdom.mem_nhds (by rwa [hπ q h0]))
    exact this.mono fun y hy => hf (π y) hy (hπℓ y)

/-- **To extend with a value is local at the face.** -/
theorem hasFaceValue_of_local [FiniteDimensional ℝ P] (hdom : IsOpen dom) {e : P} (he : 0 < ℓ e)
    (hQ : ∀ q ∈ dom, 0 < ℓ q → ContMDiffAt 𝓘(ℝ, P) J ∞ Q q ∧ Q q ∈ O)
    (hη : Manifold.IsSmoothFormOn J O η)
    (h : ∀ q ∈ dom, ℓ q = 0 → ∃ W, IsOpen W ∧ q ∈ W ∧ HasFaceValue J Q (dom ∩ W) ℓ π η v) :
    HasFaceValue J Q dom ℓ π η v := by
  obtain ⟨F, hF, hFp⟩ := exists_smooth_extension hdom ℓ
    (fun q => (show P [⋀^Fin k]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, P) J Q η q)) fun q hq h0 => by
      rcases h0.eq_or_lt with h0 | h0
      · obtain ⟨W, hW, hqW, G, hG, hGp, -⟩ := h q hq h0.symm
        exact ⟨dom ∩ W, hdom.inter hW, ⟨hq, hqW⟩, G, hG, hGp⟩
      · set S : Set P := dom ∩ {y | 0 < ℓ y}
        have hS : IsOpen S := hdom.inter (isOpen_lt continuous_const ℓ.continuous)
        refine ⟨S, hS, ⟨hq, h0⟩, _, ?_, fun _ _ _ => rfl⟩
        obtain ⟨G, hG, hGp, -⟩ := hasFaceValue_of_smooth (ℓ := ℓ) (π := π) (Q := Q) hS
          (fun y hy => (hQ y hy.1 hy.2).1) hη fun y hy => (hQ y hy.1 hy.2).2
        exact hG.congr fun y hy => (hGp y hy hy.2).symm
  refine ⟨F, hF, hFp, fun q hq h0 => ?_⟩
  obtain ⟨W, hW, hqW, G, hG, hGp, hGf⟩ := h q hq h0
  rw [← hGf q ⟨hq, hqW⟩ h0, eq_of_eventually_pos (hdom.inter hW) he ⟨hq, hqW⟩ h0
    ((hF.continuousOn.continuousAt (hdom.mem_nhds hq)))
    (hG.continuousOn.continuousAt ((hdom.inter hW).mem_nhds ⟨hq, hqW⟩))
    fun y hy hpos => (hFp y hy.1 hpos).trans (hGp y hy hpos).symm]

omit [IsManifold J ∞ X] in
/-- Composition with a map of the parameters that carries the face to the face. -/
theorem HasFaceValue.comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {R : P' → P} {dom' : Set P'} {ℓ' : P' →L[ℝ] ℝ} {π' : P' →L[ℝ] P'}
    (hdom' : IsOpen dom')
    (hQ : ∀ q ∈ dom, 0 < ℓ q → MDifferentiableAt 𝓘(ℝ, P) J Q q)
    (hR : ContDiffOn ℝ ∞ R dom') (hRd : MapsTo R dom' dom)
    (hpos : ∀ q ∈ dom', 0 < ℓ' q → 0 < ℓ (R q))
    (hface : ∀ q ∈ dom', ℓ' q = 0 → ℓ (R q) = 0 ∧
      ∀ w, π (fderiv ℝ R q (π' w)) = fderiv ℝ R q (π' w))
    (h : HasFaceValue J Q dom ℓ π η v) :
    HasFaceValue J (fun q => Q (R q)) dom' ℓ' π' η
      fun q => (v (R q)).compContinuousLinearMap (fderiv ℝ R q) := by
  obtain ⟨F, hF, hp, hf⟩ := h
  refine ⟨fun q => (F (R q)).compContinuousLinearMap (fderiv ℝ R q), ?_, fun q hq h0 => ?_,
    fun q hq h0 => ?_⟩
  · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.comp hR hRd).prodMk (hR.fderiv_of_isOpen hdom' (by simp)))
  · refine ContinuousAlternatingMap.ext fun w => ?_
    show F (R q) (fun i => fderiv ℝ R q (w i)) =
      η (Q (R q)) (fun i => mfderiv 𝓘(ℝ, P') J (fun q => Q (R q)) q (w i))
    refine ((congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A fun i => fderiv ℝ R q (w i))
      (hp _ (hRd hq) (hpos q hq h0))).trans (pullback_apply _ _ _ _)).trans ?_
    have hd : DifferentiableAt ℝ R q :=
      (hR.differentiableOn (by simp)).differentiableAt (hdom'.mem_nhds hq)
    have hc := mfderiv_comp q (g := Q) (f := R) (hQ _ (hRd hq) (hpos q hq h0))
      hd.mdifferentiableAt
    refine congrArg (η (Q (R q))) (funext fun i => ?_)
    refine Eq.trans ?_ (congrArg (fun L => L (w i)) hc).symm
    rw [mfderiv_eq_fderiv]
    rfl
  · obtain ⟨hℓ, hπ⟩ := hface q hq h0
    refine ContinuousAlternatingMap.ext fun w => ?_
    have h1 := congrArg (fun A : P [⋀^Fin k]→L[ℝ] ℝ => A fun i => fderiv ℝ R q (π' (w i)))
      (hf (R q) (hRd hq) hℓ)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hπ] at h1
    exact h1

end Gauge.AxelrodSinger

end
