/-
The operators that orient the trajectories of singular connections are defined on the weighted
Sobolev space.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed
import Canon.Lemmas.FurtherNotions.InstantonSigns.SphereDatum
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevDomain
import Canon.Lemmas.FurtherProofs.SingularForms.CylinderGradient
import Canon.Lemmas.FurtherProofs.SingularForms.TransitionOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.PathTerms

/-!
# The domain of the operators that orient trajectories

The complex of a link with an arc is oriented by the operators `d/dt + K^{s(t)}_{B(t)}` over the
cylinder, for trajectories `B` and for constant paths.  For tame auxiliary data they satisfy the
elliptic estimates.  So for every weight `ε` the closure in `exp(-ε t) L²` of the operator on smooth
sections with compact support is defined on the Sobolev space `exp(-ε t) L²₁`, and it is the
extension by continuity.

## Main definition

* `SingularInstanton.AuxData.IsOrientingPath`: the paths of connections.

## Main results

* `SingularInstanton.AuxData.domain_transitionOperator`: **the domain** is the Sobolev space.
* `SingularInstanton.AuxData.tendsto_extend_transitionOperator`: the extension by continuity.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set Filter SingularInstanton
open Metric (sphere)

noncomputable section

namespace SingularInstanton.SobolevData.IsClosure

variable {S : SobolevData} {ε : ℝ} {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : S.SquareSpace S.norm ε Y} {B : S.SquareSpace S.valueNorm ε Z} {i : E →L[ℝ] Y}
  {D : PairPath → PairPath} {L : E →L[ℝ] Z} (h : IsClosure A B i D L)
include h

/-- The closure of an elliptic operator between Banach spaces has one value at zero. -/
private theorem eq_zero_of_isImage_zero [CompleteSpace E] {w : SectionClass}
    (h0 : S.IsImage D ε 0 w) : w = 0 := by
  obtain ⟨x, h1, h2⟩ := h.isImage_iff.1 h0
  have h3 : A.Is 0 (i 0) := by simp [SquareSpace.Is]
  obtain rfl := h.injective (h1.eq h3)
  rw [← h2]
  simp

end SingularInstanton.SobolevData.IsClosure

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm}

/-- The complex linear part of an operator depends continuously on it. -/
private theorem exists_lipschitzWith {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (p q : C →L[ℝ] C) :
    ∃ K, LipschitzWith K fun b : C →L[ℝ] C => (1 / 2 : ℝ) • (b - p ∘L b ∘L p - q) := by
  have h := (((1 / 2 : ℝ) • (.id ℝ _ - .compL ℝ C C C p ∘L (ContinuousLinearMap.compL ℝ C C C).flip
    p) : (C →L[ℝ] C) →L[ℝ] C →L[ℝ] C).lipschitz).sub (.const ((1 / 2 : ℝ) • q))
  simp only [smul_sub] at h ⊢
  exact ⟨_, h⟩

/-- A bounded path in a normed space, deformed to its image. -/
private theorem exists_path {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] {P : R → R}
    (hP : ∃ K, LipschitzWith K P) {a : ℝ →ᵇ R} {c : ℝ → R} (h : ∀ t, a t = c t) {s : ℝ → ℝ}
    (hs : Continuous s) (hs' : ∀ t, s t ∈ Icc (0 : ℝ) 1) (d : R) :
    ∃ b : ℝ →ᵇ R, ∀ t, b t = (1 - s t) • c t + s t • P (c t) - d := by
  obtain ⟨K, hP⟩ := hP
  obtain rfl : ⇑a = c := funext h
  let s' : ℝ →ᵇ ℝ := .ofNormedAddCommGroup s hs 1 fun t =>
    abs_le.2 ⟨by linarith [(hs' t).1], (hs' t).2⟩
  exact ⟨(1 - s') • a + s' • a.comp P hP - .const ℝ d, fun _ => rfl⟩

/-- The terms of order zero of the operators along a path of connections. -/
private theorem exists_terms (v : N.UnitForm) {a : ℝ →ᵇ N.ZeroTerm} {c : ℝ → N.ZeroTerm}
    (h : ∀ t, a t = c t) {s : ℝ → ℝ} (hs : Continuous s) (hs' : ∀ t, s t ∈ Icc (0 : ℝ) 1) (ε : ℝ) :
    ∃ b : ℝ →ᵇ N.ZeroTerm, ∀ t,
      b t = (1 - s t) • c t + s t • v.complexPart (c t) - ε • .id ℝ _ :=
  exists_path (exists_lipschitzWith v.product _) h hs hs' _

/-- **The operators along a path of connections** satisfy the elliptic estimates, and they are
closable. -/
theorem isElliptic_transitionOperator [CompactSpace (Cover (𝓡 3) N.Slice)]
    (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term)
    (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) {B : ℝ → Form}
    (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀)) {a : ℝ →ᵇ N.ZeroTerm}
    (ha : ∀ t, a t = N.term.limitTerm (hc.isConnection t)) {s : ℝ → ℝ} (hs : Continuous s)
    (hs' : ∀ t, s t ∈ Icc (0 : ℝ) 1) (ε : ℝ) :
    (cylinderData V G).IsElliptic (fun _ x => productGram (G x)) (fun _ => (0, A₀)) ε
        (transitionOperator V G f w B s) ∧
      ∀ u, (cylinderData V G).IsImage (transitionOperator V G f w B s) ε 0 u → u = 0 := by
  obtain ⟨Q, hQ⟩ := h.exists_squareSpace ε
  obtain ⟨b, hb⟩ := exists_terms v ha hs hs' ε
  have hD := h.isClosure_transitionOperator hf hw hv hQ hB hc hs hb
  refine ⟨⟨hD.toClass_sub, fun {φ} hφ => ?_, h.exists_le_of_isClosure hQ hD⟩,
    fun _ => hD.eq_zero_of_isImage_zero⟩
  obtain ⟨_, _, h1⟩ := hD.exists_test hφ
  exact Q.mem_space_iff.1 h1.mem

end FurtherProofs.Orbifold.IsSphere

namespace SingularInstanton.AuxData

open FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The paths of connections along which the operators that orient the complex are taken: the
trajectories between critical points, moved in time, and the constant paths. -/
def IsOrientingPath (a : AuxData Γ M) (B : ℝ → Form) : Prop :=
  (∃ α ∈ criticalSet Γ.complement a.metric M a.perturbation,
    ∃ β ∈ criticalSet Γ.complement a.metric M a.perturbation, ∃ A : ℝ → Form,
      IsFlowLine Γ.complement a.metric M a.perturbation α β A ∧ ∃ c : ℝ, B = fun t => A (t + c)) ∨
    ∃ θ ∈ configurationSpace Γ.complement a.metric M, B = fun _ => θ

variable {a : AuxData Γ M} (ha : IsTame Γ.complement a.metric M a.perturbation)
  (J : TangentField Γ.link) {B : ℝ → Form} (hB : a.IsOrientingPath B) {s : ℝ → ℝ}
  (hs : Continuous s) (hs' : ∀ t, s t ∈ Icc (0 : ℝ) 1) (ε : ℝ)
include ha hB hs hs'

/-- The operators that orient the complex satisfy the elliptic estimates, and they are closable. -/
theorem isElliptic_transitionOperator :
    (cylinderData Γ.complement a.metric).IsElliptic (fun _ x => productGram (a.metric x))
        (fun _ => (0, M)) ε (transitionOperator Γ.complement a.metric a.perturbation
          (unitField a.metric J.toFun) B s) ∧
      ∀ u, (cylinderData Γ.complement a.metric).IsImage (transitionOperator Γ.complement a.metric
        a.perturbation (unitField a.metric J.toFun) B s) ε 0 u → u = 0 := by
  obtain ⟨N, R, r, v, -, _, h, hf, -, hv⟩ :=
    ha.exists_sliceDatum a.isAdmissible.2.2.1 a.isSingularModel J
  have hw := h.isReading.smoothOn_unitField (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) J
  rcases hB with ⟨α, hα, β, hβ, A, hA, c, rfl⟩ | ⟨θ, hθ, rfl⟩
  · have hc := (h.isTrajectory_toForm hf hα.1 hβ.1 hA).isFlowLine.isConnectionPath
    obtain ⟨b, hb, -⟩ := h.exists_limitTerm_path hf hα.1 hβ.1 hA hc (h.isConnection_toForm hα.1)
      (h.isConnection_toForm hβ.1)
    exact h.isElliptic_transitionOperator hf hw hv (fun t => hA.2.2.1 (t + c)) (hc.comp_add c)
      (a := b.compContinuous ⟨fun t => t + c, by fun_prop⟩) (fun t => hb (t + c)) hs hs' ε
  · have hc := h.isConnection_toForm hθ
    exact h.isElliptic_transitionOperator hf hw hv (fun _ => hθ) hc.path
      (a := .const ℝ (N.term.limitTerm hc)) (fun _ => rfl) hs hs' ε

/-- **The domain of the operators that orient the complex** is the Sobolev space `exp(-ε t) L²₁` of
the metric and of the model connection. -/
theorem domain_transitionOperator :
    (cylinderData Γ.complement a.metric).domain (transitionOperator Γ.complement a.metric
        a.perturbation (unitField a.metric J.toFun) B s) ε =
      (cylinderData Γ.complement a.metric).sobolevSpace (fun _ x => productGram (a.metric x))
        (fun _ => (0, M)) ε :=
  (isElliptic_transitionOperator ha J hB hs hs' ε).1.domain_eq a.isQuadratic_cylinderData
    a.isQuadratic_cylinderData (isOpenPart_cylinderData Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter)

/-- **The operators that orient the complex** are extended by continuity: when smooth sections `φ n`
with compact support tend to `u` in `exp(-ε t) L²₁`, their images tend to that of `u` in
`exp(-ε t) L²`. -/
theorem tendsto_extend_transitionOperator {u : SectionClass} {φ : ℕ → PairPath}
    (hu : u ∈ (cylinderData Γ.complement a.metric).values ε)
    (hφ : (cylinderData Γ.complement a.metric).TendsToSobolev (fun _ x => productGram (a.metric x))
      (fun _ => (0, M)) ε φ u) :
    let D := transitionOperator Γ.complement a.metric a.perturbation
      (unitField a.metric J.toFun) B s
    let S := cylinderData Γ.complement a.metric
    Tendsto (fun n => S.normSq S.valueNorm ε (toClass (D (φ n)) - S.extend D ε u)) atTop (𝓝 0) :=
  have h := isElliptic_transitionOperator ha J hB hs hs' ε
  h.1.tendsto_extend a.isQuadratic_cylinderData a.isQuadratic_cylinderData
    (isOpenPart_cylinderData Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter) h.2 hu hφ

end SingularInstanton.AuxData
