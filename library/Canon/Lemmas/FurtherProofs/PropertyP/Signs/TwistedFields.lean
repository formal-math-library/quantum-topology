/-
Fields of linear maps acting on twisted functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.FieldJets

/-!
# Fields of linear maps acting on twisted functions

A field of linear maps which is compatible with the actions of a group on the manifold and on the
values maps twisted functions to twisted functions, in `L²` and in `L²_1`.

## Main definitions

* `FurtherProofs.PropertyP.twistedJetMul`: the action on twisted functions of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {M G : Type*} [Group G] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

section Lp

variable [MeasurableSpace M] {μ : Measure M}

/-- The values of the product with a field. -/
theorem coeFn_twistedField {S : M → V →L[ℝ] W} (hS : MemLp S ∞ μ)
    (h : IsTwistedField S r V₀ s W₀) (F : TwistedLp r V₀ 2 μ) :
    (twistedField μ S hS h F).1 =ᵐ[μ] fun x => S x (F.1 x) :=
  coeFn_fieldMulL hS F.1

/-- A field of complex structures gives a complex structure. -/
theorem twistedField_comp_self {S : M → V →L[ℝ] V} (hS : MemLp S ∞ μ)
    (h : IsTwistedField S r V₀ r V₀) (hSS : ∀ x v, S x (S x v) = -v) :
    twistedField μ S hS h ∘L twistedField μ S hS h = -.id ℝ (TwistedLp r V₀ 2 μ) := by
  refine ContinuousLinearMap.ext fun F => Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_twistedField hS h (twistedField μ S hS h F), coeFn_twistedField hS h F,
    Lp.coeFn_neg F.1] with x h1 h2 h3
  refine h1.trans ?_
  rw [h2, hSS]
  exact h3.symm

end Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]} [FiniteDimensional ℝ W]

/-- The derivatives of a carried field are carried. -/
theorem IsTwistedField.frameDeriv {S : M → V →L[ℝ] W} (h : IsTwistedField S r V₀ s W₀)
    (ht : IsTwist e q) (hS : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ S) (i : ι) :
    IsTwistedField (frameDeriv e i S) r V₀ s W₀ := by
  have hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) S x := fun x => hS.mdifferentiableAt (by simp)
  refine ⟨fun x v hv => ?_, fun g x v => ?_⟩
  · -- a linear projection with kernel the closed subspace
    obtain ⟨W₁, hW₁⟩ := W₀.exists_isCompl
    set P : W →L[ℝ] W :=
      LinearMap.toContinuousLinearMap (W₁.subtype ∘ₗ W₁.projectionOnto W₀ hW₁.symm)
    have hP : ∀ w, P w = 0 ↔ w ∈ W₀ := fun w => by
      simp [P]
    rw [← hP]
    have h1 := frameDeriv_clm_apply e i (P ∘L ContinuousLinearMap.apply ℝ W v) (hd x)
    have h2 : (fun y => (P ∘L ContinuousLinearMap.apply ℝ W v) (S y)) = fun _ => (0 : W) :=
      funext fun y => (hP _).2 (h.mem y v hv)
    rw [h2, frameDeriv_fun_const] at h1
    exact h1.symm
  · have h1 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i (f := S) (hd _)
    have h2 := frameDeriv_clm_apply e i (ContinuousLinearMap.apply ℝ W (r g v))
      (f := S ∘ (ht.homeomorph g).toOpenPartialHomeomorph)
      ((hd _).comp x ((ht.contMDiff_smul g).mdifferentiableAt (by simp)))
    have h3 := frameDeriv_clm_apply e i (s g ∘L ContinuousLinearMap.apply ℝ W v) (hd x)
    have h4 : (fun y => ContinuousLinearMap.apply ℝ W (r g v)
        ((S ∘ (ht.homeomorph g).toOpenPartialHomeomorph) y)) =
        fun y => (s g ∘L ContinuousLinearMap.apply ℝ W v) (S y) := funext fun y => h.smul g y v
    rw [h1, h4, h3] at h2
    exact h2.symm

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Fintype ι] [BoundarylessManifold I M]
  [T2Space M]

/-- The action of a field on twisted functions of class `L²_1`. -/
def twistedJetMul (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {S : M → V →L[ℝ] W}
    (hS : IsBoundedField e S) (h : IsTwistedField S r V₀ s W₀) :
    TwistedJets r V₀ he →L[ℝ] TwistedJets s W₀ he :=
  (jetMul he hS ∘L (twistedJets r V₀ he).subtypeL).codRestrict (twistedJets s W₀ he)
    fun ⟨J, J', hJ, hJ'⟩ => ⟨fun x => prolong e S x (J' x), by
      filter_upwards [coeFn_jetMul he hS J, hJ] with x h1 h2
      rw [← h2]
      exact h1, fun x => by
        obtain ⟨h1, h2⟩ := mem_jetSubspace.1 (hJ'.mem x)
        exact mem_jetSubspace.2 ⟨h.mem x _ h1, fun i =>
          W₀.add_mem (h.mem x _ (h2 i)) ((h.frameDeriv ht hS.contMDiff i).mem x _ h1)⟩,
      fun g x => by
        simp only [hJ'.smul, jetAction_apply, prolong_apply, h.smul,
          (h.frameDeriv ht hS.contMDiff _).smul, map_add]⟩

theorem coeFn_twistedJetMul (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {S : M → V →L[ℝ] W} (hS : IsBoundedField e S) (h : IsTwistedField S r V₀ s W₀)
    (J : TwistedJets r V₀ he) :
    (twistedJetMul he ht hS h J).1.1 =ᵐ[frameVolume e] fun x =>
      (S x (J.1.1 x).1, fun i => S x ((J.1.1 x).2 i) + frameDeriv e i S x (J.1.1 x).1) :=
  coeFn_jetMul he hS J.1

/-- A field of complex structures gives a complex structure. -/
theorem twistedJetMul_comp_self (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {S : M → V →L[ℝ] V} (hS : IsBoundedField e S) (h : IsTwistedField S r V₀ r V₀)
    (hSS : ∀ x v, S x (S x v) = -v) :
    twistedJetMul he ht hS h ∘L twistedJetMul he ht hS h = -.id ℝ (TwistedJets r V₀ he) := by
  refine ContinuousLinearMap.ext fun J => Subtype.ext (Subtype.ext (Lp.ext ?_))
  filter_upwards [coeFn_twistedJetMul he ht hS h (twistedJetMul he ht hS h J),
    coeFn_twistedJetMul he ht hS h J, Lp.coeFn_neg J.1.1] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2, Pi.neg_apply]
  have hd : ∀ i v, S x (frameDeriv e i S x v) + frameDeriv e i S x (S x v) = 0 := fun i v => by
    have h4 := frameDeriv_clm_comp (e := e) (hS.contMDiff.mdifferentiableAt (x := x) (by simp))
      (hS.contMDiff.mdifferentiableAt (x := x) (by simp)) i
    have h5 : (fun y => (S y).comp (S y)) = fun _ => -.id ℝ V :=
      funext fun y => ContinuousLinearMap.ext (hSS y)
    rw [h5, frameDeriv_fun_const] at h4
    rw [add_comm]
    exact (DFunLike.congr_fun h4 v).symm
  refine Prod.ext (hSS x _) (funext fun i => ?_)
  show S x (S x ((J.1.1 x).2 i) + frameDeriv e i S x (J.1.1 x).1) +
    frameDeriv e i S x (S x (J.1.1 x).1) = -(J.1.1 x).2 i
  rw [map_add, hSS, add_assoc, hd, add_zero]

end FurtherProofs.PropertyP
