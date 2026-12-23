/-
The bundle of pairs of a section and a 1-form of the adjoint bundle of a bifold bundle without
singular set.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Canon.Lemmas.GaugeAnalysis.WebElliptic.SectionChange

/-!
# The bundle of pairs of forms

The coefficients of a section and a 1-form of the adjoint bundle change between chart sections by
conjugation with the changes of frames and by the Jacobians of the changes of charts, so on a
bifold without singular set they are the sections of a smooth vector bundle.

## Main definitions

* `GaugeAnalysis.skewEnd`: the skew endomorphisms of `ℝ³`.
* `GaugeAnalysis.PairFibre`: the fibre, a skew endomorphism and one for each coordinate.
* `GaugeAnalysis.turn`: the action of a change of frames and of a Jacobian on the fibre.
* `GaugeAnalysis.pairCore`: the bundle of pairs.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- The skew endomorphisms of `ℝ³`. -/
def skewEnd : Submodule ℝ End3 :=
  skewAdjoint.submodule ℝ End3

/-- Being skew is changing sign under the adjoint. -/
theorem mem_skewEnd {a : End3} : a ∈ skewEnd ↔ star a = -a :=
  Iff.rfl

/-- The fibre of pairs of a section and a 1-form: a type of its own, so that its structures are
found in one way only. -/
def PairFibre (n : ℕ) : Type :=
  ↥skewEnd × (Fin n → ↥skewEnd)

namespace PairFibre

instance : NormedAddCommGroup (PairFibre n) :=
  inferInstanceAs (NormedAddCommGroup (↥skewEnd × (Fin n → ↥skewEnd)))

instance : NormedSpace ℝ (PairFibre n) :=
  inferInstanceAs (NormedSpace ℝ (↥skewEnd × (Fin n → ↥skewEnd)))

instance : FiniteDimensional ℝ (PairFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ (↥skewEnd × (Fin n → ↥skewEnd)))

variable (v w : PairFibre n) (c : ℝ) (μ : Fin n)

@[simp] theorem fst_zero : (0 : PairFibre n).1 = 0 := rfl
@[simp] theorem snd_zero : (0 : PairFibre n).2 μ = 0 := rfl
@[simp] theorem fst_add : (v + w).1 = v.1 + w.1 := rfl
@[simp] theorem snd_add : (v + w).2 μ = v.2 μ + w.2 μ := rfl
@[simp] theorem fst_smul : (c • v).1 = c • v.1 := rfl
@[simp] theorem snd_smul : (c • v).2 μ = c • v.2 μ := rfl

variable {v w} in
theorem ext (h : v.1 = w.1) (h' : ∀ μ, v.2 μ = w.2 μ) : v = w :=
  Prod.ext h (funext h')

variable (n) in
/-- The section component of a pair. -/
def fstL : PairFibre n →L[ℝ] ↥skewEnd :=
  ContinuousLinearMap.fst ℝ ↥skewEnd (Fin n → ↥skewEnd)

/-- A component of the 1-form of a pair. -/
def sndL : PairFibre n →L[ℝ] ↥skewEnd :=
  (ContinuousLinearMap.proj μ).comp (ContinuousLinearMap.snd ℝ ↥skewEnd (Fin n → ↥skewEnd))

variable (n) in
/-- A skew endomorphism as the section component of a pair. -/
def inlL : ↥skewEnd →L[ℝ] PairFibre n :=
  ContinuousLinearMap.inl ℝ ↥skewEnd (Fin n → ↥skewEnd)

/-- A map to pairs is smooth if its components are. -/
theorem contDiffOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : WithTop ℕ∞}
    {f : G → PairFibre n} {s : Set G} (h : ContDiffOn ℝ k (fun x => (f x).1) s)
    (h' : ∀ μ, ContDiffOn ℝ k (fun x => (f x).2 μ) s) : ContDiffOn ℝ k f s :=
  h.prodMk (contDiffOn_pi.2 h')

end PairFibre

/-- Conjugation of skew endomorphisms. -/
def conjSkew (h : End3) : ↥skewEnd →ₗ[ℝ] ↥skewEnd :=
  LinearMap.codRestrict skewEnd
    ((LinearMap.mulLeft ℝ h ∘ₗ LinearMap.mulRight ℝ (star h)) ∘ₗ skewEnd.subtype) fun a => by
      rw [mem_skewEnd]
      simp [star_mul, mem_skewEnd.1 a.2, mul_assoc]

/-- The value of a conjugate. -/
theorem coe_conjSkew (h : End3) (a : ↥skewEnd) :
    (conjSkew h a : End3) = h * ((a : End3) * star h) :=
  rfl

/-- Conjugation by the identity. -/
theorem conjSkew_one (a : ↥skewEnd) : conjSkew 1 a = a :=
  Subtype.ext (by simp [coe_conjSkew])

/-- Conjugations compose. -/
theorem conjSkew_mul (h h' : End3) (a : ↥skewEnd) :
    conjSkew (h * h') a = conjSkew h (conjSkew h' a) :=
  Subtype.ext (by simp [coe_conjSkew, star_mul, mul_assoc])

/-- The action of a change of frames and of a Jacobian on a fibre. -/
def turnLinear (h : End3) (K : Fin n → Fin n → ℝ) : PairFibre n →ₗ[ℝ] PairFibre n where
  toFun v := (conjSkew h v.1, fun μ => ∑ ν, K ν μ • conjSkew h (v.2 ν))
  map_add' v w := PairFibre.ext (map_add _ _ _) fun μ => by
    show ∑ ν, K ν μ • conjSkew h (v.2 ν + w.2 ν) =
      ∑ ν, K ν μ • conjSkew h (v.2 ν) + ∑ ν, K ν μ • conjSkew h (w.2 ν)
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c v := PairFibre.ext (map_smul _ _ _) fun μ => by
    show ∑ ν, K ν μ • conjSkew h (c • v.2 ν) = c • ∑ ν, K ν μ • conjSkew h (v.2 ν)
    simp only [map_smul, smul_comm _ c, Finset.smul_sum]

/-- The action of a change of frames and of a Jacobian on a fibre, as a continuous map. -/
def turn (h : End3) (K : Fin n → Fin n → ℝ) : PairFibre n →L[ℝ] PairFibre n :=
  (turnLinear h K).toContinuousLinearMap

/-- The section component of a turned pair. -/
theorem turn_fst (h : End3) (K : Fin n → Fin n → ℝ) (v : PairFibre n) :
    (turn h K v).1 = conjSkew h v.1 :=
  rfl

/-- The form component of a turned pair. -/
theorem turn_snd (h : End3) (K : Fin n → Fin n → ℝ) (v : PairFibre n) (μ : Fin n) :
    (turn h K v).2 μ = ∑ ν, K ν μ • conjSkew h (v.2 ν) :=
  rfl

/-- Turning by the identities. -/
theorem turn_one (v : PairFibre n) : turn 1 (fun ν μ => (1 : Matrix (Fin n) (Fin n) ℝ) ν μ) v = v := by
  refine PairFibre.ext (by rw [turn_fst, conjSkew_one]) fun μ => ?_
  rw [turn_snd]
  simp [Matrix.one_apply, conjSkew_one]

/-- Turning twice. -/
theorem turn_turn (h h' : End3) (K K' : Matrix (Fin n) (Fin n) ℝ) (v : PairFibre n) :
    turn h (fun ν μ => K ν μ) (turn h' (fun ν μ => K' ν μ) v) =
      turn (h * h') (fun ν μ => (K' * K) ν μ) v := by
  refine PairFibre.ext (by simp only [turn_fst, conjSkew_mul]) fun μ => ?_
  simp only [turn_snd, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul, conjSkew_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => by rw [mul_comm]

/-- The skew part of an endomorphism. -/
def skewPart : End3 →L[ℝ] ↥skewEnd :=
  ((2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ End3 - (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap)).codRestrict
    skewEnd fun a => by
      rw [mem_skewEnd]
      simp [star_smul, ← smul_neg]

/-- A skew endomorphism is its skew part. -/
theorem skewPart_coe (a : ↥skewEnd) : skewPart (a : End3) = a := by
  refine Subtype.ext ?_
  simp [skewPart, mem_skewEnd.1 a.2, ← two_smul ℝ, smul_smul]

/-- The action on the fibre is smooth in the change of frames and in the Jacobian. -/
theorem contDiff_turn :
    ContDiff ℝ ∞ fun q : End3 × (Fin n → Fin n → ℝ) => turn q.1 q.2 := by
  have hc : ∀ a : ↥skewEnd, ContDiff ℝ ∞ fun h : End3 => conjSkew h a := fun a => by
    have e : (fun h : End3 => conjSkew h a) = fun h => skewPart (h * ((a : End3) * star h)) := by
      funext h
      rw [← coe_conjSkew, skewPart_coe]
    rw [e]
    exact skewPart.contDiff.comp (contDiff_id.mul (contDiff_const.mul
      ((starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap.contDiff)))
  refine contDiff_clm_apply_iff.2 fun v => contDiffOn_univ.1 (PairFibre.contDiffOn
    ((hc v.1).comp contDiff_fst).contDiffOn fun μ => ContDiff.contDiffOn ?_)
  show ContDiff ℝ ∞ fun q : End3 × (Fin n → Fin n → ℝ) => ∑ ν, q.2 ν μ • conjSkew q.1 (v.2 ν)
  exact ContDiff.sum fun ν _ => ((contDiff_apply_apply ℝ ℝ ν μ).comp contDiff_snd).smul
    ((hc (v.2 ν)).comp contDiff_fst)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- The change of coefficients of pairs from the section `ρ` to the section `σ`. -/
def pairChange (P : BifoldBundle A) (ρ σ : ChartSection A) (p : M) :
    PairFibre n →L[ℝ] PairFibre n :=
  turn (cocycle P σ ρ p) fun ν μ => sectionJacobian ρ σ p ν μ

/-- The changes of coefficients are smooth. -/
theorem contMDiffOn_pairChange (P : BifoldBundle A) (ρ σ : ChartSection A) :
    ContMDiffOn I 𝓘(ℝ, PairFibre n →L[ℝ] PairFibre n) ∞ (pairChange P ρ σ)
      (ρ.baseSet ∩ σ.baseSet) := fun p hp =>
  ((contDiff_turn (n := n)).contMDiff.contMDiffAt.comp p
    ((contMDiffAt_cocycle hp.2 hp.1).prodMk_space (contMDiffAt_pi_space.2 fun ν =>
      contMDiffAt_pi_space.2 fun μ => contMDiffAt_sectionJacobian hp.1 hp.2 ν μ))).contMDiffWithinAt

/-- The bundle of pairs of a section and a 1-form of the adjoint bundle of `P`. -/
def pairCore (P : BifoldBundle A) : VectorBundleCore ℝ M (PairFibre n) (ChartSection A) where
  baseSet σ := σ.baseSet
  isOpen_baseSet σ := σ.isOpen_baseSet
  indexAt p := (exists_chartSection_mem A p).choose
  mem_baseSet_at p := (exists_chartSection_mem A p).choose_spec
  coordChange := pairChange P
  coordChange_self σ p hp v := by
    simp only [pairChange, cocycle_self hp, sectionJacobian_self hp]
    exact turn_one v
  continuousOn_coordChange ρ σ := (contMDiffOn_pairChange P ρ σ).continuousOn
  coordChange_comp ρ σ θ p hp v := by
    obtain ⟨⟨hρ, hσ⟩, hθ⟩ := hp
    rw [pairChange, pairChange, pairChange, turn_turn, cocycle_mul hθ hσ hρ,
      sectionJacobian_mul hρ hσ hθ]

instance (P : BifoldBundle A) : (pairCore P).IsContMDiff I ∞ :=
  ⟨contMDiffOn_pairChange P⟩

end GaugeAnalysis

end
