import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Smooth families of vector fields and their flows

A family of fields with parameters in a finite-dimensional space is smooth when it is a smooth
field on the product tangent to the slices.  Over a bounded set of parameters such a family has
flows that are smooth in parameter and point together.

## Main definitions

* `IsSmoothFieldFamily V`: the family `V` is smooth.

## Main results

* `isSmoothFieldFamily_segment`, `IsSmoothFieldFamily.add_const`: segments and translates;
* `IsSmoothFieldFamily.exists_flow`, `IsSmoothFieldFamily.contMDiff_flow`: the flows.
-/

noncomputable section

open Set Filter Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.GeneralPosition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The fields `V u` form a smooth field on the product of parameters and points. -/
def IsSmoothFieldFamily (V : P → M → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) (𝓘(ℝ, P).prod (𝓡 n)).tangent ∞ fun q : P × M =>
    (⟨q, ((0 : P), V q.1 q.2)⟩ : TangentBundle (𝓘(ℝ, P).prod (𝓡 n)) (P × M))

variable {V : P → M → EuclideanSpace ℝ (Fin n)}

/-- One smooth field is a smooth family. -/
theorem isSmoothFieldFamily_const {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    IsSmoothFieldFamily fun _ : P => X :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, P)) (I' := 𝓡 n) (M := P) (M' := M)
    (n := ∞)).comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, P) : P → Type _)).comp
      contMDiff_fst).prodMk (hX.comp contMDiff_snd))

/-- The fields of a segment form a smooth family. -/
theorem isSmoothFieldFamily_segment {X Y : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) :
    IsSmoothFieldFamily fun (u : ℝ) x => (1 - u) • X x + u • Y x := by
  have h := (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff.comp
      contMDiff_fst).smul_section (isSmoothFieldFamily_const (P := ℝ) hX) |>.add_section
    ((contDiff_id.contMDiff.comp contMDiff_fst).smul_section
      (isSmoothFieldFamily_const (P := ℝ) hY))
  refine h.congr fun q => ?_
  congr 1
  show ((0 : ℝ), (1 - q.1) • X q.2 + q.1 • Y q.2) =
    (1 - q.1) • ((0 : ℝ), X q.2) + q.1 • ((0 : ℝ), Y q.2)
  simp

/-- A member of a smooth family is a smooth field. -/
theorem IsSmoothFieldFamily.contMDiff_field (hV : IsSmoothFieldFamily V) (u : P) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V u x⟩ : TangentBundle (𝓡 n) M) :=
  contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, P)) (I' := 𝓡 n) (M := P)
    (M' := M) (n := ∞)).comp (hV.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)))

/-- Adding one smooth field to all members keeps a family smooth. -/
theorem IsSmoothFieldFamily.add_const (hV : IsSmoothFieldFamily V)
    {R : M → EuclideanSpace ℝ (Fin n)}
    (hR : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, R x⟩ : TangentBundle (𝓡 n) M)) :
    IsSmoothFieldFamily fun u x => V u x + R x := by
  refine (ContMDiff.add_section hV (isSmoothFieldFamily_const (P := P) hR)).congr fun q => ?_
  congr 1
  show ((0 : P), V q.1 q.2 + R q.2) = ((0 : P), V q.1 q.2) + ((0 : P), R q.2)
  simp

variable [FiniteDimensional ℝ P] [T2Space M] [CompactSpace M]

/-- A smooth family has flows over a bounded set of parameters, smooth in parameter, time and
point together. -/
theorem IsSmoothFieldFamily.exists_flow (hV : IsSmoothFieldFamily V) {U₀ : Set P}
    (hU₀ : Bornology.IsBounded U₀) :
    ∃ Φ : P → ℝ → M → M,
      ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 n))) (𝓡 n) ∞
        (fun q : P × ℝ × M => Φ q.1 q.2.1 q.2.2) ∧
      ∀ u ∈ U₀, IsFlowOf (Φ u) (V u) := by
  obtain ⟨R, hR0, hR⟩ := hU₀.subset_closedBall_lt 0 (0 : P)
  let β : ContDiffBump (0 : P) := ⟨R, R + 1, hR0, lt_add_one R⟩
  have hβ : ∀ u ∈ U₀, β u = 1 := fun u hu => β.one_of_mem_closedBall (hR hu)
  let W : P → M → EuclideanSpace ℝ (Fin n) := fun u x => β u • V u x
  have hWs : ∀ u, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, W u x⟩ : TangentBundle (𝓡 n) M) := fun u =>
    (hV.contMDiff_field u).const_smul_section
  choose φ hφ using fun u => exists_isFlowOf (hWs u)
  let Vs : (q : P × M) → TangentSpace (𝓘(ℝ, P).prod (𝓡 n)) q := fun q =>
    β q.1 • ((0 : P), V q.1 q.2)
  have hVs : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) (𝓘(ℝ, P).prod (𝓡 n)).tangent ∞
      fun q : P × M => (⟨q, Vs q⟩ : TangentBundle (𝓘(ℝ, P).prod (𝓡 n)) (P × M)) :=
    (β.contDiff.contMDiff.comp contMDiff_fst).smul_section hV
  have hV0 : ∀ q ∉ tsupport β ×ˢ (univ : Set M), Vs q = 0 := fun q hq => by
    have : β q.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hq ⟨h, mem_univ _⟩
    simp only [Vs, this, zero_smul]
    rfl
  have hK := β.hasCompactSupport.isCompact.prod (isCompact_univ (X := M))
  obtain ⟨Φ, h0, -, hΦ, -⟩ := exists_flow_of_eq_zero hVs hK hV0
  have hs := contMDiff_flow_of_eq_zero hVs h0 hΦ hK hV0
  have heq : ∀ u t x, Φ t (u, x) = (u, φ u t x) := fun u t x => by
    have hγ : IsMIntegralCurve (I := 𝓘(ℝ, P).prod (𝓡 n)) (fun s => ((u, φ u s x) : P × M))
        Vs := fun s => by
      refine ((hasMFDerivAt_const u s).prodMk ((hφ u).isIntegralCurve x s)).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun r : ℝ => ?_
      change ((0 : P), r • W u (φ u s x)) = r • (β u • ((0 : P), V u (φ u s x)))
      simp [W]
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hVs.of_le (by simp)) (hΦ (u, x)) hγ (by rw [h0, (hφ u).map_zero])) t
  refine ⟨φ, ?_, fun u hu => ?_⟩
  · refine (contMDiff_snd.comp (hs.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
      (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))).congr fun q => ?_
    exact (congrArg Prod.snd (heq q.1 q.2.1 q.2.2)).symm
  · have h := hφ u
    simp only [W, hβ u hu, one_smul] at h
    exact h

/-- Any flows of the members of a smooth family are smooth in parameter, time and point
together. -/
theorem IsSmoothFieldFamily.contMDiff_flow (hV : IsSmoothFieldFamily V) {φ : P → ℝ → M → M}
    (hφ : ∀ u, IsFlowOf (φ u) (V u)) :
    ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 n))) (𝓡 n) ∞
      fun q : P × ℝ × M => φ q.1 q.2.1 q.2.2 := by
  rintro ⟨u₀, t, x⟩
  obtain ⟨Φ, hΦs, hΦ⟩ := hV.exists_flow (isBounded_ball (x := u₀) (r := (1 : ℝ)))
  refine hΦs.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (x := (u₀, t, x))
    (ball_mem_nhds u₀ one_pos)] with q hq
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((hV.contMDiff_field q.1).of_le (by simp)) ((hφ q.1).isIntegralCurve q.2.2)
    ((hΦ q.1 hq).isIntegralCurve q.2.2) (by rw [(hφ q.1).map_zero, (hΦ q.1 hq).map_zero])) q.2.1

end HandleCalculus.GeneralPosition

end
