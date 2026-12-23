/-
Parallel fields of linear maps of the values commute with the extended Hessian.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended

/-!
# The extended Hessian and maps of the values

The extended Hessian of the Chern-Simons function is a sum of covariant derivatives with constant
coefficients.  So a field of linear maps of the values of two bundles that is parallel for two
connections carries the extended Hessian at the one to that at the other.  Such are the pairings
with a parallel section.

## Main definitions

* `FurtherProofs.InstantonKnot.pairMap L`: a linear map of the values on pairs.
* `FurtherProofs.InstantonKnot.IsFlatField G G' q`: parallel fields of linear maps.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelPairing.isFlatField`: pairings with a parallel section.
* `FurtherProofs.InstantonKnot.IsFlatField.exists_hessian_eq`: they commute with the Hessians.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- A linear map of the values on the pairs of a value and a one-form. -/
def pairMap : (V →ₗ[ℝ] V') →ₗ[ℝ] WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ]
    WithLp 2 (V' × PiLp 2 fun _ : Fin 3 => V') :=
  LinearMap.mk₂ ℝ (fun L p => WithLp.toLp 2 (L p.fst, mapForm 3 L p.snd))
    (fun L L' p => by simp [← WithLp.toLp_add]) (fun c L p => by simp [← WithLp.toLp_smul])
    (fun L p q => by simp [← WithLp.toLp_add]) (fun c L p => by simp [← WithLp.toLp_smul])

theorem pairMap_fst (L : V →ₗ[ℝ] V') (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    (pairMap L p).fst = L p.fst := rfl

theorem pairMap_snd (L : V →ₗ[ℝ] V') (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) (i : Fin 3) :
    (pairMap L p).snd i = L (p.snd i) := rfl

/-- Adjoint maps of the values. -/
theorem inner_pairMap {L : V →ₗ[ℝ] V'} {L' : V' →ₗ[ℝ] V} (h : ∀ p q, ⟪L p, q⟫ = ⟪p, L' q⟫)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V))
    (q : WithLp 2 (V' × PiLp 2 fun _ : Fin 3 => V')) : ⟪pairMap L p, q⟫ = ⟪p, pairMap L' q⟫ := by
  refine congrArg₂ (· + ·) (h p.fst q.fst) ?_
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => h (p.snd i) (q.snd i)

/-- The symbol of the extended Hessian commutes with the maps of the values. -/
theorem hessianMap_pairMap (L : V →ₗ[ℝ] V') (i : Fin 3)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    hessianMap i (pairMap L p) = pairMap L (hessianMap i p) :=
  WithLp.ofLp_injective 2 <| Prod.ext rfl <| PiLp.ext fun j => by
    show (hessianMap i (pairMap L p)).snd j = L ((hessianMap i p).snd j)
    simp only [hessianMap_snd, pairMap_fst, pairMap_snd]
    split_ifs <;> simp

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3}

section Fields

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {P : MetricBundle T V} {G : MetricBundle T V'} {G' : MetricBundle T V''}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}

/-- Parallel pairings of a section with a pair. -/
theorem IsParallelPairing.pairs (hB : IsParallelPairing P G G' B) :
    IsParallelPairing P (G.prod G.forms) (G'.prod G'.forms) (pairMap ∘ₗ B) where
  turn hk p q := WithLp.ofLp_injective 2 (Prod.ext (hB.turn hk p q.fst) (hB.forms.turn hk p q.snd))
  form hk i p q :=
    WithLp.ofLp_injective 2 (Prod.ext (hB.form hk i p q.fst) (hB.forms.form hk i p q.snd))

variable [FiniteDimensional ℝ V]

/-- The field `q` of linear maps carries smooth pairs to smooth pairs and commutes with their
covariant derivatives. -/
structure IsFlatField (G : MetricBundle T V) (G' : MetricBundle T V') (q : N → V →ₗ[ℝ] V') :
    Prop where
  isSmooth {u : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)} : (G.prod G.forms).IsSmooth u →
    (G'.prod G'.forms).IsSmooth fun x => pairMap (q x) (u x)
  deriv {u : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)} (i : Fin 3) (x : N) :
    (G.prod G.forms).IsSmooth u → (G'.prod G'.forms).deriv i (fun y => pairMap (q y) (u y)) x =
      pairMap (q x) ((G.prod G.forms).deriv i u x)

/-- **The pairing with a parallel section.** -/
theorem IsParallelPairing.isFlatField (hB : IsParallelPairing P G G' B) {s : N → V}
    (hs : P.IsSmooth s) (h : ∀ i x, P.deriv i s x = 0) : IsFlatField G G' fun x => B (s x) where
  isSmooth hu := hB.pairs.isSmooth hs hu
  deriv i x hu := by
    have h1 := hB.pairs.deriv (hs.isDiffAt x) (hu.isDiffAt x) i
    rw [h, map_zero, LinearMap.zero_apply, zero_add] at h1
    exact h1

theorem IsFlatField.comp {q : N → V →ₗ[ℝ] V'} {q' : N → V' →ₗ[ℝ] V''} (h' : IsFlatField G G' q')
    (h : IsFlatField P G q) : IsFlatField P G' fun x => q' x ∘ₗ q x where
  isSmooth hu := h'.isSmooth (h.isSmooth hu)
  deriv i x hu := (h'.deriv i x (h.isSmooth hu)).trans (congrArg (pairMap (q' x)) (h.deriv i x hu))

end Fields

open QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N] [CompactSpace N]
  {F F' : QuaternionBundle T} {A A' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The extended Hessian as a sum of covariant derivatives. -/
private theorem coe_hessian_eq_sum (hA : F.forms.IsSmooth A) (u : SmoothSection F.imaginaryPairs)
    (x : N) : (F.hessian hA u x).1 = ∑ i, hessianMap i
      (((F.recentre hA).prod (F.recentre hA).forms).deriv i (fun y => (u y).1) x) := by
  have hu : ((F.recentre hA).prod (F.recentre hA).forms).IsDiffAt (fun y => (u y).1) x :=
    ((MetricBundle.isSmooth_restrict _).1
      ((isSmooth_imaginaryPairs_recentre hA).2 u.isSmooth)).isDiffAt x
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · exact (hessian_fst hA u x).trans
      ((divergence_recentre hA _ x).symm.trans (sum_hessianMap_fst hu).symm)
  · exact (hessian_snd hA u x i).trans (Eq.symm ((sum_hessianMap_snd hu i).trans
      (congrArg₂ (· - ·) (extDeriv_recentre hA _ _ _ x) (deriv_recentre hA i _ x))))

/-- **Parallel fields of linear maps commute with the extended Hessians.** -/
theorem IsFlatField.exists_hessian_eq {hA : F.forms.IsSmooth A} {hA' : F'.forms.IsSmooth A'}
    {q : N → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hq : IsFlatField (F.recentre hA).toMetricBundle (F'.recentre hA').toMetricBundle q)
    (h0 : ∀ x p, p.re = 0 → (q x p).re = 0) :
    ∃ Q : SmoothSection F.imaginaryPairs →ₗ[ℝ] SmoothSection F'.imaginaryPairs,
      (∀ u x, (Q u x).1 = pairMap (q x) (u x).1) ∧
        ∀ u, F'.hessian hA' (Q u) = Q (F.hessian hA u) := by
  have hu (u : SmoothSection F.imaginaryPairs) :
      ((F.recentre hA).prod (F.recentre hA).forms).IsSmooth fun y => (u y).1 :=
    (MetricBundle.isSmooth_restrict _).1 ((isSmooth_imaginaryPairs_recentre hA).2 u.isSmooth)
  let f (u : SmoothSection F.imaginaryPairs) : SmoothSection F'.imaginaryPairs :=
    .mk F'.imaginaryPairs
      (fun x => ⟨pairMap (q x) (u x).1, h0 x _ (u x).2.1, fun i => h0 x _ ((u x).2.2 i)⟩)
      ((isSmooth_imaginaryPairs_recentre hA').1
        ((MetricBundle.isSmooth_restrict _).2 (hq.isSmooth (hu u))))
  have hf (u : SmoothSection F.imaginaryPairs) (x : N) :
      (f u x).1 = pairMap (q x) (u x).1 := rfl
  refine ⟨⟨⟨f, fun u v => DFunLike.ext _ _ fun x => Subtype.ext ?_⟩, fun c u =>
    DFunLike.ext _ _ fun x => Subtype.ext ?_⟩, hf, fun u => DFunLike.ext _ _ fun x =>
      Subtype.ext ?_⟩
  · exact map_add (pairMap (q x)) _ _
  · exact map_smul (pairMap (q x)) _ _
  refine (coe_hessian_eq_sum hA' (f u) x).trans (Eq.trans ?_
    (congrArg (pairMap (q x)) (coe_hessian_eq_sum hA u x)).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hessianMap_pairMap]
  exact congrArg (hessianMap i) (hq.deriv i x (hu u))

end FurtherProofs.InstantonKnot
