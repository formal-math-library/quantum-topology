/-
Other connections of a metric bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv

/-!
# Other connections of a bundle

Two metric connections of one bundle differ by a one-form whose values are skew maps of the fibres.
The bundle with another connection has the same gauges and the same smooth sections.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsSkewForm`: smooth one-forms with values in the skew
  maps of the fibres.
* `FurtherProofs.InstantonKnot.MetricBundle.twist`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.twist`: the bundle with another connection.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.deriv_twist`: its covariant derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {b : Fin n → M → V →ₗ[ℝ] V}

/-- The maps `b i x` are the components of a smooth one-form with values in the skew maps of the
fibres. -/
structure IsSkewForm (F : MetricBundle T V) (b : Fin n → M → V →ₗ[ℝ] V) : Prop where
  contMDiffOn (k : T.Index) (i : Fin n) (p : V) : ContMDiffOn I 𝓘(ℝ, V) ∞
    (fun x => ∑ j, T.turn k x i j • F.turn k x (b j x ((F.turn k x).symm p))) (T.source k)
  inner (i : Fin n) (x : M) (p q : V) : ⟪b i x p, q⟫ + ⟪p, b i x q⟫ = 0

/-- The bundle with the connection that differs by `b` from the given one. -/
def twist (F : MetricBundle T V) (hb : F.IsSkewForm b) : MetricBundle T V where
  turn := F.turn
  measurable_turn := F.measurable_turn
  contMDiffOn_turn := F.contMDiffOn_turn
  form k i x := F.form k i x + (F.turn k x).toLinearEquiv.conj (b i x)
  contMDiffOn_form k i p := ((F.contMDiffOn_form k i p).add (hb.contMDiffOn k i p)).congr
    fun x _ => by
      simp only [LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
      rfl
  inner_form k i x p q := by
    have h1 := F.inner_form k i x p q
    have h2 := hb.inner i x ((F.turn k x).symm p) ((F.turn k x).symm q)
    have h3 (u v : V) : ⟪F.turn k x u, v⟫ = ⟪u, (F.turn k x).symm v⟫ := by
      rw [← (F.turn k x).inner_map_map u, LinearIsometryEquiv.apply_symm_apply]
    have h4 (u v : V) : ⟪u, F.turn k x v⟫ = ⟪(F.turn k x).symm u, v⟫ := by
      rw [real_inner_comm, h3, real_inner_comm]
    have h5 (u : V) : (F.turn k x).toLinearEquiv.conj (b i x) u =
      F.turn k x (b i x ((F.turn k x).symm u)) := rfl
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h5, h5, h3, h4]
    linarith
  turn_form k l i x p hk hl := by
    have h5 (k : T.Index) (u : V) : (F.turn k x).toLinearEquiv.conj (b i x) u =
      F.turn k x (b i x ((F.turn k x).symm u)) := rfl
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, F.turn_form k l i x p hk hl,
      h5, h5, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, add_assoc]

/-- The covariant derivative of the new connection. -/
theorem deriv_twist (hb : F.IsSkewForm b) (i : Fin n) (f : M → V) (x : M) :
    (F.twist hb).deriv i f x = F.deriv i f x + b i x (f x) := by
  have h : (F.twist hb).deriv i f x = (F.turn (T.index x) x).symm
      (frameDeriv T.frame i (F.read (T.index x) f) x + (F.form (T.index x) i x
        (F.read (T.index x) f x) + F.turn (T.index x) x (b i x ((F.turn (T.index x) x).symm
          (F.turn (T.index x) x (f x)))))) := rfl
  rw [h, LinearIsometryEquiv.symm_apply_apply, ← add_assoc, map_add,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

end MetricBundle

/-- The bundle of quaternion algebras with the connection that differs by `b` from the given
one. -/
def QuaternionBundle.twist (F : QuaternionBundle T) {b : Fin n → M → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hb : F.IsSkewForm b) (h : ∀ i x p q, b i x (p * q) = b i x p * q + p * b i x q) :
    QuaternionBundle T where
  toMetricBundle := F.toMetricBundle.twist hb
  turn_mul := F.turn_mul
  form_mul k i x p q := by
    have h1 (p q : ℍ[ℝ]) : (F.turn k x).symm (p * q) =
        (F.turn k x).symm p * (F.turn k x).symm q :=
      (F.turn k x).injective (by simp [F.turn_mul])
    have h5 (u : ℍ[ℝ]) : (F.toMetricBundle.twist hb).form k i x u =
      F.form k i x u + F.turn k x (b i x ((F.turn k x).symm u)) := rfl
    rw [h5, h5, h5, F.form_mul, h1, h, map_add, F.turn_mul, F.turn_mul,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, add_mul, mul_add]
    abel

end FurtherProofs.InstantonKnot
