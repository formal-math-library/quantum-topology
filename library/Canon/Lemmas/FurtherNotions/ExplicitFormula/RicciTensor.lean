/-
The Ricci tensor and the Ricci form of a Kähler structure.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.LeviCivitaCurvature
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherNotions.ExplicitFormula.KahlerMetric
import Canon.Lemmas.Riemannian.Coordinate.Bianchi

/-!
# The Ricci tensor of a Kähler manifold

For the metric of a Kähler structure the Ricci tensor at `(X, JY)` is minus the Ricci form
`tr (J R(X, Y)) / 2`.

## Main results

* `FurtherNotions.ExplicitFormula.trace_comp_curvature`: the trace, for a tensor with the symmetries of
  the curvature.
* `FurtherNotions.ExplicitFormula.ricciTensor_eq_neg`: the Ricci tensor and the Ricci form.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ExplicitFormula

/-- The trace of the product of a complex structure with a complex linear curvature operator. -/
theorem trace_comp_curvature {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {J : E →ₗ[ℝ] E} (hR : ∀ u v w, R u v w = -R v u w)
    (hB : ∀ u v w, R u v w + R v w u + R w u v = 0) (h0 : ∀ v w, LinearMap.trace ℝ E (R v w) = 0)
    (hJ : ∀ u v w, R u v (J w) = J (R u v w)) (hJ' : ∀ u v w, R (J u) v w = -R u (J v) w)
    (v w : E) :
    LinearMap.trace ℝ E (J ∘ₗ R v w) = -2 * LinearMap.trace ℝ E ((R.flip v).flip (J w)) := by
  have h1 : J ∘ₗ R v w = (R.flip w).flip (J v) - (R.flip v).flip (J w) := LinearMap.ext fun u => by
    have h2 : R v w u = R u w v - R u v w := by
      rw [hR u w v, ← sub_eq_zero, ← hB v w u]
      abel
    simp [h2, hJ]
  have h2 : (R.flip w).flip (J v) = J ∘ₗ (R.flip w).flip v := LinearMap.ext fun u => by
    simp [hJ]
  have h3 : (R.flip w).flip v ∘ₗ J = -(R.flip (J w)).flip v := LinearMap.ext fun u => by
    simp [hJ']
  have h4 : (R.flip (J w)).flip v = (R.flip v).flip (J w) + R v (J w) := LinearMap.ext fun u => by
    have h5 := hB v (J w) u
    rw [hR (J w) u v] at h5
    simp only [LinearMap.flip_apply, LinearMap.add_apply]
    rw [← sub_eq_zero, ← neg_eq_zero, ← h5]
    abel
  rw [h1, map_sub, h2, LinearMap.trace_comp_comm', h3, map_neg, h4, map_add, h0]
  ring

/-- The curvature operators of a metric have trace zero. -/
theorem trace_curvatureLM {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hg : Riemannian.IsMetricOn g U) (hy : y ∈ U) (v w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (Riemannian.curvatureLM hg hy v w) = 0 := by
  have h : (Riemannian.curvatureLM hg hy).compr₂ (LinearMap.trace ℝ _) = 0 :=
    (Riemannian.stdBasis n).ext fun j => (Riemannian.stdBasis n).ext fun k => by
      rw [LinearMap.compr₂_apply, LinearMap.trace_eq_matrix_trace ℝ (Riemannian.stdBasis n)]
      refine Eq.trans ?_ (Riemannian.Coord.sum_riem_trace hg hy j k)
      simp [Matrix.trace, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        Riemannian.Coord.riem]
  exact congrArg (fun T => T v w) h

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : Manifold.KahlerStructure (𝓡 m) Ω}
  {γ : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    (fun x : M => TangentSpace (𝓡 m) x)} {c : ℝ}
  (hγ : ∀ x X Y, γ.inner x X Y = c * Ω x X (K.J x Y))

include hγ

/-- The curvature tensor of a Kähler connection is that of the metric. -/
theorem curvature_eq_R [T2Space M] (D : Manifold.KahlerConnection K) (x : M)
    (u v w : TangentSpace (𝓡 m) x) : Riemannian.curvature (Manifold.leviCivita.chartMetric γ x)
      (chartAt (EuclideanSpace ℝ (Fin m)) x x) u v w = D.R x u v w := by
  obtain ⟨X, hX, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x u
  obtain ⟨Y, hY, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x v
  obtain ⟨Z, hZ, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x w
  refine (Manifold.leviCivita.curvature_eq hX hY hZ x).trans (Eq.trans ?_
    (D.R_apply X Y Z hX hY hZ x).symm)
  have h1 : ∀ X : Π x : M, TangentSpace (𝓡 m) x, (fun y => Manifold.leviCivita γ Z y (X y)) =
      fun y => D.cov Z y (X y) := fun X => funext fun y => leviCivita_eq hγ D hZ y (X y)
  rw [h1, h1, leviCivita_eq hγ D (D.contMDiff_cov Y Z hY hZ),
    leviCivita_eq hγ D (D.contMDiff_cov X Z hX hZ), leviCivita_eq hγ D hZ]

omit hγ in
/-- The curvature tensor of a Kähler connection is complex linear. -/
theorem R_J [T2Space M] (D : Manifold.KahlerConnection K) (x : M) (u v w : TangentSpace (𝓡 m) x) :
    D.R x u v (K.J x w) = K.J x (D.R x u v w) := by
  obtain ⟨X, hX, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x u
  obtain ⟨Y, hY, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x v
  obtain ⟨Z, hZ, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x w
  have h1 : ∀ X : Π x : M, TangentSpace (𝓡 m) x, (fun y => D.cov (fun y => K.J y (Z y)) y (X y)) =
      fun y => K.J y (D.cov Z y (X y)) := fun X => funext fun y => D.cov_J Z hZ y (X y)
  refine (D.R_apply X Y _ hX hY (K.contMDiff_J Z hZ) x).trans ?_
  rw [h1, h1, D.cov_J _ (D.contMDiff_cov Y Z hY hZ), D.cov_J _ (D.contMDiff_cov X Z hX hZ),
    D.cov_J Z hZ, D.R_apply X Y Z hX hY hZ x, map_sub, map_sub]

/-- **The Ricci tensor and the Ricci form** of a Kähler structure. -/
theorem ricciTensor_eq_neg {ric : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    (hric : Manifold.IsRicciForm K ric) (x : M) (X Y : TangentSpace (𝓡 m) x) :
    Riemannian.ricciTensor γ x X (K.J x Y) = -ric x X Y := by
  obtain ⟨_, D, hD⟩ := hric
  let E := EuclideanSpace ℝ (Fin m)
  have hy := (chartAt E x).map_source (mem_chart_source E x)
  have hg := Manifold.leviCivita.isMetricOn_chartMetric γ x
  set G := Manifold.leviCivita.chartMetric γ x
  set z := chartAt E x x
  let J : E →L[ℝ] E := K.J x
  have hR : ∀ u v w, Riemannian.curvature G z u v w = D.R x u v w := curvature_eq_R hγ D x
  have hJ : ∀ u v w, Riemannian.curvature G z u v (J w) = J (Riemannian.curvature G z u v w) :=
    fun u v w => (hR u v (J w)).trans ((R_J D x u v w).trans (congrArg J (hR u v w)).symm)
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω x
  have hG : ∀ u v, G z u v = c * B u (J v) := fun u v =>
    (Manifold.leviCivita.chartMetric_self γ x u v).trans (hγ x u v)
  have hGJ : ∀ u v, G z (J u) v = -G z u (J v) := fun u v => by
    have h1 : B (J u) (J v) = B u v := K.Ω_J x u v
    have h2 : J (J v) = -v := K.J_J x v
    rw [hG, hG, h1, h2, map_neg, mul_neg, neg_neg]
  have hJ' : ∀ u v w, Riemannian.curvature G z (J u) v w = -Riemannian.curvature G z u (J v) w :=
    fun u v w => by
      refine (hg.isInvertible hy).injective (ContinuousLinearMap.ext fun b => ?_)
      rw [hg.apply_curvature_pair hy, hJ, hGJ, hg.apply_curvature_pair hy w b u (J v), map_neg]
      rfl
  have h1 := trace_comp_curvature (R := Riemannian.curvatureLM hg hy) (J := J)
    (Riemannian.curvature_swap G z) (hg.curvature_first_bianchi z) (trace_curvatureLM hg hy) hJ hJ'
    X Y
  have h2 : Riemannian.ricciTensor γ x X (J Y) = LinearMap.trace ℝ E
      (((Riemannian.curvatureLM hg hy).flip X).flip (J Y)) := by
    refine Eq.trans ?_ (Riemannian.ricci_eq_trace hg hy X (J Y))
    have h3 := Riemannian.LocalModels.curvature_congr (Filter.eventually_of_mem
      (hg.isOpen.mem_nhds hy) fun w hw => (Manifold.leviCivita.chartMetric_eq γ hw).symm)
    change ∑ i : Fin m, Riemannian.curvature _ z (EuclideanSpace.single i 1) X (J Y) i =
      ∑ i : Fin m, Riemannian.curvature G z (EuclideanSpace.single i 1) X (J Y) i
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v : E => v i) (h3 _ _ _)
  have h3 : ric x X Y =
      LinearMap.trace ℝ E (J.toLinearMap ∘ₗ Riemannian.curvatureLM hg hy X Y) / 2 :=
    (hD x X Y).trans (congrArg (fun T => LinearMap.trace ℝ E T / 2)
      (LinearMap.ext fun u => congrArg J (hR X Y u).symm))
  rw [h3, h1]
  refine h2.trans ?_
  change _ = -(-2 * LinearMap.trace ℝ E (((Riemannian.curvatureLM hg hy).flip X).flip (J Y)) / 2)
  ring

end FurtherNotions.ExplicitFormula

end
