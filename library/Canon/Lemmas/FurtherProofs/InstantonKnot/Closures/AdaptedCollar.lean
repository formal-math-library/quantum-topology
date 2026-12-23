/-
Collars of surfaces in which a transverse curve is made of straight lines.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.StraightCollar
import Canon.Manifold3.MappingTorus

/-!
# Collars adapted to a curve

A surface dual to a map to the circle has an oriented collar in which a transverse closed curve is
made of straight lines.  The collar may be thin.

## Main results

* `InstantonKnot.exists_adaptedCollar`
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap IsCollar)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A surface dual to a map to the circle has a smooth collar in which a given transverse curve is
made of straight lines, off a given closed set that does not meet the surface. -/
theorem exists_adaptedCollar (oY : Manifold.Orientation (𝓡 3) Y) {θ : Y → ℂ}
    (hθ : IsCircleMap θ) (hreg : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
    (hc : IsConnected {y | θ y = 1}) {w : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) {K : Set Y}
    (hK : IsClosed K) (hKθ : ∀ y ∈ K, θ y ≠ 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (o : Manifold.Orientation (𝓡 2) S) (u : S × ℝ → Y) (P : Set S),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ IsOpenEmbedding u ∧ IsDual θ u ∧
        (o.prod Manifold3.realLine).Preserves oY u ∧ u ⁻¹' w = P ×ˢ univ ∧
          Disjoint (range u) K := by
  obtain ⟨S, _, _, _, _, _, _, J₀, ρ, hJ₀, hρ⟩ := PropertyP.exists_isCollar hθ.contMDiff
    hθ.norm_eq_one (fun y hy => mfderiv_ne_zero hy (hreg y hy)) hc
  obtain ⟨J, F, hJ, -, hJF⟩ := exists_straight_collar hJ₀ hθ hρ (α := 0) ⟨by linarith [hJ₀.pos],
    hJ₀.pos⟩ (by simpa using hw)
  have hKt : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, J (s, t) ∉ K := by
    have h1 : (θ '' K)ᶜ ∈ 𝓝 (Complex.exp ((0 : ℝ) * Complex.I)) :=
      (hK.isCompact.image hθ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds (by
        simpa using hKθ)
    have h2 : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
    filter_upwards [h2.continuousAt h1, Ioo_mem_nhds (neg_lt_zero.2 hJ.pos) hJ.pos]
      with t h3 h4 s h5
    exact h3 ⟨_, h5, hJ.apply_eq s t h4⟩
  obtain ⟨r, hr0, hrt⟩ := Metric.eventually_nhds_iff.1 (hJF.and hKt)
  have hJr : IsCollar θ J (min r ρ) := hJ.mono (lt_min hr0 hJ.pos) (min_le_right _ _)
  obtain ⟨h1, h2, h3⟩ := hJr.exists_openCollar ((min_le_right _ _).trans_lt hρ)
    hθ.contMDiff.continuous hθ.norm_eq_one
  obtain ⟨o, ho⟩ := exists_orientation_of_collar oY h1
  have ht : ∀ t, dist (squeeze (min r ρ) t) 0 < r := fun t => by
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.2 (squeeze_mem hJr.pos t)).trans_le (min_le_left _ _)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, _, F, h1, h2, h3, ho, Set.ext fun p => ?_, ?_⟩
  · simpa using (hrt (ht p.2)).1 p.1
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩
    exact (hrt (ht p.2)).2 p.1

end FurtherProofs.InstantonKnot
