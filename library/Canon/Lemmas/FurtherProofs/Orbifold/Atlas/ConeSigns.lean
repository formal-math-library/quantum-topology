/-
Sign charts of manifolds with a surface of cone angle `π`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.Orbifold.SignStrata

/-!
# Sign charts near a surface of cone angle `π`

Near a surface of cone angle `π` in a manifold of dimension four, the manifold is the quotient of
Euclidean space by the change of two signs.

## Main results

* `FurtherProofs.Orbifold.ConeManifold.hasSignChart`: the charts.
* `FurtherProofs.Orbifold.ConeManifold.not_isClopenOnStrata_singleton`: no point is alone in its
  stratum.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Four-dimensional space as the product of the complex plane and a plane. -/
private def planes : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) where
  toFun v := (⟨v 0, v 1⟩, !₂[v 2, v 3])
  invFun q := !₂[q.1.re, q.1.im, q.2 0, q.2 1]
  map_add' v w := by
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    fin_cases i <;> rfl
  map_smul' r v := by
    refine Prod.ext (Complex.ext ?_ ?_) (PiLp.ext fun i => ?_)
    · simp
    · simp
    · fin_cases i <;> rfl
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    fin_cases i <;> rfl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- Near each point the branched double cover is the quotient by the change of some signs. -/
private theorem ConeStructure.exists_signCover (D : ConeStructure J M) (hF : finrank ℝ F = 4)
    (x : M) : ∃ (q : EuclideanSpace ℝ (Fin 4) → M) (T : Finset (Fin 4))
      (O : Set (EuclideanSpace ℝ (Fin 4))) (u : EuclideanSpace ℝ (Fin 4)), 3 ∉ T ∧ O ∈ 𝓝 u ∧
        q u = x ∧ D.IsCoverAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) q u ∧ ∀ v ∈ O, ∀ w ∈ O, q v = q w ↔
          ∃ s : Fin 4 → ℤˣ, (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 ∧
            ∀ k, w k = ((s k : ℤ) : ℝ) * v k := by
  by_cases hx : x ∈ D.zeros
  · obtain ⟨k, hk⟩ := D.exists_mem_source x
    obtain ⟨p, -, h0, hp, hD⟩ := D.exists_chart_of_eq_zero (T := EuclideanSpace ℝ (Fin 2))
      (by simp [hF]) hk ((D.isEquationSystem.eq_zero_iff hk).2 hx)
    let A := planes.toContinuousLinearEquiv
    refine ⟨p ∘ A, {0, 1}, univ, 0, by decide, univ_mem, by simp [h0],
      (hD _).comp (A.toDiffeomorph.isLocalDiffeomorph 0), fun v _ w _ => (hp _ _).trans ?_⟩
    have h1 (v : EuclideanSpace ℝ (Fin 4)) : A v = (⟨v 0, v 1⟩, !₂[v 2, v 3]) := rfl
    have h2 (a b c d : ℝ) : !₂[a, b] = !₂[c, d] ↔ a = c ∧ b = d := by simp
    simp only [h1, Complex.ext_iff, Complex.neg_re, Complex.neg_im, h2]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact ⟨1, by simp [Fin.forall_fin_succ, h, h']⟩
      · exact ⟨![-1, -1, 1, 1], by simp [Fin.forall_fin_succ, Fin.prod_univ_succ, h, h']⟩
    · rintro ⟨s, hs, hs1, h⟩
      have h3 := hs 2 (by decide)
      have h4 := hs 3 (by decide)
      rw [Fin.prod_univ_four, h3, h4, mul_one, mul_one] at hs1
      obtain h5 | h5 := Int.units_eq_one_or (s 0) <;> obtain h6 | h6 := Int.units_eq_one_or (s 1)
        <;> simp_all
  · obtain ⟨-, p, -, -, ⟨v, hv⟩, -, hD⟩ := D.exists_chart x
    let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] F := .ofFinrankEq (by simp [hF])
    have h1 := (hD (A (A.symm v))).comp (A.toDiffeomorph.isLocalDiffeomorph (A.symm v))
    have h2 : (p ∘ A) (A.symm v) = x := by simp [hv]
    obtain ⟨O, hO, hpO⟩ := (h1.exists_injOn_iff (by simp [hF])).2 (h2.symm ▸ hx)
    refine ⟨p ∘ A, ∅, O, A.symm v, by simp, hO, h2, h1, fun v hv w hw =>
      (hpO.eq_iff hv hw).trans ⟨?_, ?_⟩⟩
    · rintro rfl
      exact ⟨1, by simp⟩
    · rintro ⟨s, hs, -, h3⟩
      exact PiLp.ext fun k => by simp [h3, hs]

namespace ConeManifold

variable [T2Space M] [SigmaCompactSpace M] {D : ConeStructure J M} (hF : finrank ℝ F = 4)
include hF

private theorem exists_signChart (x : ConeManifold D) : ∃ (φ : PartialDiffeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, F) (EuclideanSpace ℝ (Fin 4))
        (Cover 𝓘(ℝ, F) (ConeManifold D)) ∞) (T : Finset (Fin 4)), 3 ∉ T ∧
      (∃ v ∈ φ.source, proj (φ v) = x) ∧ ∀ v ∈ φ.source, ∀ w ∈ φ.source,
        proj (φ v) = (proj (φ w) : ConeManifold D) ↔ ∃ s : Fin 4 → ℤˣ,
          (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 ∧ ∀ k, w k = ((s k : ℤ) : ℝ) * v k := by
  obtain ⟨q, T, O, u, hT, hO, hu, hq, h⟩ := D.exists_signCover hF x
  obtain ⟨ψ, h1, -, h2, h3, h4⟩ := hq.exists_openPartialHomeomorph
    (isCoverAt (lift x : Cover 𝓘(ℝ, F) (ConeManifold D))) ((proj_lift x).trans hu.symm)
    (by simp [hF]) rfl
  obtain ⟨O', hO', hO'o, huO'⟩ := mem_nhds_iff.1 hO
  set ψ' := ψ.restrOpen O' hO'o
  refine ⟨⟨ψ'.toPartialEquiv, ψ'.open_source, ψ'.open_target, h2.mono fun v hv => hv.1,
    h3.mono fun v hv => hv.1⟩, T, hT, ⟨u, ⟨h1, huO'⟩, (h4 _ h1).trans hu⟩, fun v hv w hw => ?_⟩
  rw [← h v (hO' hv.2) w (hO' hw.2), ← h4 v hv.1, ← h4 w hw.1]
  rfl

/-- **Charts near the surface**: the manifold is locally the quotient by the change of signs. -/
theorem hasSignChart (x : ConeManifold D) : HasSignChart 4 𝓘(ℝ, F) x := by
  obtain ⟨φ, T, -, h⟩ := exists_signChart hF x
  exact ⟨φ, T, h⟩

/-- **No point is alone in its stratum.** -/
theorem not_isClopenOnStrata_singleton (x : ConeManifold D) : ¬IsClopenOnStrata 𝓘(ℝ, F) {x} := by
  obtain ⟨φ, T, hT, ⟨v, hv, rfl⟩, h⟩ := exists_signChart hF x
  exact Orbifold.not_isClopenOnStrata_singleton h hT hv

end ConeManifold

end FurtherProofs.Orbifold
