/-
The second differential on the forms of a closed Kähler manifold.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Ddc
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Cochains
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.DdcLemma

/-!
# The operator `d^c` on the complex of smooth forms

The smooth forms of a closed Kähler manifold with the differentials `d` and `d^c` satisfy the lemma
of `d` and `d^c`, and `d^c` commutes with the pull-backs along holomorphic maps.

## Main definitions

* `FurtherNotions.WeightFiltration.conjFormDeriv hM q`: the operator `d^c` on smooth forms.

## Main results

* `FurtherNotions.WeightFiltration.IsKahler.isDdc`: the lemma of `d` and `d^c`.
-/

open Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The operator `d^c` on the smooth forms of degree `q`. -/
def conjFormDeriv (hM : CommutesWithCharts J M) (q : ℕ) :
    smoothForms (𝓡 n) M q →ₗ[ℝ] smoothForms (𝓡 n) M (q + 1) where
  toFun η := ⟨conjDeriv J η.1, isSmoothForm_conjDeriv hM η.2⟩
  map_add' η θ := Subtype.ext (conjDeriv_add hM η.2 θ.2)
  map_smul' r η := Subtype.ext (congrArg (rotate (-J)) (extDeriv_smul r (rotate J η.1)))

/-- The operator `d^c` commutes with the pull-backs along holomorphic maps. -/
theorem conjFormDeriv_pullbackForms {m : ℕ}
    {J' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    (hM : CommutesWithCharts J M) (hN : CommutesWithCharts J' N) {f : M → N}
    (hf : ContMDiff (𝓡 n) (𝓡 m) ∞ f)
    (h : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), mfderiv (𝓡 n) (𝓡 m) f x (J v) =
      (J' (mfderiv (𝓡 n) (𝓡 m) f x v) : EuclideanSpace ℝ (Fin m)))
    {q : ℕ} (η : smoothForms (𝓡 m) N q) :
    conjFormDeriv hM q (pullbackForms hf q η) = pullbackForms hf (q + 1) (conjFormDeriv hN q η) :=
  Subtype.ext (pullback_conjDeriv hf hN h η.2).symm

/-- **The lemma of `d` and `d^c`** on a closed Kähler manifold. -/
theorem IsKahler.isDdc [T2Space M] [CompactSpace M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (h : IsKahler J g) :
    IsDdc (formDeriv (𝓡 n) M) (conjFormDeriv h.commutes) where
  c_c q η := Subtype.ext (conjDeriv_conjDeriv h.commutes h.apply_apply η.2)
  d_c q η := Subtype.ext (extDeriv_conjDeriv h.commutes h.apply_apply η.2)
  exists_eq_c q y hy := by
    have hd : extDeriv (𝓡 n) (conjDeriv J y.1) = 0 := congrArg Subtype.val hy
    rcases q with _ | q
    · exact ⟨0, zero_mem _, (map_zero _).trans (Subtype.ext (h.conjDeriv_eq_zero y.2 hd).symm)⟩
    · obtain ⟨z, hz, hyz⟩ := h.exists_conjDeriv_eq y.2 hd
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, Subtype.ext hyz.symm⟩
  exists_eq_d q y hy := by
    have hd : conjDeriv J (extDeriv (𝓡 n) y.1) = 0 := by
      rw [← neg_eq_zero, ← extDeriv_conjDeriv h.commutes h.apply_apply y.2]
      exact congrArg Subtype.val hy
    rcases q with _ | q
    · exact ⟨0, zero_mem _, (map_zero _).trans (Subtype.ext (h.extDeriv_eq_zero y.2 hd).symm)⟩
    · obtain ⟨z, hz, hyz⟩ := h.exists_extDeriv_eq y.2 hd
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, Subtype.ext hyz.symm⟩

end FurtherNotions.WeightFiltration

end
