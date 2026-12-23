/-
The BV Laplacian of the residual fields in the coordinates of dual bases of classes.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FurtherNotions.BVBFV.Laplacian

/-!
# The BV Laplacian of the residual fields

Choose a basis `[χ_i]` of `H(M, ∂₁M)` and the dual basis `[χ^i]` of `H(M, ∂₂M)`.  These classes
are a Darboux basis of the residual fields, with signs `(-1) ^ (1 + (d - 1) (1 + p))` for `χ_i` of
degree `p`.  In the coordinates `z^i`, `z⁺_i` the BV Laplacian is the sum of these signs times
`∂/∂z^i ∂/∂z⁺_i`.

## Main results

* `FurtherNotions.OddSymplectic.isDarbouxBasis_residualBases`
* `FurtherNotions.OddSymplectic.exists_gradedBasis_residualFields`
* `FurtherNotions.OddSymplectic.laplacian_residualFields`
-/

open Module BVBFV

noncomputable section

namespace FurtherNotions.OddSymplectic

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- **Dual bases of classes are a Darboux basis of the residual fields.** -/
theorem isDarbouxBasis_residualBases (hb : IsResidualPairing P b) (c : ResidualBases gf) :
    IsDarbouxBasis b (ι := Σ p : Fin (n + 2), Fin (c.rank p))
      (fun r => residualA P r.1 (c.basisA r.1 r.2))
      (fun r => residualB P (n + 1 - r.1) (c.basisB r.1 r.2))
      (fun r => (-1) ^ (1 + n * (1 + r.1.1))) where
  degree r := by have := r.1.2; omega
  sign r := neg_one_pow_eq_or ℝ _
  pairing_left i j := hb.2.2.1 _ _ _ _
  pairing_right i j := hb.2.2.2.1 _ _ _ _
  pairing i j := by
    have h := hb.2.2.2.2 i.1 (n + 1 - j.1) (gf.repA _ (c.basisA i.1 i.2))
      (gf.repB _ (c.basisB j.1 j.2))
    rw [gf.classA_repA, gf.classB_repB] at h
    rw [hb.1, h]
    obtain ⟨p, i⟩ := i
    obtain ⟨q, j⟩ := j
    by_cases hpq : p = q
    · subst hpq
      rw [c.duality]
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg (Ne.symm hij), if_neg fun h => hij (by simpa using h), mul_zero]
    · rw [P.wedgeIntegral_eq_zero_of_ne, mul_zero, if_neg fun h => hpq (congrArg Sigma.fst h)]
      have := p.2
      have := q.2
      have : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
      show (p : ℕ) + (n + 1 - q) ≠ n + 1
      omega
  span g := by
    set S : ∀ g, Submodule ℝ (ResidualFields P g) := fun g => Submodule.span ℝ
      {v | ∃ r : Σ p : Fin (n + 2), Fin (c.rank p), (⟨g, v⟩ : Σ g, ResidualFields P g) =
        ⟨1 - r.1, residualA P r.1 (c.basisA r.1 r.2)⟩ ∨
        (⟨g, v⟩ : Σ g, ResidualFields P g) =
          ⟨(n : ℤ) - 1 - (n + 1 - r.1 : ℕ), residualB P (n + 1 - r.1) (c.basisB r.1 r.2)⟩}
    have hS : (fun g => (S g).mkQ) = fun g => 0 := by
      refine residual_ext P (fun p x => (Submodule.Quotient.mk_eq_zero _).2 ?_)
        fun q y => (Submodule.Quotient.mk_eq_zero _).2 ?_
      · by_cases hp : p < n + 2
        · rw [← (c.basisA ⟨p, hp⟩).sum_repr x, map_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨p, hp⟩, i⟩, Or.inl rfl⟩)
        · rw [P.cohomologyA_eq_zero (by omega) x, map_zero]
          exact Submodule.zero_mem _
      · by_cases hq : q < n + 2
        · obtain ⟨p, hp, rfl⟩ : ∃ p < n + 2, q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
          rw [← (c.basisB ⟨p, hp⟩).sum_repr y, map_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨p, hp⟩, i⟩, Or.inr rfl⟩)
        · rw [P.cohomologyB_eq_zero (by omega) y, map_zero]
          exact Submodule.zero_mem _
    have h := congrArg LinearMap.ker (congrFun hS g)
    rwa [Submodule.ker_mkQ, LinearMap.ker_zero] at h

/-- **Dual bases of classes are a graded basis of the residual fields.** -/
theorem exists_gradedBasis_residualFields (c : ResidualBases gf) :
    ∃ e : GradedBasis (ResidualFields P), ∀ g v, v ∈ Set.range (e g) ↔
      ∃ (p : Fin (n + 2)) (i : Fin (c.rank p)),
        (⟨g, v⟩ : Σ g, ResidualFields P g) = ⟨_, residualA P p (c.basisA p i)⟩ ∨
        (⟨g, v⟩ : Σ g, ResidualFields P g) = ⟨_, residualB P (n + 1 - p) (c.basisB p i)⟩ := by
  obtain ⟨b, hb, -⟩ := exists_unique_isResidualPairing P
  obtain ⟨e, he⟩ := (isDarbouxBasis_residualBases hb c).exists_gradedBasis hb.isOddSymplectic
  exact ⟨e, fun g v => (he g v).trans Sigma.exists⟩

/-- **The BV Laplacian of the residual fields** in the coordinates `z^i`, `z⁺_i` of dual bases of
classes is `∑ (-1) ^ (1 + (d - 1) (1 + p)) ∂/∂z^i ∂/∂z⁺_i`, `p` the degree of the class `χ_i`. -/
theorem laplacian_residualFields (hb : IsResidualPairing P b) (c : ResidualBases gf)
    {B : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]
    {f : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees (ResidualFields P)).prod B) R)
    (l : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point) :
    laplacian b f l = ∑ p : Fin (n + 2), ∑ i : Fin (c.rank p), (-1) ^ (1 + n * (1 + p.1)) *
      f (leftPoint B (residualB P (n + 1 - p) (c.basisB p i)) ::
        leftPoint B (residualA P p (c.basisA p i)) :: l) := by
  rw [(isDarbouxBasis_residualBases hb c).laplacian_eq hb.isOddSymplectic hf,
    Finset.sum_apply, Fintype.sum_sigma]
  simp [insertion]

end FurtherNotions.OddSymplectic
