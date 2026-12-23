/-
The cables of the core of the solid torus which wind once along it or not at all.
-/
import Canon.Lemmas.FurtherTheory.AlgebraicCable.Gluing
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom
import Canon.Lemmas.Homfly.FramedSkein.AnnulusInSpace
import Canon.Lemmas.Homfly.FramedSkein.Cables.Bands
import Canon.Lemmas.Homfly.FramedSkein.Cables.Meridian
import Canon.Lemmas.Homfly.SpaceValue.Functional

/-!
# Cables of the core of the solid torus

The cable of slope `(1, k)` is the core with `k` turns of its framing, and that of slope `(0, 1)` is
a trivial circle.  The core is not zero in the skein, both where the circle has a value that is not
zero and at `v = s = 1`.

## Main results

* `FurtherTheory.AlgebraicCable.map_tube_twist`, `FurtherTheory.AlgebraicCable.map_tube_meridian`
* `FurtherTheory.AlgebraicCable.powerSum_one_ne_zero`
* `FurtherTheory.AlgebraicCable.powerSum_one_ne_zero_at_one`
-/

noncomputable section

namespace FurtherTheory.AlgebraicCable

open scoped Manifold ContDiff
open Skein Homfly Homfly.FramedAnnulus Homfly.TorusPlacement

variable {K : Type*} [Field K] (v s : Kˣ) {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}

/-- The cable of slope `(1, k)` is the core with `k` positive turns of its framing. -/
theorem map_tube_twist {k : ℤ} (h₀ : γ 0 0 = 1) (h₁ : γ 1 0 = k) :
    FramedSkein.map (o := thickenedOrientation annulusOrientation)
        (o' := thickenedOrientation annulusOrientation) _ _ _ (contMDiff_tube_slopeEmbedding γ)
        (injective_tube_slopeEmbedding γ) (preserves_tube_slopeEmbedding γ) (powerSum v s 1) =
      ((v⁻¹ ^ k : Kˣ) : K) • powerSum v s 1 := by
  refine (map_tube_eq_boundaryAction γ v s (γ' := Cables.twistMatrix (-k)) h₀.symm
    (congrArg Neg.neg h₁.symm) _).trans ?_
  rw [Cables.powerSum_one, boundaryAction_eq_collarAction]
  refine ((Cables.collarAction_shell_one _ _ _ _).trans
    (Cables.shellMap_decorate_twist v⁻¹ _ _ (-k))).trans ?_
  rw [neg_neg]

/-- The cable of slope `(0, 1)` is a trivial circle. -/
theorem map_tube_meridian (h₀ : γ 0 0 = 0) (h₁ : γ 1 0 = 1) :
    FramedSkein.map (o := thickenedOrientation annulusOrientation)
        (o' := thickenedOrientation annulusOrientation) _ _ _ (contMDiff_tube_slopeEmbedding γ)
        (injective_tube_slopeEmbedding γ) (preserves_tube_slopeEmbedding γ) (powerSum v s 1) =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • (1 : AnnulusAlgebra v s) := by
  refine (map_tube_eq_boundaryAction γ v s (γ' := -Cables.meridianMatrix) h₀.symm
    (congrArg Neg.neg h₁.symm) _).trans ?_
  rw [Cables.powerSum_one, boundaryAction_eq_collarAction]
  refine (Cables.collarAction_shell_one _ _ _ _).trans ?_
  rw [Cables.map_shell_decorate_neg, Cables.shellMap_decorate_meridian, map_smul,
    Cables.map_flipAcross_one]

/-- Where `s - s⁻¹` and the value of the circle are not zero, neither is the core. -/
theorem powerSum_one_ne_zero (hz : (s : K) - ↑s⁻¹ ≠ 0)
    (hδ : ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) ≠ 0) : powerSum v s 1 ≠ 0 := by
  rw [Cables.powerSum_one]
  intro h
  have h1 := Cables.shellMap_decorate_meridian v⁻¹ ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
  rw [h, map_zero, map_zero, eq_comm, smul_eq_zero] at h1
  obtain ⟨T, hT, hTi, hTo⟩ := exists_annulusInSpace
  have e := congrArg (FramedSkein.map _ _ _ hT hTi hTo) (h1.resolve_left hδ)
  rw [show (1 : AnnulusAlgebra v s) = FramedSkein.mk _ _ _ _ Fin.elim0
    (IsBandFamily.of_fin_zero _) from rfl, map_zero, FramedSkein.map_mk] at e
  have e' := congrArg (spaceValue v (Ne.isUnit hz) (mul_div_cancel₀ _ hz)) e
  rw [spaceValue_empty, map_zero] at e'
  exact one_ne_zero e'

/-- At `v = s = 1`, where links are counted by their homology, the core is not zero. -/
theorem powerSum_one_ne_zero_at_one : powerSum (1 : Kˣ) 1 1 ≠ 0 := by
  rw [Cables.powerSum_one]
  intro h
  obtain ⟨Φ, hΦ⟩ := exists_degree_algHom (↑(1 : Kˣ)⁻¹ : K) (((1 : Kˣ) : K) - ↑(1 : Kˣ)⁻¹)
    ((↑(1 : Kˣ)⁻¹ - ((1 : Kˣ) : K)) / (((1 : Kˣ) : K) - ↑(1 : Kˣ)⁻¹))
    (fun k : ℤ => if k = 1 then 1 else 0) (by simp) (by simp) (by simp)
  have h2 := congrArg Φ h
  rw [map_zero, FramedAnnulus.closure, hΦ _ _ _ _ (hasDegree_braidBands _),
    (prod_degree_core fun k : ℤ => if k = 1 then (1 : K) else 0).1] at h2
  simp at h2

end FurtherTheory.AlgebraicCable

end
