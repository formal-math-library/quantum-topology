/-
Symmetric glueing of a modular functor in terms of the scalars which exchange the points.
-/
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Rescaling
import Canon.FurtherNotions.SymmetricGlueing

/-!
# Symmetric glueing and exchange scalars

A modular functor with exchange scalars has symmetric glueing when they are one, up to a sign for
the labels which are their own duals.  So a modular functor with exchange scalars has a rescaling
with symmetric glueing, and two such rescalings differ by scalars which are equal at dual labels.

## Main results

* `FurtherNotions.hasSymmetricGlueing_iff`: the criterion.
* `FurtherNotions.HasSymmetricGlueing.of_isomorphism`: symmetric glueing passes along isomorphisms.
* `FurtherNotions.HasExchangeScalars.exists_hasSymmetricGlueing_rescale`: a rescaling is symmetric.
* `FurtherNotions.exists_hasExchangeScalars_iff`: comparison with the axiom of Bakalov and Kirillov.
* `FurtherNotions.eq_dual_of_hasSymmetricGlueing_rescale`: the rescalings which keep the glueing
  symmetric have equal scalars at dual labels.
-/

open BordismB BordismB.MarkedSurface CategoryTheory FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

noncomputable section

namespace FurtherNotions

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ} {r : Λ → ℂ}

/-- Symmetric glueing in terms of exchange scalars: they are one, or a sign when the label is its
own dual. -/
theorem hasSymmetricGlueing_iff : HasSymmetricGlueing V ↔ ∃ r : Λ → ℂ, HasExchangeScalars V r ∧
    ∀ μ, r μ * r (LabelSet.dual μ) = 1 ∧ (LabelSet.dual μ ≠ μ → r μ = 1) := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨fun μ => ((ε μ : ℤ) : ℂ), fun S S' p q c c' G G' hG l μ ι hι x => ?_, fun μ => ⟨?_, ?_⟩⟩
    · rw [h G G' hG l μ ι hι x, Units.smul_def, Int.cast_smul_eq_zsmul]
    · by_cases hμ : LabelSet.dual μ = μ
      · rw [hμ, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      · have hμ' : LabelSet.dual (LabelSet.dual μ) ≠ LabelSet.dual μ := fun h' =>
          hμ (h'.symm.trans (LabelSet.dual_dual μ))
        simp [hε μ hμ, hε _ hμ']
    · intro hμ
      simp [hε μ hμ]
  · rintro ⟨r, h, hr⟩
    have key : ∀ μ, ∃ ε : ℤˣ, ((ε : ℤ) : ℂ) = r μ := fun μ => by
      by_cases hμ : LabelSet.dual μ = μ
      · have h1 := (hr μ).1
        rw [hμ] at h1
        rcases mul_self_eq_one_iff.1 h1 with h2 | h2
        · exact ⟨1, by simp [h2]⟩
        · exact ⟨-1, by simp [h2]⟩
      · exact ⟨1, by simp [(hr μ).2 hμ]⟩
    choose ε hε using key
    refine ⟨ε, fun μ hμ => ?_, fun S S' p q c c' G G' hG l μ ι hι x => ?_⟩
    · refine Units.ext (Int.cast_injective (α := ℂ) ?_)
      rw [hε, (hr μ).2 hμ, Units.val_one, Int.cast_one]
    · rw [h G G' hG l μ ι hι x, Units.smul_def, ← hε, Int.cast_smul_eq_zsmul]

/-- **Symmetric glueing passes along isomorphisms.** -/
theorem HasSymmetricGlueing.of_isomorphism (h : HasSymmetricGlueing W)
    (e : BordismB.ModularFunctor.Isomorphism V W) : HasSymmetricGlueing V :=
  let ⟨r, hr, hr'⟩ := hasSymmetricGlueing_iff.1 h
  hasSymmetricGlueing_iff.2 ⟨r, hr.of_isomorphism e, hr'⟩

/-- **A modular functor with exchange scalars has a rescaling with symmetric glueing.** -/
theorem HasExchangeScalars.exists_hasSymmetricGlueing_rescale (h : HasExchangeScalars V r)
    (hr : ∀ μ, r μ * r (LabelSet.dual μ) = 1) :
    ∃ a : Λ → ℂˣ, HasSymmetricGlueing (FarTopology.ConformalBlocks.rescale a V) := by
  obtain ⟨a, ha⟩ := exists_scalars hr
  refine ⟨a, hasSymmetricGlueing_iff.2 ⟨_, h.rescale a, fun μ => ⟨?_, fun hμ => ?_⟩⟩⟩
  · rw [LabelSet.dual_dual]
    have h1 := hr μ
    have h2 : (a μ : ℂ) * ↑(a μ)⁻¹ = 1 := Units.mul_inv _
    have h3 : (a (LabelSet.dual μ) : ℂ) * ↑(a (LabelSet.dual μ))⁻¹ = 1 := Units.mul_inv _
    linear_combination (r μ * r (LabelSet.dual μ)) * ((a (LabelSet.dual μ) : ℂ) *
      ↑(a (LabelSet.dual μ))⁻¹) * h2 + (r μ * r (LabelSet.dual μ)) * h3 + h1
  · rw [ha μ hμ, Units.mul_inv]

/-- **The axiom of Bakalov and Kirillov** compares the glueing isomorphisms for the two orders of
the points through a symmetric structure of the glueing object, the sum of the `μ ⊠ μ̂`.  Such a
structure consists of scalars `r μ`, those of dual labels inverse to each other.  A modular functor
satisfies the axiom for one of them exactly if a rescaling of it has symmetric glueing. -/
theorem exists_hasExchangeScalars_iff :
    (∃ r : Λ → ℂ, (∀ μ, r μ * r (LabelSet.dual μ) = 1) ∧ HasExchangeScalars V r) ↔
      ∃ a : Λ → ℂˣ, HasSymmetricGlueing (rescale a V) := by
  refine ⟨fun ⟨_, hr, h⟩ => h.exists_hasSymmetricGlueing_rescale hr, fun ⟨a, ha⟩ => ?_⟩
  obtain ⟨r, h, -⟩ := hasSymmetricGlueing_iff.1 ha
  have key : HasExchangeScalars V fun μ => ↑(a μ)⁻¹ * r μ * a (LabelSet.dual μ) :=
    fun S S' p q c c' G G' hG l μ ι hι x => by
      have h1 := congrArg ((↑(a μ)⁻¹ : ℂ) • ·) (h G G' hG l μ ι hι x)
      have h2 : (↑(a μ)⁻¹ : ℂ) • (V.map ι).hom.hom ((a μ : ℂ) • V.glueIso G l x μ) =
          (V.map ι).hom.hom (V.glueIso G l x μ) := by
        rw [map_smul, smul_smul, Units.inv_mul, one_smul]
      refine h2.symm.trans (h1.trans ?_)
      show (↑(a μ)⁻¹ : ℂ) • r μ • (a (LabelSet.dual μ) : ℂ) • V.glueIso G' l x (LabelSet.dual μ) = _
      rw [smul_smul, smul_smul]
  exact ⟨_, key.mul_dual, key⟩

/-- Modular functors with symmetric glueing, of which one is isomorphic to a rescaling of the other,
differ by equal scalars at dual labels. -/
theorem eq_dual_of_isomorphism_rescale (hV : HasSymmetricGlueing V) (hW : HasSymmetricGlueing W)
    {a : Λ → ℂˣ} (e : BordismB.ModularFunctor.Isomorphism V (rescale a W)) (μ : Λ) :
    a (LabelSet.dual μ) = a μ := by
  by_cases hμ : LabelSet.dual μ = μ
  · rw [hμ]
  obtain ⟨r, h, hr⟩ := hasSymmetricGlueing_iff.1 hW
  obtain ⟨r', h', hr'⟩ := hasSymmetricGlueing_iff.1 hV
  have h1 := congrFun (((h.rescale a).of_isomorphism e).unique h') μ
  rw [(hr μ).2 hμ, (hr' μ).2 hμ, mul_one, Units.mul_inv_eq_one] at h1
  exact Units.ext h1.symm

/-- **The rescalings which keep the glueing symmetric** have equal scalars at dual labels. -/
theorem eq_dual_of_hasSymmetricGlueing_rescale (hV : HasSymmetricGlueing V) {a : Λ → ℂˣ}
    (ha : HasSymmetricGlueing (rescale a V)) (μ : Λ) : a (LabelSet.dual μ) = a μ :=
  eq_dual_of_isomorphism_rescale ha hV
    { natIso := Iso.refl _
      unionIso_app := fun _ _ _ => (LinearMap.congr_fun TensorProduct.map_id _).symm
      glueIso_app := fun _ _ _ _ => rfl } μ

end FurtherNotions

end
