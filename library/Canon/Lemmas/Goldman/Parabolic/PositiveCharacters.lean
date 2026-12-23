/-
The positive characters of the group of the torus.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive characters of the torus

The classes of homomorphisms `ℤ² → ℝˣ` with positive values form an open set of classes, which the
logarithms of the two values parametrise.

## Main results

* `Goldman.isOpenEmbedding_positiveCharacters`.
-/

open Topology

noncomputable section

namespace Goldman

/-- A continuous injective family of positive characters of `ℤ²` is an open embedding into the
classes when the logarithms of the values on the generators parametrise it continuously. -/
theorem isOpenEmbedding_positiveCharacters {X : Type*} [TopologicalSpace X]
    {S : Set (CharacterVariety.HomConj (Multiplicative (ℤ × ℤ)) ℝˣ)} {e : X → S}
    (he : Function.Injective e) (hol : X → Multiplicative (ℤ × ℤ) →* ℝˣ)
    (hclass : ∀ x, (e x).1 = CharacterVariety.HomConj.mk (hol x))
    (hcont : ∀ γ, Continuous fun x => hol x γ) (hpos : ∀ x γ, 0 < ((hol x γ : ℝˣ) : ℝ))
    (r : ℝ × ℝ → X) (hr : Continuous r)
    (hval : ∀ p, ((hol (r p) (.ofAdd (1, 0)) : ℝˣ) : ℝ) = Real.exp p.1 ∧
      ((hol (r p) (.ofAdd (0, 1)) : ℝˣ) : ℝ) = Real.exp p.2) :
    letI := homConjTopology (Multiplicative (ℤ × ℤ)) ℝˣ
    IsOpenEmbedding e := by
  let _ := homTopology (Multiplicative (ℤ × ℤ)) ℝˣ
  let _ := homConjTopology (Multiplicative (ℤ × ℤ)) ℝˣ
  have hev : ∀ γ, Continuous fun φ : Multiplicative (ℤ × ℤ) →* ℝˣ => ((φ γ : ℝˣ) : ℝ) := fun γ =>
    Units.continuous_val.comp ((continuous_apply γ).comp
      (continuous_induced_dom (f := fun φ : Multiplicative (ℤ × ℤ) →* ℝˣ => (φ : _ → ℝˣ))))
  let a : Multiplicative (ℤ × ℤ) := .ofAdd (1, 0)
  let b : Multiplicative (ℤ × ℤ) := .ofAdd (0, 1)
  let W : Set (Multiplicative (ℤ × ℤ) →* ℝˣ) :=
    {φ | 0 < ((φ a : ℝˣ) : ℝ) ∧ 0 < ((φ b : ℝˣ) : ℝ)}
  let q : W → ℝ × ℝ := fun φ => (Real.log (φ.1 a : ℝˣ), Real.log (φ.1 b : ℝˣ))
  refine isOpenEmbedding_of_parameter he W (fun φ => r (q φ)) ?_ ?_ ?_ ?_ ?_
  · rw [show (fun x => (e x).1) = CharacterVariety.HomConj.mk ∘ hol from funext hclass]
    exact continuous_coinduced_rng.comp (continuous_induced_rng.2 (continuous_pi hcont))
  · exact (isOpen_Ioi.preimage (hev a)).inter (isOpen_Ioi.preimage (hev b))
  · exact hr.comp ((((hev a).comp continuous_subtype_val).log fun φ => φ.2.1.ne').prodMk
      (((hev b).comp continuous_subtype_val).log fun φ => φ.2.2.ne'))
  · intro φ
    have ha : hol (r (q φ)) a = φ.1 a :=
      Units.ext ((hval (q φ)).1.trans (Real.exp_log φ.2.1))
    have hb : hol (r (q φ)) b = φ.1 b :=
      Units.ext ((hval (q φ)).2.trans (Real.exp_log φ.2.2))
    refine (hclass _).trans (congrArg _ (MonoidHom.ext fun γ => ?_))
    obtain ⟨⟨m, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective γ
    have hγ : Multiplicative.ofAdd ((m, n) : ℤ × ℤ) = a ^ m * b ^ n :=
      Multiplicative.toAdd.injective (by ext <;> simp [a, b])
    rw [hγ, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, ha, hb]
  · intro φ x hx
    obtain ⟨γ, hγ⟩ : CharacterVariety.IsHomConj (Multiplicative (ℤ × ℤ)) ℝˣ (hol x) φ :=
      Quotient.exact ((hclass x).symm.trans hx)
    have hφ : ∀ δ, 0 < ((φ δ : ℝˣ) : ℝ) := fun δ => by
      have h1 : φ δ = γ * hol x δ * γ⁻¹ := DFunLike.congr_fun hγ δ
      rw [mul_inv_cancel_comm] at h1
      exact h1 ▸ hpos x δ
    exact ⟨hφ a, hφ b⟩

end Goldman
