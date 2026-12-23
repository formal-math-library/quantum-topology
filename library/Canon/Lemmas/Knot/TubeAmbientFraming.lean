/-
Uniqueness of framed tubes, ambient form.
-/
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeCone.Basic
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration

/-!
# Uniqueness of framed tubes, ambient form

Two tubes of a link differ by twists and a diffeomorphism of the manifold
(`Knot.Tube.exists_diffeomorph_twist`).  If the meridians have infinite order in the first homology
of the complements of the components, the framings count the twists.

## Main results

* `Knot.Tube.exists_diffeomorph_of_hasFraming`: tubes with the same framings correspond under a
  diffeomorphism.
-/

open Set Function
open scoped Manifold ContDiff

namespace Knot.Tube

/-- **Uniqueness of framed tubes.**  Two tubes of a link that preserve orientation and have the same
framings correspond under an orientation-preserving diffeomorphism on their solid tori, as
parametrized, if the meridians have infinite order in the first homology of the complements. -/
theorem exists_diffeomorph_of_hasFraming {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Link (𝓡 3) M n} {A B : Tube L}
    (hA : A.PreservesOrientation o) (hB : B.PreservesOrientation o)
    (hinj : ∀ i, Injective fun k : ℤ => B.meridianHomology i ^ k) {f : Fin n → ℤ}
    (fA : ∀ i, A.HasFraming i (f i)) (fB : ∀ i, B.HasFraming i (f i)) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w) := by
  obtain ⟨S, G, k, ε, Ξ, -, hG, hAG, hε, hΞo, hΞ⟩ := A.exists_diffeomorph_twist B
  have hΞ' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A.twist k i (t, w)) = B i (t, w) := by
    intro i t w hw
    have h := hΞ i t w hw
    rw [(hε i).2 fun t => coreDet_pos_of_preservesOrientation hA hB i (hG i) (hAG i) t] at h
    exact h
  -- the diffeomorphism carries the framings of the twisted tube to those of the other one
  have hk : ∀ i, k i = 0 := fun i => by
    have hL : ∀ t, Ξ (L i t) = L i t := fun t => by
      have h := hΞ' i t 0 (by simp)
      rwa [core, core] at h
    have hmem : ∀ x : ↥(range (L i))ᶜ, Ξ x ∈ (range (L i))ᶜ := fun x ⟨t, ht⟩ =>
      x.2 ⟨t, Ξ.injective ((hL t).trans ht)⟩
    have h1 : B.HasFraming i (f i + k i) := FundamentalGroup.abelianization_fromPath_eq_zpow_of_map
      ⟨fun x : ↥(range (L i))ᶜ => (⟨Ξ x, hmem x⟩ : ↥(range (L i))ᶜ),
        Continuous.subtype_mk (Ξ.continuous.comp continuous_subtype_val) _⟩
      (fun s => Subtype.ext (hΞ' i _ 1 (by simp)).symm)
      (fun s => Subtype.ext (hΞ' i 0 _ (by simp [Complex.norm_exp])).symm)
      ((A.hasFraming_twist_iff k i (f i)).2 (fA i))
    simpa using hinj i (h1.symm.trans (fB i))
  refine ⟨Ξ, hΞo o, fun i t w hw => ?_⟩
  have h := hΞ' i t w hw
  rwa [twist_apply, hk i, Int.cast_zero, zero_mul, zero_mul, Complex.exp_zero, one_mul] at h

end Knot.Tube
