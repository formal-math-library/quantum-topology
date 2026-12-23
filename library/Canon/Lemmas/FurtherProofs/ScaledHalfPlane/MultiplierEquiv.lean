/-
Multipliers of sections of the half plane with marked points that are inverse to each other.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierMap
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator

/-!
# Isomorphisms given by multipliers

Two multipliers that are inverse to each other give isomorphisms of the spaces of sections and of
right-hand sides.  A complex linear one carries one Cauchy-Riemann operator to another if the terms
of order zero are related by the product rule.

## Main results

* `ScaledHalfPlane.exists_multiplierEquiv`: the isomorphisms.
-/

open MeasureTheory Set
open scoped ContDiff
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C c c' : ℝ} {w : ℂ → ℝ} {F F' : ℝ → Submodule ℝ (Fin d → ℂ)}
  {m m' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- A multiplier that is the identity changes no jet. -/
private theorem productRule_id (hX : IsMarking X) {z : ℂ} (hz : z ∈ upperHalf \ X)
    (hm : ∀ z ∈ upperHalf \ X, m z = .id ℝ _) (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    productRule X X m z j = j := by
  have hs := (scale_pos hX.1 hz.2).ne'
  have h1 : fderivWithin ℝ m upperHalf z = 0 := by
    have h2 : m =ᶠ[nhdsWithin z upperHalf] fun _ => .id ℝ _ := by
      rw [← nhdsWithin_sdiff hz.2]
      filter_upwards [self_mem_nhdsWithin] with y hy using hm y hy
    rw [h2.fderivWithin_eq (hm z hz), fderivWithin_const_apply]
  simp [productRule, h1, hm z hz, hs]

/-- **Multipliers that are inverse to each other** give isomorphisms of the function spaces, and
carry one operator to the other if they do so with the terms of order zero. -/
theorem exists_multiplierEquiv (hX : IsMarking X) (hw : IsWeight X C w)
    (hm : IsMultiplier X w F X w F' c m) (hm' : IsMultiplier X w F' X w F c' m')
    (h : ∀ z ∈ upperHalf \ X, (m' z).comp (m z) = .id ℝ _ ∧ (m z).comp (m' z) = .id ℝ _) :
    ∃ (M : sections X w F ≃L[ℝ] sections X w F')
      (N : Lp (Fin d → ℂ) 4 (area X w) ≃L[ℝ] Lp (Fin d → ℂ) 4 (area X w)),
      (∀ ξ, (fun z => ((M ξ).1 z).1) =ᵐ[area X w] fun z => m z (ξ.1 z).1) ∧
      (∀ f, (N f : ℂ → _) =ᵐ[area X w] fun z => m z (f z)) ∧
      ∀ B B', GLUA.IsBoundedField (area X w) (symbol X B) →
        GLUA.IsBoundedField (area X w) (symbol X B') →
        (∀ z ∈ upperHalf \ X, ∀ v, m z (Complex.I • v) = Complex.I • m z v ∧
          fderivWithin ℝ m upperHalf z 1 v + Complex.I • fderivWithin ℝ m upperHalf z Complex.I v +
            B' z (m z v) = m z (B z v)) →
        ∀ ξ, operator X w F' B' (M ξ) = N (operator X w F B ξ) := by
  have hae {E : Type} {f g : ℂ → E} (h : f =ᵐ[volume.restrict upperHalf] g) : f =ᵐ[area X w] g :=
    (ae_area_iff hX hw).2 h
  have hmem := (ae_area_iff hX hw).1 (ae_mem_area X w)
  have hd {m : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hm : ContDiffOn ℝ ∞ m (upperHalf \ X)) {z : ℂ}
      (hz : z ∈ upperHalf \ X) : DifferentiableWithinAt ℝ m upperHalf z :=
    (contDiffWithinAt_of_sdiff hm hz).differentiableWithinAt (by simp)
  obtain ⟨M, -, hM⟩ := hm.exists_map hX hX hw hw
  obtain ⟨M', -, hM'⟩ := hm'.exists_map hX hX hw hw
  obtain ⟨N, -, hN⟩ := exists_targetMap hX hX hw hw hm.one_le
    (aestronglyMeasurable_of_continuousOn hm.contDiffOn.continuousOn)
    (hmem.mono fun z hz => .inr ⟨hm.norm_le z (by rwa [Finset.union_self]),
      le_mul_of_one_le_left (scale_pos hX.1 hz.2).le hm.one_le⟩)
  obtain ⟨N', -, hN'⟩ := exists_targetMap hX hX hw hw hm'.one_le
    (aestronglyMeasurable_of_continuousOn hm'.contDiffOn.continuousOn)
    (hmem.mono fun z hz => .inr ⟨hm'.norm_le z (by rwa [Finset.union_self]),
      le_mul_of_one_le_left (scale_pos hX.1 hz.2).le hm'.one_le⟩)
  have h1 : ∀ ξ, M' (M ξ) = ξ := fun ξ => Subtype.ext (Lp.ext (by
    filter_upwards [hae (hM' (M ξ)), hae (hM ξ), ae_mem_area X w] with z h1 h2 hz
    rw [h1, h2, productRule_productRule hX.1 hz (hd hm.contDiffOn hz) (hd hm'.contDiffOn hz),
      productRule_id hX hz fun z hz => (h z hz).1]))
  have h2 : ∀ ξ, M (M' ξ) = ξ := fun ξ => Subtype.ext (Lp.ext (by
    filter_upwards [hae (hM (M' ξ)), hae (hM' ξ), ae_mem_area X w] with z h1 h2 hz
    rw [h1, h2, productRule_productRule hX.1 hz (hd hm'.contDiffOn hz) (hd hm.contDiffOn hz),
      productRule_id hX hz fun z hz => (h z hz).2]))
  have h3 : ∀ f, N' (N f) = f := fun f => Lp.ext (by
    filter_upwards [hae (hN' (N f)), hae (hN f), ae_mem_area X w] with z h1 h2 hz
    rw [h1, h2]
    exact congrArg (· (f z)) (h z hz).1)
  have h4 : ∀ f, N (N' f) = f := fun f => Lp.ext (by
    filter_upwards [hae (hN (N' f)), hae (hN' f), ae_mem_area X w] with z h1 h2 hz
    rw [h1, h2]
    exact congrArg (· (f z)) (h z hz).2)
  refine ⟨.equivOfInverse M M' h1 h2, .equivOfInverse N N' h3 h4, fun ξ => ?_, fun f => hae (hN f),
    fun B B' hB hB' hBB ξ => Lp.ext ?_⟩
  · filter_upwards [hae (hM ξ)] with z hz
    exact congrArg Prod.fst hz
  · filter_upwards [coeFn_operator hB' (M ξ), hae (hN (operator X w F B ξ)), coeFn_operator hB ξ,
      hae (hM ξ), ae_mem_area X w] with z h1 h2 h3 h4 hz
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [h3, h4, symbol_productRule (fun v => (hBB z hz v).1) hz.2 hX.1 B,
      div_self (scale_pos hX.1 hz.2).ne', one_smul, (hBB z hz _).2, sub_self, smul_zero, add_zero]

end ScaledHalfPlane

end
