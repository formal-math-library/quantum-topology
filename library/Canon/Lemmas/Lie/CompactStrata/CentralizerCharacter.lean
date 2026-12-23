/-
Characters of the centraliser of a torus point.
-/
import Canon.Lemmas.Lie.CompactStrata.InvariantCharacters

/-!
# Characters of centralisers

A weight that vanishes at the coroots of the roots integral at `x` is the weight of a line in a
representation of the group in which it is longest, and the component of the centraliser of the
torus point of `x` preserves this line: so the weight extends to a character of the component.

## Main results

* `LieStrata.IsCompactFrame.exists_componentCharacter`: the character.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

/-- **A weight vanishing at the coroots of a centraliser extends to a character.** -/
theorem exists_componentCharacter (x : ι → ℝ) (y : ι → ℤ)
    (hy : ∀ β ∈ integralRoots b x,
      weightForm y (hF.alcoveSystem.coroot (rootForm b β)) = 0) :
    ∃ d : Matrix n n ℂ → ℂ,
      ContinuousOn d (centralizerComponent φ τ (torusPoint b φ x) : Set (Matrix n n ℂ)) ∧
      (∀ g ∈ centralizerComponent φ τ (torusPoint b φ x),
        ∀ h ∈ centralizerComponent φ τ (torusPoint b φ x), d (g * h) = d g * d h) ∧
      ∀ z, d (torusPoint b φ z) = weightCharacter y z := by
  classical
  obtain ⟨k, π, ρ, v, hπ, hρ, hexp, hv, hv0, hlong⟩ := hF.exists_representation_longest y
  obtain ⟨u, hu₁⟩ := hF.alcoveSystem.exists_simple_eq fun _ => 1
  have hu : ∀ α ∈ rootForms b, α u ≠ 0 := fun α hα =>
    hF.alcoveSystem.apply_ne_zero_of_pos (fun i => by rw [hu₁]; norm_num) hα
  have hdom : ∀ u', hF.IsDominantAt x u' y := fun u' β hβ _ => (hy β hβ).ge
  have hkill : ∀ β ∈ integralRoots b x, ∀ a ∈ b.weightSpace β, ρ a *ᵥ v = 0 := by
    intro β hβ a ha
    by_contra hne
    obtain ⟨u', hu'⟩ : ∃ u', 0 < rootForm b β u' := by
      rcases (hu _ (rootForm_mem_rootForms_of_mem hβ)).lt_or_gt with h | h
      · exact ⟨-u, by rw [map_neg]; exact neg_pos.2 h⟩
      · exact ⟨u, h⟩
    exact absurd (hlong β hβ.2.1 a ha hne)
      (not_le.2 (hF.weightNorm_lt_add_rootWeight (hdom u') hβ hu'))
  set W : Submodule ℂ (Fin k → ℂ) := Submodule.span ℂ {v}
  have hstab : ∀ a : L, Commute (torusPoint b φ x) (φ a) → ρ a *ᵥ v ∈ W := by
    intro a ha
    have ha' := hF.mem_biSup_weightSpace_of_commute ha
    rw [iSup_subtype'] at ha'
    clear ha
    induction ha' using Submodule.iSup_induction' with
    | mem β a ha =>
      rcases eq_or_ne (β : ι → ℤ) 0 with h0 | h0
      · obtain ⟨c, rfl⟩ : ∃ c : ι → ℂ, ∑ j, c j • b.h j = a :=
          (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by
            rw [← b.coe_cartan_eq_span, ← b.weightSpace_zero, ← h0]
            exact ha)
        rw [map_sum, Matrix.sum_mulVec]
        refine sum_mem fun j _ => ?_
        have hvj : ρ (b.h j) *ᵥ v = (y j : ℂ) • v := hv j
        rw [map_smul, Matrix.smul_mulVec, hvj]
        exact W.smul_mem _ (W.smul_mem _ (Submodule.mem_span_singleton_self v))
      by_cases hb : b.weightSpace β = ⊥
      · rw [(Submodule.eq_bot_iff _).1 hb a ha, map_zero, Matrix.zero_mulVec]
        exact zero_mem _
      · rw [hkill _ ⟨h0, hb, β.2⟩ a ha]
        exact zero_mem _
    | zero => rw [map_zero, Matrix.zero_mulVec]; exact zero_mem _
    | add a a' _ _ h h' => rw [map_add, Matrix.add_mulVec]; exact add_mem h h'
  have hWstab : ∀ a : L, Commute (torusPoint b φ x) (φ a) → ∀ w ∈ W, ρ a *ᵥ w ∈ W := by
    intro a ha w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Matrix.mulVec_smul]
    exact W.smul_mem _ (hstab a ha)
  set K := centralizerComponent φ τ (torusPoint b φ x)
  let S : Submonoid (Matrix n n ℂ) :=
    { carrier := {g | ∃ hg : g ∈ G, ∀ w ∈ W, π ⟨g, hg⟩ *ᵥ w ∈ W}
      one_mem' := ⟨one_mem G, fun w hw => by
        rw [show (⟨1, one_mem G⟩ : G) = 1 from rfl, map_one, Matrix.one_mulVec]
        exact hw⟩
      mul_mem' := by
        rintro g g' ⟨hg, h⟩ ⟨hg', h'⟩
        refine ⟨mul_mem hg hg', fun w hw => ?_⟩
        rw [show (⟨g * g', mul_mem hg hg'⟩ : G) = ⟨g, hg⟩ * ⟨g', hg'⟩ from rfl, map_mul,
          ← Matrix.mulVec_mulVec]
        exact h _ (h' w hw) }
  have hScl : IsClosed (S : Set (Matrix n n ℂ)) := by
    have h : (S : Set (Matrix n n ℂ)) =
        Subtype.val '' (⋂ w ∈ W, (fun g : G => π g *ᵥ w) ⁻¹' (W : Set (Fin k → ℂ))) := by
      ext g
      simp only [Set.mem_image, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun ⟨hg, h⟩ => ⟨⟨g, hg⟩, h, rfl⟩, fun ⟨g', h, hg'⟩ => hg' ▸ ⟨g'.2, h⟩⟩
    rw [h]
    exact hF.isCompactForm.isCompact.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_biInter fun w _ => W.closed_of_finiteDimensional.preimage
        (hπ.matrix_mulVec continuous_const))
  have hKS : K ≤ S := by
    refine Submonoid.topologicalClosure_minimal _ ((Submonoid.closure_le).2 ?_) hScl
    rintro _ ⟨a, ha, hc, rfl⟩
    refine ⟨hF.exp_mem ha, fun w hw => ?_⟩
    rw [hexp a ha]
    exact WittenVolume.exp_mulVec_mem (hWstab a hc) hw
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  let q : G → ℂ := fun g => (π g *ᵥ v) j / v j
  have hline : ∀ g (hg : g ∈ K),
      π ⟨g, hF.centralizerComponent_le _ hg⟩ *ᵥ v =
        q ⟨g, hF.centralizerComponent_le _ hg⟩ • v := by
    intro g hg
    obtain ⟨hgG, h⟩ := hKS hg
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h v (Submodule.mem_span_singleton_self v))
    have hc' : c = q ⟨g, hF.centralizerComponent_le _ hg⟩ := by
      show c = (π ⟨g, hgG⟩ *ᵥ v) j / v j
      rw [← hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hj]
    rw [← hc']
    exact hc.symm
  let d : Matrix n n ℂ → ℂ := fun g => if hg : g ∈ G then q ⟨g, hg⟩ else 0
  have hd : ∀ {g} (hg : g ∈ G), d g = q ⟨g, hg⟩ := fun hg => dif_pos hg
  refine ⟨d, ?_, fun g hg h hh => ?_, fun z => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (((continuous_apply j).comp ((hπ.comp (continuous_inclusion
      (hF.centralizerComponent_le _))).matrix_mulVec (continuous_const (y := v)))).div_const
        (v j)).congr fun g => ?_
    exact (hd _).symm
  · have hgG := hF.centralizerComponent_le _ hg
    have hhG := hF.centralizerComponent_le _ hh
    rw [hd (mul_mem hgG hhG), hd hgG, hd hhG]
    show (π (⟨g, hgG⟩ * ⟨h, hhG⟩) *ᵥ v) j / v j = _
    rw [map_mul, ← Matrix.mulVec_mulVec, hline h hh, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, mul_div_assoc, mul_comm]
  · rw [hd (hF.torusPoint_mem z)]
    show (π _ *ᵥ v) j / v j = _
    rw [hF.mulVec_torusPoint hexp hv, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hj]

end IsCompactFrame

end LieStrata
