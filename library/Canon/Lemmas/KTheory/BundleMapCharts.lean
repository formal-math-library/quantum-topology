/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback.BundleMap
import Canon.Lemmas.KTheory.Sections.Norm

/-!
# Maps of twistings in charts

A morphism of fibre bundles with a structure group is a continuous map over a map of the bases that
is, in any two charts, the multiplication by a continuous function with values in the group.  The
frames of a twisting are a bundle whose structure group is the projective unitary group, and the
maps of twistings are the morphisms in this sense that commute with the acting group.

An element of the projective unitary group is given here as the automorphism `T ↦ w⁻¹ T w` of the
algebra of operators, so products are composites.

## Main results

* `KTheory.CompactOperatorBundle.isBundleMap_iff_forall_chart`: the maps of twistings are the
  morphisms of bundles with structure group the projective unitary group.
-/

namespace KTheory.CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ' : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P} {f : X' → X}
  {F : P' → P}

/-- **Maps of twistings are morphisms of fibre bundles with structure group.**  The map `F` of the
frames is a map of twistings over `f` if and only if both are continuous, `F` lies over `f` and
commutes with `G`, and in any two charts `φ'` and `φ` it is the left multiplication by a continuous
function `a` with values in the projective unitary group. -/
theorem isBundleMap_iff_forall_chart :
    IsBundleMap τ' τ f F ↔ Continuous f ∧ Continuous F ∧ (∀ p, τ.proj (F p) = f (τ'.proj p)) ∧
      (∀ (g : G) p, F (g • p) = g • F p) ∧
      ∀ (U' : Set X') (φ' : τ'.proj ⁻¹' U' ≃ₜ U' × Frame H) (U : Set X)
        (φ : τ.proj ⁻¹' U ≃ₜ U × Frame H),
        ((∀ p, ((φ' p).1 : X') = τ'.proj p.1) ∧
          ∀ p u (h : τ'.act p.1 u ∈ τ'.proj ⁻¹' U'), (φ' ⟨τ'.act p.1 u, h⟩).2 = (φ' p).2.act u) →
        ((∀ p, ((φ p).1 : X) = τ.proj p.1) ∧
          ∀ p u (h : τ.act p.1 u ∈ τ.proj ⁻¹' U), (φ ⟨τ.act p.1 u, h⟩).2 = (φ p).2.act u) →
        ∃ a : ↥(U' ∩ f ⁻¹' U) → Frame H, Continuous a ∧
          ∀ p (h' : τ'.proj p ∈ U') (h : τ.proj (F p) ∈ U) (hx : τ'.proj p ∈ U' ∩ f ⁻¹' U) T,
            (φ ⟨F p, h⟩).2.1 T = (φ' ⟨p, h'⟩).2.1 ((a ⟨τ'.proj p, hx⟩).1 T) := by
  constructor
  · intro hb
    refine ⟨τ'.isOpenQuotientMap_proj.isQuotientMap.continuous_iff.2
      ((τ.continuous_proj.comp hb.continuous_map).congr hb.proj_map), hb.continuous_map,
      hb.proj_map, hb.map_smul, ?_⟩
    rintro U' φ' U φ ⟨h₁', h₂'⟩ ⟨h₁, h₂⟩
    let p₀ : ↥(U' ∩ f ⁻¹' U) → τ'.proj ⁻¹' U' := fun x => φ'.symm (⟨x.1, x.2.1⟩, Frame.one)
    have hp₀ x : τ'.proj (p₀ x).1 = x.1 := by rw [← h₁', φ'.apply_symm_apply]
    have hF x : F (p₀ x).1 ∈ τ.proj ⁻¹' U := by
      rw [Set.mem_preimage, hb.proj_map, hp₀]
      exact x.2.2
    refine ⟨fun x => (φ ⟨F (p₀ x).1, hF x⟩).2, ?_, fun p h' h hx T => ?_⟩
    · exact continuous_snd.comp (φ.continuous.comp ((hb.continuous_map.comp
        (continuous_subtype_val.comp (φ'.symm.continuous.comp
          ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)))).subtype_mk _))
    · obtain ⟨u, hu⟩ := Frame.exists_act_eq Frame.one (φ' ⟨p, h'⟩).2
      have hm : τ'.act (p₀ ⟨τ'.proj p, hx⟩).1 u ∈ τ'.proj ⁻¹' U' := by
        rw [Set.mem_preimage, τ'.proj_act]
        exact (p₀ _).2
      have hp : τ'.act (p₀ ⟨τ'.proj p, hx⟩).1 u = p := by
        refine congrArg Subtype.val (φ'.injective (a₁ := ⟨_, hm⟩) (a₂ := ⟨p, h'⟩)
          (Prod.ext (Subtype.ext ?_) ?_))
        · rw [h₁', h₁', τ'.proj_act, hp₀]
        · rw [h₂' (p₀ _) u hm, φ'.apply_symm_apply, hu]
      have hm' : τ.act (F (p₀ ⟨τ'.proj p, hx⟩).1) u ∈ τ.proj ⁻¹' U := by
        rw [Set.mem_preimage, τ.proj_act]
        exact hF _
      have he : (⟨F p, h⟩ : τ.proj ⁻¹' U) = ⟨_, hm'⟩ :=
        Subtype.ext ((congrArg F hp).symm.trans (hb.map_act _ u))
      rw [he, h₂ ⟨_, hF _⟩ u hm', ← hu]
      rfl
  · rintro ⟨-, hF, hproj, hsmul, hchart⟩
    refine ⟨hF, hproj, fun p u => ?_, hsmul⟩
    obtain ⟨U', -, hx', φ', h'⟩ := τ'.exists_trivialization (τ'.proj p)
    obtain ⟨U, -, hx, φ, h⟩ := τ.exists_trivialization (f (τ'.proj p))
    obtain ⟨a, -, ha⟩ := hchart U' φ' U φ h' h
    have hu' : τ'.proj (τ'.act p u) ∈ U' := by rwa [τ'.proj_act]
    have hFp : τ.proj (F p) ∈ U := by rwa [hproj]
    have hFu : τ.proj (F (τ'.act p u)) ∈ U := by rwa [hproj, τ'.proj_act]
    have hu : τ.proj (τ.act (F p) u) ∈ U := by rwa [τ.proj_act]
    have hxu : τ'.proj (τ'.act p u) ∈ U' ∩ f ⁻¹' U := by
      rw [τ'.proj_act]
      exact ⟨hx', hx⟩
    have he : (⟨τ'.proj (τ'.act p u), hxu⟩ : ↥(U' ∩ f ⁻¹' U)) = ⟨τ'.proj p, hx', hx⟩ :=
      Subtype.ext (τ'.proj_act p u)
    refine congrArg Subtype.val (φ.injective (a₁ := ⟨_, hFu⟩) (a₂ := ⟨_, hu⟩)
      (Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun T => ?_))))
    · rw [h.1, h.1, hproj, τ'.proj_act, τ.proj_act, hproj]
    · rw [ha _ hu' hFu hxu, h.2 ⟨F p, hFp⟩ u hu, he, h'.2 ⟨p, hx'⟩ u hu']
      exact congrArg (fun S => star (u : H →L[ℂ] H) * S * u) (ha p hx' hFp ⟨hx', hx⟩ T).symm

end KTheory.CompactOperatorBundle
