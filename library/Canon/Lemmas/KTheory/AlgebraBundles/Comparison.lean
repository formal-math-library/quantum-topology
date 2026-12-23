/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.Total

/-!
# Twistings are bundles of algebras of compact operators

A twisting of equivariant `K`-theory is given by its bundle of frames.  It is the same as a
`G`-equivariant bundle of algebras, locally isomorphic to the constant one with fibre `K(H)`: the
frames over a point are the isomorphisms of `K(H)` with the algebra there.

## Main results

* `KTheory.CompactOperatorBundle.exists_iff_algebraBundle`: the comparison.
* `KTheory.CompactOperatorBundle.isSection_iff_continuous`: the sections of a twisting are those of
  its bundle of algebras. -/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology Set

universe u v

namespace KTheory.CompactOperatorBundle

variable {G X : Type*} {H : Type u} {P : Type v} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- The frames of a twisting are the isomorphisms of `K(H)` with the fibres of its bundle of
algebras. -/
theorem range_element (τ : CompactOperatorBundle G X H P) : range τ.element =
    {i | ∃ x, ∃ φ : compactOperators H ≃⋆ₐ[ℂ] τ.Fibre x, ∀ T, i T = ⟨x, φ T⟩} := by
  refine Set.ext fun i => ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨τ.proj p, (evalFrame rfl).symm, fun T => rfl⟩
  · rintro ⟨x, φ, hφ⟩
    obtain ⟨q, hq⟩ := τ.surjective_proj x
    obtain ⟨w, hw⟩ := exists_unitary_compactOperators (φ.trans (evalFrame hq))
    refine ⟨τ.act q (star w), funext fun T => ?_⟩
    rw [hφ, element_act q (S := (φ.trans (evalFrame hq)) T) (by
      rw [hw, Unitary.coe_star, star_star])]
    exact element_apply (z := ⟨x, φ T⟩) hq

/-- The frames of a twisting have the topology of pointwise convergence of the isomorphisms of
`K(H)` with the fibres. -/
theorem isEmbedding_element (τ : CompactOperatorBundle G X H P) : IsEmbedding τ.element := by
  -- the twisting on the space of these isomorphisms
  let F := range τ.element
  let _ : MulAction G F :=
    { smul := fun g i => ⟨fun T => g • i.1 T, i.2.imp' (g • ·) fun p hp => funext fun T => by
        rw [← hp, smul_element]⟩
      one_smul := fun i => Subtype.ext (funext fun T => one_smul G (i.1 T))
      mul_smul := fun g h i => Subtype.ext (funext fun T => mul_smul g h (i.1 T)) }
  choose r hr using fun i : F => i.2
  let τ' : CompactOperatorBundle G X H F := τ.isCompactAlgebraBundle.frameBundle
    (f := fun i : F => i.1) IsEmbedding.subtypeVal
    ((Subtype.range_coe (s := range τ.element)).trans τ.range_element)
    (proj := fun i => τ.proj (r i)) (fun i T => by rw [← hr i]; rfl)
    (act := fun i u => ⟨τ.element (τ.act (r i) u), mem_range_self _⟩)
    (fun i u S T h => (element_act _ h).trans (congrFun (hr i) S)) fun g i T => rfl
  have hb : IsBundleMap τ τ' id fun p => ⟨τ.element p, mem_range_self p⟩ :=
    { continuous_map := ?_
      proj_map := fun p => ?_
      map_act := fun p u => ?_
      map_smul := fun g p => ?_ }
  · exact IsEmbedding.subtypeVal.comp (hb.isOpenEmbedding .id).isEmbedding
  · exact (continuous_pi fun T => (isQuotientMap_element τ).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  · exact congrArg TotalSpace.proj (congrFun (hr ⟨τ.element p, mem_range_self p⟩) 0)
  · refine Subtype.ext (funext fun T => ?_)
    obtain ⟨S, hS⟩ : ∃ S : compactOperators H, (S : H →L[ℂ] H) =
        (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H) :=
      ⟨⟨_, (T.2.clm_comp (u : H →L[ℂ] H)).comp_clm (star (u : H →L[ℂ] H))⟩, rfl⟩
    exact (element_act p hS).trans ((congrFun (hr ⟨τ.element p, mem_range_self p⟩) S).symm.trans
      (element_act _ hS).symm)
  · exact Subtype.ext (funext fun T => (smul_element g p T).symm)

/-- **A twisting is an equivariant bundle of algebras of compact operators.**  A space `P` over the
`G`-space `X`, with actions of `G` and of the unitary group, is the bundle of frames of a twisting
exactly if there is a `G`-equivariant bundle `A` of algebras over `X`, locally isomorphic to the
constant bundle with fibre `K(H)`, such that `P` is the space of the isomorphisms of `K(H)` with the
fibres of `A`, where `p u` is `T ↦ p (u T u⁻¹)` and `g p` is `T ↦ g (p T)`. -/
theorem exists_iff_algebraBundle {proj : P → X} {act : P → unitary (H →L[ℂ] H) → P} :
    (∃ τ : CompactOperatorBundle G X H P, τ.proj = proj ∧ τ.act = act) ↔
      ∃ (A : X → Type max u v) (_ : ∀ x, NonUnitalRing (A x)) (_ : ∀ x, Module ℂ (A x))
        (_ : ∀ x, StarRing (A x)) (_ : TopologicalSpace (TotalSpace (compactOperators H) A))
        (_ : MulAction G (TotalSpace (compactOperators H) A))
        (f : P → compactOperators H → TotalSpace (compactOperators H) A),
        IsCompactAlgebraBundle G H A ∧ IsEmbedding f ∧
        range f = {i | ∃ x, ∃ φ : compactOperators H ≃⋆ₐ[ℂ] A x, ∀ T, i T = ⟨x, φ T⟩} ∧
        (∀ p T, (f p T).proj = proj p) ∧
        (∀ p (w : unitary (H →L[ℂ] H)) (S T : compactOperators H),
          (S : H →L[ℂ] H) = (w : H →L[ℂ] H) * T * star (w : H →L[ℂ] H) → f (act p w) T = f p S) ∧
        ∀ (g : G) p T, f (g • p) T = g • f p T := by
  constructor
  · rintro ⟨τ, rfl, rfl⟩
    refine ⟨τ.Fibre, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      τ.element, τ.isCompactAlgebraBundle, τ.isEmbedding_element, τ.range_element, fun p T => rfl,
      fun p w S T h => element_act p h, fun g p T => (smul_element g p T).symm⟩
  · rintro ⟨A, _, _, _, _, _, f, hA, hf, hr, hp, ha, hs⟩
    exact ⟨hA.frameBundle hf hr hp ha hs, rfl, rfl⟩

/-- **The sections of a twisting** that vanish at infinity are the continuous sections of its bundle
of algebras whose norm vanishes at infinity. -/
theorem isSection_iff_continuous (τ : CompactOperatorBundle G X H P) {s : P → H →L[ℂ] H} :
    τ.IsSection s ↔ ∃ a : ∀ x, τ.Fibre x,
      (Continuous fun x => (⟨x, a x⟩ : TotalSpace (compactOperators H) τ.Fibre)) ∧
      (∀ ε > 0, ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ p, τ.proj p = x → ‖(a x).1 p‖ < ε) ∧
      ∀ p, s p = (a (τ.proj p)).1 p := by
  classical
  constructor
  · rintro ⟨hc, hk, hu, hv⟩
    choose p₀ hp₀ using τ.surjective_proj
    choose a ha using fun x => Fibre.exists_apply_eq (hp₀ x) ⟨s (p₀ x), hk _⟩
    have hs : ∀ x p, τ.proj p = x → s p = (a x).1 p := fun x p hp => by
      obtain ⟨u, rfl⟩ := τ.exists_act_eq (p₀ x) p ((hp₀ x).trans hp.symm)
      rw [hu, Fibre.apply_act, ha]
    refine ⟨a, continuous_iff_continuousAt.2 fun x => ?_, fun ε hε => ?_, fun p => hs _ p rfl⟩
    · obtain ⟨U, hU, hx, σ, hσ, hσ'⟩ := τ.exists_section x
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hx)
      let T : X → compactOperators H := fun y => ⟨s (σ y), hk _⟩
      have hT : ContinuousOn T U :=
        Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hc.comp_continuousOn hσ)
      have h : ContinuousOn (fun y => τ.element (σ y) (T y)) U :=
        (isQuotientMap_element τ).continuous.comp_continuousOn (hσ.prodMk hT)
      refine h.congr fun y hy => total_ext (p := σ y) (hσ' y hy) rfl ?_
      rw [element_apply_self]
      exact Subtype.ext (hs y _ (hσ' y hy)).symm
    · obtain ⟨K, hK, h⟩ := hv ε hε
      refine ⟨K, hK, fun x hx p hp => ?_⟩
      have h1 := h p (hp.symm ▸ hx)
      rwa [hs x p hp] at h1
  · rintro ⟨a, hc, hv, hs⟩
    obtain rfl : s = fun p => ((a (τ.proj p)).1 p : H →L[ℂ] H) := funext hs
    refine ⟨?_, fun p => ((a (τ.proj p)).1 p).2, fun p u => ?_, fun ε hε => ?_⟩
    · refine continuous_iff_continuousAt.2 fun p₀ => ?_
      obtain ⟨U, hU, hx, σ, hσ, hσ'⟩ := τ.exists_section (τ.proj p₀)
      refine ContinuousOn.continuousAt ?_ ((hU.preimage τ.continuous_proj).mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have hp : Continuous fun q : τ.proj ⁻¹' U => τ.proj q.1 :=
        τ.continuous_proj.comp continuous_subtype_val
      refine (continuous_subtype_val.comp (continuous_element_apply (q := Subtype.val)
        (hσ.comp_continuous hp fun q => q.2) continuous_subtype_val
        ((continuousOn_apply_section hU hσ hσ').comp_continuous (hc.comp hp) fun q => q.2)
        fun q => hσ' _ q.2)).congr fun q => ?_
      exact congrArg (fun z : τ.AlgebraTotal => (z.2.1 q.1 : H →L[ℂ] H))
        (element_apply (z := ⟨τ.proj q.1, a (τ.proj q.1)⟩) (hσ' _ q.2))
    · have h : ∀ x, x = τ.proj p → ((a x).1 (τ.act p u) : H →L[ℂ] H) =
          star (u : H →L[ℂ] H) * (a (τ.proj p)).1 p * u := by
        rintro _ rfl
        exact Fibre.apply_act _ p u
      exact h _ (τ.proj_act p u)
    · obtain ⟨K, hK, h⟩ := hv ε hε
      exact ⟨K, hK, fun p hp => h _ hp p rfl⟩

end KTheory.CompactOperatorBundle

end
