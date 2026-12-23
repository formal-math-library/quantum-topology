/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistingPower.Exterior
import Canon.Lemmas.KTheory.AlgebraBundles.Comparison

/-!
# Every bundle of algebras of compact operators is that of a twisting

A `G`-equivariant bundle of algebras over `X`, locally isomorphic to the constant one with fibre
`K(H)`, has a bundle of frames, the isomorphisms of `K(H)` with its fibres. These form a twisting,
whose bundle of algebras is the given one.

## Main results

* `KTheory.Twisting.exists_homeomorph_of_isCompactAlgebraBundle`: the twisting of a bundle.
-/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology Set

namespace KTheory

/-- The identity frame, restricted to the compact operators, is the identity. -/
theorem Frame.restrict_one_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : compactOperators H) : (Frame.one : Frame H).restrict.symm T = T :=
  EquivLike.injective (Frame.one : Frame H).restrict (by
    rw [StarAlgEquiv.apply_symm_apply]
    exact Subtype.ext (Frame.one_apply _).symm)

namespace IsCompactAlgebraBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {A : X → Type*} [∀ x, NonUnitalRing (A x)] [∀ x, Module ℂ (A x)] [∀ x, StarRing (A x)]
  [TopologicalSpace (TotalSpace (compactOperators H) A)]
  [MulAction G (TotalSpace (compactOperators H) A)]
  (hA : IsCompactAlgebraBundle G H A)
  {f : P → compactOperators H → TotalSpace (compactOperators H) A} (hf : IsEmbedding f)
  (hr : range f = {i | ∃ x, ∃ φ : compactOperators H ≃⋆ₐ[ℂ] A x, ∀ T, i T = ⟨x, φ T⟩})
  {proj : P → X} (hp : ∀ p T, (f p T).1 = proj p)
  {act : P → unitary (H →L[ℂ] H) → P}
  (ha : ∀ p (u : unitary (H →L[ℂ] H)) (S T : compactOperators H),
    (S : H →L[ℂ] H) = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H) → f (act p u) T = f p S)
  (hs : ∀ (g : G) p T, f (g • p) T = g • f p T)

/-- **The bundle of algebras of the twisting of frames** is the given one. -/
theorem exists_homeomorph_frameBundle :
    ∃ Φ : TotalSpace (compactOperators H) A ≃ₜ (hA.frameBundle hf hr hp ha hs).AlgebraTotal,
      (∀ x, ∃ φ : A x ≃⋆ₐ[ℂ] (hA.frameBundle hf hr hp ha hs).Fibre x, ∀ a, Φ ⟨x, a⟩ = ⟨x, φ a⟩) ∧
      ∀ (g : G) z, Φ (g • z) = g • Φ z := by
  set τ := hA.frameBundle hf hr hp ha hs
  -- the frames as isomorphisms of algebras
  have hfr : ∀ p, ∃ φ : compactOperators H ≃⋆ₐ[ℂ] A (proj p), ∀ T, f p T = ⟨proj p, φ T⟩ :=
    fun p => by
      obtain ⟨x, φ, hφ⟩ := hr.subset (mem_range_self p)
      obtain rfl : x = proj p := (congrArg TotalSpace.proj (hφ 0)).symm.trans (hp p 0)
      exact ⟨φ, hφ⟩
  choose φ hφ using hfr
  have hinj : ∀ p S T, f p S = f p T → S = T := fun p S T h => by
    rw [hφ, hφ, TotalSpace.mk_inj] at h
    exact EquivLike.injective (φ p) h
  -- two elements of the one bundle are equal exactly if the two of the other are
  have hiff : ∀ p q S T, f p T = f q S ↔ τ.element p T = τ.element q S := by
    have key : ∀ p q S T, proj p = proj q → (f p T = f q S ↔ τ.element p T = τ.element q S) := by
      intro p q S T h
      obtain ⟨u, hu⟩ := τ.exists_act_eq q p h.symm
      obtain ⟨R, hR⟩ : ∃ R : compactOperators H,
          (R : H →L[ℂ] H) = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H) :=
        ⟨⟨_, (T.2.clm_comp (u : H →L[ℂ] H)).comp_clm (star (u : H →L[ℂ] H))⟩, rfl⟩
      have h₁ : f p T = f q R := by
        rw [← ha q u R T hR]
        exact congrArg (f · T) hu.symm
      rw [h₁, ← hu, CompactOperatorBundle.element_act q hR]
      refine ⟨fun h => by rw [hinj q R S h], fun h => congrArg (f q) ?_⟩
      rw [← CompactOperatorBundle.element_apply_self (τ := τ) q R, h,
        CompactOperatorBundle.element_apply_self]
    exact fun p q S T => ⟨fun h => (key p q S T (by rw [← hp p T, h, hp])).1 h,
      fun h => (key p q S T (congrArg TotalSpace.proj h)).2 h⟩
  have hsurj : ∀ z : TotalSpace (compactOperators H) A, ∃ q : P × compactOperators H,
      f q.1 q.2 = z := by
    rintro ⟨x, a⟩
    obtain ⟨p, hx⟩ := τ.surjective_proj x
    obtain rfl : proj p = x := hx
    exact ⟨(p, (φ p).symm a), by rw [hφ, StarAlgEquiv.apply_symm_apply]⟩
  choose q hq using hsurj
  choose r hr' using CompactOperatorBundle.element_surjective (τ := τ)
  -- the elements of the bundle depend continuously on the frame and the value
  have hcont : Continuous fun q : P × compactOperators H => f q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    obtain ⟨e, hx, he⟩ := hA.exists_trivialization (proj q₀.1)
    obtain ⟨Ψ, hΨ, hΨ'⟩ := hA.exists_frameHomeomorph hf hr hp he
    have hV : IsOpen {q : P × compactOperators H | proj q.1 ∈ e.baseSet} :=
      e.open_baseSet.preimage (τ.continuous_proj.comp continuous_fst)
    refine ContinuousOn.continuousAt ?_ (hV.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have hΨc : Continuous fun q : {q : P × compactOperators H | proj q.1 ∈ e.baseSet} =>
        (Ψ ⟨q.1.1, q.2⟩).2 :=
      continuous_snd.comp (Ψ.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2))
    refine (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      ((τ.continuous_proj.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((Frame.continuous_inverse_apply hΨc (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)) fun q => q.1.2.2).subtype_mk
            fun q => Frame.isCompactOperator_inverse _ q.1.2.2))
      fun q => e.mem_target.2 q.2).congr fun q => ?_
    have h := hΨ' ⟨q.1.1, q.2⟩ q.1.2
    exact (congrArg e.toOpenPartialHomeomorph.symm h).symm.trans
      (e.symm_apply_apply (e.mem_source.2 ((congrArg (· ∈ e.baseSet) (hp _ _)).mpr q.2)))
  have hΦ : ∀ p T, τ.element (q (f p T)).1 (q (f p T)).2 = τ.element p T := fun p T =>
    (hiff _ _ _ _).1 (hq _)
  have hfib : ∀ x, ∃ φ : A x ≃⋆ₐ[ℂ] τ.Fibre x,
      ∀ a, τ.element (q ⟨x, a⟩).1 (q ⟨x, a⟩).2 = ⟨x, φ a⟩ := by
    intro x
    obtain ⟨p, hx⟩ := τ.surjective_proj x
    obtain rfl : proj p = x := hx
    refine ⟨(φ p).symm.trans (CompactOperatorBundle.evalFrame (τ := τ) (p := p) rfl).symm,
      fun a => ?_⟩
    have h := hΦ p ((φ p).symm a)
    rw [hφ, StarAlgEquiv.apply_symm_apply] at h
    exact h
  have hsmul : ∀ (g : G) z, τ.element (q (g • z)).1 (q (g • z)).2 =
      g • τ.element (q z).1 (q z).2 := fun g z => by
    have h := hΦ (g • (q z).1) (q z).2
    rwa [hs, hq, ← CompactOperatorBundle.smul_element] at h
  refine ⟨{
    toFun := fun z => τ.element (q z).1 (q z).2
    invFun := fun w => f (r w).1 (r w).2
    left_inv := fun z => ((hiff _ _ _ _).2 (hr' _)).trans (hq z)
    right_inv := fun w => ((hiff _ _ _ _).1 (hq _)).trans (hr' w)
    continuous_toFun := continuous_iff_continuousAt.2 fun z₀ => ?_
    continuous_invFun := (CompactOperatorBundle.isQuotientMap_element τ).continuous_iff.2
      (hcont.congr fun p => ((hiff _ _ _ _).2 (hr' _)).symm) }, hfib, hsmul⟩
  obtain ⟨e, hx, he⟩ := hA.exists_trivialization z₀.1
  obtain ⟨Ψ, hΨ, hΨ'⟩ := hA.exists_frameHomeomorph hf hr hp he
  refine ContinuousOn.continuousAt ?_ (e.open_source.mem_nhds (e.mem_source.2 hx))
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ z : e.source, (z : TotalSpace (compactOperators H) A).1 ∈ e.baseSet := fun z =>
    e.mem_source.1 z.2
  have hs : Continuous fun z : e.source => (Ψ.symm (⟨z.1.1, hmem z⟩, Frame.one)).1 :=
    continuous_subtype_val.comp (Ψ.symm.continuous.comp
      (((hA.continuous_proj.comp continuous_subtype_val).subtype_mk hmem).prodMk
        continuous_const))
  refine ((CompactOperatorBundle.isQuotientMap_element τ).continuous.comp (hs.prodMk
    (continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtype_val
      fun z => z.2)))).congr fun z => ?_
  refine (hΦ _ _).symm.trans (congrArg (fun w => τ.element (q w).1 (q w).2) ?_)
  have hΨz := Ψ.apply_symm_apply (⟨z.1.1, hmem z⟩, (Frame.one : Frame H))
  have h := hΨ' (Ψ.symm (⟨z.1.1, hmem z⟩, Frame.one)) (e z.1).2
  have h₁ : proj (Ψ.symm (⟨z.1.1, hmem z⟩, Frame.one)).1 = z.1.1 :=
    (hΨ _).symm.trans (congrArg (fun v => (v.1 : X)) hΨz)
  rw [hΨz, h₁, Frame.restrict_one_symm_apply] at h
  refine e.injOn (e.mem_source.2 ?_) z.2 (h.trans (Prod.ext (e.coe_fst z.2).symm rfl))
  exact (congrArg (· ∈ e.baseSet) ((hp _ _).trans h₁)).mpr (hmem z)

end IsCompactAlgebraBundle

variable {G X H : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {A : X → Type} [∀ x, NonUnitalRing (A x)] [∀ x, Module ℂ (A x)]
  [∀ x, StarRing (A x)] [TopologicalSpace (TotalSpace (compactOperators H) A)]
  [MulAction G (TotalSpace (compactOperators H) A)]

/-- **Every equivariant bundle of algebras of compact operators is that of a twisting**: it is
isomorphic to the bundle of algebras of a twisting, equivariantly. -/
theorem Twisting.exists_homeomorph_of_isCompactAlgebraBundle (hA : IsCompactAlgebraBundle G H A) :
    ∃ (t : Twisting G X) (Φ : TotalSpace (compactOperators H) A ≃ₜ t.bundle.AlgebraTotal),
      (∀ x, ∃ φ : A x ≃⋆ₐ[ℂ] t.bundle.Fibre x, ∀ a, Φ ⟨x, a⟩ = ⟨x, φ a⟩) ∧
      ∀ (g : G) z, Φ (g • z) = g • Φ z := by
  let P := {i : compactOperators H → TotalSpace (compactOperators H) A |
    ∃ x, ∃ φ : compactOperators H ≃⋆ₐ[ℂ] A x, ∀ T, i T = ⟨x, φ T⟩}
  let _ : MulAction G P :=
    { smul := fun g i => ⟨fun T => g • i.1 T, by
        obtain ⟨x, φ, hφ⟩ := i.2
        obtain ⟨ψ, hψ⟩ := hA.exists_smul_eq g x
        exact ⟨_, φ.trans ψ, fun T => (congrArg (g • ·) (hφ T)).trans (hψ _)⟩⟩
      one_smul := fun i => Subtype.ext (funext fun T => one_smul G (i.1 T))
      mul_smul := fun g h i => Subtype.ext (funext fun T => mul_smul g h (i.1 T)) }
  let f : P → compactOperators H → TotalSpace (compactOperators H) A := Subtype.val
  let act : P → unitary (H →L[ℂ] H) → P := fun i u =>
    ⟨fun T => i.1 ((Frame.one.act u).restrict.symm T), by
      obtain ⟨x, φ, hφ⟩ := i.2
      exact ⟨x, (Frame.one.act u).restrict.symm.trans φ, fun T => hφ _⟩⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal
  have hp : ∀ i T, (f i T).1 = (f i 0).1 := fun i T => by
    obtain ⟨x, φ, hφ⟩ := i.2
    exact (congrArg TotalSpace.proj (hφ T)).trans (congrArg TotalSpace.proj (hφ 0)).symm
  have ha : ∀ i (u : unitary (H →L[ℂ] H)) (S T : compactOperators H),
      (S : H →L[ℂ] H) = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H) → f (act i u) T = f i S :=
    fun i u S T h => congrArg i.1 ((Frame.restrict_act_symm_apply _ h).trans
      (Frame.restrict_one_symm_apply S))
  have hs : ∀ (g : G) i T, f (g • i) T = g • f i T := fun _ _ _ => rfl
  exact ⟨{ Fibre := H, Frames := P, bundle := hA.frameBundle hf Subtype.range_coe hp ha hs },
    hA.exists_homeomorph_frameBundle hf Subtype.range_coe hp ha hs⟩

end KTheory

end
