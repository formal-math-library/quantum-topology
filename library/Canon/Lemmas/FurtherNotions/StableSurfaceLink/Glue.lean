/-
Two closed manifolds, each with a hole, glued along a common part.
-/
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn

/-!
# Closed manifolds glued along a common part

Let open subsets of two closed manifolds `X₁` and `X₂` be identified with open subsets of a closed
manifold `S` which cover `S`.  Then there is a closed manifold `R` which contains both the part of
`X₁` that `X₂` does not cover and the part of `X₂` that `X₁` does not cover.  If `X₁` and `X₂` are
obtained from `S` by surgery at disjoint places, `R` is obtained by both surgeries.

## Main results

* `exists_union`: the manifold `R`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace FurtherNotions.StableSurfaceLink

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The inclusion of an open subset is a partial diffeomorphism. -/
theorem exists_partialDiffeomorph_val {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (U : Opens M) [Nonempty U] :
    ∃ ι : PartialDiffeomorph I I U M ∞,
      ι.source = univ ∧ ι.target = U ∧ (ι : U → M) = Subtype.val := by
  obtain ⟨ι, h1, h2, h3⟩ := Manifold.exists_partialDiffeomorph_of_injOn (I := I) (J := I) (n := ∞)
    (f := (Subtype.val : U → M)) (U := univ)
    (fun x _ => Manifold.isLocalDiffeomorph_subtype_val U x) Subtype.val_injective.injOn isOpen_univ
  exact ⟨ι, h1, h2.trans (by simp), h3⟩

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [ChartedSpace H X₁] [IsManifold I ∞ X₁] [T2Space X₁]
  [CompactSpace X₁] [TopologicalSpace X₂] [ChartedSpace H X₂] [IsManifold I ∞ X₂] [T2Space X₂]
  [CompactSpace X₂] {F G S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
  [T2Space S] [CompactSpace S]

/-- **Two surgeries at disjoint places.**  Let open parts of the closed manifolds `X₁` and `X₂` be
identified with open subsets of the closed manifold `S` which cover `S`.  Then the part of `X₁`
outside the image of the rest of `S` and the corresponding part of `X₂` are open parts of one
closed manifold, in which they meet as they meet in `S`. -/
theorem exists_union [FiniteDimensional ℝ E] (k₁ : PartialDiffeomorph I J X₁ S ∞)
    (k₂ : PartialDiffeomorph I J X₂ S ∞)
    (h : k₁.target ∪ k₂.target = univ) (h₁ : k₁.source ≠ univ) (h₂ : k₂.source ≠ univ)
    {o₁ : Manifold.Orientation I X₁} {o₂ : Manifold.Orientation I X₂}
    {o : Manifold.Orientation J S} (ho₁ : ∀ x ∈ k₁.source, o₁.PreservesAt o k₁ x)
    (ho₂ : ∀ x ∈ k₂.source, o₂.PreservesAt o k₂ x) :
    ∃ (R : Type) (_ : TopologicalSpace R) (_ : ChartedSpace H R) (_ : IsManifold I ∞ R)
      (oR : Manifold.Orientation I R) (i₁ : PartialDiffeomorph I I R X₁ ∞)
      (i₂ : PartialDiffeomorph I I R X₂ ∞), T2Space R ∧ CompactSpace R ∧
      i₁.target = (k₁.symm '' k₂.targetᶜ)ᶜ ∧ i₂.target = (k₂.symm '' k₁.targetᶜ)ᶜ ∧
      i₁.source = (i₂.symm '' k₂.sourceᶜ)ᶜ ∧ i₂.source = (i₁.symm '' k₁.sourceᶜ)ᶜ ∧
      (∀ p ∈ i₁.source, p ∈ i₂.source → k₁ (i₁ p) = k₂ (i₂ p)) ∧
      (∀ p ∈ i₁.source, oR.PreservesAt o₁ i₁ p) ∧ ∀ p ∈ i₂.source, oR.PreservesAt o₂ i₂ p := by
  classical
  have hc₁ : k₁.targetᶜ ⊆ k₂.target := compl_subset_iff_union.2 h
  have hc₂ : k₂.targetᶜ ⊆ k₁.target := compl_subset_iff_union.2 (union_comm _ _ ▸ h)
  -- images of closed sets are closed
  have hcl₁ : ∀ C : Set S, IsClosed C → C ⊆ k₁.target → IsClosed (k₁.symm '' C) := fun C hC hCt =>
    (hC.isCompact.image_of_continuousOn (k₁.symm.contMDiffOn.continuousOn.mono hCt)).isClosed
  have hcl₂ : ∀ C : Set S, IsClosed C → C ⊆ k₂.target → IsClosed (k₂.symm '' C) := fun C hC hCt =>
    (hC.isCompact.image_of_continuousOn (k₂.symm.contMDiffOn.continuousOn.mono hCt)).isClosed
  obtain ⟨W₁, W₂, hW₁, hW₂, hW₁', hW₂', hW⟩ := SeparatedNhds.of_isCompact_isCompact
    k₁.open_target.isClosed_compl.isCompact k₂.open_target.isClosed_compl.isCompact
    (disjoint_compl_left_iff_subset.2 hc₂)
  -- the two open pieces
  let A : Opens X₁ :=
    ⟨(k₁.symm '' k₂.targetᶜ)ᶜ, (hcl₁ _ k₂.open_target.isClosed_compl hc₂).isOpen_compl⟩
  let B : Opens X₂ :=
    ⟨(k₂.symm '' k₁.targetᶜ)ᶜ, (hcl₂ _ k₁.open_target.isClosed_compl hc₁).isOpen_compl⟩
  have hA : ∀ x ∉ k₁.source, x ∈ A := by
    rintro x hx ⟨y, hy, rfl⟩
    exact hx (k₁.symm.map_source (hc₂ hy))
  have hB : ∀ x ∉ k₂.source, x ∈ B := by
    rintro x hx ⟨y, hy, rfl⟩
    exact hx (k₂.symm.map_source (hc₁ hy))
  obtain ⟨x₁, hx₁⟩ := (ne_univ_iff_exists_notMem _).1 h₁
  obtain ⟨x₂, hx₂⟩ := (ne_univ_iff_exists_notMem _).1 h₂
  have : Nonempty A := ⟨⟨x₁, hA x₁ hx₁⟩⟩
  have : Nonempty B := ⟨⟨x₂, hB x₂ hx₂⟩⟩
  obtain ⟨ιA, hAs, hAt, hAι⟩ := exists_partialDiffeomorph_val (I := I) A
  obtain ⟨ιB, hBs, hBt, hBι⟩ := exists_partialDiffeomorph_val (I := I) B
  have hAu : ∀ a : A, (a : X₁) ∈ k₁.source → k₁ a ∈ k₂.target := fun a ha => by
    by_contra hn
    exact a.2 ⟨k₁ a, hn, k₁.left_inv ha⟩
  have hBu : ∀ b : B, (b : X₂) ∈ k₂.source → k₂ b ∈ k₁.target := fun b hb => by
    by_contra hn
    exact b.2 ⟨k₂ b, hn, k₂.left_inv hb⟩
  let Ψ : PartialDiffeomorph I I A B ∞ := ιA.trans ((k₁.trans k₂.symm).trans ιB.symm)
  have hΨs : ∀ a : A, a ∈ Ψ.source ↔ (a : X₁) ∈ k₁.source := fun a => by
    show a ∈ ιA.source ∧ (ιA a ∈ k₁.source ∧ k₁ (ιA a) ∈ k₂.target) ∧
      k₂.symm (k₁ (ιA a)) ∈ ιB.target ↔ _
    rw [hAs, hAι, hBt]
    refine ⟨fun h => h.2.1.1, fun h => ⟨mem_univ _, ⟨h, hAu a h⟩, ?_⟩⟩
    rintro ⟨y, hy, he⟩
    exact hy (k₂.symm.injOn (hc₁ hy) (hAu a h) he ▸ k₁.map_source h)
  have hΨt : ∀ b : B, b ∈ Ψ.target ↔ (b : X₂) ∈ k₂.source := fun b => by
    show (b ∈ ιB.source ∧ (ιB b ∈ k₂.source ∧ k₂ (ιB b) ∈ k₁.target)) ∧
      k₁.symm (k₂ (ιB b)) ∈ ιA.target ↔ _
    rw [hBs, hBι, hAt]
    refine ⟨fun h => h.1.2.1, fun h => ⟨⟨mem_univ _, ⟨h, hBu b h⟩⟩, ?_⟩⟩
    rintro ⟨y, hy, he⟩
    exact hy (k₁.symm.injOn (hc₂ hy) (hBu b h) he ▸ k₂.map_source h)
  have hΨ : ∀ a : A, (a : X₁) ∈ k₁.source →
      (Ψ a : X₂) ∈ k₂.source ∧ k₂ (Ψ a) = k₁ a := fun a ha => by
    have h1 : Ψ a ∈ Ψ.target := Ψ.map_source ((hΨs a).2 ha)
    have h2 : ((Ψ a : B) : X₂) = k₂.symm (k₁ a) := by
      have h3 : ιB (ιB.symm (k₂.symm (k₁ (ιA a)))) = k₂.symm (k₁ (ιA a)) :=
        ιB.right_inv ((hΨs a).2 ha).2.2
      rw [hBι, hAι] at h3
      rw [← h3]
      show ((ιB.symm (k₂.symm (k₁ (ιA a))) : B) : X₂) = _
      rw [hAι]
    exact ⟨(hΨt _).1 h1, by rw [h2]; exact k₂.right_inv (hAu a ha)⟩
  -- the glued space
  let D : Manifold.OpenGluing A B :=
    { U := ⟨Ψ.source, Ψ.open_source⟩
      V := ⟨Ψ.target, Ψ.open_target⟩
      σ := Ψ
      τ := Ψ.symm
      σ_mem := fun _ => Ψ.map_source
      τ_mem := fun _ => Ψ.map_target
      τ_σ := fun _ => Ψ.left_inv
      σ_τ := fun _ => Ψ.right_inv
      continuousOn_σ := Ψ.contMDiffOn.continuousOn
      continuousOn_τ := Ψ.symm.contMDiffOn.continuousOn }
  have hD : D.IsSmooth I ∞ :=
    ⟨fun x hx => Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hx),
      fun y hy => Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds hy)⟩
  have hD1 : D.IsSmooth I 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have hman : IsManifold I ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have hman1 : IsManifold I 1 D.Space := .of_le (n := ∞) (by simp)
  have hT2 : T2Space D.Space := D.t2Space fun a b ha hb =>
    ⟨Subtype.val ⁻¹' (k₁.symm '' W₁ᶜ)ᶜ, Subtype.val ⁻¹' (k₂.symm '' W₂ᶜ)ᶜ,
      (hcl₁ _ hW₁.isClosed_compl (compl_subset_comm.1 hW₁')).isOpen_compl.preimage
        continuous_subtype_val,
      (hcl₂ _ hW₂.isClosed_compl (compl_subset_comm.1 hW₂')).isOpen_compl.preimage
        continuous_subtype_val, by
      rintro ⟨y, hy, he⟩
      exact ha ((hΨs a).2 (he ▸ k₁.symm.map_source (compl_subset_comm.1 hW₁' hy))), by
      rintro ⟨y, hy, he⟩
      exact hb ((hΨt b).2 (he ▸ k₂.symm.map_source (compl_subset_comm.1 hW₂' hy))),
      fun a' ha' haU hbB => by
      have h1 : (a' : X₁) ∈ k₁.source := (hΨs a').1 haU
      have h2 := hΨ a' h1
      have h3 : k₁ a' ∈ W₁ := by
        by_contra hn
        exact ha' ⟨_, hn, k₁.left_inv h1⟩
      have h4 : k₂ (Ψ a') ∈ W₂ := by
        by_contra hn
        exact hbB ⟨_, hn, k₂.left_inv h2.1⟩
      exact disjoint_left.1 hW h3 (h2.2 ▸ h4)⟩
  have hcomp : CompactSpace D.Space := by
    have hO₁ : IsOpen (k₁.source ∩ k₁ ⁻¹' W₂) :=
      k₁.contMDiffOn.continuousOn.isOpen_inter_preimage k₁.open_source hW₂
    have hO₂ : IsOpen (k₂.source ∩ k₂ ⁻¹' W₁) :=
      k₂.contMDiffOn.continuousOn.isOpen_inter_preimage k₂.open_source hW₁
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' (k₁.source ∩ k₁ ⁻¹' W₂)ᶜ)
      (K₂ := Subtype.val ⁻¹' (k₂.source ∩ k₂ ⁻¹' W₁)ᶜ) ?_ ?_ (fun a => ?_) fun b => ?_
    · refine Topology.IsInducing.subtypeVal.isCompact_preimage' hO₁.isClosed_compl.isCompact ?_
      rintro x hx
      rw [Subtype.range_coe]
      rintro ⟨y, hy, rfl⟩
      exact hx ⟨k₁.symm.map_source (hc₂ hy), by
        show k₁ (k₁.symm y) ∈ W₂
        rw [show k₁ (k₁.symm y) = y from k₁.right_inv (hc₂ hy)]
        exact hW₂' hy⟩
    · refine Topology.IsInducing.subtypeVal.isCompact_preimage' hO₂.isClosed_compl.isCompact ?_
      rintro x hx
      rw [Subtype.range_coe]
      rintro ⟨y, hy, rfl⟩
      exact hx ⟨k₂.symm.map_source (hc₁ hy), by
        show k₂ (k₂.symm y) ∈ W₁
        rw [show k₂ (k₂.symm y) = y from k₂.right_inv (hc₁ hy)]
        exact hW₁' hy⟩
    · by_cases ha : (a : X₁) ∈ k₁.source ∩ k₁ ⁻¹' W₂
      · have h2 := hΨ a ha.1
        exact .inr ⟨(hΨs a).2 ha.1, fun hb => disjoint_left.1 hW hb.2 (h2.2 ▸ ha.2)⟩
      · exact .inl ha
    · by_cases hb : (b : X₂) ∈ k₂.source ∩ k₂ ⁻¹' W₁
      · have hbt : b ∈ Ψ.target := (hΨt b).2 hb.1
        have h1 : Ψ.symm b ∈ Ψ.source := Ψ.map_target hbt
        have h2 := hΨ _ ((hΨs _).1 h1)
        have h3 : Ψ (Ψ.symm b) = b := Ψ.right_inv hbt
        rw [h3] at h2
        exact .inr ⟨hbt, fun ha => disjoint_left.1 hW hb.2 (h2.2 ▸ ha.2)⟩
      · exact .inl hb
  have hvA : ∀ a : A, MDifferentiableAt I I (Subtype.val : A → X₁) a := fun a =>
    (Manifold.isLocalDiffeomorph_subtype_val (n := 1) A a).mdifferentiableAt one_ne_zero
  have hvB : ∀ b : B, MDifferentiableAt I I (Subtype.val : B → X₂) b := fun b =>
    (Manifold.isLocalDiffeomorph_subtype_val (n := 1) B b).mdifferentiableAt one_ne_zero
  obtain ⟨oR, hoA, hoB⟩ := Manifold.OpenGluing.exists_orientation hD1 (o₁.restrictOpens A)
    (o₂.restrictOpens B) fun a ha => by
      have h1 : (a : X₁) ∈ k₁.source := (hΨs a).1 ha
      have h2 := hΨ a h1
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := k₂ ∘ Subtype.val) (o'' := o)
        ((ho₂ _ h2.1).comp (o₂.restrictOpens_preserves B _) (k₂.mdifferentiableAt (by simp) h2.1)
          (hvB _)) ?_ ((k₂.mdifferentiableAt (by simp) h2.1).comp _ (hvB _))
        (Ψ.mdifferentiableAt (by simp) ha)
      refine ((ho₁ _ h1).comp (o₁.restrictOpens_preserves A _) (k₁.mdifferentiableAt (by simp) h1)
          (hvA _)).congr_of_eventuallyEq ?_
      filter_upwards [Ψ.open_source.mem_nhds ha] with a' ha'
      exact (hΨ a' ((hΨs a').1 ha')).2.symm
  -- the two pieces as parts of the glued space
  obtain ⟨Λ₁, hΛ₁s, hΛ₁t, hΛ₁⟩ := Manifold.exists_partialDiffeomorph_of_injOn (U := univ)
    (fun a _ => Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD a) D.inl_injective.injOn isOpen_univ
  obtain ⟨Λ₂, hΛ₂s, hΛ₂t, hΛ₂⟩ := Manifold.exists_partialDiffeomorph_of_injOn (U := univ)
    (fun b _ => Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD b) D.inr_injective.injOn isOpen_univ
  rw [image_univ] at hΛ₁t hΛ₂t
  let i₁ : PartialDiffeomorph I I D.Space X₁ ∞ := Λ₁.symm.trans ιA
  let i₂ : PartialDiffeomorph I I D.Space X₂ ∞ := Λ₂.symm.trans ιB
  have hs₁ : i₁.source = range D.inl := by
    show Λ₁.target ∩ Λ₁.symm ⁻¹' ιA.source = _
    rw [hAs, preimage_univ, inter_univ, hΛ₁t]
  have hs₂ : i₂.source = range D.inr := by
    show Λ₂.target ∩ Λ₂.symm ⁻¹' ιB.source = _
    rw [hBs, preimage_univ, inter_univ, hΛ₂t]
  have hi₁ : ∀ a : A, i₁ (D.inl a) = a := fun a => by
    show ιA (Λ₁.symm (D.inl a)) = a
    rw [hAι, ← hΛ₁]
    exact congrArg Subtype.val (Λ₁.left_inv (hΛ₁s ▸ mem_univ a))
  have hi₂ : ∀ b : B, i₂ (D.inr b) = b := fun b => by
    show ιB (Λ₂.symm (D.inr b)) = b
    rw [hBι, ← hΛ₂]
    exact congrArg Subtype.val (Λ₂.left_inv (hΛ₂s ▸ mem_univ b))
  have ht₁ : i₁.target = A := by
    show ιA.target ∩ ιA.symm ⁻¹' Λ₁.source = _
    rw [hΛ₁s, preimage_univ, inter_univ, hAt]
  have ht₂ : i₂.target = B := by
    show ιB.target ∩ ιB.symm ⁻¹' Λ₂.source = _
    rw [hΛ₂s, preimage_univ, inter_univ, hBt]
  have hj₁ : ∀ a : A, i₁.symm a = D.inl a := fun a => by
    rw [← hi₁ a]
    exact i₁.left_inv (hs₁ ▸ mem_range_self a)
  have hj₂ : ∀ b : B, i₂.symm b = D.inr b := fun b => by
    rw [← hi₂ b]
    exact i₂.left_inv (hs₂ ▸ mem_range_self b)
  refine ⟨D.Space, inferInstance, inferInstance, hman, oR, i₁, i₂, hT2, hcomp, ht₁, ht₂, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hs₁]
    ext p
    constructor
    · rintro ⟨a, rfl⟩ ⟨y, hy, he⟩
      obtain ⟨ha, hab⟩ := D.inl_eq_inr_iff.1 (he.symm.trans (hj₂ ⟨y, hB y hy⟩))
      exact hy ((hΨt ⟨y, hB y hy⟩).1 (hab ▸ D.σ_mem a ha))
    · intro hp
      obtain ⟨a | b, rfl⟩ := D.surjective_proj p
      · exact ⟨a, rfl⟩
      · have hb : (b : X₂) ∈ k₂.source := by
          by_contra hn
          exact hp ⟨b, hn, hj₂ b⟩
        exact ⟨_, (D.inr_of_mem ((hΨt b).2 hb)).symm⟩
  · rw [hs₂]
    ext p
    constructor
    · rintro ⟨b, rfl⟩ ⟨x, hx, he⟩
      obtain ⟨ha, -⟩ := D.inl_eq_inr_iff.1 ((hj₁ ⟨x, hA x hx⟩).symm.trans he)
      exact hx ((hΨs ⟨x, hA x hx⟩).1 ha)
    · intro hp
      obtain ⟨a | b, rfl⟩ := D.surjective_proj p
      · have ha : (a : X₁) ∈ k₁.source := by
          by_contra hn
          exact hp ⟨a, hn, hj₁ a⟩
        exact ⟨_, D.inr_σ ((hΨs a).2 ha)⟩
      · exact ⟨b, rfl⟩
  · intro p hp₁ hp₂
    obtain ⟨a, rfl⟩ := hs₁ ▸ hp₁
    obtain ⟨b, hb⟩ := hs₂ ▸ hp₂
    obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 hb.symm
    rw [hi₁, ← hb, hi₂]
    exact (hΨ a ((hΨs a).1 ha)).2.symm
  · intro p hp
    obtain ⟨a, rfl⟩ := hs₁ ▸ hp
    refine (hoA a).of_comp_right ?_ (i₁.mdifferentiableAt (by simp) hp)
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD a).mdifferentiableAt (by simp))
    rw [show i₁ ∘ D.inl = Subtype.val from funext hi₁]
    exact o₁.restrictOpens_preserves A a
  · intro p hp
    obtain ⟨b, rfl⟩ := hs₂ ▸ hp
    refine (hoB b).of_comp_right ?_ (i₂.mdifferentiableAt (by simp) hp)
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD b).mdifferentiableAt (by simp))
    rw [show i₂ ∘ D.inr = Subtype.val from funext hi₂]
    exact o₂.restrictOpens_preserves B b

end FurtherNotions.StableSurfaceLink
