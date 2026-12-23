/-
Attaching circles are equivalent when their compression bodies are diffeomorphic.
-/
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FurtherNotions.CompressionBody.ExistsBody
import Canon.Lemmas.FurtherNotions.CompressionBody.Proofs.MovesOfBodies
import Canon.Lemmas.FurtherNotions.CompressionBody.SlideStep

/-!
# The equivalence of attaching circles

Isotopies and handleslides off the basepoint lead from one family of attaching circles to another
one exactly when the compression bodies of the two families are diffeomorphic with the bottom
fixed.

## Main results

* `FurtherNotions.tfae_areEquivalentFamilies`: for any compression bodies of the two families.
* `FurtherNotions.areEquivalentFamilies_iff`: the handleslide lemma and its converse.
-/

open Set Function FloerAnalysis TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {w : S} {U : Opens S}
  {n m : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The circles of an open part determine their images there. -/
private theorem range_eq_of_val {a : Fin n → Circle → U} {b : Fin m → Circle → U}
    (h : (range fun i => range (Subtype.val ∘ a i)) = range fun i => range (Subtype.val ∘ b i)) :
    range (range ∘ a) = range (range ∘ b) := by
  refine Subtype.val_injective.image_injective.image_injective ?_
  rw [← range_comp, ← range_comp]
  simp only [range_comp Subtype.val] at h
  exact h

/-- An isotopy of circles off a point is one in the surface without the point. -/
theorem isSmoothCircleIsotopy_of_val (hU : (U : Set S) = {w}ᶜ) {γ : Fin n → Circle → U}
    {γ' : Fin m → Circle → U}
    (h : IsSmoothCircleIsotopy {w} (fun i => Subtype.val ∘ γ i) fun i => Subtype.val ∘ γ' i) :
    IsSmoothCircleIsotopy ∅ γ γ' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have hT : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hFU : ∀ i (p : ℝ × Circle), F i (Real.smoothTransition p.1, p.2) ∈ U := fun i p =>
    hU.symm.subset fun h => disjoint_left.1 ((ht _ (hT p.1)).1 i).2 ⟨p.2, rfl⟩ h
  let G : Fin n → ℝ × Circle → U := fun i p => ⟨F i (Real.smoothTransition p.1, p.2), hFU i p⟩
  have hG : ∀ i t, (Subtype.val ∘ fun u => G i (t, u)) =
      fun u => F i (Real.smoothTransition t, u) := fun _ _ => rfl
  refine ⟨G, fun i p => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_, range_eq_of_val ?_,
    range_eq_of_val ?_, fun t _ => ⟨fun i => ⟨?_, disjoint_empty _⟩, fun i j hij => ?_⟩⟩
  · exact (hF i _).comp p (((Real.smoothTransition.contDiff.contMDiff _).comp p
      contMDiffAt_fst).prodMk contMDiffAt_snd)
  · simp only [hG, Real.smoothTransition.zero]
    exact h0
  · simp only [hG, Real.smoothTransition.one]
    exact h1
  · rw [← FurtherProofs.FloerNaturality.isSmoothEmbedding_val, hG]
    exact ((ht _ (hT t)).1 i).1
  · refine Disjoint.of_image (f := Subtype.val) ?_
    rw [← range_comp, ← range_comp, hG, hG]
    exact (ht _ (hT t)).2 hij

omit [RiemannSurface S] in
/-- A handleslide off a point is one in the surface without the point. -/
theorem isSmoothHandleslide_of_val (hU : (U : Set S) = {w}ᶜ) {γ : Fin n → Circle → U}
    {γ' : Fin m → Circle → U}
    (h : IsSmoothHandleslide {w} (fun i => Subtype.val ∘ γ i) fun i => Subtype.val ∘ γ' i) :
    IsSmoothHandleslide ∅ γ γ' := by
  classical
  obtain ⟨σ, i, j, hij, hl, O, P, hO, hsub, hinj, hP, hdiff, hw, hdis, hbd⟩ := h
  let Q : ℂ → U := fun ζ => if h : P ζ ∈ U then ⟨P ζ, h⟩ else γ i 1
  have hQ : ∀ ζ, P ζ ∈ U → (Q ζ : S) = P ζ := fun ζ h => by simp only [Q, dif_pos h]
  have hPU : ∀ ζ ∈ Manifold3.discWithHoles 2, P ζ ∈ U := fun ζ hζ =>
    hU.symm.subset fun h => disjoint_left.1 hw (mem_image_of_mem P hζ) h
  have hO' : IsOpen (O ∩ P ⁻¹' U) := hP.continuousOn.isOpen_inter_preimage hO U.isOpen
  have himage : ∀ {A : Set ℂ}, A ⊆ Manifold3.discWithHoles 2 → Subtype.val '' (Q '' A) = P '' A :=
    fun {A} hA => by
      rw [image_image]
      exact image_congr fun ζ hζ => hQ ζ (hPU ζ (hA hζ))
  have hQP : ∀ ζ ∈ O ∩ P ⁻¹' U, Subtype.val ∘ Q =ᶠ[nhds ζ] P := fun ζ hζ =>
    Filter.eventually_of_mem (hO'.mem_nhds hζ) fun ξ hξ => hQ ξ hξ.2
  have hQs : ∀ ζ ∈ O ∩ P ⁻¹' U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q ζ := fun ζ hζ =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
      ((hP.contMDiffAt (hO.mem_nhds hζ.1)).congr_of_eventuallyEq (hQP ζ hζ))
  have hr : ∀ {k l : ℕ} {a : Fin k → Circle → U} {b : Fin l → Circle → U} {x : Fin k} {y : Fin l},
      range (Subtype.val ∘ a x) = range (Subtype.val ∘ b y) → range (a x) = range (b y) :=
    fun {k l a b x y} h => by
      rw [range_comp, range_comp] at h
      exact Subtype.val_injective.image_injective h
  refine ⟨σ, i, j, hij, fun l hlj => hr (hl l hlj), O ∩ P ⁻¹' U, Q, hO',
    fun ζ hζ => ⟨hsub hζ, hPU ζ hζ⟩, fun ζ hζ ξ hξ h => hinj hζ.1 hξ.1 ?_,
    fun ζ hζ => (hQs ζ hζ).contMDiffWithinAt, fun ζ hζ => ?_, disjoint_empty _,
    fun l hli hlj => ?_, ?_⟩
  · rw [← hQ ζ hζ.2, ← hQ ξ hξ.2, h]
  · have h := hdiff ζ hζ.1
    rw [← (hQP ζ hζ).mfderiv_eq, mfderiv_comp ζ
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hQs ζ hζ).mdifferentiableAt (by simp))] at h
    exact Injective.of_comp h
  · refine Disjoint.of_image (f := Subtype.val) ?_
    rw [himage Subset.rfl, ← range_comp]
    exact hdis l hli hlj
  · refine Subtype.val_injective.image_injective.image_injective ?_
    have hs := fun {z : ℂ} => FloerAnalysis.BP.spheres_subset_discWithHoles (z := z)
    simp only [image_insert_eq, image_singleton, ← range_comp]
    rw [himage fun z hz => hs (Or.inl (Or.inl hz)), himage fun z hz => hs (Or.inl (Or.inr hz)),
      himage fun z hz => hs (Or.inr hz)]
    exact hbd

/-- The families at the ends of an isotopy off a point have compression bodies. -/
theorem exists_compressionBody_of_isSmoothCircleIsotopy (hU : (U : Set S) = {w}ᶜ)
    {γ γ' : Fin n → Circle → S} (h : IsSmoothCircleIsotopy {w} γ γ') :
    ∃ δ : Fin n → Circle → U, (fun i => Subtype.val ∘ δ i) = γ ∧ Nonempty (CompressionBody δ) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ U := HeegaardFloer.SmoothEmbedding.isManifold_real U
  obtain ⟨F, -, h0, -, ht⟩ := h
  obtain ⟨hF, hd⟩ := ht 0 (left_mem_Icc.2 zero_le_one)
  have hFU : ∀ i u, F i (0, u) ∈ U := fun i u => hU.symm.subset fun h =>
    disjoint_left.1 (hF i).2 (mem_range_self u) h
  let c : Fin n → Circle → U := fun i u => ⟨F i (0, u), hFU i u⟩
  have hc : ∀ i, Subtype.val ∘ c i = fun u => F i (0, u) := fun _ => rfl
  obtain ⟨a, ha, -⟩ := exists_isTubeFamily (δ := c)
    (fun i => FurtherProofs.FloerNaturality.isSmoothEmbedding_val.1 (hF i).1) (fun i j hij =>
      Disjoint.of_image (f := Subtype.val) (by
        rw [← range_comp, ← range_comp, hc, hc]
        exact hd hij)) isOpen_univ fun _ => subset_univ _
  -- the numbering
  choose σ hσ using fun i => h0.symm.subset (mem_range_self i)
  have hσs : Surjective σ := fun k => by
    obtain ⟨i, hi⟩ := h0.subset (mem_range_self k)
    exact ⟨i, by_contra fun hik =>
      (hd hik).ne (range_nonempty _).ne_empty ((hσ i).trans hi)⟩
  have hσi : Injective σ := Finite.injective_iff_surjective.2 hσs
  have hγU : ∀ i u, γ i u ∈ U := fun i u => by
    obtain ⟨v, hv⟩ := (hσ i).symm.subset (mem_range_self u)
    exact hv ▸ hFU _ v
  let δ : Fin n → Circle → U := fun i u => ⟨γ i u, hγU i u⟩
  have hδ : ∀ i, range (c (σ i)) = range (δ i) := fun i => by
    refine Subtype.val_injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    exact hσ i
  have hT : IsTubeFamily δ (a ∘ σ) := ⟨fun i => ha.isLocalDiffeomorph _, fun i => ha.injective _,
    ha.disjoint.comp_of_injective hσi, fun i => (ha.range_core _).trans (hδ i)⟩
  exact ⟨δ, rfl, hT.exists_compressionBody.nonempty⟩

variable [CompactSpace S]

/-- **Moves give diffeomorphisms of the compression bodies.** -/
theorem CompressionBody.isEquivalent_of_areEquivalentFamilies (hU : (U : Set S) = {w}ᶜ)
    {γ δ : Fin n → Circle → U} (C : CompressionBody γ) (C' : CompressionBody δ)
    (h : AreEquivalentFamilies w (fun i => Subtype.val ∘ γ i) fun i => Subtype.val ∘ δ i) :
    C.IsEquivalent C' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ U := HeegaardFloer.SmoothEmbedding.isManifold_real U
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace ℂ U
  have key : ∀ ε, Relation.ReflTransGen (IsCircleMove w) (fun i => Subtype.val ∘ γ i) ε →
      ∃ ε' : Fin n → Circle → U, (fun i => Subtype.val ∘ ε' i) = ε ∧
        ∃ E : CompressionBody ε', C.IsEquivalent E := fun ε h => by
    induction h with
    | refl => exact ⟨γ, rfl, C, C.isEquivalent_of_range_eq C (Equiv.refl _) fun _ => rfl⟩
    | tail _ h ih =>
      obtain ⟨b, rfl, B, hB⟩ := ih
      rcases h with h | ⟨d, hs, h⟩
      · obtain ⟨c, rfl, ⟨E⟩⟩ := exists_compressionBody_of_isSmoothCircleIsotopy hU
          (MOV.isSmoothCircleIsotopy_symm h)
        exact ⟨c, rfl, E, hB.trans
          (B.isEquivalent_of_isSmoothCircleIsotopy E (isSmoothCircleIsotopy_of_val hU h))⟩
      · obtain ⟨d, rfl, ⟨D⟩⟩ := exists_compressionBody_of_isSmoothCircleIsotopy hU h
        obtain ⟨c, rfl, ⟨E⟩⟩ := exists_compressionBody_of_isSmoothCircleIsotopy hU
          (MOV.isSmoothCircleIsotopy_symm h)
        exact ⟨c, rfl, E, (hB.trans (B.isEquivalent_of_isSmoothHandleslide D
          (isSmoothHandleslide_of_val hU hs))).trans
            (D.isEquivalent_of_isSmoothCircleIsotopy E (isSmoothCircleIsotopy_of_val hU h))⟩
  obtain ⟨δ', hδ', D, hD⟩ := key _ h
  obtain rfl : δ' = δ := funext fun i => Subtype.val_injective.comp_left (congrFun hδ' i)
  exact hD.trans (D.isEquivalent_of_range_eq C' (Equiv.refl _) fun _ => rfl)

variable {z : S} {γ γ' : Fin n → Circle → S}

/-- The circles of an attaching family in the surface without the basepoint. -/
def offPoint (h : IsAttachingFamily γ z) :
    Fin n → Circle → (⟨{z}ᶜ, isOpen_compl_singleton⟩ : Opens S) :=
  fun i u => ⟨γ i u, fun hz => h.2.2.2 (mem_iUnion.2 ⟨i, u, hz⟩)⟩

omit [CompactSpace S] in
/-- Attaching circles have compression bodies. -/
theorem nonempty_compressionBody (h : IsAttachingFamily γ z) :
    Nonempty (CompressionBody (offPoint h)) := by
  obtain ⟨a, ha, -⟩ := exists_isTubeFamily (δ := offPoint h)
    (fun i => FurtherProofs.FloerNaturality.isSmoothEmbedding_val.1 (h.1 i)) (fun i j hij =>
      Disjoint.of_image (f := Subtype.val) (by
        rw [← range_comp, ← range_comp]
        exact h.2.1 hij)) isOpen_univ fun _ => subset_univ _
  have := HeegaardFloer.SmoothEmbedding.isManifold_real (⟨{z}ᶜ, isOpen_compl_singleton⟩ : Opens S)
  exact ha.exists_compressionBody.nonempty

/-- **The equivalence of attaching circles**, in terms of any compression bodies of two families:
isotopies and handleslides off the basepoint lead from one family to the other; some diffeomorphism
of the bodies is the identity of the bottom and near the basepoint; some diffeomorphism is the
identity of the bottom; some homeomorphism is. -/
theorem tfae_areEquivalentFamilies (hγ : IsAttachingFamily γ z) (hγ' : IsAttachingFamily γ' z)
    (C : CompressionBody (offPoint hγ)) (C' : CompressionBody (offPoint hγ')) :
    List.TFAE [AreEquivalentFamilies z γ γ', C.IsEquivalent C',
      ∃ e : C.carrier ≃ₘ⟮productModel, productModel⟯ C'.carrier,
        ∀ x, e (C.product (x, 0)) = C'.product (x, 0),
      ∃ e : C.carrier ≃ₜ C'.carrier, ∀ x, e (C.product (x, 0)) = C'.product (x, 0)] := by
  tfae_have 1 → 2 := C.isEquivalent_of_areEquivalentFamilies rfl C'
  tfae_have 2 → 3 := fun ⟨e, _, _, he⟩ => ⟨e, fun x => he x 0 (Or.inl rfl)⟩
  tfae_have 3 → 4 := fun ⟨e, he⟩ => ⟨e.toHomeomorph, he⟩
  tfae_have 4 → 1 := fun ⟨e, he⟩ => C.areEquivalentFamilies rfl hγ hγ' C' e he
  tfae_finish

/-- **The handleslide lemma and its converse.**  Two families of attaching circles are equivalent
exactly when some diffeomorphism of their compression bodies is the identity of the bottom. -/
theorem areEquivalentFamilies_iff (hγ : IsAttachingFamily γ z) (hγ' : IsAttachingFamily γ' z) :
    AreEquivalentFamilies z γ γ' ↔
      ∃ (C : CompressionBody (offPoint hγ)) (C' : CompressionBody (offPoint hγ'))
        (e : C.carrier ≃ₘ⟮productModel, productModel⟯ C'.carrier),
        ∀ x, e (C.product (x, 0)) = C'.product (x, 0) := by
  refine ⟨fun h => ?_, fun ⟨C, C', h⟩ => ((tfae_areEquivalentFamilies hγ hγ' C C').out 2 0).1 h⟩
  obtain ⟨C⟩ := nonempty_compressionBody hγ
  obtain ⟨C'⟩ := nonempty_compressionBody hγ'
  exact ⟨C, C', ((tfae_areEquivalentFamilies hγ hγ' C C').out 0 2).1 h⟩

end FurtherNotions

end
