import Canon.Other.Proofs.Lemmas.Skein.SphereFunctional
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The product of the state spaces of handlebodies

The proofs put a skein of one standard handlebody beside a skein of others by the bilinear map
`Canon.BHMVPlanar.splitQuot` of their state spaces.  Over a field it makes the state space of all
the handlebodies the tensor product of the two.

## Main definitions

* `Published2.Links.StateProduct.splitEquiv`: the isomorphism with the tensor product.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Published2.Links.StateProduct

open Canon Canon.BHMVPlanar
open Canon.Skein (joinClass joinClass_eq_mk)
open Canon.Skein.SpaceBracket (spaceBracket spaceBracket_empty)

/-- A bilinear map is injective on the tensor product if functionals that tell the vectors of the
two factors apart have products which factor through it. -/
theorem injective_lift_of_functionals {𝕜 V W U ι κ : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [AddCommGroup U] [Module 𝕜 U] (B : V →ₗ[𝕜] W →ₗ[𝕜] U)
    (φ : ι → V →ₗ[𝕜] 𝕜) (ψ : κ → W →ₗ[𝕜] 𝕜) (hφ : ∀ v, (∀ i, φ i v = 0) → v = 0)
    (hψ : ∀ w, (∀ j, ψ j w = 0) → w = 0)
    (h : ∀ i j, ∃ χ : U →ₗ[𝕜] 𝕜, ∀ v w, χ (B v w) = φ i v * ψ j w) :
    Injective (TensorProduct.lift B) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let b := Module.Free.chooseBasis 𝕜 V
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b t
  suffices c = 0 by simp [this]
  ext k
  refine hψ _ fun j => ?_
  have hv : (c.sum fun i w => ψ j w • b i) = 0 := hφ _ fun i => by
    obtain ⟨χ, hχ⟩ := h i j
    have h0 := congrArg χ ht
    rw [map_zero, Finsupp.sum, map_sum, map_sum] at h0
    rw [Finsupp.sum, map_sum, ← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, TensorProduct.lift.tmul, hχ, smul_eq_mul, mul_comm]
  have hk := congrArg (fun v => b.repr v k) hv
  by_cases h0 : c k = 0
  · rw [h0, map_zero]
  · simpa [Finsupp.sum, Finsupp.single_apply, h0] using hk

/-- Every list of standard handlebodies has a collar of a closed surface. -/
theorem exists_collar : ∀ l : List ℕ, ∃ (X : ClosedOrientedManifold 2)
    (c : X.carrier × openUnitInterval → standardHandlebodyUnion l),
    IsBoundaryCollar (Skein.thickeningOrientation X.orientation) (standardHandlebodyOrientation l) c
  | [] => ⟨.empty 2, StandardCollar.exists_isBoundaryCollar_nil _ inferInstance⟩
  | g :: l => by
    obtain ⟨X, c, hc⟩ := exists_collar l
    exact ⟨⟨_, (StandardCollar.surface g).orientation.sum X.orientation⟩, _,
      (StandardCollar.isBoundaryCollar g).union hc⟩

section Collar

variable {𝕜 : Type*} [Field 𝕜] {A : 𝕜ˣ} {genera : List ℕ} {X : ClosedOrientedManifold 2}
  {c : X.carrier × openUnitInterval → standardHandlebodyUnion genera}

/-- The value in space of a vector of the handlebodies with a link of the collar added. -/
private def collarValue
    (Φ : SkeinAlgebra X.orientation 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera))
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (X.carrier × openUnitInterval)) :
    bhmvStateSpace 𝕜 A genera →ₗ[𝕜] 𝕜 :=
  (spaceBracket A).comp ((emptyPairing 𝕜 A genera).comp (Φ (SkeinAlgebra.mk X.orientation 𝕜 A L)))

variable {hc : IsBoundaryCollar (Skein.thickeningOrientation X.orientation)
    (standardHandlebodyOrientation genera) c}
  {Φ : SkeinAlgebra X.orientation 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera)}
  (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk X.orientation 𝕜 A L)))
include hΦ

/-- These values tell the vectors apart. -/
private theorem eq_zero_of_collarValue {v : bhmvStateSpace 𝕜 A genera}
    (hv : ∀ L, collarValue Φ L v = 0) : v = 0 := by
  refine eq_zero_of_forall_emptyPairing_eq_zero (spanSpace 𝕜 A) hΦ fun x => ?_
  induction x using SkeinAlgebra.induction_on with
  | h0 => rw [map_zero, LinearMap.zero_apply, map_zero]
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
  | hmk r L =>
    rw [map_smul, LinearMap.smul_apply, map_smul]
    exact (congrArg (r • ·) (Skein.SpaceBracket.eq_zero_of_spaceBracket_eq_zero (hv L))).trans
      (smul_zero r)

/-- For a link below the link of the collar it is the bracket of their union. -/
private theorem collarValue_vector {a : openUnitInterval}
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (X.carrier × openUnitInterval)}
    (ha : L.image ⊆ univ ×ˢ Ioi a) {M : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (hM : Disjoint M.image (c '' (univ ×ˢ Ici a))) :
    Disjoint (inSpace M).image
        (inSpace (L.map hc.contMDiff hc.injective hc.injective_mfderiv)).image ∧
      collarValue Φ L (bhmvStateSpace.vector 𝕜 A M) = spaceBracket A (joinClass 𝕜 A (inSpace M)
        (inSpace (L.map hc.contMDiff hc.injective hc.injective_mfderiv))) := by
  have hd : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image M.image := by
    rw [FramedLink.image_map]
    exact (hM.mono_right (image_mono (ha.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))).symm
  have hd' : Disjoint (inSpace M).image
      (inSpace (L.map hc.contMDiff hc.injective hc.injective_mfderiv)).image := by
    rw [inSpace, inSpace, FramedLink.image_map, FramedLink.image_map (L := L.map _ _ _),
      disjoint_image_iff Subtype.val_injective]
    exact hd.symm
  refine ⟨hd', ?_⟩
  show spaceBracket A (emptyPairing 𝕜 A genera (Φ _ _)) = _
  rw [hΦ L a M ha hM hd, emptyPairing_vector]
  refine congrArg _ (joinClass_eq_mk 𝕜 A hd' ?_).symm
  rw [inSpace, inSpace, inSpace, FramedLink.support_map, FramedLink.support_map,
    FramedLink.support_map (L := L.map _ _ _), FramedLink.support_union, image_union, union_comm]

end Collar

section Ring

variable {R : Type*} [CommRing R] (A : Rˣ) {g : ℕ} {l : List ℕ}

/-- The points of a link with the framed points of two. -/
theorem image_split {M : FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l))}
    {M₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {M₂ : FramedLink (𝓡 3) (standardHandlebodyUnion l)}
    (hM : M.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' M₁.support ∪
      tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' M₂.support) :
    M.image = firstIncl g l '' M₁.image ∪ restIncl g l '' M₂.image := by
  simp only [FramedLink.image, hM, image_union, image_image]
  rfl

/-- The product of the vectors of two links is the vector of the link with the framed points of
both. -/
theorem splitQuot_vector {M : FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l))}
    {M₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {M₂ : FramedLink (𝓡 3) (standardHandlebodyUnion l)}
    (hM : M.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' M₁.support ∪
      tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' M₂.support) :
    splitQuot g l R A (bhmvStateSpace.vector R A M₁) (bhmvStateSpace.vector R A M₂) =
      bhmvStateSpace.vector R A M := by
  show Submodule.Quotient.mk (SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A M₁)
    (SkeinModule.mk _ R A M₂)) = Submodule.Quotient.mk _
  rw [SkeinModule.union₂_mk]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  rw [hM, FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]

end Ring

variable {𝕜 : Type*} [Field 𝕜] (A : 𝕜ˣ) (g : ℕ) (l : List ℕ)

/-- The product of the state spaces is injective on the tensor product. -/
theorem injective_lift_splitQuot :
    Injective (TensorProduct.lift (splitQuot g l 𝕜 A)) := by
  obtain ⟨X₁, c₁, h₁⟩ := exists_collar [g]
  obtain ⟨X₂, c₂, h₂⟩ := exists_collar l
  obtain ⟨Φ₁, hΦ₁⟩ := exists_algHom_isTQFTOperator (R := 𝕜) (A := A) h₁
  obtain ⟨Φ₂, hΦ₂⟩ := exists_algHom_isTQFTOperator (R := 𝕜) (A := A) h₂
  let X : ClosedOrientedManifold 2 := ⟨_, X₁.orientation.sum X₂.orientation⟩
  have h : IsBoundaryCollar (Skein.thickeningOrientation X.orientation)
    (standardHandlebodyOrientation (g :: l)) (IsBoundaryCollar.sumCollar c₁ c₂) := h₁.union h₂
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := 𝕜) (A := A) h
  refine injective_lift_of_functionals _ (collarValue Φ₁) (collarValue Φ₂)
    (fun v hv => eq_zero_of_collarValue hΦ₁ hv) (fun v hv => eq_zero_of_collarValue hΦ₂ hv)
    fun L₁ L₂ => ?_
  obtain ⟨K, hK⟩ := exists_join g l (L₁.map h₁.contMDiff h₁.injective h₁.injective_mfderiv)
    (L₂.map h₂.contMDiff h₂.injective h₂.injective_mfderiv)
  obtain ⟨L, rfl⟩ := FramedLink.exists_map_eq h.contMDiff h.injective h.bijective_mfderiv K (by
    rw [image_split hK, FramedLink.image_map, FramedLink.image_map]
    rintro _ (⟨_, ⟨q, -, rfl⟩, rfl⟩ | ⟨_, ⟨q, -, rfl⟩, rfl⟩)
    exacts [⟨(.inl q.1, q.2), rfl⟩, ⟨(.inr q.1, q.2), rfl⟩])
  obtain ⟨a₁, ha₁⟩ := L₁.exists_image_subset_Ioi
  obtain ⟨a₂, ha₂⟩ := L₂.exists_image_subset_Ioi
  obtain ⟨a₀, ha₀⟩ := L.exists_image_subset_Ioi
  set a := min a₀ (min a₁ a₂)
  have hmono : ∀ {Y : Type} {b : openUnitInterval}, a ≤ b →
      (univ : Set Y) ×ˢ Ioi b ⊆ univ ×ˢ Ioi a := fun hb => prod_mono Subset.rfl (Ioi_subset_Ioi hb)
  refine ⟨collarValue Φ L, fun v w => LinearMap.congr_fun₂
    (f := (splitQuot g l 𝕜 A).compr₂ (collarValue Φ L))
    (g := (LinearMap.mul 𝕜 𝕜).compl₁₂ (collarValue Φ₁ L₁) (collarValue Φ₂ L₂))
    (Submodule.linearMap_qext _ (SkeinModule.hom_ext fun M₁ => Submodule.linearMap_qext _
      (SkeinModule.hom_ext fun M₂ => ?_))) v w⟩
  show collarValue Φ L (splitQuot g l 𝕜 A (bhmvStateSpace.vector 𝕜 A M₁)
    (bhmvStateSpace.vector 𝕜 A M₂)) = collarValue Φ₁ L₁ (bhmvStateSpace.vector 𝕜 A M₁) *
      collarValue Φ₂ L₂ (bhmvStateSpace.vector 𝕜 A M₂)
  obtain ⟨M₁', e₁, hd₁⟩ := h₁.exists_vector_eq_disjoint (R := 𝕜) (A := A) a M₁
  obtain ⟨M₂', e₂, hd₂⟩ := h₂.exists_vector_eq_disjoint (R := 𝕜) (A := A) a M₂
  obtain ⟨M, hM⟩ := exists_join g l M₁' M₂'
  obtain ⟨hj₁, hv₁⟩ := collarValue_vector hΦ₁
    (ha₁.trans (hmono ((min_le_right _ _).trans (min_le_left _ _)))) hd₁
  obtain ⟨hj₂, hv₂⟩ := collarValue_vector hΦ₂
    (ha₂.trans (hmono ((min_le_right _ _).trans (min_le_right _ _)))) hd₂
  obtain ⟨hj, hv⟩ := collarValue_vector (M := M) hΦ (ha₀.trans (hmono (min_le_left _ _))) (by
    rw [image_split hM, disjoint_left]
    have hne := disjoint_left.1 (disjoint_range_firstIncl_restIncl g l)
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) ⟨⟨y | y, t⟩, ht, he⟩
    · exact disjoint_left.1 hd₁ hp ⟨(y, t), ⟨mem_univ _, ht.2⟩, firstIncl_injective g l he⟩
    · exact hne ⟨p, rfl⟩ ⟨_, he⟩
    · exact hne ⟨_, he⟩ ⟨p, rfl⟩
    · exact disjoint_left.1 hd₂ hp ⟨(y, t), ⟨mem_univ _, ht.2⟩, restIncl_injective g l he⟩)
  rw [e₁, e₂, splitQuot_vector A hM, hv₁, hv₂, hv,
    joinClass_split A hM hK hj₁ hj₂ (Skein.SpaceBracket.eq_spaceBracket_smul_empty _)
      (Skein.SpaceBracket.eq_spaceBracket_smul_empty _), map_smul, spaceBracket_empty, smul_eq_mul,
    mul_one]

/-- The products of vectors span the state space. -/
theorem surjective_lift_splitQuot :
    Surjective (TensorProduct.lift (splitQuot g l 𝕜 A)) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 fun v _ => ?_)
  induction v using Submodule.Quotient.induction_on with | H x => ?_
  induction x using SkeinModule.induction_on with
  | h0 => exact zero_mem _
  | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | hmk r L =>
    obtain ⟨L₁, L₂, h, -⟩ := exists_split g l 𝕜 A L
    have key : bhmvStateSpace.vector 𝕜 A L ∈
        LinearMap.range (TensorProduct.lift (splitQuot g l 𝕜 A)) :=
      h ▸ ⟨bhmvStateSpace.vector 𝕜 A L₁ ⊗ₜ[𝕜] bhmvStateSpace.vector 𝕜 A L₂,
        TensorProduct.lift.tmul _ _⟩
    exact Submodule.smul_mem _ r key

/-- **The state space of several handlebodies is a tensor product.**  Over a field the product of
the state spaces of the standard handlebody of genus `g` and of those of the genera `l` is an
isomorphism of their tensor product with the state space of all these handlebodies. -/
def splitEquiv : bhmvStateSpace 𝕜 A [g] ⊗[𝕜] bhmvStateSpace 𝕜 A l ≃ₗ[𝕜]
    bhmvStateSpace 𝕜 A (g :: l) :=
  .ofBijective _ ⟨injective_lift_splitQuot A g l, surjective_lift_splitQuot A g l⟩

@[simp] theorem splitEquiv_tmul (v : bhmvStateSpace 𝕜 A [g]) (w : bhmvStateSpace 𝕜 A l) :
    splitEquiv A g l (v ⊗ₜ[𝕜] w) = splitQuot g l 𝕜 A v w :=
  TensorProduct.lift.tmul _ _

end Published2.Links.StateProduct
