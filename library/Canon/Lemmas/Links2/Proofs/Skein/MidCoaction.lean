/-
The coaction of the middle line of a strip without points of its right edge is the official one.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Bigon
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Skein.CutPair
import Canon.Lemmas.Skein.CutProduct
import Canon.Lemmas.Skein.NotchedStrip.MidCoaction
import Canon.Lemmas.Skein.Wall.WallPresentation
import Canon.Lemmas.Surface.PuncturedBorderedSum
import Canon.Published2.StatedSkein.Coaction

/-!
# The coaction of the middle line

Remove finitely many points of the right edge of the strip `[0, 1] × ℝ`.  The middle line cuts this
surface into a bigon and a copy of the surface.  The coaction of the middle line sends a tangle to
the sum over its pairs of pieces.  It is the official coaction of the left edge: the splitting
homomorphism of this cut, read in the tensor product of the two stated skein algebras.

## Main definitions

* `Published2.Links.NotchedStrip.push`: the isotopy that pushes the surface into its right half.

## Main results

* `Published2.Links.NotchedStrip.isEdgeGluing_half`: the middle line cuts the surface into a strip
  and a copy of the surface.
* `Published2.Links.NotchedStrip.exists_algHom_sum`: the stated skein algebra of a disjoint union is
  the tensor product of the two stated skein algebras.
* `Published2.Links.NotchedStrip.isMidCoaction_iff`: a linear map is the coaction of the middle line
  if and only if it is the official coaction of the left edge.
-/

noncomputable section

open Set Skein Skein.NotchedStrip Manifold FurtherTheory.CornerGeneration
open scoped Manifold ContDiff TensorProduct

namespace Published2.Links.NotchedStrip

variable {N : TopologicalSpace.Closeds ℝ}

/-- Without finitely many points of its right edge the strip is a punctured bordered surface, and so
is its disjoint union with the strip. -/
theorem exists_isPuncturedBordered (hN : (N : Set ℝ).Finite) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace (EuclideanHalfSpace 2) S')
      (_ : IsManifold (𝓡∂ 2) ∞ S') (o' : Orientation (𝓡∂ 2) S')
      (e : ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ S'),
      Surface.IsPuncturedBordered o' ∧
        (Skein.Bigon.orientation.sum (orientation N)).Preserves o' e := by
  let d := bigonDiffeomorph
  have hF : ((surface N : Set (Icc (0 : ℝ) 1 × ℝ))ᶜ).Finite := by
    refine (hN.image fun y => ((1 : Icc (0 : ℝ) 1), y)).subset fun z hz => ?_
    rw [mem_compl_iff, SetLike.mem_coe, mem_surface_iff, Classical.not_imp, not_not] at hz
    exact ⟨z.2, hz.2, Prod.ext (Subtype.ext hz.1.symm) rfl⟩
  let V : TopologicalSpace.Opens FurtherTheory.CornerGeneration.Bigon :=
    ⟨(d '' (surface N : Set (Icc (0 : ℝ) 1 × ℝ))ᶜ)ᶜ, (hF.image d).isClosed.isOpen_compl⟩
  have hV := isPuncturedBordered_bigon.restrictOpens (hF.image d) V rfl
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_opens (V := surface N) (U := V)
    (fun x _ => d.isLocalDiffeomorph x) d.injective.injOn
    (by
      show _ = (d '' (surface N : Set (Icc (0 : ℝ) 1 × ℝ))ᶜ)ᶜ
      rw [image_compl_eq (f := d) d.bijective, compl_compl])
  have hp : (orientation N).Preserves (bigonOrientation.restrictOpens V) Φ :=
    Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => (Φ.contMDiff v).mdifferentiableAt (by simp))
      (fun x _ => (d.contMDiff x).mdifferentiableAt (by simp))
      fun x _ => preserves_bigonDiffeomorph x
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, Diffeomorph.sumCongrModel d Φ,
    Surface.isPuncturedBordered_sum isPuncturedBordered_bigon hV,
    preserves_bigonDiffeomorph.sumMap hp⟩

/-- **The middle line cuts the surface** into a strip and a copy of the surface. -/
theorem isEdgeGluing_half (hN : (N : Set ℝ).Finite) :
    Surface.IsEdgeGluing (Skein.Bigon.orientation.sum (orientation N)) (orientation N)
      (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}) (Sum.inr '' leftEdge N)
      (Sum.elim (halfLeft N) (halfRight N)) := by
  have h1 : ((⟨1, right_mem_Icc.2 zero_le_one⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 (Or.inr rfl)
  have h0 : (⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, 0),
      (mem_surface_iff _).2 fun h => absurd h zero_ne_one⟩ : surface N) ∈ leftEdge N := rfl
  have hb : ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) =
      Sum.inl '' ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∪
        Sum.inr '' ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) :=
    ModelWithCorners.boundary_disjointUnion
  have key : ∀ p q, halfLeft N p = halfRight N q → (p.1 : ℝ) = 1 ∧ q ∈ leftEdge N := fun p q h =>
    have h' := halfLeft_mem_midLine_of_eq_halfRight h
    ⟨(halfLeft_mem_midLine_iff p).1 h', (halfRight_mem_midLine_iff q).1 (h ▸ h')⟩
  refine ⟨⟨.inl _, hb.symm.subset (.inl ⟨_, h1, rfl⟩), ?_⟩,
    ⟨.inr _, hb.symm.subset (.inr ⟨_, leftEdge_subset_boundary h0, rfl⟩), ?_⟩,
    fun h => ?_, contMDiff_sumElim_half, preserves_sumElim_half,
    (sumElim_boundarySelfGluing isBoundaryGluing_half).1, ?_, ?_, ?_, ?_,
    exists_isPuncturedBordered hN⟩
  · rw [hb, connectedComponentIn_inl h1, connectedComponentIn_boundary_strip h1]
  · rw [hb, connectedComponentIn_inr (leftEdge_subset_boundary h0),
      connectedComponentIn_boundary_eq_leftEdge h0]
  · obtain ⟨_, -, e⟩ := h.subset ⟨_, (rfl : (((1 : Icc (0 : ℝ) 1), (0 : ℝ)).1 : ℝ) = 1), rfl⟩
    cases e
  · rw [image_image, image_image]
    exact halfLeft_image_eq_midLine.trans halfRight_image_eq_midLine.symm
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    exact congrArg Sum.inl (injective_halfLeft h)
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    exact congrArg Sum.inr (injective_halfRight h)
  · rintro (p | p) (q | q) h
    · exact .inl (congrArg Sum.inl (injective_halfLeft h))
    · exact .inr (.inl ⟨⟨p, (key p q h).1, rfl⟩, ⟨q, (key p q h).2, rfl⟩⟩)
    · exact .inr (.inr ⟨⟨p, (key q p h.symm).2, rfl⟩, ⟨q, (key q p h.symm).1, rfl⟩⟩)
    · exact .inl (congrArg Sum.inr (injective_halfRight h))

variable (N) in
/-- The isotopy that pushes the surface away from its left edge. -/
def push (t : Icc (0 : ℝ) 1) (z : surface N) : surface N :=
  ⟨(⟨((z.1.1 : ℝ) + t) / (1 + t), div_nonneg (add_nonneg z.1.1.2.1 t.2.1) (by linarith [t.2.1]),
      (div_le_one (by linarith [t.2.1])).2 (by linarith [z.1.1.2.2])⟩, z.1.2),
    (mem_surface_iff _).2 fun h => (mem_surface_iff z.1).1 z.2
      (add_right_cancel ((div_eq_one_iff_eq (by linarith [t.2.1])).1 h))⟩

/-- The isotopy starts at the identity. -/
theorem push_zero : push N 0 = id :=
  funext fun z => Subtype.ext (Prod.ext (Subtype.ext (by simp [push])) rfl)

/-- The isotopy ends at the right half. -/
theorem push_one : push N 1 = halfRight N := by
  refine funext fun z => Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  rw [coe_halfRight, Bigon.half_one_fst]
  norm_num [push]

/-- The isotopy moves no point of the right edge off it. -/
theorem mapsTo_push (t : Icc (0 : ℝ) 1) :
    MapsTo (push N t) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) \ leftEdge N)
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) := by
  rintro z ⟨hz, hz0⟩
  have h := ((NotchedStrip.mem_boundary_iff z).1 hz).resolve_left hz0
  refine (NotchedStrip.mem_boundary_iff _).2 (.inr ?_)
  change ((z.1.1 : ℝ) + t) / (1 + t) = 1
  rw [h, div_self (by linarith [t.2.1])]

/-- The isotopy is a closed embedding of the cylinder over the surface. -/
theorem isClosedEmbedding_push :
    Topology.IsClosedEmbedding fun p : Icc (0 : ℝ) 1 × surface N => (p.1, push N p.1 p.2) := by
  have h (t : Icc (0 : ℝ) 1) : (1 + t : ℝ) ≠ 0 := by linarith [t.2.1]
  have hm (t : Icc (0 : ℝ) 1) (z : surface N) :
      (projIcc 0 1 zero_le_one ((z.1.1 : ℝ) * (1 + t) - t), z.1.2) ∈ surface N := by
    refine (mem_surface_iff _).2 fun e => (mem_surface_iff z.1).1 z.2 ?_
    have h1 : (1 : ℝ) ≤ z.1.1 * (1 + t) - t := (projIcc_eq_right zero_lt_one).1 (Subtype.ext e)
    have h2 := t.2.1
    have h3 := z.1.1.2.2
    nlinarith
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun p : Icc (0 : ℝ) 1 × surface N => (p.1, ⟨_, hm p.1 p.2⟩)) ?_ ?_ ?_
  · rintro ⟨t, z⟩
    refine Prod.ext rfl (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl))
    change (projIcc 0 1 zero_le_one (((z.1.1 : ℝ) + t) / (1 + t) * (1 + t) - t) : ℝ) = z.1.1
    rw [div_mul_cancel₀ _ (h t), add_sub_cancel_right, projIcc_val]
  · fun_prop
  · refine continuous_fst.prodMk (.subtype_mk (.prodMk (.subtype_mk ?_ _) (by fun_prop)) _)
    exact .div (by fun_prop) (by fun_prop) fun p => h p.1

section Sum

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [Nonempty S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂] [Nonempty S₂]

/-- The stated skein algebra of a disjoint union is the tensor product of the two stated skein
algebras. -/
theorem exists_algHom_sum (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
    (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ F : StatedSkein (o₁.sum o₂) R r →ₐ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r,
      Function.Bijective F ∧
        ∀ T T₁ T₂, IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
          F (.mk (o₁.sum o₂) R r T) = .mk o₁ R r T₁ ⊗ₜ .mk o₂ R r T₂ := by
  obtain ⟨e, he, -⟩ := StatedSkein.existsUnique_linearEquiv_sum o₁ o₂ R r
  obtain ⟨F₀, hF₀⟩ := StatedSkein.exists_sumSplit o₁ o₂ R r
  obtain ⟨F, hF⟩ := StatedSkein.exists_algHom_of_stack F₀ (fun _ => True) _
    (fun T => ⟨T, trivial, rfl⟩) (fun T _ => hF₀ T) trivial (fun _ _ _ _ => trivial) rfl
    fun T U _ _ => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, StatedSkein.mk_mul_mk, StatedSkein.mk_mul_mk]
      congr 2 <;> exact Subtype.ext (Prod.ext (Height.preimage_layers _ _ _)
        (funext fun _ => Height.preimage_layers _ _ _))
  have h : (F : StatedSkein (o₁.sum o₂) R r → _) = e.symm := funext fun x => by
    rw [LinearEquiv.eq_symm_apply, hF]
    exact LinearMap.congr_fun (f := e.toLinearMap ∘ₗ F₀) (g := .id)
      (StatedSkein.linearMap_ext _ R r fun T => by
        rw [LinearMap.comp_apply, hF₀]
        exact he _ _ T (StatedTangle.sum_boundaryParts o₁ o₂ T).1
          (StatedTangle.sum_boundaryParts o₁ o₂ T).2) x
  refine ⟨F, h ▸ e.symm.bijective, fun T T₁ T₂ h₁ h₂ => ?_⟩
  rw [hF, hF₀]
  congr 2
  · exact Subtype.ext (Prod.ext h₁.1.symm (funext fun l => (h₁.2 l).symm))
  · exact Subtype.ext (Prod.ext h₂.1.symm (funext fun l => (h₂.2 l).symm))

end Sum

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The sum over the lifts of a tangle, read in the tensor product, is the sum over its pairs of
pieces. -/
theorem map_finsum_lifts
    {F : StatedSkein (Skein.Bigon.orientation.sum (orientation N)) R r →ₗ[R]
      StatedSkein Skein.Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r}
    (hF : ∀ T T₁ T₂, IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
      F (.mk _ R r T) = .mk _ R r T₁ ⊗ₜ .mk _ R r T₂)
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)) :
    F (∑ᶠ T₀ ∈ IsSplittingHom.lifts (Sum.elim (halfLeft N) (halfRight N)) T, .mk _ R r T₀) =
      ∑ᶠ (q : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) ×
          StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N))
        (_ : StatedTangle.IsGluing (halfLeft N) (halfRight N) T q.1 q.2),
        .mk Skein.Bigon.orientation R r q.1 ⊗ₜ[R] .mk (orientation N) R r q.2 := by
  have : Nonempty (surface N) := ⟨halfLeft N (0, 0)⟩
  refine (F.toAddMonoidHom.map_finsum_mem _ (IsSplittingHom.finite_lifts _ T)).trans ?_
  refine StatedTangle.finsum_lifts_sumElim Skein.Bigon.orientation (orientation N)
    isBoundaryGluing_half (fun T₁ T₂ => StatedSkein.mk _ R r T₁ ⊗ₜ[R] StatedSkein.mk _ R r T₂) _
    (fun T₁ T₂ T' h1 h2 => hF T' T₁ T₂ ⟨?_, fun l => ?_⟩ ⟨?_, fun l => ?_⟩) T
  · exact h1 ▸ ext fun z => (mk_inl_mem_union_image_iff z.1 z.2).symm
  · exact h2 l ▸ ext fun z => (mk_inl_mem_union_image_iff z.1 z.2).symm
  · exact h1 ▸ ext fun z => (mk_inr_mem_union_image_iff z.1 z.2).symm
  · exact h2 l ▸ ext fun z => (mk_inr_mem_union_image_iff z.1 z.2).symm

/-- The left half carries the left edge of the strip onto the left edge of the surface. -/
theorem halfLeft_image_left :
    halfLeft N '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} = leftEdge N := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change ((halfLeft N p).1.1 : ℝ) = 0
    rw [coe_halfLeft, Bigon.half_zero_fst, show (p.1 : ℝ) = 0 from hp, zero_div]
  · intro hz
    have hz : (z.1.1 : ℝ) = 0 := hz
    refine ⟨z.1, hz, Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
    rw [coe_halfLeft, Bigon.half_zero_fst, hz, zero_div]

/-- **The coaction of the middle line is the official coaction of the left edge**, for the cut of
the surface along its middle line, when finitely many points of the right edge are removed. -/
theorem isMidCoaction_iff (hN : (N : Set ℝ).Finite)
    {Δ : StatedSkein (orientation N) R r →ₗ[R]
      StatedSkein Skein.Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r} :
    IsMidCoaction N R r Δ ↔ ∃ Δ' : StatedSkein (orientation N) R r →ₐ[R]
        StatedSkein Skein.Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r,
      StatedSkein.IsLeftCoaction (.refl _ _ _) (halfLeft N) (push N) (leftEdge N) Δ' ∧
        Δ'.toLinearMap = Δ := by
  have : Nonempty (surface N) := ⟨halfLeft N (0, 0)⟩
  have hm : Sum.elim (halfLeft N) (halfRight N) '' (Sum.inl '' {z | (z.1 : ℝ) = 1}) = midLine N :=
    (image_image _ _ _).trans halfLeft_image_eq_midLine
  constructor
  · intro h
    obtain ⟨F, hF, hF'⟩ := exists_algHom_sum Skein.Bigon.orientation (orientation N) R r
    let F₀ := LinearEquiv.ofBijective F.toLinearMap hF
    have hrep (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)) :
        ∃ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N),
          T'.IsVerticallyTransverse (midLine N) ∧
            StatedSkein.mk (orientation N) R r T' = .mk (orientation N) R r T := by
      obtain ⟨T', hT', e⟩ := KRel.exists_isWallTransverse_class (by simp) (orientation N)
        isWallCurve_midLine (Quot.mk _ T)
      exact ⟨T', (isWallTransverse_midLine_iff T').1 hT', by rw [StatedSkein.mk, StatedSkein.mk, e]⟩
    obtain ⟨θ, hθ, hθ'⟩ := IsSplittingHom.exists_algHom_of_linearMap (isEdgeGluing_half hN)
      (F₀.symm.toLinearMap ∘ₗ Δ) (hm.symm ▸ hrep) fun T hT =>
        (LinearEquiv.symm_apply_eq F₀).2 ((h T (hm ▸ hT)).trans (map_finsum_lifts hF' T).symm)
    exact ⟨F.comp θ, ⟨.id _, halfLeft_image_left, push_zero, isClosedEmbedding_push, mapsTo_push, θ,
      F.toLinearMap, push_one (N := N) ▸ hθ, hF', fun _ => rfl⟩,
      LinearMap.ext fun x => (congrArg F (hθ' x)).trans (F₀.apply_symm_apply _)⟩
  · rintro ⟨Δ', ⟨-, -, -, -, -, θ, F, hθ, hF, hΔ⟩, rfl⟩ T hT
    rw [push_one] at hθ
    refine (hΔ _).trans ?_
    rw [hθ.2 T (hm.symm ▸ hT), map_finsum_lifts hF]

end Published2.Links.NotchedStrip
