import Canon.Lemmas.Bordism.GluingUpsideDown
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Excision
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.BordismSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Radical

/-!
# Pieces of a negative definite gluing

Let a negative definite four-dimensional bordism be glued from two pieces, the first cohomology
of the second piece and the first and second cohomology of the incoming end vanishing over `ℚ`.
A class of the first piece relative to its boundary extends by excision, and its image in the
gluing has the same square.  So such a class is zero when its image in the absolute cohomology of
the piece is.  If also the first piece has no first cohomology, neither has the middle end, and
between rational homology spheres the first piece is negative definite.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.forget_injective_left`
* `FurtherProofs.DInvariant.FloerAnalysis.subsingleton_singularCohomologyB_middle`
* `FurtherProofs.DInvariant.FloerAnalysis.isNegativeDefinite_left_of_subsingleton_one`,
  `FurtherProofs.DInvariant.FloerAnalysis.isNegativeDefinite_right_of_subsingleton_one`
-/

open scoped Manifold ContDiff

open Set Function AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- The square of the zero class is zero. -/
theorem IsCupSquare.eq_zero_of_class_eq_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q : ℚ}
    (h : IsCupSquare oX c q) (hc : c = 0) : q = 0 := by
  obtain ⟨z, φ, hz, hφ, rfl⟩ := h
  refine linearCombination_cup_eq_zero hz.2.1 (Or.inl ⟨φ.2,
    mem_relativeCoboundaries_empty_of_forget_eq_zero φ ?_⟩)
  rw [← forget_map_id_empty, hφ, hc, map_zero]

variable {M N P : BordismB.ClosedOrientedManifold 3}

/-- A class relative to the boundary of a bordism is zero when it is zero relative to the outgoing
end and the incoming end has no first cohomology. -/
private theorem eq_zero_of_map_outEnd (V : BordismB M N)
    [Subsingleton (singularCohomologyB ℚ M.carrier ℚ 1)]
    (hS : MapsTo (ContinuousMap.id V.carrier) (range V.outEnd) ((𝓡∂ 4).boundary V.carrier))
    (a : relativeCohomology ℚ V.carrier ℚ ((𝓡∂ 4).boundary V.carrier) 2)
    (ha : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id V.carrier) hS a = 0) : a = 0 := by
  obtain ⟨b, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ 1 hS a ha
  suffices hb : b = 0 by rw [hb, map_zero]
  have he := boundary_eq_range_ends V
  let g₁ : C(M.carrier, ↥((𝓡∂ 4).boundary V.carrier)) :=
    ⟨fun x => ⟨V.inEnd x, he.ge (Or.inl (mem_range_self x))⟩, V.inEnd.continuous.subtype_mk _⟩
  let g₂ : C(N.carrier, ↥((𝓡∂ 4).boundary V.carrier)) :=
    ⟨fun y => ⟨V.outEnd y, he.ge (Or.inr (mem_range_self y))⟩, V.outEnd.continuous.subtype_mk _⟩
  have e₁ : range g₁ = Subtype.val ⁻¹' range V.inEnd := by
    ext y; exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  have hc₁ : IsClosed (range g₁) := (isCompact_range g₁.continuous).isClosed
  have hc₂ : IsClosed (range g₂) := (isCompact_range g₂.continuous).isClosed
  have hne : ∀ x y, V.inEnd x ≠ V.outEnd y := fun x y h =>
    disjoint_left.1 V.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩
  have hdisj : Disjoint (range g₁) (range g₂) := disjoint_left.2 fun _ hx hy => by
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, hy⟩ := hy
    exact hne x y (congrArg Subtype.val hy).symm
  have hcover : ∀ y, y ∈ range g₁ ∨ y ∈ range g₂ := fun y =>
    (he.le y.2).imp (fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩) fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩
  have ecompl : (range g₁)ᶜ = range g₂ := subset_antisymm
    (fun y hy => (hcover y).resolve_left hy) fun y hy h => disjoint_left.1 hdisj h hy
  have hcl₁ : IsClopen (range g₁) := ⟨hc₁, by rw [← isClosed_compl_iff, ecompl]; exact hc₂⟩
  have hcl₂ : IsClopen (range g₂) := ecompl ▸ hcl₁.compl
  refine relativeCohomology.eq_of_map_eq_of_map_eq 1 g₁ g₂
    (.of_comp g₁.continuous continuous_subtype_val V.isClosedEmbedding_inCollar_zero.isEmbedding)
    hcl₁
    (.of_comp g₂.continuous continuous_subtype_val V.isClosedEmbedding_outCollar_zero.isEmbedding)
    hcl₂ hdisj hcover (S₁ := ∅) (S₂ := univ) (T := Subtype.val ⁻¹' range V.outEnd)
    (mapsTo_empty _ _)
    (fun x ⟨y, hy⟩ => (hne x y hy.symm).elim) (fun y _ => ⟨y, rfl⟩) (subset_univ _) ?_ ?_
  · have : Subsingleton (relativeCohomology ℚ M.carrier ℚ (∅ : Set M.carrier) 1) :=
      (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 1).1.subsingleton
    exact Subsingleton.elim _ _
  · rw [map_zero]
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hg : MapsTo g₂ univ (Subtype.val ⁻¹' range V.outEnd) := fun y _ => ⟨y, rfl⟩
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
    funext σ
    exact mem_relativeCochains_iff_forall.1
      (relativeCocycleMap ℚ ℚ 1 g₂ hg β).2.1 σ fun _ => trivial

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {W : BordismB M P}
  {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- A class of the first piece relative to its boundary and a class of the gluing with a common
square, the first zero if the second is. -/
private theorem exists_isCupSquare_extension (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    [Subsingleton (singularCohomologyB ℚ M.carrier ℚ 1)]
    [Subsingleton (singularCohomologyB ℚ M.carrier ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ W₂.carrier ℚ 1)]
    (a : relativeCohomology ℚ W₁.carrier ℚ ((𝓡∂ 4).boundary W₁.carrier) 2) :
    ∃ (c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2) (q : ℚ),
      IsCupSquare W.orientation c q ∧
      IsCupSquare W₁.orientation
        (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W₁.carrier) (mapsTo_empty _ _) a) q ∧
      (c = 0 → a = 0) := by
  have hS : MapsTo (ContinuousMap.id W₁.carrier) (range W₁.outEnd)
      ((𝓡∂ 4).boundary W₁.carrier) := fun x hx => (boundary_eq_range_ends W₁).ge (Or.inr hx)
  let f₁ : C(W₁.carrier, W.carrier) := ⟨j₁, h.continuous_left⟩
  let f₂ : C(W₂.carrier, W.carrier) := ⟨j₂, h.continuous_right⟩
  have hm : MapsTo f₁ (range W₁.outEnd) (range j₂) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨W₂.inEnd y, (DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y).symm⟩
  obtain ⟨d, hd⟩ := (h.bijective_relativeCohomology_left ℚ 2 hm).2
    (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W₁.carrier) hS a)
  have hdisj : Disjoint (range W.inEnd) (range j₂) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨w, hw⟩
    obtain ⟨y, hy, -⟩ := (h.eq_iff (W₁.inEnd x) w).1
      ((DFunLike.congr_fun h.comp_inEnd_eq x).trans hw.symm)
    exact disjoint_left.1 W₁.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩
  have hid : MapsTo (ContinuousMap.id W.carrier) (∅ : Set W.carrier) (range j₂) := mapsTo_empty _ _
  let c := relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) hid d
  have h₂ : relativeCohomology.map ℚ ℚ 2 f₂ (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ W₂.carrier ℚ ∅ 2) := by
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ d
    simp only [c, ← hφ, relativeCohomology.map_mk]
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
    funext σ
    have huniv : MapsTo f₂ univ (range j₂) := fun w _ => mem_range_self w
    exact mem_relativeCochains_iff_forall.1
      (relativeCocycleMap ℚ ℚ 2 f₂ huniv φ).2.1 σ fun _ => trivial
  have : Subsingleton (relativeCohomology ℚ M.carrier ℚ (∅ : Set M.carrier) 2) :=
    (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1.subsingleton
  obtain ⟨q, hq, hq₁⟩ := exists_isCupSquare_left h hdisj c h₂ (Subsingleton.elim _ _)
  have e : relativeCohomology.map ℚ ℚ 2 f₁ (mapsTo_empty _ _) c =
      relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W₁.carrier)
        (mapsTo_empty _ _ : MapsTo (ContinuousMap.id W₁.carrier) ∅ _) a := by
    have := congrArg (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W₁.carrier)
      (mapsTo_empty _ (range W₁.outEnd))) hd
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ d
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ a
    simp only [c, ← hφ, ← hα, relativeCohomology.map_mk] at this ⊢
    exact this
  refine ⟨c, q, hq, e ▸ hq₁, fun hc => eq_zero_of_map_outEnd W₁ hS a ?_⟩
  obtain ⟨b, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ 1 hid d hc
  let e₂ : W₂.carrier ≃ₜ ↥(range j₂) :=
    (h.continuous_right.isClosedEmbedding h.injective_right).isEmbedding.toHomeomorph
  have : Subsingleton (singularCohomologyB ℚ ↥(range j₂) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 e₂.toHomotopyEquiv).toEquiv.subsingleton
  have : Subsingleton
      (relativeCohomology ℚ ↥(range j₂) ℚ (Subtype.val ⁻¹' (∅ : Set W.carrier)) 1) :=
    (relativeCohomology.forget_empty_bijective ℚ ℚ preimage_empty 1).1.subsingleton
  rw [← hd, Subsingleton.elim b 0, map_zero, map_zero]

/-- **Injectivity.**  On the first piece a class relative to the boundary with zero absolute
class is zero. -/
theorem forget_injective_left (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (hW : IsNegativeDefinite W.orientation)
    [Subsingleton (singularCohomologyB ℚ M.carrier ℚ 1)]
    [Subsingleton (singularCohomologyB ℚ M.carrier ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ W₂.carrier ℚ 1)] :
    Injective (relativeCohomology.forget ℚ W₁.carrier ℚ ((𝓡∂ 4).boundary W₁.carrier) 2) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨c, q, hq, hq₁, hca⟩ := exists_isCupSquare_extension h a
  refine hca (hq.class_eq_zero hW (hq₁.eq_zero_of_class_eq_zero ?_))
  exact (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1
    ((forget_map_id_empty a).trans (ha.trans (map_zero _).symm))

/-- **The middle end.**  When neither piece has first cohomology, neither has the middle end. -/
theorem subsingleton_singularCohomologyB_middle (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (hW : IsNegativeDefinite W.orientation)
    [Subsingleton (singularCohomologyB ℚ M.carrier ℚ 1)]
    [Subsingleton (singularCohomologyB ℚ M.carrier ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ W₁.carrier ℚ 1)]
    [Subsingleton (singularCohomologyB ℚ W₂.carrier ℚ 1)] [Nonempty N.carrier] :
    Subsingleton (singularCohomologyB ℚ N.carrier ℚ 1) := by
  have := relativeCohomology.subsingleton_of_forget_injective ℚ ℚ (n := 1)
    (forget_injective_left h hW)
  have : Subsingleton (singularCohomologyB ℚ (M.carrier ⊕ N.carrier) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1
      W₁.boundaryHomeomorph.toHomotopyEquiv).symm.toEquiv.subsingleton
  let i : C(N.carrier, M.carrier ⊕ N.carrier) := ⟨Sum.inr, continuous_inr⟩
  let r : C(M.carrier ⊕ N.carrier, N.carrier) :=
    ⟨Sum.elim (fun _ => Classical.arbitrary N.carrier) id,
      continuous_const.sumElim continuous_id⟩
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have e : singularCohomologyB.map ℚ ℚ 1 (r.comp i) a = a := by
    rw [show r.comp i = ContinuousMap.id N.carrier from ContinuousMap.ext fun _ => rfl,
      singularCohomologyB.map_id, LinearMap.id_apply]
  rw [← e, singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 r a) 0, map_zero]

/-- **The first piece is negative definite**, if the incoming and middle ends are rational
homology spheres and the second piece has no first cohomology. -/
theorem isNegativeDefinite_left_of_subsingleton_one (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (hW : IsNegativeDefinite W.orientation)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    [Subsingleton (singularCohomologyB ℚ W₂.carrier ℚ 1)] :
    IsNegativeDefinite W₁.orientation := by
  have := hM.subsingleton_singularCohomologyB_one
  have := hM.subsingleton_singularCohomologyB_two M.orientation
  refine ⟨Manifold.exists_isFundamentalCycle_halfSpace W₁.orientation, fun a ha q' hq' => ?_⟩
  obtain ⟨c, q, hq, hq₁, hca⟩ := exists_isCupSquare_extension h a
  rw [hq'.unique (isRelativeRestrictionBijective_bordism W₁ hM hN) hq₁]
  exact (hq.nonpos hW).lt_of_ne fun h0 => ha (hca (hq.class_eq_zero hW h0))

/-- **The second piece is negative definite**, if the middle and outgoing ends are rational
homology spheres and the first piece has no first cohomology. -/
theorem isNegativeDefinite_right_of_subsingleton_one (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (hW : IsNegativeDefinite W.orientation)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hP : Manifold3.IsRationalHomologySphere (𝓡 3) P.carrier)
    [hW₁ : Subsingleton (singularCohomologyB ℚ W₁.carrier ℚ 1)] :
    IsNegativeDefinite W₂.orientation :=
  have : Subsingleton (singularCohomologyB ℚ W₁.upsideDown.carrier ℚ 1) := hW₁
  isNegativeDefinite_left_of_subsingleton_one (W₁ := W₂.upsideDown) (W₂ := W₁.upsideDown)
    (W := W.upsideDown)
    h.upsideDown hW hP hN

end FurtherProofs.DInvariant.FloerAnalysis

end
