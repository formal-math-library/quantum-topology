import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Excision
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.BordismSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Square

/-!
# Gluings along rational homology spheres

When the three levels of a gluing are rational homology spheres, a rational class of degree two
of the gluing is the same as a pair of classes of the pieces, its square is the sum of the two
squares, so second Betti numbers add and a gluing of negative definite bordisms is negative
definite.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.bijective_restrict_pieces`: the classes of a gluing.
* `FurtherProofs.DInvariant.FloerAnalysis.finrank_eq_add_of_isGluing`: second Betti numbers add.
* `FurtherProofs.DInvariant.FloerAnalysis.exists_isCupSquare_pieces`: squares add.
* `FurtherProofs.DInvariant.FloerAnalysis.isNegativeDefinite_of_isGluing`: definiteness of a
  gluing. -/

open scoped Manifold ContDiff

open Set Function AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology Module

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- The rational classes of degree two of a space, relative to nothing. -/
@[reducible] private def H (U : Type) [TopologicalSpace U] := relativeCohomology ℚ U ℚ (∅ : Set U) 2

/-- Pull-back of absolute classes. -/
@[reducible] private def res {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (f : C(U, V)) :
    H V →ₗ[ℚ] H U :=
  relativeCohomology.map ℚ ℚ 2 f (mapsTo_empty _ _)

/-- Without absolute classes in a degree there are none relative to the empty set. -/
private theorem subsingleton_empty {U : Type} [TopologicalSpace U]
    (h : Subsingleton (singularCohomologyB ℚ U ℚ 2)) : Subsingleton (H U) :=
  (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).1.subsingleton

/-- A class relative to a set restricts to zero along a map into the set. -/
private theorem res_map_id_eq_zero {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {S : Set V} (f : C(U, V)) (hf : ∀ x, f x ∈ S) (d : relativeCohomology ℚ V ℚ S 2) :
    res f (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id V) (mapsTo_empty _ _) d) = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
  show singularCochainMap ℚ ℚ 2 f (singularCochainMap ℚ ℚ 2 (ContinuousMap.id V) φ.1) = 0
  rw [singularCochainMap_id, LinearMap.id_apply]
  funext σ
  exact mem_relativeCochains_iff_forall.1 φ.2.1 _ fun t => by
    rw [toMap_toSSet_map]
    exact hf _

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- The boundary of a bordism between manifolds without classes of degree two has none. -/
private theorem subsingleton_boundaryMap (hA : Subsingleton (singularCohomologyB ℚ A.carrier ℚ 2))
    (hC : Subsingleton (singularCohomologyB ℚ C.carrier ℚ 2)) :
    Subsingleton (H (A.carrier ⊕ C.carrier)) :=
  subsingleton_empty <| subsingleton_of_forall_eq 0 fun a =>
    singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℚ ℚ 2 a
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)

section Seam

variable (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
  (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier)

include h hB

/-- The classes relative to the second piece are those of the first. -/
private theorem bijective_restrict_left :
    Bijective fun d : relativeCohomology ℚ W.carrier ℚ (range j₂) 2 =>
      res ⟨j₁, h.continuous_left⟩
        (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) d) := by
  have hm : MapsTo (⟨j₁, h.continuous_left⟩ : C(W₁.carrier, W.carrier)) (range W₁.outEnd)
      (range j₂) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y).symm⟩
  let e : B.carrier ≃ₜ ↥(range W₁.outEnd) :=
    W₁.isClosedEmbedding_outCollar_zero.isEmbedding.toHomeomorph
  have := hB.subsingleton_singularCohomologyB_one
  have := hB.subsingleton_singularCohomologyB_two B.orientation
  have : Subsingleton (singularCohomologyB ℚ ↥(range W₁.outEnd) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 e.toHomotopyEquiv).toEquiv.subsingleton
  have : Subsingleton (singularCohomologyB ℚ ↥(range W₁.outEnd) ℚ (1 + 1)) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2 e.toHomotopyEquiv).toEquiv.subsingleton
  refine (Bijective.of_comp_iff' (relativeCohomology.forget_empty_bijective ℚ ℚ
    (rfl : (∅ : Set W₁.carrier) = ∅) 2) _).1 ?_
  have hbij := (relativeCohomology.forget_bijective_of_subsingleton ℚ ℚ (X := W₁.carrier)
    (S := range W₁.outEnd) (n := 1)).comp (h.bijective_relativeCohomology_left ℚ 2 hm)
  convert hbij using 1
  funext d
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  rfl

/-- The classes relative to the first piece are those of the second. -/
private theorem bijective_restrict_right :
    Bijective fun d : relativeCohomology ℚ W.carrier ℚ (range j₁) 2 =>
      res ⟨j₂, h.continuous_right⟩
        (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) d) := by
  have hm : MapsTo (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, W.carrier)) (range W₂.inEnd)
      (range j₁) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y⟩
  let e : B.carrier ≃ₜ ↥(range W₂.inEnd) :=
    W₂.isClosedEmbedding_inCollar_zero.isEmbedding.toHomeomorph
  have := hB.subsingleton_singularCohomologyB_one
  have := hB.subsingleton_singularCohomologyB_two B.orientation
  have : Subsingleton (singularCohomologyB ℚ ↥(range W₂.inEnd) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 e.toHomotopyEquiv).toEquiv.subsingleton
  have : Subsingleton (singularCohomologyB ℚ ↥(range W₂.inEnd) ℚ (1 + 1)) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2 e.toHomotopyEquiv).toEquiv.subsingleton
  refine (Bijective.of_comp_iff' (relativeCohomology.forget_empty_bijective ℚ ℚ
    (rfl : (∅ : Set W₂.carrier) = ∅) 2) _).1 ?_
  have hbij := (relativeCohomology.forget_bijective_of_subsingleton ℚ ℚ (X := W₂.carrier)
    (S := range W₂.inEnd) (n := 1)).comp (h.bijective_relativeCohomology_right ℚ 2 hm)
  convert hbij using 1
  funext d
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  rfl

/-- **The classes of a gluing**: when the ends and the seam are rational homology spheres, the
rational classes of degree two of a gluing are the pairs of those of its pieces. -/
theorem bijective_restrict_pieces (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier) :
    Bijective ((relativeCohomology.map ℚ ℚ 2 (⟨j₁, h.continuous_left⟩ : C(_, W.carrier))
      (mapsTo_empty _ (∅ : Set W.carrier))).prod
      (relativeCohomology.map ℚ ℚ 2 (⟨j₂, h.continuous_right⟩ : C(_, W.carrier))
        (mapsTo_empty _ (∅ : Set W.carrier)))) := by
  have hd : Disjoint (range W.inEnd) (range j₂) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨w, hw⟩
    rw [← DFunLike.congr_fun h.comp_inEnd_eq x] at hw
    obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hw.symm
    exact disjoint_left.1 W₁.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩
  have := subsingleton_empty (hA.subsingleton_singularCohomologyB_two A.orientation)
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun a => ?_⟩
  · obtain ⟨hc₁, hc₂⟩ := Prod.ext_iff.1 hc
    obtain ⟨d, hd'⟩ := relativeCohomology.exists_map_id_eq_of_map_eq_zero ℚ 2 W.inEnd
      ⟨j₂, h.continuous_right⟩ W.isClosedEmbedding_inCollar_zero
      (h.continuous_right.isClosedEmbedding h.injective_right) hd c (Subsingleton.elim _ _) hc₂
    have hd₂ : MapsTo (ContinuousMap.id W.carrier) (range j₂)
        (range W.inEnd ∪ range (⟨j₂, h.continuous_right⟩ : C(_, W.carrier))) :=
      fun _ hx => Or.inr hx
    have e : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _)
        (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) hd₂ d) = c := by
      rw [← hd']
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
      rfl
    have h0 : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) hd₂ d = 0 :=
      (bijective_restrict_left h hB).1 (show res _ _ = res _ _ by rw [e, map_zero, map_zero]; exact hc₁)
    rw [← e, h0, map_zero]
  · obtain ⟨d₁, hd₁⟩ := (bijective_restrict_left h hB).2 a.1
    obtain ⟨d₂, hd₂⟩ := (bijective_restrict_right h hB).2 a.2
    refine ⟨relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) d₁ +
      relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) d₂, Prod.ext ?_ ?_⟩
    · show res ⟨j₁, h.continuous_left⟩ _ = a.1
      rw [map_add, res_map_id_eq_zero ⟨j₁, h.continuous_left⟩ mem_range_self d₂, add_zero]
      exact hd₁
    · show res ⟨j₂, h.continuous_right⟩ _ = a.2
      rw [map_add, res_map_id_eq_zero ⟨j₂, h.continuous_right⟩ mem_range_self d₁, zero_add]
      exact hd₂

/-- **Second Betti numbers add** in a gluing along rational homology spheres. -/
theorem finrank_eq_add_of_isGluing (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier) :
    finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) =
      finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2) +
        finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) := by
  have hfin : ∀ (U : Type) [TopologicalSpace U] [T2Space U] [CompactSpace U]
      [ChartedSpace (EuclideanHalfSpace 4) U], Module.Finite ℚ (H U) ∧
        finrank ℤ (singularCohomologyB ℤ U ℤ 2) = finrank ℚ (H U) := fun U _ _ _ _ => by
    let e := LinearEquiv.ofBijective _
      (relativeCohomology.forget_empty_bijective ℚ ℚ (rfl : (∅ : Set U) = ∅) 2)
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) U
    have := hN.finite_singularCohomologyB_rat 2
    exact ⟨Module.Finite.equiv e.symm,
      (finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) U 1).trans e.finrank_eq.symm⟩
  have := (hfin W₁.carrier).1
  have := (hfin W₂.carrier).1
  rw [(hfin W.carrier).2, (hfin W₁.carrier).2, (hfin W₂.carrier).2,
    (LinearEquiv.ofBijective _ (bijective_restrict_pieces h hB hA)).finrank_eq, finrank_prod]

/-- **Squares add**: every rational class of a gluing along rational homology spheres has a
square, the sum of squares of its restrictions. -/
theorem exists_isCupSquare_pieces (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hC : Manifold3.IsRationalHomologySphere (𝓡 3) C.carrier)
    (c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2) :
    ∃ q₁ q₂, IsCupSquare W.orientation c (q₁ + q₂) ∧
      IsCupSquare W₁.orientation (relativeCohomology.map ℚ ℚ 2
        (⟨j₁, h.continuous_left⟩ : C(_, W.carrier)) (mapsTo_empty _ (∅ : Set W.carrier)) c) q₁ ∧
      IsCupSquare W₂.orientation (relativeCohomology.map ℚ ℚ 2
        (⟨j₂, h.continuous_right⟩ : C(_, W.carrier)) (mapsTo_empty _ (∅ : Set W.carrier)) c) q₂ := by
  let f₁ : C(W₁.carrier, W.carrier) := ⟨j₁, h.continuous_left⟩
  let f₂ : C(W₂.carrier, W.carrier) := ⟨j₂, h.continuous_right⟩
  let seam : C(B.carrier, W.carrier) := f₁.comp W₁.outEnd
  let ends : C(A.carrier ⊕ C.carrier, W.carrier) := ⟨W.boundaryMap, W.continuous_boundaryMap⟩
  have := subsingleton_empty (hB.subsingleton_singularCohomologyB_two B.orientation)
  have := subsingleton_boundaryMap (A := A) (C := C)
    (hA.subsingleton_singularCohomologyB_two A.orientation)
    (hC.subsingleton_singularCohomologyB_two C.orientation)
  have hbd : (range ends) = (𝓡∂ 4).boundary W.carrier := W.range_boundaryMap
  have hd : Disjoint (range ends) (range seam) := by
    rw [hbd, disjoint_right]
    rintro _ ⟨y, rfl⟩
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.isInteriorPoint_seam y)
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_eq_zero ℚ 2 ends seam
    (W.continuous_boundaryMap.isClosedEmbedding W.injective_boundaryMap)
    ((h.continuous_left.isClosedEmbedding h.injective_left).comp
      W₁.isClosedEmbedding_outCollar_zero) hd c (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hm₁ : MapsTo f₁ ((𝓡∂ 4).boundary W₁.carrier) (range ends ∪ range seam) := by
    rw [boundary_eq_range_ends]
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨.inl x, (DFunLike.congr_fun h.comp_inEnd_eq x).symm⟩
    · exact Or.inr ⟨y, rfl⟩
  have hm₂ : MapsTo f₂ ((𝓡∂ 4).boundary W₂.carrier) (range ends ∪ range seam) := by
    rw [boundary_eq_range_ends]
    rintro _ (⟨y, rfl⟩ | ⟨z, rfl⟩)
    · exact Or.inr ⟨y, DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y⟩
    · exact Or.inl ⟨.inr z, (DFunLike.congr_fun h.comp_outEnd_eq z).symm⟩
  have hid : MapsTo (ContinuousMap.id W.carrier) ((𝓡∂ 4).boundary W.carrier) (range ends ∪ range seam) :=
    fun _ hx => Or.inl (hbd.ge hx)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  obtain ⟨w₁, w₂, hw₁, hw₂, hz⟩ := exists_isFundamentalCycle_pieces h
  refine ⟨_, _, ⟨_, relativeCocycleMap ℚ ℚ 2 (ContinuousMap.id _) hid φ, hz, ?_, ?_⟩,
    ⟨w₁, relativeCocycleMap ℚ ℚ 2 f₁ hm₁ φ, hw₁, ?_, rfl⟩,
    ⟨w₂, relativeCocycleMap ℚ ℚ 2 f₂ hm₂ φ, hw₂, ?_, rfl⟩⟩
  · rfl
  · show _ = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
      (singularCochainMap ℚ ℚ 2 (ContinuousMap.id _) φ.1)
      (singularCochainMap ℚ ℚ 2 (ContinuousMap.id _) φ.1))
      (singularChainPush (2 + 2) f₁ w₁ + singularChainPush (2 + 2) f₂ w₂)
    rw [singularCochainMap_id, LinearMap.id_apply, map_add,
      ← linearCombination_singularCochainMap_eq (R := ℚ),
      ← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCup,
      singularCochainMap_cochainCup]
    rfl
  · rfl
  · rfl

/-- **A gluing of negative definite bordisms along rational homology spheres is negative
definite.** -/
theorem isNegativeDefinite_of_isGluing
    (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hC : Manifold3.IsRationalHomologySphere (𝓡 3) C.carrier)
    (h₁ : IsNegativeDefinite W₁.orientation) (h₂ : IsNegativeDefinite W₂.orientation) :
    IsNegativeDefinite W.orientation := by
  refine ⟨W.exists_isFundamentalCycle, fun a ha q hq => ?_⟩
  have hbij := isRelativeRestrictionBijective_bordism W hA hC
  obtain ⟨q₁, q₂, hW, hq₁, hq₂⟩ := exists_isCupSquare_pieces h hB hA hC
    (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) a)
  rw [hq.unique hbij hW]
  rcases (add_nonpos (hq₁.nonpos h₁) (hq₂.nonpos h₂)).lt_or_eq with hlt | heq
  · exact hlt
  · obtain ⟨e₁, e₂⟩ : q₁ = 0 ∧ q₂ = 0 := by
      constructor <;> linarith [hq₁.nonpos h₁, hq₂.nonpos h₂]
    have h0 := (bijective_restrict_pieces h hB hA).1
      (a₁ := relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id _) (mapsTo_empty _ _) a) (a₂ := 0)
      ((Prod.ext (hq₁.class_eq_zero h₁ e₁) (hq₂.class_eq_zero h₂ e₂)).trans (map_zero _).symm)
    refine absurd (hbij.1 ?_) ha
    rw [map_zero, ← forget_map_id_empty, h0, map_zero]

end Seam

end FurtherProofs.DInvariant.FloerAnalysis

end
