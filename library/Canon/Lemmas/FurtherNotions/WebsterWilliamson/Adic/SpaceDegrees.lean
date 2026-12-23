import Canon.Lemmas.Supplements.WebsterWilliamson.PerverseExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedUnion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ShiftedExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Pieces

/-!
# Perverse constant sheaves on varieties

Let a variety be an open part of affine space, and let some functions on it be smooth coordinates.
Then the constant sheaf on the common zeros of some of them is perverse after a shift. This applies
to the closures of the strata on the stack of a closed braid.

## Main definitions

* `FurtherNotions.WebsterWilliamson.perverseDegrees`: the complexes on the charts of a quotient that are
  perverse on the variety.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_closedCohomology_coordinates`: semi-purity for the zeros of
  coordinates.
* `FurtherNotions.WebsterWilliamson.hasPerverseDegrees_coordinates`,
  `FurtherNotions.WebsterWilliamson.perverseDegrees_constant`: the constant sheaves.
* `FurtherNotions.WebsterWilliamson.isPerverse_shift_ofLattice`: the perverse complexes they give.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The values of the functions on an open part of affine space at a point with values in a field
have a transcendence degree of at most the dimension of the space. -/
theorem trdeg_range_le_natCard {k σ L : Type} [Field k] [Finite σ] {D : MvPolynomial σ k} [Field L]
    [Algebra k L] (f : Localization.Away D →ₐ[k] L) : Algebra.trdeg k f.range ≤ Nat.card σ := by
  let v (s : σ) : L := f (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X s))
  have key (p : MvPolynomial σ k) :
      f (algebraMap _ _ p) ∈ IntermediateField.adjoin k (Set.range v) := by
    have h : f.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Localization.Away D)) =
        MvPolynomial.aeval v := MvPolynomial.algHom_ext fun s ↦ by simp [v]
    have h' : f (algebraMap _ _ p) = MvPolynomial.aeval v p := congr($h p)
    rw [h']
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have h : f.range ≤ (IntermediateField.adjoin k (Set.range v)).toSubalgebra := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj (Submonoid.powers D) a
    have hs : f (algebraMap _ _ s.1) ≠ 0 :=
      ((IsLocalization.map_units (Localization.Away D) s).map f).ne_zero
    have h : f a = f (algebraMap _ _ p) / f (algebraMap _ _ s.1) := by
      rw [eq_div_iff hs, ← map_mul, hp]
    exact h ▸ (IntermediateField.adjoin k (Set.range v)).div_mem (key _) (key _)
  exact (trdeg_le_of_injective (Subalgebra.inclusion h) (Subalgebra.inclusion_injective h)).trans
    (trdeg_adjoin_range_le v)

section

variable {k : Type} [Field k] [Fintype k] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O] {σ : Type} [Finite σ] {D : MvPolynomial σ k}
  {x : T.Points (Localization.Away D)} (hx : ∀ (B : Type) [CommRing B] [Algebra k B]
    (y : T.Points B), ∃! f : Localization.Away D →ₐ[k] B, mapPoint f x = y)
  {ι : Type*} {b : ι → SemiInvariant T}
  (hb : ∀ (p : Chart T F) (S : Finset ι) (a : ι), a ∉ S → IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (b '' S)) ((b a).value p.point)))
  {q : Oˣ} (hq : (q : O) = Nat.card k) (u : Oˣ) (S : Finset ι)

include hx hb hq

/-- **Semi-purity for the zeros of coordinates.** The sections of the constant sheaf on the common
zeros of some coordinates with support in a closed subvariety of these zeros lie in degrees at least
twice the codimension. -/
theorem isZero_closedCohomology_coordinates {U : OpenPart T} {d : ℕ} (hd : Adic.IsComplementDim U d)
    (hS : ∀ a ∈ S, (b a).openPart.1 ≤ U.1) (V : OpenPart T) {j : ℤ}
    (hj : j < 2 * (Nat.card σ - d - S.card : ℤ)) :
    IsZero ((closedCohomology F O U V true j).obj ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) (b '' S)))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, S.card = r := ⟨_, rfl⟩
  let e := S.equivFinOfCardEq hr
  let c (i : Fin r) : SemiInvariant T := b (e.symm i).1
  have hc₀ : Set.range c = b '' S := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (e.symm i).2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e ⟨a, ha⟩, by simp [c]⟩
  have hc (p : Chart T F) (i : Fin r) : IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (∅ ∪ c '' Set.Iio i)) ((c i).value p.point)) := by
    have h := hb p ((Finset.Iio i).image fun j ↦ (e.symm j).1) (e.symm i).1 (by
      simp only [Finset.mem_image, Finset.mem_Iio, not_exists, not_and]
      exact fun j hj h ↦ hj.ne (e.symm.injective (Subtype.ext h)))
    have h' : b '' ((Finset.Iio i).image fun j ↦ (e.symm j).1 : Finset ι) = ∅ ∪ c '' Set.Iio i := by
      rw [Set.empty_union, Finset.coe_image, Finset.coe_Iio, ← Set.image_comp]
      rfl
    rwa [h'] at h
  let l := (List.ofFn c).reverse
  have hl : {f | f ∈ l} = Set.range c := Set.ext fun f ↦ by simp [l]
  obtain ⟨U₀, hU₀⟩ := exists_openPart {f | f ∈ l}
  have hU₀U : U₀.1 ≤ U.1 := fun A _ _ y hy ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ by
    by_contra h₀
    refine top_ne_bot (((hU₀ L _).1 (OpenPart.map f hy)).symm.trans (Ideal.span_eq_bot.2 ?_))
    rw [hl, hc₀]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    by_contra h
    exact h₀ (hS a ha _ _ _ (isUnit_iff_ne_zero.2 h))
  let X := (Plus.singleFunctor _ 0).obj
    (locallyConstantSheaf (S := T) F (adicQuotients ℓ O) (scalarAut _ ((q ^ r)⁻¹ * u)) ∅)
  obtain ⟨e₁⟩ := nonempty_closedPart_iso_foldr (F := F) (R := O) (U := U₀) (l := l)
    (fun p ↦ hU₀ p.ring p.point) (X⟦(0 : ℤ)⟧)
  obtain ⟨e₂⟩ := nonempty_foldr_closedPart_locallyConstantSheaf_iso (F := F) (ℓ := ℓ) hq (Z := ∅)
    (c := c) hc ((q ^ r)⁻¹ * u) 0
  rw [Set.empty_union, hc₀, mul_inv_cancel_left] at e₂
  obtain ⟨e₃⟩ := nonempty_closedPart_union_iso (U := U₀) (V := U) (W := U) hU₀U le_rfl
    (fun L _ _ y hy ↦ ⟨U, .inl rfl, hy⟩) X
  obtain ⟨e₄⟩ := nonempty_closedCohomology_shift_iso (U := U) (V := V) true
    ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf (S := T) F (adicQuotients ℓ O) (scalarAut _ u) (b '' S)))
    (by ring : (0 - 2 * r : ℤ) + (j + 2 * r) = j)
  refine (isZero_closedCohomology_of_trdeg_add_le hq ((q ^ r)⁻¹ * u) (n := Nat.card σ - d) hx
    (fun L _ _ f _ hf ↦ ?_) (j := j + 2 * r) ?_).of_iso (e₄.symm ≪≫
      (closedCohomology F O U V true (j + 2 * r)).mapIso ((e₁ ≪≫ e₂).symm ≪≫
        (Charts.closedPart F O U₀ true).mapIso ((shiftFunctorZero _ ℤ).app X)) ≪≫
          (Plus.homologyFunctor _ (j + 2 * r) ⋙ Charts.restriction F O V).mapIso e₃.symm)
  · have h₁ := trdeg_range_le hx hd hf
    have h₂ := trdeg_range_le_natCard f
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (h₂.trans_lt Cardinal.natCast_lt_aleph0)
    rw [hm] at h₁ h₂ ⊢
    norm_cast at h₁ h₂ ⊢
    lia
  · subst hr
    lia

/-- **The constant sheaves on the zeros of coordinates** are perverse after a shift, if these zeros
have the expected dimension. -/
theorem hasPerverseDegrees_coordinates (hdim : ∀ (U : OpenPart T) (d : ℕ),
      Adic.IsComplementDim U d → (∀ a ∈ S, (b a).openPart.1 ≤ U.1) → d + S.card ≤ Nat.card σ) :
    HasPerverseDegrees ℓ (((toSystem T F O).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) (b '' S))))⟦
        (Nat.card σ - S.card : ℤ)⟧) := by
  let K := (Plus.singleFunctor _ 0).obj
    (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) (b '' S))
  have h₀ {j : ℤ} (hj : j ≠ 0) : IsZero ((Plus.homologyFunctor _ j).obj K) :=
    isZero_homology ⟨(shiftFunctorZero _ ℤ).symm.app _⟩ (by simpa using hj)
  refine hasPerverseDegrees_shift_toSystem fun U d hU hd ↦ ?_
  by_cases hS : ∀ a ∈ S, (b a).openPart.1 ≤ U.1
  · obtain ⟨V, hV⟩ := exists_openPart_eq_top T
    have h := hdim U d hd hS
    exact ⟨V, fun h' ↦ hU.1 (top_le_iff.1 (hV ▸ h')), fun j hj ↦ isZero_restriction_closedPart_false
        ((Charts.restriction F O V).map_isZero (h₀ (by lia))),
      fun j hj ↦ isZero_closedCohomology_coordinates hx hb hq u S hd hS V (by lia)⟩
  · push Not at hS
    obtain ⟨a, ha, h⟩ := hS
    have h₁ (j : ℤ) : IsZero ((Charts.restriction F O (b a).openPart).obj
        ((Plus.homologyFunctor _ j).obj K)) := by
      obtain rfl | hj := eq_or_ne j 0
      · obtain ⟨e⟩ := nonempty_homology_iso (K := K)
          ⟨(shiftFunctorZero _ ℤ).symm.app _⟩ neg_zero.symm
        exact (isZero_restriction _ _ _ (Set.mem_image_of_mem b ha)).of_iso
          ((Charts.restriction F O _).mapIso e)
      · exact (Charts.restriction F O _).map_isZero (h₀ hj)
    exact ⟨_, h, fun j _ ↦ isZero_restriction_closedPart_false (h₁ j),
      fun j _ ↦ isZero_restriction_closedPart h₁ j⟩

end

/-- A property of the objects of a triangulated category passes to finite sums, if it passes to the
middle terms of distinguished triangles. -/
theorem prop_biproduct_of_isTriangulatedClosed₂ {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    {ι : Type} [Finite ι] {X : ι → C} [HasBiproduct X] (h : ∀ i, P (X i)) : P (⨁ X) := by
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
        (P.ext_of_isTriangulatedClosed₂ _ (Pretriangulated.binaryProductTriangle_distinguished _ _)
          (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))⟩
  have : P.IsClosedUnderFiniteProducts := .mk'
  exact P.prop_of_isLimit_fan (biproduct.isLimit _) h

section

variable {ℓ : ℕ} {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type}
  [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (ℓ S F R) in
/-- The complexes on the charts of the quotient of a variety that have the degrees of a perverse
complex on the variety. -/
def perverseDegrees : ObjectProperty (Plus (Charts.WeilSheaf S F R)) :=
  (HasPerverseDegrees ℓ).inverseImage ((inverseImage S.isSmooth_fromSpace R).mapDerivedPlus ⋙
    (toSystem S.spaceStack F R).mapDerivedPlus)

instance : (perverseDegrees ℓ S F R).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsClosedUnderIsomorphisms

instance : (perverseDegrees ℓ S F R).IsTriangulatedClosed₂ :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsTriangulatedClosed₂

instance : (perverseDegrees ℓ S F R).ContainsZero :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).ContainsZero

end

/-- A shift of a complex of `ℓ`-adic systems is perverse, if this shift of the complex on the charts
has the degrees of a perverse complex on the variety. -/
theorem isPerverse_shift_ofLattice [IsAlgClosure k F] [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {L : (Adic.constructibleComplex S F E).FullSubcategory}
    {K : Plus (Charts.WeilSheaf S F (IntegerRing E))}
    (e : Nonempty ((adicι _ F E).mapDerivedPlus.obj L.obj ≅ (toSystem _ F _).mapDerivedPlus.obj K))
    {d : ℤ} (hK : perverseDegrees ℓ S F (IntegerRing E) (K⟦d⟧)) :
    Adic.IsPerverse (((Adic.ofLattice _ F E).obj L)⟦d⟧) := by
  obtain ⟨e⟩ := e
  let T := (toSystem S F (IntegerRing E)).mapDerivedPlus
  let I := (adicι S F E).mapDerivedPlus
  exact Adic.IsPerverse.prop_of_iso (((Adic.ofLattice _ F E).commShiftIso d).app L)
    (isPerverse_ofLattice ((HasPerverseDegrees ℓ).prop_of_iso
      ((derivedSquare (inverseImageSystemIso F S.isSmooth_fromSpace _)).app _ ≪≫
        (Weil.inverseImage F S.isSmooth_fromSpace _).mapDerivedPlus.mapIso
          ((T.commShiftIso d).app K ≪≫ (shiftFunctor _ d).mapIso e.symm ≪≫
            (I.commShiftIso d).symm.app _ ≪≫ I.mapIso
              (((Adic.constructibleComplex _ F E).ι.commShiftIso d).symm.app L))) hK))

end

section

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

open braidStack PrimeSpectrum

/-- The dimension of a closed subspace on which the entries of the crossings in `S` vanish. -/
theorem add_card_le_of_isComplementDim {U : OpenPart (braidStack w k).spaceStack} {d : ℕ}
    (hd : Adic.IsComplementDim U d) {S : Finset (Fin w.length)}
    (hS : ∀ a ∈ S, ((letter w k a).pullback (braidStack w k).fromSpace).openPart.1 ≤ U.1) :
    d + S.card ≤ w.length * (n + 2) + n := by
  obtain ⟨I, hI⟩ := U.2 _ (universalPoint w k)
  rw [isComplementDim_iff (S := (braidStack w k).spaceStack) (x := universalPoint w k)
    (fun _ _ _ ↦ existsUnique_mapPoint) hI] at hd
  obtain ⟨v, hv, hdet⟩ := exists_eval (k := k) S
  have h := topologicalKrullDim_locus (A := CoordinateRing w k) hdet (fun a : S ↦ entryPlace a.1)
    Set.univ fun a ↦ iff_of_true ((hv a).2 a.2) trivial
  have h₁ : (fun a : S ↦ entryPlace a.1) '' Set.univ = entryPlace '' S := by
    ext
    simp
  rw [h₁, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_image_of_injective _ injective_entryPlace,
    Set.ncard_coe_finset, card_place] at h
  have h₂ : zeroLocus (I : Set (CoordinateRing w k)) ⊆ {P | ∀ a : S, algebraMap
      (MvPolynomial (Place w) k) _ (.X (entryPlace a.1)) ∈ P.asIdeal ↔ a ∈ Set.univ} := by
    refine fun P hP a ↦ iff_of_true ?_ trivial
    obtain ⟨L, _, _, g, hg⟩ := exists_ker_eq k P.asIdeal
    change coordinate k (entryPlace a.1) ∈ _
    rw [← entry_universalPoint, ← hg]
    by_contra h'
    refine (map_eq_top_iff_not_le_ker g.toRingHom I).1 ((hI L g).1 (hS a.1 a.2 L _ _ ?_))
      (hg ▸ hP)
    change IsUnit (entry a.1 (mapPoint (S := braidStack w k) g (universalPoint w k)))
    rw [entry_mapPoint]
    exact isUnit_iff_ne_zero.2 h'
  have h₃ := (Topology.IsEmbedding.inclusion h₂).isInducing.topologicalKrullDim_le.trans_eq h
  rw [hd] at h₃
  have h₄ : S.card ≤ w.length := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  have h₆ := Nat.le_mul_of_pos_right w.length (Nat.succ_pos (n + 1))
  have h₅ : d ≤ w.length * (n + 2) + n - S.card := by exact_mod_cast h₃
  lia

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ}

/-- The constant sheaves on the closures of the strata, in degree minus the dimension, have the
degrees of perverse complexes. -/
theorem perverseDegrees_constant (hq : (q : O) = Nat.card k) (S : Finset (Fin w.length)) (u : Oˣ) :
    perverseDegrees ℓ (braidStack w k) F O (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ O) (scalarAut _ u) (letter w k '' S)))⟦
        (w.length * (n + 2) + n - S.card : ℤ)⟧) := by
  let φ := (braidStack w k).fromSpace
  have hφ : φ.IsSmooth := (braidStack w k).isSmooth_fromSpace
  let b (a : Fin w.length) : SemiInvariant (braidStack w k).spaceStack := (letter w k a).pullback φ
  have hb (S : Finset (Fin w.length)) : b '' S = (fun c ↦ c.pullback φ) '' (letter w k '' S) :=
    Set.image_comp (fun c : SemiInvariant (braidStack w k) ↦ c.pullback φ) (letter w k) S
  have h := hasPerverseDegrees_coordinates (F := F) (ℓ := ℓ) (x := universalPoint w k)
    (T := (braidStack w k).spaceStack) (fun _ _ _ ↦ existsUnique_mapPoint) (b := b)
      (fun p S a ha ↦ by
        have h := braidStack.isSmoothCoordinate_letter ((chartMap hφ).obj p) S ha
        have h' : p.locusIdeal (b '' S) = ((chartMap hφ).obj p).locusIdeal (letter w k '' S) := by
          rw [hb]
          exact congrArg Ideal.span (Set.image_comp _ _ _).symm
        rw [h']
        exact h) hq u S fun U d hd hS ↦
          (add_card_le_of_isComplementDim hd hS).trans_eq card_place.symm
  have : IsIso (locallyConstantPullback (F := F) hφ (Z := letter w k '' S) (Z' := b '' S)
      (fun c hc ↦ hb S ▸ ⟨c, hc, rfl⟩) (adicQuotients ℓ O) (scalarAut _ u)) :=
    isIso_locallyConstantPullback _ _ _ (hb S).le
  rw [card_place, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h
  let G := (inverseImage (F := F) hφ O).mapDerivedPlus
  let T := (toSystem (braidStack w k).spaceStack F O).mapDerivedPlus
  exact (HasPerverseDegrees ℓ).prop_of_iso ((shiftFunctor _ _).mapIso (T.mapIso
    (((singlePlusIso (inverseImage hφ O)).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso
      (asIso (locallyConstantPullback hφ _ _ _))).symm)) ≪≫
        ((G ⋙ T).commShiftIso _).symm.app _) h

end

end FurtherNotions.WebsterWilliamson
