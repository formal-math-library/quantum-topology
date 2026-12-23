import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.ClosedParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.Fullness
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Exists
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Total
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Objects
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.SpectralObject

/-!
# The complex with given pieces for all levels of several letters

For all levels of several letters let constructible complexes of `ℓ`-adic systems on a quotient
stack be given, with maps between the corresponding complexes on the charts that change the level of
one letter. On an open part of every closed substack, let the restrictions `i^*` of all pieces lie
in degrees that are at most those of their restrictions `i^!`. Then the pieces are the graded pieces
of a constructible complex with a filtration. One of the two restrictions of this complex to the
closed substack of a letter vanishes, if it takes the maps of this letter to exact sequences.

## Main definition

* `FurtherNotions.WebsterWilliamson.IsExactOnStrata c b f`: the conditions on the strata.

## Main result

* `FurtherNotions.WebsterWilliamson.exists_isGradedComplex_letters`
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack Charts
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- There are no maps of negative degree between two complexes, if on an open part of every closed
substack the restriction `i^*` of the first one lies in degrees at most `e` and the restriction
`i^!` of the second one in degrees at least `e`, for some `e`. -/
theorem shift_eq_zero_of_forall_closedPart (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    {X Y : Plus (Charts.WeilSheaf S F R)} (h : ∀ U : OpenPart S, U.1 ≠ ⊤ →
      ∃ (V : OpenPart S) (e : ℤ), ¬ V.1 ≤ U.1 ∧
        (∀ j > e, IsZero ((closedCohomology F R U V false j).obj X)) ∧
        ∀ j < e, IsZero ((closedCohomology F R U V true j).obj Y)) {n : ℤ} (hn : n < 0)
    (f : X ⟶ Y⟦n⟧) : f = 0 := by
  refine eq_zero_of_forall_closedPart hS (fun U hU ↦ ?_) f
  obtain ⟨V, e, hV, hX, hY⟩ := h U hU
  refine ⟨V, e, hV, hX, fun j hj ↦ ?_⟩
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  let H := closedPart F R U true ⋙ Plus.homologyFunctor _ 0
  exact (hY (n + j) (by lia)).of_iso ((Charts.restriction F R V).mapIso
    ((H.shiftIso n j (n + j) rfl).app Y))

/-- The conditions on some complexes `X` and maps between them for several letters, stratum by
stratum. For any two of the complexes there is, on an open part of every closed substack, a degree
`e` such that the restriction `i^*` of the first one lies in degrees at most `e` and the restriction
`i^!` of the second one in degrees at least `e`; so there are no maps of negative degree, but there
may be maps of degree zero. In the complement of the open substack `c t` of a letter `t`, its maps
are exact for the restriction `i^!`, if `b t` is true, and else for `i^*`. -/
structure IsExactOnStrata {Λ : Type} {ι : Type*} {X : Λ → Plus (Charts.WeilSheaf S F R)}
    (c : ι → OpenPart S) (b : ι → Bool) (f : ι → ∀ I J, X I ⟶ X J) : Prop where
  degrees {U : OpenPart S} (hU : U.1 ≠ ⊤) (I J : Λ) : ∃ (V : OpenPart S) (e : ℤ), ¬ V.1 ≤ U.1 ∧
    (∀ j > e, IsZero ((closedCohomology F R U V false j).obj (X I))) ∧
    ∀ j < e, IsZero ((closedCohomology F R U V true j).obj (X J))
  exact (t : ι) {U : OpenPart S} (ht : (c t).1 ≤ U.1) (hU : U.1 ≠ ⊤) : ∃ V : OpenPart S,
    ¬ V.1 ≤ U.1 ∧ ∀ j, IsExactFamily (closedCohomology F R U V (b t) j) (f t)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {Λ : Type} [Fintype Λ] {X : Λ → Plus (Charts.WeilSheaf S F (IntegerRing E))}
  {L : Λ → (Adic.constructibleComplex S F E).FullSubcategory}
  (e : ∀ I, (toSystem S F _).mapDerivedPlus.obj (X I) ≅ (adicι S F E).mapDerivedPlus.obj (L I).obj)
  {ι : Type*} [Fintype ι] [LinearOrder ι] {ε : ι → ℤˣ} {l : Λ → ι → ℤ} {f : ι → ∀ I J, X I ⟶ X J}

/-- **The complex with given pieces** for all levels of several letters. -/
theorem exists_isGradedComplex_letters (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hl : Function.Injective l) (hf : IsLetterFamily ε l f) {c : ι → OpenPart S} {b : ι → Bool}
    (h : IsExactOnStrata c b f) :
    ∃ (g : ι → ∀ I J, L I ⟶ L J) (hg : IsLetterFamily ε l g)
      (A : (Adic.constructibleComplex S F E).FullSubcategory),
      (∀ t I J, (adicι S F E).mapDerivedPlus.map (g t I J).hom =
        (e I).inv ≫ (toSystem S F _).mapDerivedPlus.map (f t I J) ≫ (e J).hom) ∧
      IsGradedComplex A (totalComplex hg.letterSum_eq_zero hg.sum_letterSum_comp) ∧
      ∀ t, (b t = true → IsZero ((Adic.closedSupport F E (c t)).obj A.obj)) ∧
        (b t = false → IsZero ((Adic.closedRestriction F E (c t)).obj A.obj)) := by
  let P := Adic.constructibleComplex S F E
  let H := (adicι S F E).mapDerivedPlus
  let G := P.ι ⋙ H
  let T := (toSystem S F (IntegerRing E)).mapDerivedPlus
  obtain ⟨T', _, _, _, ⟨i⟩, ⟨i'⟩⟩ := SpectralObject.exists_triangulated_inverse T
  have hQ (I J : Λ) {n : ℤ} :=
    bijective_map_adicι hS (e I) (e J) (fun U hU ↦ h.degrees hU I J) (n := n)
  -- maps between the pieces
  have hG (I J : Λ) : Function.Bijective fun f : L I ⟶ L J ↦ G.map f := by
    let s := (shiftFunctorZero (Plus (Adic.ModuleSystem S F E)) ℤ).app (L J).obj
    refine ⟨fun f g hfg ↦ P.hom_ext ((cancel_mono s.inv).1 ((hQ I J le_rfl).1 ?_)), fun f ↦ ?_⟩
    · exact (H.map_comp _ _).trans ((congrArg (· ≫ _) hfg).trans (H.map_comp _ _).symm)
    · obtain ⟨f', hf'⟩ := (hQ I J le_rfl).2 (f ≫ H.map s.inv)
      refine ⟨ObjectProperty.homMk (f' ≫ s.hom),
        (H.map_comp _ _).trans ((congrArg (· ≫ _) hf').trans ?_)⟩
      rw [Category.assoc, ← H.map_comp, Iso.inv_hom_id, H.map_id]
      exact Category.comp_id _
  have hG' (I J : Λ) {n : ℤ} (hn : n < 0) (f : L I ⟶ (L J)⟦n⟧) : f = 0 := by
    let j := (T.commShiftIso n).app (X J) ≪≫ (shiftFunctor _ n).mapIso (e J) ≪≫
      ((H.commShiftIso n).app (L J).obj).symm ≪≫ H.mapIso ((P.ι.commShiftIso n).app (L J)).symm
    obtain ⟨x, hx⟩ := T.map_surjective ((e I).hom ≫ H.map f.hom ≫ j.inv)
    rw [shift_eq_zero_of_forall_closedPart hS (fun U hU ↦ h.degrees hU I J) hn x, T.map_zero,
      eq_comm, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at hx
    let s := (P.ι.commShiftIso n).app (L J)
    refine P.hom_ext ((cancel_mono s.hom).1 (((hQ I J hn.le).1 ?_).trans zero_comp.symm))
    exact (H.map_comp _ _).trans
      (((congrArg (· ≫ _) hx).trans zero_comp).trans (H.map_zero _ _).symm)
  choose g hg using fun t I J ↦ (hG I J).2 ((e I).inv ≫ T.map (f t I J) ≫ (e J).hom)
  have hg' : IsLetterFamily ε l g := .of_map G (fun I J ↦ (hG I J).1) (by
    simpa only [hg] using hf.map T e)
  obtain ⟨A, hA⟩ : ∃ A, IsGradedComplex A
      (totalComplex hg'.letterSum_eq_zero hg'.sum_letterSum_comp) := by
    let deg (I : Λ) : ℤ := ∑ t, ε t * l I t
    obtain ⟨a, ha⟩ := (Set.finite_range deg).bddBelow
    obtain ⟨b, hb⟩ := (Set.finite_range deg).bddAbove
    refine exists_isGradedComplex (a := a) (b := b + 1) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      fun p q hpq n hn f ↦ ?_
    · exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun I ↦
        (hp.not_ge (ha ⟨I.1, I.2⟩)).elim)
    · exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun I ↦
        (((hb ⟨I.1, I.2⟩).trans_lt (Int.lt_succ b)).not_ge hp).elim)
    · refine biproduct.hom_ext' _ _ fun I ↦ (eq_sum_map_biproduct (shiftFunctor _ n) _ _).trans
        ((Finset.sum_eq_zero fun J _ ↦ ?_).trans comp_zero.symm)
      exact (congrArg (· ≫ _) (hG' I J hn _)).trans zero_comp
  refine ⟨g, hg', A, hg, hA, fun t ↦ ?_⟩
  have key : IsZero ((closedPart F _ (c t) (b t)).obj ((G ⋙ T').obj A)) := by
    refine isZero_closedPart_of_forall hS (hA.map (G ⋙ T')) fun U hU hU' ↦ ?_
    obtain ⟨V, hV, h⟩ := h.exact t hU hU'
    refine ⟨V, hV, fun j ↦ ?_⟩
    let Q := closedCohomology F (IntegerRing E) U V (b t) j
    let α (I : Λ) : X I ≅ T'.obj (G.obj (L I)) := i'.symm.app (X I) ≪≫ T'.mapIso (e I)
    have hα (I J : Λ) : f t I J ≫ (α J).hom = (α I).hom ≫ T'.map (G.map (g t I J)) := by
      simp only [hg, α, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← T'.map_comp,
        Iso.hom_inv_id_assoc, Iso.app_hom, Iso.symm_hom]
      rw [T'.map_comp]
      exact i'.inv.naturality_assoc (f t I J) _
    exact hg'.acyclic (H := (G ⋙ T') ⋙ Q) hl ((h j).of_iso (fun I ↦ Q.mapIso (α I)) fun I J ↦
      (Q.map_comp _ _).symm.trans ((congrArg Q.map (hα I J)).trans (Q.map_comp _ _)))
  exact ⟨fun hb ↦ (isZero_closedSupport_iff (c t) (i.app (G.obj A))).2 (hb ▸ key),
    fun hb ↦ (isZero_closedRestriction_iff (c t) (i.app (G.obj A))).2 (hb ▸ key)⟩

end FurtherNotions.WebsterWilliamson
