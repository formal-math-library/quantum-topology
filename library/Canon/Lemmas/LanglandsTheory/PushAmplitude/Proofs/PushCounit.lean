import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibre
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushSupport

/-!
# Modifications away from the support of a crystal

Let a proper map be an isomorphism over an immersed piece of its target and let a crystal on the
target be zero at the field points off that piece.  Pushing the pullback of the crystal gives the
crystal back: on the piece this is base change, and off it both sides have no values at field
points, so the cone of the comparison is zero at all field points.

## Main results

* `LanglandsTheory.isUniversalArrowTo_id_of_isPullback`: the identity of the pullback is universal.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  AlgebraicGeometry InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

/-- A universal arrow to the identity functor is invertible. -/
theorem isIso_of_isUniversalArrowTo_id {C : Type*} [Category* C] {G : C ⥤ C} (e : G = 𝟭 C)
    {M N : C} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) : IsIso η := by
  subst e
  obtain ⟨φ, hφ⟩ := (hη M).2 (𝟙 M)
  exact ⟨φ, hφ, (hη N).1 (by simp [reassoc_of% hφ])⟩

/-- A map with a section of the same universal property is invertible, so the section is
universal. -/
theorem isUniversalArrowTo_id_of_isIso {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {P N : D} {σ : G.obj N ⟶ G.obj P} (hσ : G.IsUniversalArrowTo σ) (c : P ⟶ N) [IsIso c]
    (hc : σ ≫ G.map c = 𝟙 _) : G.IsUniversalArrowTo (𝟙 (G.obj N)) :=
  hc ▸ (Functor.IsUniversalArrowTo.postcomp_iff c σ).2 hσ

variable {k : Type u} [Field k] [CharZero k]

/-- The reduced components of a field algebra are its field of components. -/
theorem nonempty_iso_reducedComponents_of_isFieldAlgebra
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R) :
    Nonempty (CommAlgCat.of k R.1.zeroHomology ≅ reducedComponents R) := by
  obtain ⟨e, -⟩ := exists_zeroHomology_reducedComponents R
  have hnil : nilradical R.1.zeroHomology = ⊥ := by
    have : _root_.IsReduced R.1.zeroHomology :=
      @isReduced_of_noZeroDivisors _ _ hR.1.isDomain.to_noZeroDivisors
    exact nilradical_eq_zero _
  exact ⟨CommAlgCat.isoMk ((AlgEquiv.quotientBot k _).symm.trans
    ((Ideal.quotientEquivAlgOfEq k hnil.symm).trans e))⟩

/-- Where the pullback of a sheaf is zero, so are its values at the images of dg points. -/
theorem forall_homologyVanishes_of_isZero_sheafPullback {Y Z : Prestack k} (f : Y ⟶ Z)
    (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (h : IsZero ((sheafPullback f).obj (SSet.hoObj F : qcohHo.obj (op Z))))
    (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∀ a, ((valueTuple Z F ((dgPointsMap f).app _ z)).obj a).toDGModule.HomologyVanishes n :=
  have := quasicategory_dgAlgebra k
  valueTuple_pullback f F z ▸ (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh _)
    (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange _).2.2 ((underlyingPullback f).app _ F)).1 h z n

/-- A field point whose image meets an immersed piece comes from a dg point of the piece. -/
theorem exists_dgPoint_over_of_mem_range {Z X : Over (Spec (CommRingCat.of k))}
    (ι : Z ⟶ X) [IsImmersion ι.left] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R) {p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra ((schemeDeRham k).obj X)).app _ p = algebraVertex R)
    {x : X.left} (hx : x ∈ ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt
      (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)) p))
    (hxZ : x ∈ Set.range ι.left) :
    ∃ z, (dgPointsMap ((schemeDeRham k).map ι)).app _ z = p := by
  obtain ⟨ε⟩ := nonempty_iso_reducedComponents_of_isFieldAlgebra hR
  obtain ⟨y, z, -, rfl⟩ := exists_schemePoint_over ε hp
  rw [pointRange_classicalPointAt_dgPointsMap] at hx
  obtain ⟨v, -, rfl⟩ := hx
  let _ : Field R.1.zeroHomology := hR.1.toField
  have : AlgebraicGeometry.IsReduced
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R.1.zeroHomology))).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R.1.zeroHomology)))
  have : Subsingleton (PrimeSpectrum R.1.zeroHomology) := inferInstance
  obtain ⟨g, rfl⟩ := exists_lift_over_of_range_subset ι y (by
    rintro _ ⟨w, rfl⟩
    rwa [show w = v from Subsingleton.elim (α := PrimeSpectrum R.1.zeroHomology) w v])
  exact ⟨(dgPointsMap ((schemeDeRham k).map g)).app _ z, by
    rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, ← Functor.map_comp]⟩

/-- **A crystal zero on an immersed piece and at the field points off it is zero.** -/
theorem isZero_of_vanishesOff_of_isZero_pullback {Z X : Over (Spec (CommRingCat.of k))}
    (ι : Z ⟶ X) [IsImmersion ι.left] [LocallyOfFiniteType X.hom]
    {K : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hoff : vanishesOff X (Set.range ι.left) K)
    (hon : IsZero ((sheafPullback ((schemeDeRham k).map ι)).obj K)) : IsZero K := by
  have := quasicategory_dgAlgebra k
  refine isZero_of_forall_fieldBound (k := k) (X := X) K ?_
  intro m R p hp hR n _
  let W := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  let zp : W.obj := ClassicalPrestack.classicalPointAt (X := W) p
  by_cases hT : ClosedSupport.pointRange zp ⊆ (Set.range ι.left)ᶜ
  · exact hoff R p hp hR hT n
  obtain ⟨x, hx, hxZ⟩ := Set.not_subset.1 hT
  obtain ⟨z, hz⟩ := exists_dgPoint_over_of_mem_range ι hR hp hx (not_not.1 hxZ)
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1})) = K :=
    SSet.Truncated.HomotopyCategory.mk_surjective K
  have hv := forall_homologyVanishes_of_isZero_sheafPullback ((schemeDeRham k).map ι) F hon z n
  exact hz ▸ hv

/-- **A modification over the complement of the support changes nothing.**  Let `π` be proper
and the base change of the identity of `U` along the immersion `i`.  For a crystal zero at the
field points outside `U` the identity of its pullback is universal. -/
theorem isUniversalArrowTo_id_of_isPullback {X' X : Over (Spec (CommRingCat.of k))} (π : X' ⟶ X)
    [IsProper π.left] (hX : IsSeparatedFiniteType X) {U : Scheme.{u}} (j : U ⟶ X'.left)
    (i : U ⟶ X.left) [IsImmersion i] (hpb : IsPullback j (𝟙 U) π.left i)
    (C : qcohHo.obj (op ((schemeDeRham k).obj X))) (hC : vanishesOff X (Set.range i) C) :
    (sheafPullback ((schemeDeRham k).map π)).IsUniversalArrowTo
      (𝟙 ((sheafPullback ((schemeDeRham k).map π)).obj C)) := by
  have := quasicategory_dgAlgebra k
  have := hX.2.1
  let Z : Over (Spec (CommRingCat.of k)) := Over.mk (i ≫ X.hom)
  let ι : Z ⟶ X := Over.homMk i rfl
  let j' : Z ⟶ X' := Over.homMk j (by
    show j ≫ X'.hom = i ≫ X.hom
    rw [← Over.w π, ← Category.assoc, hpb.w, Category.id_comp])
  have hw : j' ≫ π = ι := Over.OverMorphism.ext (hpb.w.trans (Category.id_comp i))
  have sq : IsPullback j' (𝟙 Z) π ι := IsPullback.of_map (Over.forget _)
    (hw.trans (Category.id_comp ι).symm) hpb
  have : IsImmersion ι.left := ‹IsImmersion i›
  obtain ⟨P, σ, hσ⟩ := exists_universalArrow_schemeDeRham_of_isProper π hX
    ((sheafPullback ((schemeDeRham k).map π)).obj C)
  obtain ⟨c, hc⟩ := (hσ C).2 (𝟙 _)
  suffices IsIso c from isUniversalArrowTo_id_of_isIso hσ c hc
  -- over the piece the comparison is invertible
  have h1 : IsIso ((sheafPullback ((schemeDeRham k).map j')).map
      ((sheafPullback ((schemeDeRham k).map π)).map c)) := by
    have := isIso_of_isUniversalArrowTo_id
      (G := sheafPullback ((schemeDeRham k).map (𝟙 Z)))
      (by rw [CategoryTheory.Functor.map_id, sheafPullback_id])
      (isKeptUniversal_schemeDeRham sq
        (isUniversallyLeftAdjointable_schemeDeRham_of_isProper π hX) hσ)
    have : IsIso ((sheafPullback ((schemeDeRham k).map j')).map σ) :=
      IsIso.of_isIso_comp_right _ (eqToHom (CategoryTheory.Functor.congr_obj
        (sheafPullback_square (show (schemeDeRham k).map j' ≫ (schemeDeRham k).map π =
          (schemeDeRham k).map (𝟙 Z) ≫ (schemeDeRham k).map ι by
            rw [← Functor.map_comp, ← Functor.map_comp, sq.w])) P))
    have h := congrArg (sheafPullback ((schemeDeRham k).map j')).map hc
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    rw [← IsIso.inv_eq_of_hom_inv_id h]
    infer_instance
  have hιc : IsIso ((sheafPullback ((schemeDeRham k).map ι)).map c) := by
    have e : sheafPullback ((schemeDeRham k).map ι) =
        sheafPullback ((schemeDeRham k).map π) ⋙ sheafPullback ((schemeDeRham k).map j') := by
      rw [← hw, Functor.map_comp, sheafPullback_comp]
    exact (NatIso.isIso_map_iff (eqToIso e) c).2 h1
  -- off the piece both crystals are zero
  have hP : vanishesOff X (Set.range i) P := fun R p hp hR hT =>
    vanishesOff_image_of_isProper π hX (i.isLocallyClosed_range.preimage π.left.continuous)
      (vanishesOff_sheafPullback π hC) hσ R p hp hR
      (pointsOver_mono _ _ (Set.compl_subset_compl.2 (Set.image_preimage_subset _ _)) hT)
  obtain ⟨hshift, hpre, hzero, hadd, htri, _, -, hexact, -, -, hψ⟩ :=
    exists_triangulated_qcohHo (k := k)
  let _ : ∀ T : Prestack k, HasShift (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := hshift
  let _ : ∀ T : Prestack k, Preadditive (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hpre
  have : ∀ T : Prestack k, HasZeroObject (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hzero
  have : ∀ (T : Prestack k) (n : ℤ),
      (shiftFunctor (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) n).Additive := hadd
  let _ : ∀ T : Prestack k, Pretriangulated (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := htri
  have := hexact ((schemeDeRham k).map ι)
  obtain ⟨φ, hdist⟩ := hψ ((schemeDeRham k).obj X)
  obtain ⟨K, g, δ, hT⟩ := distinguished_cocone_triangle c
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_vanishesOff_of_isZero_pullback ι ?_
    ((Triangle.isZero₃_iff_isIso₁ _
      ((sheafPullback ((schemeDeRham k).map ι)).map_distinguished _ hT)).2 hιc))
  intro R p hp hR hp' d a
  have key : ∀ (M : qcohHo.obj (op ((schemeDeRham k).obj X))) (n : ℤ),
      (∀ a, ((valueTuple _ M.as.as p).obj a).toDGModule.HomologyVanishes n) ↔
        IsZero ((valueHomologyGroup hp).obj (M⟦-n⟧)) := fun M n => by
    refine Iff.trans ?_ (isZero_valueHomology_shift_iff hp φ (isStableCategory_qcoh _) M _).symm
    rw [neg_neg, valueTuple_eq_pointValue hp M.as.as]
    exact ⟨fun h => h 0, fun h _ => h⟩
  have := isHomological_valueHomology hp φ (isStableCategory_qcoh _) hdist
  refine (key K d).2 ?_ a
  refine ((valueHomologyGroup hp).map_distinguished_exact _
    (Triangle.shift_distinguished _ (rot_of_distTriang _ hT) (-d))).isZero_of_both_zeros
    (((key C d).1 fun a => hC R p hp hR hp' d a).eq_of_src _ _)
    ((IsZero.of_iso ?_ ((valueHomologyGroup hp).mapIso
      ((shiftFunctorAdd' _ 1 (-d) (-(d - 1)) (by omega)).app P).symm)).eq_of_tgt _ _)
  exact (key P (d - 1)).1 fun a => hP R p hp hR hp' (d - 1) a

end LanglandsTheory

end
