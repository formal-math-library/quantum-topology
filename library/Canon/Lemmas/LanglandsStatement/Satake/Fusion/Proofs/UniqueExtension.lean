import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Restrictions
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.PairSupports
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SeparatedPoints
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Immersions
import Canon.Lemmas.SatakeTheory.Existence.Strata.ClosedParts

/-!
# Intermediate extensions are unique

Let `S` be cut out in a prestack in groupoids, with complement `O`.  The maps between intermediate
extensions from `O` are those of their restrictions to `O`.  So each isomorphism over `O` extends to
exactly one, and intermediate extensions on the Grassmannian `Gr_{T,X²}` of a torus are determined
by what they are over pairs of different points of the curve.

See more: Beilinson, Bernstein and Deligne, *Faisceaux pervers*, 1.4.24.

## Main results

* `LanglandsStatement.IsIntermediateExtensionFrom.bijective_hoPullback_map`
* `LanglandsStatement.IsIntermediateExtensionFrom.existsUnique_mapIso_eq`
* `LanglandsStatement.IsIntermediateExtensionFrom.existsUnique_mapIso_separatedι_eq`
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory SatakeTheory.MainEquivalence
open AlgebraicGeometry (IsSeparated LocallyOfFiniteType QuasiCompact Spec)
open AlgebraicGeometry.BeilinsonDrinfeld (Point coord_comp power property_power_hom separatedι)
open DerivedGeometry.ClosedSupport (pointRange_subset)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut cutOut_pointsLandingIn locusPoints locusPoints_of_hom
  pointsLandingIn)
open SatakeTheory (CoversLocus StableHomotopy HasChartBound HoCrystals hasChartBound_of_pullback
  hasChartBound_iff_of_isSuspension mem_perverseCoconnective_iff_hasChartBound)
open SatakeTheory.OneLabel (ZeroOver)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

section CutOut

variable {Y E : ClassicalPrestack k} {S O : Set Y.obj} (h : CutOut Y S O)

include h

/-- **The part over a cut-out locus** has the bounds of the crystal on the charts there. -/
theorem hasChartBound_part {s : ℤ} {A N C : StableHomotopy (isStableCategory_qcoh Y.deRham)}
    {t : A ⟶ N} {g : N ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk t g δ ∈ distTriang _)
    (hA : ZeroOver O A) (hC : ZeroOver S C)
    (hN : ∀ d y, IsSmoothQuasiFiniteChart Y d y → deRhamPointObject Y y ∈ S →
      ∀ n : ℤ, s - d < n → ValueVanishes Y N.as.as y n) : HasChartBound Y s A.as.as := by
  let ι := Y.restrictPointsι (locusPoints S) locusPoints_of_hom
  let F := StableHomotopy.map (isStableCategory_qcoh Y.deRham)
    (isStableCategory_qcoh (Y.restrictPoints (locusPoints S) locusPoints_of_hom).deRham)
    (underlyingPullback (deRhamMap ι))
  obtain ⟨hs, ht⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh (Y.restrictPoints (locusPoints S) locusPoints_of_hom).deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap ι))
  let _ : F.CommShift ℤ := hs
  have : F.IsTriangulated := ht
  have : IsIso (F.map t) := (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).1
    ((isZero_locus_iff h.mem_of_hom).2 hC)
  let e : F.obj A ≅ F.obj N := asIso (F.map t)
  exact hasChartBound_of_pullback ι h (coversLocus_locusPoints h)
    (SatakeTheory.OneLabel.mem_zeroCrystals_iff.2 hA) (HasChartBound.of_retract (fun d y hy n hn =>
      (valueVanishes_dmodPullback_iff ι N.as.as y n).2 (hN d _
        ((isSmoothQuasiFiniteChart_restrictPointsι_iff y).2 hy) ((classicalPointAt y).property _
          (𝟙 _) (Kashiwara.isReduced_obj_classicalPointAt y)) n hn)) (.ofIso e))

variable {Z : Set Y.obj}
  (hS : ∀ b ∈ S, Nonempty (Y.p.obj b ≅ CommAlgCat.of k k) → ∃ c ∈ Z, Nonempty (b ≅ c))
  {Φ : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hΦ : CoversLocus Φ O)
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))
  {M N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}

include hS hΦ hff

/-- **Maps between intermediate extensions** are those over the complement. -/
theorem IsIntermediateExtensionFrom.bijective_hoPullback_map
    (hM : IsIntermediateExtensionFrom Y Z M) (hN : IsIntermediateExtensionFrom Y Z N) :
    Function.Bijective ((hoPullback Φ).map : (hoObj M ⟶ hoObj N) → _) := by
  obtain ⟨A, C, t, g, δ, hT, hA, hC⟩ := exists_partTriangle h (hoObj N)
  have hb : HasChartBound Y (-1) A.as.as := hasChartBound_part h hT hA hC fun d y hy hyS n hn =>
    hN.2.2 d y hy (fun b ⟨i⟩ ⟨φ⟩ => hS b (h.mem_of_hom φ
      (Kashiwara.isReduced_obj_classicalPointAt y) (isReduced_of_injective _
        (CommAlgCat.algEquivOfIso i).injective) hyS) ⟨i⟩) n (by omega)
  obtain ⟨B, hB⟩ := InfinityCat.exists_isSuspension (isStableCategory_qcoh Y.deRham) A.as.as
  let B' : StableHomotopy (isStableCategory_qcoh Y.deRham) := hoObj B
  obtain ⟨i⟩ : Nonempty (A⟦(1 : ℤ)⟧ ≅ B') := StableHomotopy.nonempty_shift_iso _ (n := 1)
    ⟨B, hB, ⟨Iso.refl _⟩⟩
  have hA' := isSupportedIn_of_zeroOver h hS hA
  have h₁ := hM.2.1 A.as.as ((mem_perverseCoconnective_iff_hasChartBound Y _).2
    fun d y hy n hn => hb d y hy n (by omega)) hA'
  have h₂ := hM.2.1 B ((mem_perverseCoconnective_iff_hasChartBound Y _).2
    ((hasChartBound_iff_of_isSuspension (s := -1) hB).2 hb)) fun d y hy hav n =>
      (valueVanishes_iff_of_isSuspension Y hB y n).2 (hA' d y hy hav _)
  let F := StableHomotopy.map (isStableCategory_qcoh Y.deRham) (isStableCategory_qcoh E.deRham)
    (underlyingPullback (deRhamMap Φ))
  obtain ⟨hs, ht⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh E.deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap Φ))
  let _ : F.CommShift ℤ := hs
  have : F.IsTriangulated := ht
  have : IsIso (F.map g) := (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hT)).1
    ((isZero_hoPullback_iff_of_open h hΦ hff).2 hA)
  let M' : StableHomotopy (isStableCategory_qcoh Y.deRham) := hoObj M
  have h₃ := (bijective_hoPullback_map_of_open h hΦ hff (M := hoObj M) hC).comp
    (SatakeTheory.Stratification.bijective_comp_of_triangle (J := M') hT (fun φ => h₁.elim _ _)
      fun φ => (cancel_mono i.hom).1 (h₂.elim _ _))
  refine (Function.Bijective.of_comp_iff' (f := fun φ : F.obj M' ⟶ F.obj (hoObj N) => φ ≫ F.map g)
    ⟨fun _ _ => (cancel_mono _).1, fun φ => ⟨φ ≫ inv (F.map g), by simp⟩⟩ F.map).1 ?_
  exact (congrArg Function.Bijective (funext fun φ => F.map_comp φ g)).mp h₃

/-- **Intermediate extensions are unique**: an isomorphism over the complement extends to exactly
one. -/
theorem IsIntermediateExtensionFrom.existsUnique_mapIso_eq
    (hM : IsIntermediateExtensionFrom Y Z M) (hN : IsIntermediateExtensionFrom Y Z N)
    (e : (hoPullback Φ).obj (hoObj M) ≅ (hoPullback Φ).obj (hoObj N)) :
    ∃! i : hoObj M ≅ hoObj N, (hoPullback Φ).mapIso i = e := by
  obtain ⟨f, hf⟩ := (hM.bijective_hoPullback_map h hS hΦ hff hN).2 e.hom
  obtain ⟨g, hg⟩ := (hN.bijective_hoPullback_map h hS hΦ hff hM).2 e.inv
  refine ⟨⟨f, g, (hM.bijective_hoPullback_map h hS hΦ hff hM).1 (by simp [hf, hg]),
    (hN.bijective_hoPullback_map h hS hΦ hff hN).1 (by simp [hf, hg])⟩, Iso.ext hf, fun i hi =>
      Iso.ext ((hM.bijective_hoPullback_map h hS hΦ hff hN).1 ?_)⟩
  exact (congrArg Iso.hom hi).trans hf.symm

end CutOut

section Pair

variable {M : Type u} [AddCommGroup M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

omit [CharZero k] [IsAlgClosed k] in
/-- The rational points of `Gr_{T,X²}` over the diagonal. -/
theorem exists_iso_equalPairs {b : (pairPrestack M X).obj}
    (hb : b ∈ pointsLandingIn (pairCoordinates M X) (differentPairs X)ᶜ)
    (h : Nonempty ((pairPrestack M X).p.obj b ≅ CommAlgCat.of k k)) :
    ∃ c ∈ rationalPoints (equalPairs M X), Nonempty (b ≅ c) := by
  obtain ⟨y, ⟨i⟩⟩ := exists_iso_rationalPoint h
  let T : Over (Spec (CommRingCat.of k)) :=
    (AlgebraicGeometry.algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  have : AlgebraicGeometry.IsReduced T.left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of k)))
  have h₁ := coord_eq_of_range_subset (T := T) (x := Point.x y)
    ((pointRange_subset ((pairCoordinates M X).map i.hom)).trans hb)
  exact ⟨_, ⟨y, (coord_comp _ _ _).trans ((congrArg _ h₁).trans (coord_comp _ _ _).symm), rfl⟩, ⟨i⟩⟩

variable [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  {N N' : (Prestack.QCoh (pairPrestack M X).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Intermediate extensions to `Gr_{T,X²}` are unique**: an isomorphism over the pairs of
different points of the curve extends to exactly one. -/
theorem IsIntermediateExtensionFrom.existsUnique_mapIso_separatedι_eq
    (hN : IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N)
    (hN' : IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N')
    (e : (hoPullback (setPrestackMap (separatedι X (torusScheme k M) id))).obj (hoObj N) ≅
      (hoPullback (setPrestackMap (separatedι X (torusScheme k M) id))).obj (hoObj N')) :
    ∃! i : hoObj N ≅ hoObj N',
      (hoPullback (setPrestackMap (separatedι X (torusScheme k M) id))).mapIso i = e :=
  have : IsSeparated (power X (ULift.{u} Bool)).hom := property_power_hom @IsSeparated ‹_› _
  hN.existsUnique_mapIso_eq (cutOut_pointsLandingIn (pairCoordinates M X) (differentPairs X).isOpen)
    (fun _ => exists_iso_equalPairs) coversLocus_separatedι
      (fun a b _ => bijective_map_separatedι a b) hN' e

end Pair

end LanglandsStatement

end
