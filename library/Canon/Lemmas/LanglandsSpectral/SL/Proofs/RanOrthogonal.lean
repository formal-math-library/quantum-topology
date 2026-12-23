import Canon.Lemmas.DerivedGeometry.RanContractible.PullbackRestriction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.LanglandsSpectral.SL.SectionsContractible
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PowersOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanPowersLocality
import Canon.Lemmas.SSet.DiscreteOfNullSpheres
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Pullback to products with the Ran space keeps orthogonality to connective sheaves

A sheaf with no maps from connective sheaves has contractible spaces of maps from them.  For a
smooth proper curve the product of an affine with the Ran space is the homotopy colimit of the
products with the powers, so maps of sheaves there are sections over their mapping simplex.  As
pullback to each power keeps orthogonality, these sections are contractible, so pullback to the
product with the Ran space keeps orthogonality and its left adjoint keeps connective sheaves.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_prodFst_ranSpace`;
* `LanglandsSpectral.connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section General

/-- Boundaries extend in the space of maps when spheres of arrows fill. -/
theorem exists_extension_mapSpace_of_arrowsFill {C : SSet.{u}} {v y : C _⦋0⦌}
    (h : ∀ n, ArrowsFill v y n) (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ C.mapSpace v y) :
    ∃ τ : Δ[n] ⟶ C.mapSpace v y, ∂Δ[n].ι ≫ τ = σ := by
  obtain ⟨F, h₀, h₁, hF⟩ := h n ((β_ (∂Δ[n] : SSet.{u}) Δ[1]).hom ≫ homSpaceCylinder σ)
    (lift_const_zero_homSpaceCylinder σ) (lift_const_one_homSpaceCylinder σ)
  obtain ⟨τ, hτ⟩ := exists_homSpaceCylinder_eq (x := v) (y := y) ((β_ Δ[1] Δ[n]).hom ≫ F) h₀ h₁
  refine ⟨τ, homSpaceCylinder_injective ((homSpaceCylinder_comp _ _).trans ?_)⟩
  rw [hτ, BraidedCategory.braiding_naturality_right_assoc, hF,
    SymmetricCategory.symmetry_assoc]

variable {E B K T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- Morphisms of coCartesian sections agree when sections of their arrows are connected. -/
theorem subsingleton_hom_of_sectionArrows [Quasicategory (sectionsAt q G t : SSet.{u})]
    {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}
    (h : ∀ x y : (mapOver (𝟙 K) (sectionArrows.proj q (sectionsAt.value q G t a)
      (sectionsAt.value q G t b))) _⦋0⦌, Nonempty (Edge x y)) :
    Subsingleton (hoObj a ⟶ hoObj b) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨m, hm⟩ := sectionsAt.exists_section e
  obtain ⟨m', hm'⟩ := sectionsAt.exists_section e'
  obtain ⟨r⟩ := h (vertexOfMap m hm.1) (vertexOfMap m' hm'.1)
  obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge r
  have hv : ∀ (l : K ⟶ _) (hl : l ≫ sectionArrows.proj q (sectionsAt.value q G t a)
      (sectionsAt.value q G t b) = 𝟙 K), mapOverVertex (vertexOfMap l hl) = l := fun l hl => by
    rw [mapOverVertex, lift_fst_assoc, Category.id_comp]
  exact sectionsAt.homMk_eq_of_homotopy hm hm' H (by rw [hH, Category.comp_id])
    (h₀.trans (hv m hm.1)) (h₁.trans (hv m' hm'.1))

end General

variable {k : Type u} [Field k] [CharZero k] {Z R : Prestack k}

/-- **Spheres of arrows from connective sheaves to orthogonal ones fill.** -/
theorem arrowsFill_of_connective_of_orthogonal {N y : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hN : connectiveHo Z (hoObj N)) (hy : IsOrthogonalToConnective (X := Z) (hoObj y)) (n : ℕ) :
    ArrowsFill N y n := by
  have hC := isStableCategory_qcoh Z
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := suspensionHasShift hC
  let ψ := suspensionShiftIso hC
  refine arrowsFill_of_orthogonal hC
    (N := {z | IsOrthogonalToConnective (X := Z) (hoObj z)}) ?_ ?_ (fun z hz => hz _ hN) hy n
  · intro z hz z' hw
    suffices key : ∀ P : hoFunctor.obj (QCoh Z : SSet.{u + 1}), connectiveHo Z P →
        Subsingleton (P ⟶ hoObj z') from key
    intro P hP
    obtain ⟨i⟩ := nonempty_shift_iso_of_isSuspension ψ hw
    let P₁ : hoFunctor.obj (QCoh Z : SSet.{u + 1}) := P⟦(1 : ℤ)⟧
    have hP' : connectiveHo Z P₁ := fun p a m hm =>
      (homologyVanishes_valueTuple_shift_iff ψ P p 1 m).2 (fun a' => hP p a' (m - 1) (by omega)) a
    have : Subsingleton (P⟦(1 : ℤ)⟧ ⟶ hoObj z) := hz _ hP'
    have : Subsingleton (P⟦(1 : ℤ)⟧ ⟶ (hoObj z')⟦(1 : ℤ)⟧) :=
      ((Iso.refl _).homCongr i).subsingleton
    exact (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)).map_injective.subsingleton
  · intro z
    obtain ⟨_, w, -, -, hw, -⟩ := exists_loop_cone_of_isStableCategory hC z
    exact ⟨w, hw⟩

/-- **Boundaries of sections of arrows over a prestack fill** when pullback there sends the source
to a connective sheaf and the target to an orthogonal one. -/
theorem exists_extension_mapOver_sectionArrows_of_orthogonal (f : Z ⟶ R)
    (a b : (QCoh R : SSet.{u + 1}) _⦋0⦌)
    (ha : connectiveHo Z (hoObj ((underlyingPullback f).app _ a)))
    (hb : IsOrthogonalToConnective (X := Z) (hoObj ((underlyingPullback f).app _ b))) (n : ℕ)
    (σ : (∂Δ[n] : SSet.{u + 1}) ⟶ mapOver (dgPointsMap f) (sectionArrows.proj (moduleFamilyProj k)
      (sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra R ▷ NFin.{u + 1}) (NFin.pt 1) a)
      (sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra R ▷ NFin.{u + 1}) (NFin.pt 1) b))) :
    ∃ τ, ∂Δ[n].ι ≫ τ = σ := by
  have hR := RanContractible.whiskerLeft_underlyingPullback_family f
  obtain ⟨φ, -⟩ := sectionsAt.exists_mapSpaceIso (dgPointsMap f) _ _
    (sectionsAt.value_app_of_whiskerLeft_family hR a)
    (sectionsAt.value_app_of_whiskerLeft_family hR b)
  obtain ⟨τ, hτ⟩ := exists_extension_mapSpace_of_arrowsFill
    (arrowsFill_of_connective_of_orthogonal ha hb) n (σ ≫ φ.inv)
  exact ⟨τ ≫ φ.hom, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom) hτ).trans
    ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) φ.inv_hom_id).trans (Category.comp_id σ))))⟩

variable (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]

/-- **Pullback to the product with the Ran space keeps orthogonality to connective sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_prodFst_ranSpace {S : Prestack k}
    {M : qcohHo.obj (op S)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback (prod.fst S (ranSpace X))).obj M) := by
  intro N hN
  let P := Prestack.prod S (ranSpace X)
  let q := moduleFamilyProj k
  let G := dgPoints.algebra P ▷ NFin.{u + 1}
  let a : (QCoh P : SSet.{u + 1}) _⦋0⦌ := N.as.as
  let b : (QCoh P : SSet.{u + 1}) _⦋0⦌ :=
    (underlyingPullback (prod.fst S (ranSpace X))).app _ M.as.as
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have : Quasicategory (sectionsAt q G (NFin.pt 1) : SSet.{u + 1}) := quasicategory_qcoh P
  let p := sectionArrows.proj q (sectionsAt.value q G (NFin.pt 1) a)
    (sectionsAt.value q G (NFin.pt 1) b)
  have hp : SSet.leftFibrations p := sectionArrows.leftFibrations_proj hq
    ((sectionsAt.value_comp _).trans (sectionsAt.value_comp _).symm)
    (sectionsAt.isCoCartesianEdge_value _) (sectionsAt.isCoCartesianEdge_value _)
  have hfill := exists_extension_mapOver_of_legs p
    (leg := fun I : SurjectionIndex.{u} => (tuplesToRan X S).app (op I))
    (h := totalDesc (tuplesToRan X S)) (fun _ _ _ => rfl)
    (fun f => ((tuplesToRan X S).naturality f.op).trans (Category.comp_id _))
    fun I n σ => by
      let f := prodTupleRange X S (ULift.down I).carrier
      refine exists_extension_mapOver_sectionArrows_of_orthogonal f a b
        (connectiveHo_pullback f hN) ?_ n σ
      have e : (sheafPullback f).obj ((sheafPullback (prod.fst S (ranSpace X))).obj M) =
          (sheafPullback (prod.fst S (tuplesDeRham X (ULift.down I).carrier))).obj M :=
        Functor.congr_obj ((sheafPullback_comp f (prod.fst S (ranSpace X))).symm.trans
          (congrArg sheafPullback (Prestack.prod.lift_fst _ _))) M
      exact (congrArg IsOrthogonalToConnective e).mpr
        (isOrthogonalToConnective_sheafPullback_prodFst_tuplesDeRham X _ hM)
  have hL := trivialFibrations_toUnit_iff_boundary _ |>.2 hfill
  have hloc := (isHomotopyEquivalence_restrict_tuplesToRan X S p hp).bijective_mapπ₀
  have : KanComplex (mapOver (𝟙 _) p) := hp.kanComplex_mapOver _
  refine subsingleton_hom_of_sectionArrows (a := a) (b := b) fun x y =>
    exists_edge_of_π₀_eq (hloc.1 ?_)
  rw [mapπ₀_mk, mapπ₀_mk]
  obtain ⟨r⟩ := nonempty_edge_of_trivialFibrations_toUnit hL
    ((mapOver.restrict (totalDesc (tuplesToRan X S)) p).app _ x)
    ((mapOver.restrict (totalDesc (tuplesToRan X S)) p).app _ y)
  exact π₀.sound r

/-- **The left adjoint of pullback to the product with the Ran space keeps connective sheaves.** -/
theorem connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace (U : Prestack k)
    (hU : ∃ w : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w)
    (N : qcohHo.obj (op (Prestack.prod U (ranSpace X)))) (A : qcohHo.obj (op U))
    (a : N ⟶ (sheafPullback (prod.fst U (ranSpace X))).obj A) (hN : connectiveHo _ N)
    (ha : (sheafPullback (prod.fst U (ranSpace X))).IsUniversalArrowTo a) :
    connectiveHo U A := by
  obtain ⟨w, hw⟩ := hU
  exact connectiveHo_of_isUniversalArrowTo_pullback _ hw
    (fun _ hM => isOrthogonalToConnective_sheafPullback_prodFst_ranSpace X hM) hN ha

end LanglandsSpectral

end
