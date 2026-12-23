import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibrePoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.OpenMaps
import Canon.Lemmas.MainEquivalence.Local.Proofs.DiagonalScalars
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafMultiples
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.StructureEndomorphisms
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenPart

/-!
# Maps between shifts of the structure sheaf

The maps between two crystals on a smooth connected scheme that are the same shift of the structure
sheaf are the multiples of one, and pullback to another such scheme is bijective on them.  So if a
crystal on a prestack is the pushforward of a shift of the structure sheaf of an irreducible closed
smooth subscheme, then its maps to a shift of the structure sheaf over an open part that meets this
subscheme are the restrictions of the maps on the whole.

## Main results

* `SatakeTheory.exists_eq_smul_id_of_isShift`: endomorphisms are scalars.
* `SatakeTheory.bijective_hoPullback_map_of_isShift`: pullback of maps.
* `SatakeTheory.CoversLocus.nonempty_linearEquiv_hom`: the maps out of a pushforward.
* `SatakeTheory.CoversLocus.bijective_restriction`: their restriction to an open part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry SSet LanglandsStatement InfinityCat Simplicial
open DerivedGeometry.Prestack (QCoh structureSheaf isStableCategory_qcoh)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- A linear functor is bijective on the maps between two isomorphic objects if the endomorphisms
of the objects and of their images are scalars and the images are not zero. -/
theorem bijective_map_of_scalars (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k]
    {A B : C} (e : A ≅ B) (hA : ∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A)
    (hF : ∀ g : F.obj A ⟶ F.obj A, ∃ c : k, g = c • 𝟙 _) (h₀ : ¬ Limits.IsZero (F.obj A)) :
    Function.Bijective (F.map : (A ⟶ B) → _) := by
  constructor
  · refine (injective_iff_map_eq_zero (F.mapAddHom : (A ⟶ B) →+ _)).2 fun f hf => ?_
    obtain ⟨c, hc⟩ := hA (f ≫ e.inv)
    have h : c • 𝟙 (F.obj A) = 0 := by
      rw [← F.map_id, ← F.map_smul, ← hc, F.map_comp, show F.map f = 0 from hf, Limits.zero_comp]
    have : c = 0 := by_contra fun hc => h₀ ((Limits.IsZero.iff_id_eq_zero _).2
      ((smul_eq_zero.1 h).resolve_left hc))
    rw [← cancel_mono e.inv, hc, this, zero_smul, Limits.zero_comp]
  · intro g
    obtain ⟨c, hc⟩ := hF (g ≫ F.map e.inv)
    refine ⟨c • e.hom, ?_⟩
    rw [F.map_smul, ← cancel_mono (F.map e.inv), hc, Linear.smul_comp, ← F.map_comp, e.hom_inv_id,
      F.map_id]

/-- The maps between two isomorphic objects are a line if the endomorphisms are scalars and the
objects are not zero. -/
theorem nonempty_linearEquiv_hom_of_scalars (k : Type*) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {A B : C} (e : A ≅ B) (hA : ∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A)
    (h₀ : ¬ Limits.IsZero A) : Nonempty ((A ⟶ B) ≃ₗ[k] k) := by
  have he : e.hom ≠ 0 := fun h => h₀ ((Limits.IsZero.iff_id_eq_zero _).2 (by
    rw [← e.hom_inv_id, h, Limits.zero_comp]))
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (A ⟶ B) e.hom)
    ⟨smul_left_injective k he, fun f => ?_⟩).symm⟩
  obtain ⟨c, hc⟩ := hA (f ≫ e.inv)
  refine ⟨c, (cancel_mono e.inv).1 ?_⟩
  rw [hc, LinearMap.toSpanSingleton_apply, Linear.smul_comp, e.hom_inv_id]

variable {k : Type u} [Field k] [CharZero k]

open CoarseFunctor

section Linear

variable {X V : (smoothSeparatedFiniteType k).FullSubcategory} {n : ℤ}
  {A B : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  (hA : IsShift _ n (structureSheaf _) A.as.as) (hB : IsShift _ n (structureSheaf _) B.as.as)

include hA

/-- Shifts of the structure sheaf of a scheme with a point are not zero. -/
theorem not_isZero_of_isShift [Nonempty X.obj.left] : ¬ Limits.IsZero A := fun h => by
  have := (subsingleton_hom_iff_of_isShift (isStableCategory_qcoh _) hA hA).2 ⟨h.eq_of_src⟩
  exact not_isZero_of_iso_structureSheaf X (Iso.refl _) ((Limits.IsZero.iff_id_eq_zero
    (unitObject (schemePrestack X.obj).deRham)).2 (this.elim _ _))

variable [IsAlgClosed k] [ConnectedSpace X.obj.left]

/-- Endomorphisms of shifts of the structure sheaf are multiples of the identity. -/
theorem exists_eq_smul_id_of_isShift (f : A ⟶ A) : ∃ c : k, f = c • 𝟙 A :=
  (MainEquivalence.exists_eq_sectionScalar_of_isShift X hA f).imp fun c hc =>
    hc.trans (sectionScalar_eq_smul_id A c)

include hB

/-- **The maps between two shifts of the structure sheaf** of a smooth connected scheme are a
line. -/
theorem nonempty_linearEquiv_hom_of_isShift : Nonempty ((A ⟶ B) ≃ₗ[k] k) := by
  obtain ⟨e⟩ := hA.nonempty_iso (isStableCategory_qcoh _) (Iso.refl _) hB
  exact nonempty_linearEquiv_hom_of_scalars k e (exists_eq_smul_id_of_isShift hA)
    (not_isZero_of_isShift hA)

/-- **Maps between shifts of the structure sheaf** of a smooth connected scheme are those of their
pullbacks to another one. -/
theorem bijective_hoPullback_map_of_isShift [ConnectedSpace V.obj.left]
    (Ψ : (schemePrestack V.obj).toBasedCategory ⥤ᵇ (schemePrestack X.obj).toBasedCategory) :
    Function.Bijective ((hoPull (ClassicalPrestack.deRhamMap Ψ)).map : (A ⟶ B) → _) := by
  let f := ClassicalPrestack.deRhamMap Ψ
  obtain ⟨e⟩ := hA.nonempty_iso (isStableCategory_qcoh _) (Iso.refl _) hB
  have hA' : IsShift _ n (structureSheaf _) ((hoPull f).obj A).as.as :=
    Prestack.underlyingPullback_structureSheaf f ▸ isShift_underlyingPullback f hA
  exact bijective_map_of_scalars k (hoPull f) e (exists_eq_smul_id_of_isShift hA)
    (exists_eq_smul_id_of_isShift hA') (not_isZero_of_isShift hA')

end Linear

section Locus

open DerivedGeometry.ClassicalPrestack LanglandsTheory LanglandsTheory.Kashiwara

variable [IsAlgClosed k] {P : ClassicalPrestack k} {S O : Set P.obj}
  {X : (smoothSeparatedFiniteType k).FullSubcategory} [IrreducibleSpace X.obj.left]
  {Φ : (schemePrestack X.obj).toBasedCategory ⥤ᵇ P.toBasedCategory} (hΦ : CoversLocus Φ S)
  (hcut : CutOut P S O) (hff : ∀ a b : (schemePrestack X.obj).obj,
    _root_.IsReduced ((schemePrestack X.obj).p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))
  {n : ℤ} {N J : StableHomotopy (isStableCategory_qcoh P.deRham)}
  (hN : N.as.as ∈ zeroCrystals P O)
  (hN' : IsShift _ n (structureSheaf _) ((hoPull (deRhamMap Φ)).obj N).as.as)
  (hJ : IsShift _ n (structureSheaf _) ((hoPull (deRhamMap Φ)).obj J).as.as)

include hΦ hcut hff hN hN' hJ

/-- The maps from the pushforward of a shift of the structure sheaf of a closed smooth subscheme to
a crystal that is the same shift of the structure sheaf there are a line. -/
theorem CoversLocus.nonempty_linearEquiv_hom :
    Nonempty ((N ⟶ J) ≃ₗ[k] k) :=
  (nonempty_linearEquiv_hom_of_isShift hN' hJ).map ((LinearEquiv.ofBijective
    ((hoPull (deRhamMap Φ)).mapLinearMap k) (hΦ.bijective_hoPullback_map hff hcut hN)).trans ·)

/-- **Restriction of maps to an open part**: let `X` be a smooth irreducible scheme that covers a
cut-out locus of a prestack, `N` a crystal supported there and `J` another one, which both are the
same shift of the structure sheaf on `X`.  Restriction to a part of the prestack is bijective on the
maps from `N` to `J` if the inverse image of the part is open in `X` and not empty. -/
theorem CoversLocus.bijective_restriction {L : ObjectProperty P.obj}
    {hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b} {U : X.obj.left.Opens}
    (hU : (U : Set X.obj.left).Nonempty)
    (hLU : ∀ b, L (Φ.obj b) ↔ Set.range (b.2 : _ ⟶ X.obj).left ⊆ U) :
    Function.Bijective ((hoPull (deRhamMap (restrictPointsι P L hL))).map : (N ⟶ J) → _) := by
  have hX := X.property
  have : IsNoetherian X.obj.left := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType hX
  have := hX.1
  have := hX.2.1
  let V : (smoothSeparatedFiniteType k).FullSubcategory := ⟨Over.mk (U.ι ≫ X.obj.hom),
    inferInstanceAs (Smooth (U.ι ≫ X.obj.hom)), inferInstanceAs (IsSeparated (U.ι ≫ X.obj.hom)),
    inferInstanceAs (QuasiCompact (U.ι ≫ X.obj.hom))⟩
  let j : V.obj ⟶ X.obj := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : ConnectedSpace V.obj.left := Subtype.connectedSpace
    ⟨hU, ((PreirreducibleSpace.isPreirreducible_univ).open_subset U.isOpen
      (Set.subset_univ _)).isPreconnected⟩
  let Ψ : (schemePrestack V.obj).toBasedCategory ⥤ᵇ (schemePrestack X.obj).toBasedCategory :=
    ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map j)
  refine (hΦ.bijective_restriction_iff (Ψ := Ψ) (fun x => (hLU _).2 ?_) (fun b _ hb => ?_) hcut hff
    (fun a b _ => bijective_map_ofFunctorMap _ ?_ a b) hN J).2
      (bijective_hoPullback_map_of_isShift hN' hJ Ψ)
  · rintro _ ⟨q, rfl⟩
    exact (x.2.left q).2
  · obtain ⟨A, b⟩ := b
    refine ⟨⟨A, Over.homMk (IsOpenImmersion.lift j.left b.left (((hLU _).1 hb).trans_eq
      U.range_ι.symm)) ?_⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
    · rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w b]
    · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  · exact fun A z z' h => (cancel_mono j).1 h

end Locus

end SatakeTheory
