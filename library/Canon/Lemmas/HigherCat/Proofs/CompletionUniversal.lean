import Canon.CobordismLurie.Completion
import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.Lemmas.Checks.Proofs.HigherCatDuals.Completion
import Canon.Lemmas.Links3.HomotopyCoherent.VogtTheorem

/-!
# A completion is universal in the homotopy category

Calaque and Scheimbauer, Definition 2.14, characterise the completion of an n-fold Segal space by
the map to it: in the homotopy category it is universal among the maps to complete n-fold Segal
spaces.  The completions `CobordismLurie.IsCompletionOfGamma` of a `Γ`-object are the maps of
`Γ`-objects that have this property at every value.

## Main results

* `CobordismLurie.isCompletionOfGamma_iff_universal`
-/

universe u

open CategoryTheory HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open Published3.VogtTheorem (levelwise)

namespace CobordismLurie

/-- Two maps that differ by an isomorphism of a localisation are inverted by the same functors among
those that invert the localised class. -/
theorem isIso_map_iff_of_localization {C E H : Type*} [Category* C] [Category* E] [Category* H]
    (L : C ⥤ H) (W : MorphismProperty C) [L.IsLocalization W] {F : C ⥤ E} (hF : W.IsInvertedBy F)
    {X Y Y' : C} {f : X ⟶ Y} {g : X ⟶ Y'} (e : L.obj Y ≅ L.obj Y') (h : L.map f ≫ e.hom = L.map g) :
    IsIso (F.map f) ↔ IsIso (F.map g) := by
  have key {Z : C} (t : X ⟶ Z) :
      IsIso (F.map t) ↔ IsIso ((Localization.lift F hF L).map (L.map t)) :=
    (NatIso.isIso_map_iff (Localization.fac F hF L) t).symm
  rw [key, key, ← h, Functor.map_comp, isIso_comp_right_iff]

variable {n : ℕ} {H : Type*} [Category* H] (L : NUpleSimplicialSpace.{u} n ⥤ H)
  [hL : L.IsLocalization fun _ _ f => ∀ K, IsWeakEquivalence (f.app K)]

/-- The homotopy classes of maps from the coherent transformations into `Z` to a simplicial set. -/
noncomputable def coherentClasses (Z : NUpleSimplicialSpace.{u} n) (W : SSet.{u}) :
    NUpleSimplicialSpace.{u} n ⥤ Type u where
  obj X := HomotopyClass (coherentNat X Z) W
  map f := ↾HomotopyClass.precomp (coherentNat.precomp f Z) W
  map_id X := by
    ext c
    induction c using Quot.ind
    refine congrArg HomotopyClass.mk ?_
    rw [coherentNat.precomp_id, Category.id_comp]
  map_comp f g := by
    ext c
    induction c using Quot.ind
    refine congrArg HomotopyClass.mk ?_
    rw [coherentNat.precomp_comp, Category.assoc]

include hL

/-- Whether restriction of coherent transformations along a map is a weak homotopy equivalence
depends on its image in the homotopy category only. -/
theorem isWeakEquivalence_precomp_iff_of_iso {X Y Y' Z : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    {g : X ⟶ Y'} (e : L.obj Y ≅ L.obj Y') (h : L.map f ≫ e.hom = L.map g)
    (hZ : ∀ K, SSet.KanComplex (Z.obj K)) :
    IsWeakEquivalence (coherentNat.precomp f Z) ↔ IsWeakEquivalence (coherentNat.precomp g Z) := by
  refine forall_congr' fun W => forall_congr' fun hW => ?_
  have hF : (levelwise _).IsInvertedBy (coherentClasses Z W) := fun _ _ f hf =>
    (isIso_iff_bijective _).2 (HigherFusion.coherentNat.isWeakEquivalence_precomp f hf hZ W)
  have : L.IsLocalization (levelwise _) := hL
  exact (isIso_iff_bijective _).symm.trans
    ((isIso_map_iff_of_localization L _ hF e h).trans (isIso_iff_bijective _))

/-- Restriction along a replacement followed by a completion is a bijection on the maps of the
homotopy category to every complete n-fold Segal space. -/
theorem bijective_comp_of_isCompletion {A P B Z : NUpleSimplicialSpace.{u} n} {j : A ⟶ P}
    {i : P ⟶ B} (hj : ∀ K, IsWeakEquivalence (j.app K)) (hi : IsCompletion i)
    (hZ : IsCompleteNFoldSegal Z) :
    Function.Bijective fun f : L.obj B ⟶ L.obj Z => L.map (j ≫ i) ≫ f := by
  have : L.IsLocalization (levelwise _) := hL
  obtain ⟨e, -, he⟩ := Published3.VogtTheorem.exists_equiv L fun K => hZ.2.1 K.unop
  obtain ⟨hR, hR'⟩ := HigherFusion.Condensation.canon_isCompleteNFoldSegalSpace_replacement hZ
  have h := ((Checks.HigherCatDuals.isWeakEquivalence_precomp_iff (j ≫ i) Z).2
    (Bridge.isWeakEquivalence_precomp_of_isCompletion hj hi hR hR')).bijective_mapπ₀
  have h' : (fun f : L.obj B ⟶ L.obj Z => L.map (j ≫ i) ≫ f) =
      (e A).symm ∘ SSet.mapπ₀ (coherentNat.precomp (j ≫ i) Z) ∘ e B :=
    funext fun f => ((e A).symm_apply_eq.2 (he (j ≫ i) f).symm).symm
  rw [h']
  exact (e A).symm.bijective.comp (h.comp (e B).bijective)

/-- **A completion is universal in the homotopy category.**  Let `A` be a `Γ`-object whose values
are, up to levelwise weak homotopy equivalence, n-fold Segal spaces: so are those of every
`Γ`-object of Kan complexes with such an equivalence from `A`.  Let `L` be any localisation of the
n-uple simplicial spaces at the levelwise weak homotopy equivalences.  A map `k : A ⟶ B` exhibits
`B` as a completion of `A` if and only if every `B⟨m⟩` is a complete n-fold Segal space and every
map from `L A⟨m⟩` to the image `L Z` of a complete n-fold Segal space factors in exactly one way
through `L k⟨m⟩`. -/
theorem isCompletionOfGamma_iff_universal {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (k : A ⟶ B) (hA : ∀ (P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (j : A ⟶ P),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) →
        (∀ m K, SSet.KanComplex ((P.obj m).obj K)) → ∀ m, IsNFoldSegal (P.obj m)) :
    IsCompletionOfGamma k ↔ ∀ m, IsCompleteNFoldSegal (B.obj m) ∧
      ∀ Z : NUpleSimplicialSpace.{u} n, IsCompleteNFoldSegal Z →
        Function.Bijective fun f : L.obj (B.obj m) ⟶ L.obj Z => L.map (k.app m) ≫ f := by
  constructor
  · rintro ⟨P, j, i, rfl, hj, hi⟩ m
    exact ⟨(hi m).2.1, fun Z hZ => bijective_comp_of_isCompletion L (hj m) (hi m) hZ⟩
  intro h
  have : L.IsLocalization (levelwise _) := hL
  -- a factorisation of `k` through a diagram of Kan complexes
  let J : MorphismProperty SSet.{u} := SSet.modelCategoryQuillen.J.{u}.rlp
  let fac := MorphismProperty.factorizationData
    ((J.llp.functorCategory (Fin n → SimplexCategory)ᵒᵖ).functorCategory SegalGamma)
    ((J.functorCategory (Fin n → SimplexCategory)ᵒᵖ).functorCategory SegalGamma) k
  have hj m K : IsWeakEquivalence ((fac.i.app m).app K) := .of_anodyneExtensions (fac.hi m K)
  have kP m K : SSet.KanComplex ((fac.Z.obj m).obj K) := by
    have : SSet.KanComplex ((B.obj m).obj K) := (h m).1.2.1 K.unop
    have : Fibration ((fac.p.app m).app K) := (fibration_iff _).2 (fac.hp m K)
    exact isFibrant_of_fibration ((fac.p.app m).app K)
  refine ⟨fac.Z, fac.i, fac.p, fac.fac, hj, fun m => ?_⟩
  have hX := hA fac.Z fac.i hj kP m
  -- the second factor is universal, and so is a completion
  have hi (Z : NUpleSimplicialSpace.{u} n) (hZ : IsCompleteNFoldSegal Z) :
      Function.Bijective fun f : L.obj (B.obj m) ⟶ L.obj Z => L.map (fac.p.app m) ≫ f := by
    have : IsIso (L.map (fac.i.app m)) := Localization.inverts L (levelwise _) _ (hj m)
    refine ((asIso (L.map (fac.i.app m))).symm.homFromEquiv.bijective.of_comp_iff' _).1 ?_
    convert (h m).2 Z hZ using 2 with f
    change L.map _ ≫ L.map _ ≫ f = _
    rw [← L.map_comp_assoc, ← NatTrans.comp_app, fac.fac]
  obtain ⟨C, c, hc⟩ := Checks.HigherCatDuals.exists_isCompletion hX (kP m)
  have hc' (Z : NUpleSimplicialSpace.{u} n) (hZ : IsCompleteNFoldSegal Z) :
      Function.Bijective fun f : L.obj C ⟶ L.obj Z => L.map c ≫ f := by
    have := bijective_comp_of_isCompletion L (j := 𝟙 _) (fun _ => isWeakEquivalence_id _) hc hZ
    rwa [Category.id_comp] at this
  obtain ⟨φ, hφ : L.map (fac.p.app m) ≫ φ = L.map c⟩ := (hi C hc.2.1).2 (L.map c)
  obtain ⟨ψ, hψ : L.map c ≫ ψ = L.map (fac.p.app m)⟩ := (hc' _ (h m).1).2 (L.map (fac.p.app m))
  let e : L.obj (B.obj m) ≅ L.obj C :=
    { hom := φ
      inv := ψ
      hom_inv_id := (hi _ (h m).1).1 (by
        change _ ≫ φ ≫ ψ = _ ≫ 𝟙 _
        rw [reassoc_of% hφ, hψ, Category.comp_id])
      inv_hom_id := (hc' _ hc.2.1).1 (by
        change _ ≫ ψ ≫ φ = _ ≫ 𝟙 _
        rw [reassoc_of% hψ, hφ, Category.comp_id]) }
  refine (Checks.HigherCatDuals.isCompletion_iff_universal _ hX (kP m) (h m).1).2 fun Z hZ => ?_
  exact (isWeakEquivalence_precomp_iff_of_iso L e hφ fun K => hZ.2.1 K.unop).2
    ((Checks.HigherCatDuals.isCompletion_iff_universal c hX (kP m) hc.2.1).1 hc Z hZ)

end CobordismLurie
