import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage
import Canon.Lemmas.HigherCat.Proofs.EquivalentSegalSpaces
import Canon.Lemmas.HigherCat.UnderlyingSegalComponents
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Parts

/-!
# Fully faithful maps and full subcategories

A fully faithful map of simplicial spaces is an equivalence of its source with the full subcategory
of its target on the objects that it meets.  The same holds for zigzags of weak equivalences and
fully faithful maps.

## Main results

* `HigherCat.InfinityEquivalence.exists_fullSub`
* `HigherCat.InfinityEquivalence.exists_fullSub_of_zigzag`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.NUpleSimplicialSpace
open HigherFusion HigherFusion.Condensation
open FurtherProofs.FiniteSets (fibration_of_isComponentwiseMono isHomotopyPullback_of_fibration
  isPullback_of_isComponentwiseMono)

noncomputable section

namespace HigherCat

/-- A part of a simplicial space that contains every simplex with all of its objects in it is
full. -/
theorem isFullyFaithfulAt_of_full {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y)
    (hφ : ∀ m : ℕ, IsComponentwiseMono (φ.app (op ⦋m⦌)))
    (hfull : ∀ (m : ℕ) (y : (Y _⦋m⦌) _⦋0⦌),
      (∀ j : Fin (m + 1), (Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op).app (op ⦋0⦌) y ∈
        Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) →
          y ∈ Set.range ((φ.app (op ⦋m⦌)).app (op ⦋0⦌))) (a : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt φ a := by
  have h₀ := (hφ 0).vertexPower a
  have := fibration_of_isComponentwiseMono h₀
  exact (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_of_fibration
    (isPullback_of_isComponentwiseMono h₀ (hφ a.unop.len) (toVertexObjects_naturality φ a).symm
      fun y ⟨r, hr⟩ => hfull _ y fun j => ⟨r j, congrFun hr j⟩))

/-- A fully faithful map induces one of the presented flagged `∞`-categories. -/
theorem isFullyFaithfulAt_flagged_map {X Y : SimplicialObject SSet.{u}} {φ : X ⟶ Y}
    (h : ∀ a, IsFullyFaithfulAt φ a) (k : Fin 1 → SimplexCategory) (a : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt (Functor.whiskerLeft (sliceFunctor 0 k).op (flagged.map φ)) a :=
  (isFullyFaithfulAt_iff_of_isWeakEquivalence (toKan_naturality φ) (isWeakEquivalence_toKan X)
    (isWeakEquivalence_toKan Y) a).1 (h a)

variable {A B : NUpleSimplicialSpace.{u} 1} {S : Set (SSet.π₀ (B.obj (op (zeroIndex 1))))}

/-- The inclusion of a full subcategory is fully faithful in every degree. -/
theorem isFullyFaithfulAt_fullSubι (k : Fin 1 → SimplexCategory) (a : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt (Functor.whiskerLeft (sliceFunctor 0 k).op (fullSubι B S)) a :=
  isFullyFaithfulAt_of_full _ (fun _ => isComponentwiseMono_fullSubι _ S _)
    (mem_range_fullSubι_slice _ S 0 k) a

/-- The components of the objects of a full subcategory are the given ones. -/
theorem mem_iff_exists_fullSub (c : SSet.π₀ (B.obj (op (zeroIndex 1)))) :
    c ∈ S ↔ ∃ y : (fullSub B S).Obj, SSet.π₀.mk (objMap (fullSubι B S) y) = c := by
  have e : ∀ (v : zeroIndex 1 ⟶ zeroIndex 1) (b : B.Obj), (B.map v.op).app (op ⦋0⦌) b = b :=
    fun v b => by
      rw [hom_zeroIndex_ext v (𝟙 _), op_id, B.map_id]
      rfl
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨⟨b, fun v => mem_componentsSubcomplex_zero.2 ((e v b).symm ▸ h)⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    have h := mem_componentsSubcomplex_zero.1 (y.2 (𝟙 _))
    rwa [e] at h

/-- Diagrams in a full subcategory are joined if they are so in the whole category. -/
theorem mk_eq_of_fullSubι {K} {x y : ((fullSub B S).obj K) _⦋0⦌} (h : SSet.π₀.mk
    (((fullSubι B S).app K).app _ x) = SSet.π₀.mk (((fullSubι B S).app K).app _ y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨r, hr, -⟩ := (isComponentwiseMono_fullSubι B S K).exists_retraction x
  have e : ∀ z, r.app _ (((fullSubι B S).app K).app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) z
  exact (congrArg SSet.π₀.mk (e x)).symm.trans ((congrArg (SSet.mapπ₀ r) h).trans
    (congrArg SSet.π₀.mk (e y)))

namespace InfinityEquivalence

/-- **Fully faithful maps.**  A fully faithful map is an equivalence with the full subcategory on
the components of objects that it meets. -/
theorem exists_fullSub {g : A ⟶ B} (hA : IsNFoldSegal A) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (h : ∀ k a, IsFullyFaithfulAt (Functor.whiskerLeft (sliceFunctor 0 k).op g) a)
    (h' : ∀ x x', IsDwyerKanEquivalence (homSpaceMap g x x'))
    (hS : ∀ c, c ∈ S ↔ ∃ x, SSet.π₀.mk (objMap g x) = c) :
    ∃ e : InfinityEquivalence A (fullSub B S), ∀ {K} (x : (A.obj K) _⦋0⦌), ∃ y,
      ((fullSubι B S).app K).app _ y = (g.app K).app _ x ∧ e.Matches x y := by
  obtain ⟨f, rfl⟩ := exists_comp_fullSubι B S g fun x => (hS _).2 ⟨x, rfl⟩
  have kW := kanComplex_fullSub kB S
  have hs : ∀ K, K = zeroIndex 1 → Function.Surjective (SSet.mapπ₀ (f.app (op K))) := by
    rintro _ rfl c
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨x, hx⟩ := (hS _).1 ((mem_iff_exists_fullSub _).2 ⟨y, rfl⟩)
    exact ⟨SSet.π₀.mk x, mk_eq_of_fullSubι hx⟩
  have hW : IsNFoldSegal (fullSub B S) := isNFoldSegal_of_hasSegalSquares kW fun k => by
    refine hasSegalSquares_of_isFullyFaithfulAt
      (φ := (Functor.whiskerLeft (sliceFunctor 0 k).op f : A.slice 0 k ⟶ _))
      (fun a => (isFullyFaithfulAt_fullSubι k a).comp_iff.1 (h k a)) (hs _ (funext fun j => ?_))
      (hA.1 0 k).2
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have hf : IsDwyerKanEquivalence f := by
    refine AdditionalLemmas.Completion.isDwyerKanEquivalence_of_surjective kW
      (hs _ (funext fun j => ?_)) fun x x' => ?_
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · have h := h' x x'
      rw [homSpaceMap_comp] at h
      exact .of_comp_right (isWeakEquivalence_of_isIso
        ((homSpaceMap (fullSubι B S) (objMap f x) (objMap f x')).app (op (zeroIndex 0)))) h
  obtain ⟨e, he⟩ := exists_of_isDwyerKanEquivalence hA hW kW hf
  exact ⟨e, fun x => ⟨_, rfl, he x⟩⟩

variable {X Y Z F T : SimplicialObject SSet.{u}} {α : Z ⟶ X} {β : Z ⟶ F} {γ : T ⟶ F} {δ : T ⟶ Y}

/-- **Zigzags.**  In a zigzag `X ← Z → F ← T → Y` let the maps to the left be weak equivalences and
the maps to the right fully faithful, in every degree.  Then `X` is equivalent to the full
subcategory of `Y` on the objects that correspond to one of `X`, and the equivalence matches the
chains of arrows that correspond to each other. -/
theorem exists_fullSub_of_zigzag (hX : HasSegalSquares X) (hα : ∀ a, IsWeakEquivalence (α.app a))
    (hβ : ∀ a, IsFullyFaithfulAt β a) (hγ : ∀ a, IsWeakEquivalence (γ.app a))
    (hδ : ∀ a, IsFullyFaithfulAt δ a)
    {S : Set (SSet.π₀ ((flagged.obj Y).obj (op (zeroIndex 1))))}
    (hS : ∀ c, c ∈ S ↔ ∃ (z : (Z _⦋0⦌) _⦋0⦌) (t : (T _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk ((β.app _).app _ z) = SSet.π₀.mk ((γ.app _).app _ t) ∧
        SSet.π₀.mk (toFlagged ((δ.app (op ⦋0⦌)).app _ t)) = c) :
    ∃ e : InfinityEquivalence (flagged.obj X) (fullSub (flagged.obj Y) S),
      ∀ {m} (z : (Z _⦋m⦌) _⦋0⦌) (t : (T _⦋m⦌) _⦋0⦌),
        SSet.π₀.mk ((β.app _).app _ z) = SSet.π₀.mk ((γ.app _).app _ t) → ∃ y,
          ((fullSubι _ S).app _).app _ y = toFlagged ((δ.app (op ⦋m⦌)).app _ t) ∧
            e.Matches (toFlagged ((α.app (op ⦋m⦌)).app _ z)) y := by
  have key : ∀ {W W' : SimplicialObject SSet.{u}} (ψ : W ⟶ W') {m : ℕ} (x : (W _⦋m⦌) _⦋0⦌),
      SSet.mapπ₀ ((flagged.map ψ).app _) (SSet.π₀.mk (toFlagged x)) =
        SSet.π₀.mk (toFlagged ((ψ.app (op ⦋m⦌)).app _ x)) := fun ψ _ x =>
    congrArg SSet.π₀.mk (flagged_map_toFlagged ψ x)
  let R : Set (SSet.π₀ ((flagged.obj F).obj (op (zeroIndex 1)))) :=
    {c | ∃ z, SSet.π₀.mk (toFlagged ((β.app (op ⦋0⦌)).app _ z)) = c}
  let R' : Set (SSet.π₀ ((flagged.obj T).obj (op (zeroIndex 1)))) :=
    SSet.mapπ₀ ((flagged.map γ).app (op (zeroIndex 1))) ⁻¹' R
  have hR : ∀ c, c ∈ R' ↔ SSet.mapπ₀ ((flagged.map γ).app (op (zeroIndex 1))) c ∈ R := fun _ =>
    Iff.rfl
  have hZ := (hasSegalSquares_iff_of_isWeakEquivalence hα).2 hX
  have kF := kanComplex_fullSub (kanComplex_flagged_obj F) R
  have kT := kanComplex_fullSub (kanComplex_flagged_obj T) R'
  have hr := isWeakEquivalence_fullSubMap_of_kanComplex (flagged.map γ) (kanComplex_flagged_obj T)
    (kanComplex_flagged_obj F) (isWeakEquivalence_flagged_map hγ) hR
  obtain ⟨e₀, he₀⟩ := exists_of_isFullyFaithfulAt hZ hX
    (isFullyFaithfulAt_of_isWeakEquivalence hα _) (hα _).bijective_mapπ₀.2
  obtain ⟨e₁, he₁⟩ := exists_fullSub (S := R) (isNFoldSegal_flagged hZ) (kanComplex_flagged_obj F)
    (isFullyFaithfulAt_flagged_map hβ) (isDwyerKanEquivalence_homSpaceMap_flagged (hβ _))
      fun c => by
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨toFlagged z, key β z⟩
        · rintro ⟨x, rfl⟩
          obtain ⟨z, hz⟩ := exists_mk_toFlagged x
          exact ⟨z, (key β z).symm.trans (congrArg (SSet.mapπ₀ ((flagged.map β).app _)) hz)⟩
  have hF := e₁.isUnivalentCompletion_right.1
  have hT := (isNFoldSegal_iff_of_levelwise _ kT kF hr).2 hF
  obtain ⟨e₂, he₂⟩ := exists_of_isDwyerKanEquivalence hT hF kF
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ kT kF hr)
  obtain ⟨e₃, he₃⟩ := exists_fullSub (S := S) (g := fullSubι _ R' ≫ flagged.map δ) hT
    (kanComplex_flagged_obj Y)
    (fun k a => (isFullyFaithfulAt_flagged_map hδ k a).comp_iff.2 (isFullyFaithfulAt_fullSubι k a))
    (fun x x' => by
      rw [homSpaceMap_comp]
      exact (isWeakEquivalence_of_isIso ((homSpaceMap (fullSubι _ R') x x').app _)).comp
        (isDwyerKanEquivalence_homSpaceMap_flagged (hδ _) _ _)) fun c => by
      refine (hS c).trans ⟨?_, ?_⟩
      · rintro ⟨z, t, h, rfl⟩
        obtain ⟨x, hx⟩ := (mem_iff_exists_fullSub (S := R') (SSet.π₀.mk (toFlagged t))).1
          ⟨z, (mk_toFlagged_eq.2 h).trans (key γ t).symm⟩
        exact ⟨x, (congrArg (SSet.mapπ₀ ((flagged.map δ).app _)) hx).trans (key δ t)⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨t, ht⟩ := exists_mk_toFlagged (objMap (fullSubι _ R') x)
        obtain ⟨z, hz⟩ := (mem_iff_exists_fullSub (S := R') _).2 ⟨x, rfl⟩
        exact ⟨z, t, mk_toFlagged_eq.1 (hz.trans ((congrArg (SSet.mapπ₀ ((flagged.map γ).app _))
          ht).symm.trans (key γ t))), (key δ t).symm.trans
            (congrArg (SSet.mapπ₀ ((flagged.map δ).app _)) ht)⟩
  obtain ⟨a, ha⟩ := e₀.symm.exists_trans e₁
  obtain ⟨b, hb⟩ := a.exists_trans e₂.symm
  obtain ⟨c, hc⟩ := b.exists_trans e₃
  refine ⟨c, fun {m} z t h => ?_⟩
  obtain ⟨w, hw, h₁⟩ := he₁ (toFlagged z)
  obtain ⟨x, hx⟩ := (hr _).bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, hy, h₃⟩ := he₃ x
  have ht : SSet.π₀.mk (((fullSubι _ R').app _).app _ x) = SSet.π₀.mk (toFlagged t) := by
    refine (isWeakEquivalence_flagged_map hγ _).bijective_mapπ₀.1 (Eq.trans ?_
      (((congrArg SSet.π₀.mk (hw.trans (flagged_map_toFlagged β z))).trans
        (mk_toFlagged_eq.2 h)).trans (key γ t).symm))
    exact congrArg (SSet.mapπ₀ ((fullSubι _ R).app _)) hx
  have hy' := (congrArg SSet.π₀.mk hy).trans
    ((congrArg (SSet.mapπ₀ ((flagged.map δ).app _)) ht).trans (key δ t))
  obtain ⟨y', hι⟩ := ((isComponentwiseMono_fullSubι _ S _).mem_range_of_π₀_mk_eq hy').1 ⟨y, rfl⟩
  exact ⟨y', hι, hc _ x _ (hb _ w _ (ha _ (toFlagged z) _ (he₀ z).symm h₁)
    ((he₂ x).trans (congrArg (SSet.mapπ₀ (e₂.right.app _)) hx)).symm) (h₃.trans
      (congrArg (SSet.mapπ₀ (e₃.right.app _)) (mk_eq_of_fullSubι (hy'.trans
        (congrArg SSet.π₀.mk hι).symm))))⟩

end InfinityEquivalence

end HigherCat

end
