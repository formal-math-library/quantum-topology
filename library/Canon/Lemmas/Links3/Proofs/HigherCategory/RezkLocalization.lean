/-
The localising maps of complete Segal spaces: the two families have the same local objects.
-/
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Bridge.Proofs.Export.Higher.MappingSpace.Invariance
import Canon.Lemmas.Links3.Proofs.HigherCategory.CoherentIsoSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence

/-!
# Localising maps of complete Segal spaces

`Canon.MultiSimplicialSpace.EquivalenceShape.arrow` lists the maps along which restriction into a
complete `n`-fold Segal space is a weak equivalence: inclusions of a union of two faces for the
Segal condition, the first vertex of the walking chain of invertible edges for completeness, and
the first vertices above a vanishing index for essential constancy.  Rezk's localising maps
`rezkLocalizingMaps` are the Segal maps and the map of the walking isomorphism to a point.  With one
direction the two families are different, but an injectively fibrant simplicial space is local for
the one exactly when it is local for the other, and these are the complete Segal spaces.

## Main results

* `Published3.Links.RezkLocalization.mapSpaceIso`: the two forms of the mapping space.
* `Published3.Links.RezkLocalization.isLocal_iff`: the local objects are the complete Segal spaces.
* `Published3.Links.RezkLocalization.isLocal_arrow_iff`: the two families have the same local
  objects.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite SimplicialPresheaf HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon Canon.SimplicialSpace

namespace Published3.Links.RezkLocalization

section MappingSpace

variable {J : Type} [SmallCategory J] {X X' Y : J ⥤ SSet.{0}}

/-- The two mapping spaces of diagrams of simplicial sets are isomorphic. -/
def mapSpaceIso (X Y : J ⥤ SSet.{0}) : mapSpace X Y ≅ mappingSpace X Y where
  hom := Export.Higher.MapSpace.homEquiv.symm (mapSpace.homEquiv (𝟙 _))
  inv := mapSpace.homEquiv.symm (Export.Higher.MapSpace.homEquiv (𝟙 _))
  hom_inv_id := mapSpace.homEquiv.injective (by
    rw [mapSpace.homEquiv_comp, Equiv.apply_symm_apply,
      ← Export.Higher.MapSpace.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply])
  inv_hom_id := Export.Higher.MapSpace.homEquiv.injective (by
    rw [Export.Higher.MapSpace.homEquiv_comp, Equiv.apply_symm_apply,
      ← mapSpace.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply])

/-- The isomorphism respects restriction along a map of diagrams. -/
theorem precomp_comp_mapSpaceIso (f : X ⟶ X') :
    mapSpace.precomp f Y ≫ (mapSpaceIso X Y).hom =
      (mapSpaceIso X' Y).hom ≫ mappingSpacePrecomp f Y :=
  Export.Higher.MapSpace.homEquiv.injective (by
    rw [Export.Higher.MapSpace.homEquiv_comp, Export.Higher.MapSpace.homEquiv_precomp, mapSpaceIso,
      mapSpaceIso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl)

/-- Restriction along a map of diagrams is a weak equivalence for both mapping spaces or for
none. -/
theorem weakEquivalences_mappingSpacePrecomp_iff (f : X ⟶ X') :
    SSet.weakEquivalences (mappingSpacePrecomp f Y) ↔
      IsWeakEquivalence (mapSpace.precomp f Y) := by
  rw [Export.Higher.MapSpace.weakEquivalences_iff,
    ← IsWeakEquivalence.comp_iff_right (.of_isIso (mapSpaceIso X' Y).hom),
    ← precomp_comp_mapSpaceIso, IsWeakEquivalence.comp_iff_left (.of_isIso _)]

/-- The two forms of injective fibrancy. -/
theorem injectiveFibrations_iff :
    injectiveFibrations J (terminal.from Y) ↔ IsInjectivelyFibrant Y := by
  constructor
  · intro h A B i hi hw v
    have := h i ⟨fun j => (inferInstance : Mono (i.app j)),
      fun j => (Export.Higher.MapSpace.weakEquivalences_iff _).2 (hw j)⟩
    have sq : CommSq v i (terminal.from Y) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h A B i hi
    have : ∀ j, Mono (i.app j) := hi.1
    refine ⟨fun {u v} _ => ?_⟩
    obtain ⟨l, hl⟩ := h i (NatTrans.mono_of_mono_app _)
      (fun j => (Export.Higher.MapSpace.weakEquivalences_iff _).1 (hi.2 j)) u
    exact CommSq.HasLift.mk' ⟨l, hl, terminal.hom_ext _ _⟩

end MappingSpace

/-! ### The localising maps -/

variable (X : SimplicialSpace.{0}) (a b : ℕ)

/-- The initial part of an ordinal, in two forms. -/
theorem subinterval_zero_eq :
    SimplexCategory.subinterval (n := a + b) 0 a (by omega) = frontIncl a b := by
  ext i
  rfl

/-- The final part of an ordinal, in two forms. -/
theorem subinterval_eq : SimplexCategory.subinterval (n := a + b) a b le_rfl = backIncl a b := by
  ext i
  exact Nat.add_comm _ _

/-- The official Segal map on the initial part. -/
theorem inl_deltaSegalLocalizer : pushout.inl _ _ ≫ deltaSegalLocalizer a b =
    discreteSpaceMap (SSet.stdSimplex.map (frontIncl a b)) :=
  (pushout.inl_desc _ _ _).trans
    (congrArg (fun f => discrete.map (SSet.stdSimplex.map f)) (subinterval_zero_eq a b))

/-- The official Segal map on the final part. -/
theorem inr_deltaSegalLocalizer : pushout.inr _ _ ≫ deltaSegalLocalizer a b =
    discreteSpaceMap (SSet.stdSimplex.map (backIncl a b)) :=
  (pushout.inr_desc _ _ _).trans
    (congrArg (fun f => discrete.map (SSet.stdSimplex.map f)) (subinterval_eq a b))

/-- Restriction along the official Segal map is the map onto the composable pairs. -/
theorem nonempty_arrowIso_deltaSegalLocalizer :
    Nonempty (Arrow.mk (mapSpace.precomp (deltaSegalLocalizer a b) X) ≅
      Arrow.mk (spineMap X a b)) := by
  have pb := (mapSpace.isPullback_precomp (IsPushout.of_hasPushout
    (discrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a))))
    (discrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)))) X).of_iso
      (Iso.refl _) (evalStd ⦋a⦌ X) (evalStd ⦋b⦌ X) (evalStd ⦋0⦌ X)
      (fst' := mapSpace.precomp (pushout.inl _ _) X ≫ (evalStd ⦋a⦌ X).hom)
      (snd' := mapSpace.precomp (pushout.inr _ _) X ≫ (evalStd ⦋b⦌ X).hom)
      (Category.id_comp _).symm (Category.id_comp _).symm (evalStd_naturality _ X)
      (evalStd_naturality _ X)
  refine ⟨Arrow.isoMk (evalStd ⦋a + b⦌ X) pb.isoPullback (pullback.hom_ext ?_ ?_)⟩
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg ((evalStd ⦋a + b⦌ X).hom ≫ ·) (pullback.lift_fst _ _ _)).trans (Eq.trans ?_
      (congrArg (mapSpace.precomp (deltaSegalLocalizer a b) X ≫ ·)
        (IsPullback.isoPullback_hom_fst _)).symm)
    refine (evalStd_naturality _ X).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ (evalStd ⦋a⦌ X).hom) (Eq.trans ?_ (mapSpace.precomp_comp _ _ _))
    exact congrArg (mapSpace.precomp · X) (inl_deltaSegalLocalizer a b).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg ((evalStd ⦋a + b⦌ X).hom ≫ ·) (pullback.lift_snd _ _ _)).trans (Eq.trans ?_
      (congrArg (mapSpace.precomp (deltaSegalLocalizer a b) X ≫ ·)
        (IsPullback.isoPullback_hom_snd _)).symm)
    refine (evalStd_naturality _ X).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ (evalStd ⦋b⦌ X).hom) (Eq.trans ?_ (mapSpace.precomp_comp _ _ _))
    exact congrArg (mapSpace.precomp · X) (inr_deltaSegalLocalizer a b).symm


variable {X}

/-- Isomorphic maps are weak equivalences together. -/
theorem isWeakEquivalence_congr {A B A' B' : SSet.{0}} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : Arrow.mk f ≅ Arrow.mk g) : IsWeakEquivalence f ↔ IsWeakEquivalence g := by
  have : IsIso e.hom.left := inferInstance
  have : IsIso e.hom.right := inferInstance
  have h : e.hom.left ≫ g = f ≫ e.hom.right := e.hom.w
  rw [← IsWeakEquivalence.comp_iff_left (.of_isIso e.hom.right), ← h,
    IsWeakEquivalence.comp_iff_right (.of_isIso _)]

/-- Restriction along the official Segal maps is a weak equivalence exactly for the Segal spaces,
among the discretely fibrant simplicial spaces with Kan complexes as levels. -/
theorem isSegalSpace_iff (hF : X.IsDiscretelyFibrant) (hK : ∀ a, SSet.KanComplex (X.obj a)) :
    X.IsSegalSpace ↔
      ∀ a b, SSet.weakEquivalences (mappingSpacePrecomp (deltaSegalLocalizer a b) X) := by
  have h : ∀ a b, (MorphismProperty.monomorphisms SSet).rlp (spineMap X a b) ↔
      SSet.weakEquivalences (mappingSpacePrecomp (deltaSegalLocalizer a b) X) := fun a b => by
    obtain ⟨e⟩ := nonempty_arrowIso_deltaSegalLocalizer X a b
    rw [weakEquivalences_mappingSpacePrecomp_iff, isWeakEquivalence_congr e]
    have := hF.fibration_spineMap a b
    have := hK
    have := hF.fibration_vertex a (Fin.last a)
    have := fibration_pullback_snd (X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op)
    have := isFibrant_of_fibration (pullback.snd
      (X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op))
    exact ⟨.of_rlp, fun h => h.rlp_of_fibration⟩
  exact ⟨fun hX a b => (h a b).1 ((hF.isHomotopyPullback_iff hK a b).1 (hX.segal a b)),
    fun hX => ⟨hK, fun a b => (hF.isHomotopyPullback_iff hK a b).2 ((h a b).2 (hX a b))⟩⟩

/-- **Local objects are complete Segal spaces.**  An injectively fibrant simplicial space is local
for the official localising maps exactly when it is a complete Segal space. -/
theorem isLocal_iff (hX : IsInjectivelyFibrant X) :
    IsLocal rezkLocalizingMaps X ↔ X.IsCompleteSegalSpace := by
  have hF : X.IsDiscretelyFibrant := fun K L c hc =>
    have := mono_discreteSpaceMap c
    mapSpace.fibration_precomp _ hX
  have hK : ∀ a, SSet.KanComplex (X.obj a) := fun a => hX.kanComplex_obj a
  have hS := isSegalSpace_iff hF hK
  have hC := fun hX => (WalkingChain.isWeakEquivalence_toInvertibleEdges_iff hF hX).trans
    (weakEquivalences_mappingSpacePrecomp_iff
      (discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso))).symm
  constructor
  · intro h
    have hX := hS.2 fun a b => h.2 _ (Or.inl ⟨(a, b)⟩)
    exact ⟨hX, (hC hX).2 (h.2 _ (Or.inr ⟨()⟩))⟩
  · intro h
    refine ⟨injectiveFibrations_iff.2 hX, ?_⟩
    rintro A B s (⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩)
    · exact hS.1 h.toIsSegalSpace a b
    · exact (hC h.toIsSegalSpace).1 h.complete

/-! ### Simplicial spaces with one direction -/

open MultiSimplicialSpace (EquivalenceShape)

variable {Y : MultiSimplicialSpace.{0} 1}

/-- With one direction nothing lies above an index. -/
theorem isIso_fromZeroAbove (i : Fin 1) (k : MultiSimplex 1) :
    IsIso (MultiSimplicialSpace.fromZeroAbove i k) := by
  refine ⟨MultiSimplicialSpace.toZeroAbove i k,
    MultiSimplicialSpace.fromZeroAbove_toZeroAbove i k, funext fun j => ?_⟩
  have h : ¬ i < j := by omega
  change MultiSimplicialSpace.toZeroAbove i k j ≫
    MultiSimplicialSpace.fromZeroAbove i k j = 𝟙 _
  rw [MultiSimplicialSpace.toZeroAbove, MultiSimplicialSpace.fromZeroAbove, dif_neg h,
    dif_neg h]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- For an injectively fibrant target, restriction along a monomorphism is a weak equivalence when
it is a trivial fibration. -/
theorem weakEquivalences_iff_rlp {J : Type} [SmallCategory J] {A B Z : J ⥤ SSet.{0}}
    (hZ : IsInjectivelyFibrant Z) (f : A ⟶ B) [Mono f] :
    SSet.weakEquivalences (mappingSpacePrecomp f Z) ↔
      (MorphismProperty.monomorphisms SSet).rlp (mapSpace.precomp f Z) := by
  have := mapSpace.fibration_precomp f hZ
  have := mapSpace.kanComplex (X := A) hZ
  rw [weakEquivalences_mappingSpacePrecomp_iff]
  exact ⟨fun h => h.rlp_of_fibration, .of_rlp⟩

/-- Restriction along a map of simplicial sets in the only direction. -/
theorem weakEquivalences_alongDirection_iff (hY : IsInjectivelyFibrant Y)
    (k k' : MultiSimplex 1) {K L : SSet.{0}} (c : K ⟶ L) [Mono c] :
    SSet.weakEquivalences (mappingSpacePrecomp
        ((MultiSimplicialSpace.alongDirection 0 k').map (discreteSpaceMap c)) Y) ↔
      (Y.direction 0 k).restrictionEquivalences c := by
  have := mono_discreteSpaceMap c
  have := MultiSimplicialSpace.mono_alongDirection_map (i := 0) (k := k')
    (discreteSpaceMap c)
  have h : Function.update k 0 (k' 0) = k' := funext fun j => by
    rw [Subsingleton.elim j 0, Function.update_self]
  rw [weakEquivalences_iff_rlp hY, ← MultiSimplicialSpace.direction_update Y 0 k (k' 0), h]
  exact MultiSimplicialSpace.rlp_precomp_alongDirection _ Y _

/-- **The localising maps agree.**  An injectively fibrant simplicial space with one direction is
local for the maps given by the shapes of the Segal condition, of constancy and of completeness
exactly when it is local for the official localising maps. -/
theorem isLocal_arrow_iff (hY : IsInjectivelyFibrant Y) (k : MultiSimplex 1) :
    IsLocal (MorphismProperty.ofHoms fun s : EquivalenceShape 1 => s.arrow.hom) Y ↔
      IsLocal rezkLocalizingMaps (Y.direction 0 k) := by
  have hD := MultiSimplicialSpace.isInjectivelyFibrant_direction hY 0 k
  have hF : (Y.direction 0 k).IsDiscretelyFibrant := fun K L c hc =>
    have := mono_discreteSpaceMap c
    mapSpace.fibration_precomp _ hD
  have hK : ∀ a, SSet.KanComplex ((Y.direction 0 k).obj a) := fun a => hD.kanComplex_obj a
  have hS : ∀ m l, (Y.direction 0 k).restrictionEquivalences
      (pairShape (frontIncl m l) (backIncl m l)).ι ↔
        (MorphismProperty.monomorphisms SSet).rlp (spineMap (Y.direction 0 k) m l) := fun m l =>
    (MorphismProperty.rlp _).arrow_mk_iso_iff (nonempty_arrowIso_spineMap _ m l).some
  rw [isLocal_iff hD]
  constructor
  · intro h
    have hX : (Y.direction 0 k).IsSegalSpace := ⟨hK, fun m l =>
      (hF.isHomotopyPullback_iff hK m l).2 ((hS m l).1
        ((weakEquivalences_alongDirection_iff hY k k _).1 
          (h.2 _ ⟨EquivalenceShape.spine 0 k m l⟩)))⟩
    exact (hF.isCompleteSegalSpace_iff hX).2 ((weakEquivalences_alongDirection_iff hY k k _).1
      (h.2 _ ⟨EquivalenceShape.complete 0 k fun j hj => absurd hj (by omega)⟩))
  · intro h
    have key : ∀ s : EquivalenceShape 1,
        SSet.weakEquivalences (mappingSpacePrecomp s.arrow.hom Y) := by
      rintro (⟨i, k', m, l⟩ | ⟨i, k', -⟩ | ⟨i, k', -⟩)
      · obtain rfl := Subsingleton.elim i 0
        exact (weakEquivalences_alongDirection_iff hY k k' _).2
          ((hS m l).2 ((hF.isHomotopyPullback_iff hK m l).1 (h.segal m l)))
      · have := isIso_fromZeroAbove i k'
        exact (weakEquivalences_mappingSpacePrecomp_iff _).2 ((isWeakEquivalence_congr
          (MultiSimplicialSpace.nonempty_arrowIso_constant Y i k').some).2 (.of_isIso _))
      · obtain rfl := Subsingleton.elim i 0
        exact (weakEquivalences_alongDirection_iff hY k k' _).2
          ((hF.isCompleteSegalSpace_iff h.toIsSegalSpace).1 h)
    exact ⟨injectiveFibrations_iff.2 hY, fun _ _ _ ⟨s⟩ => key s⟩

end Published3.Links.RezkLocalization
