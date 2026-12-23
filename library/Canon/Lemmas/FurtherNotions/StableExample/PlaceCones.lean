import Canon.Lemmas.InfinityCat.RightComplete.Restriction
import Canon.Lemmas.FurtherNotions.StableExample.PlaceFamilies

/-!
# Colimit cones on the integers

The integers below the top followed by further places are the integers followed by these places.
So a cone on the integers that is read through an initial arrow out of a universal apex is a
colimit cone.

## Main definitions and results

* `FurtherNotions.StableExample.Places.toPlaces`, `FurtherNotions.StableExample.Places.ofPlaces`: the cones
  of the integers below the top as places.
* `FurtherNotions.StableExample.Places.ofIndex`, `FurtherNotions.StableExample.Places.toIndex`: the
  integers with a top as places.
* `FurtherNotions.StableExample.Places.isColimitOver_of_isStronglyInitial`: the colimit cone.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.DGNerve
  InfinityCat.RightCompleteness FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace FurtherNotions.StableExample.Places

/-- The integers below the top. -/
abbrev UnderTop : Type w := KanExtension.Below.{w, w} isLevel top.{w}

/-- An integer below the top. -/
def underTop (a : ℤ) : UnderTop.{w} :=
  CostructuredArrow.mk (Y := (⟨idx a, fun e => WithTop.coe_ne_top (congrArg ULift.down e)⟩ :
    ObjectProperty.FullSubcategory isLevel.{w})) (homOfLE (ULift.up_le.2 le_top))

/-- The integer of an index below the top. -/
def levelUnder (x : UnderTop.{w}) : ℤ :=
  (levelOfNeTop x.left.obj x.left.property).down

theorem underTop_levelUnder (x : UnderTop.{w}) : underTop (levelUnder x) = x := by
  obtain ⟨⟨i, hi⟩, ⟨⟨⟩⟩, f⟩ := x
  obtain ⟨_ | j⟩ := i
  · exact absurd rfl hi
  · rfl

theorem levelUnder_mono {x y : UnderTop.{w}} (f : x ⟶ y) : levelUnder x ≤ levelUnder y :=
  WithTop.coe_le_coe.1 (by
    rw [levelUnder, levelUnder, levelOfNeTop, levelOfNeTop, WithTop.coe_untop, WithTop.coe_untop]
    exact ULift.down_le.2 (leOfHom f.left.hom))

instance : Quiver.IsThin UnderTop.{w} := fun _ _ =>
  ⟨fun _ _ => CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩

variable {r : ℕ}

instance : Quiver.IsThin (Join UnderTop.{w} (Fin (r + 1))) := fun _ _ => ⟨fun f g => by
  cases f with
  | left a b f => cases g with | left a b g => exact congrArg _ (Subsingleton.elim f g)
  | right a b f => cases g with | right a b g => exact congrArg _ (Subsingleton.elim f g)
  | edge a b => cases g with | edge a b => rfl⟩

variable (r) in
/-- The places of the integers below the top and of the vertices after them. -/
def toPlaces : Join UnderTop.{w} (Fin (r + 1)) ⥤ Places.{w} r where
  obj
    | .left x => low (levelUnder x)
    | .right i => high i
  map f := homOfLE (by
    cases f with
    | left a b f => exact low_le_low.2 (levelUnder_mono f)
    | right a b f => exact high_le_high.2 (leOfHom f)
    | edge a b => exact low_le_high _ _)

variable (r) in
/-- The places as integers below the top and vertices after them. -/
def ofPlaces : Places.{w} r ⥤ Join UnderTop.{w} (Fin (r + 1)) where
  obj x := (ofLex (ULift.down x)).elim (fun a => .left (underTop a)) .right
  map {x y} f := Nonempty.some (by
    obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := cases x <;> obtain ⟨b, rfl⟩ | ⟨j, rfl⟩ := cases y
    · exact ⟨(Join.inclLeft _ _).map (CostructuredArrow.homMk (ObjectProperty.homMk (homOfLE
        (ULift.up_le.2 (WithTop.coe_le_coe.2 (low_le_low.1 (leOfHom f))))))
          (Subsingleton.elim _ _))⟩
    · exact ⟨Join.edge _ _⟩
    · exact (not_high_le_low _ _ (leOfHom f)).elim
    · exact ⟨(Join.inclRight _ _).map (homOfLE (high_le_high.1 (leOfHom f)))⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem toPlaces_ofPlaces : toPlaces.{w} r ⋙ ofPlaces r = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun _ _ _ => Subsingleton.elim _ _
  rcases x with x | i
  · exact congrArg Join.left (underTop_levelUnder x)
  · rfl

/-- The integers with one place after them, sent to one of the further places. -/
def atPlace (i : Fin (r + 1)) : Places.{w} 0 ⥤ Places.{w} r :=
  (elim ⟨low, fun _ _ => low_le_low.2⟩ (OrderHom.const _ (high i))
    fun a _ => low_le_high a i).monotone.functor

theorem atPlace_ofPlaces :
    atPlace.{w} 0 ⋙ ofPlaces (r + 1) = ofPlaces 0 ⋙ NerveCone.inclZero _ (r + 1) := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := cases x <;> rfl

/-- A chain of integers followed by one of the further places. -/
theorem nerveMap_atPlace_joinChain (i : Fin (r + 1)) {a : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) :
    (nerveMap (atPlace i)).app (op ⦋a + 0 + 1⦌) (joinChain κ OrderHom.id) =
      joinChain κ (OrderHom.const (Fin (0 + 1)) i) := by
  refine nerve.ext_of_isThin (funext fun z => ?_)
  change (atPlace i).obj ((joinChain κ OrderHom.id : ComposableArrows (Places.{w} 0) _).obj z) =
    (joinChain κ (OrderHom.const (Fin (0 + 1)) i) : ComposableArrows (Places.{w} r) _).obj z
  obtain ⟨l, rfl⟩ | ⟨j, rfl⟩ := join_cases (a := a) (n := 0) z
  · rw [joinChain_joinLeft, joinChain_joinLeft]
    rfl
  · rw [joinChain_joinRight, joinChain_joinRight]
    rfl

/-- The indices are the integers with one place after them. -/
def ofIndex : Index.{w} ⥤ Places.{w} 0 :=
  ((WithTop.monotone_iff (f := WithTop.recTopCoe (high 0) low)).2
    ⟨fun _ _ => low_le_low.2, fun a => low_le_high a 0⟩ |>.comp
      (show Monotone (ULift.down : Index.{w} → WithTop ℤ) from fun _ _ => ULift.down_le.2)).functor

/-- The integers with one place after them are the indices. -/
def toIndex : Places.{w} 0 ⥤ Index.{w} :=
  (elim (β := Index.{w}) ⟨idx, fun _ _ h => ULift.up_le.2 (WithTop.coe_le_coe.2 h)⟩
    (OrderHom.const _ top) fun _ _ => ULift.up_le.2 le_top).monotone.functor

theorem ofIndex_toIndex : ofIndex.{w} ⋙ toIndex = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun _ _ _ => Subsingleton.elim _ _
  rcases x with ⟨_ | a⟩ <;> rfl

theorem topCone_ofIndex : topCone.{w} ⋙ ofIndex = toPlaces 0 := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun _ _ _ => Subsingleton.elim _ _
  rcases x with x | i
  · rw [← underTop_levelUnder x]
    rfl
  · exact congrArg high (Subsingleton.elim (α := Fin 1) _ _)

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C} {T : C}
  {p : (adjacentChains.{max u v} : SSet.{max u v}) ⟶ (objectsIn k P : SSet.{max u v})}
  {b : TopCocone (p ≫ (objectsIn k P).ι) T}

/-- **A cone read through an initial arrow out of a universal apex is a colimit cone.** -/
theorem isColimitOver_of_isStronglyInitial [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hb : b.IsUniversal P) {s : (apexSlice k P T) _⦋0⦌} (hs : IsStronglyInitial s)
    {g : nerve (Places.{max u v} 0) ⟶ (objectsIn k P : SSet.{max u v})}
    (hg : adjacentChains.ι ≫ lows 0 ≫ g = p)
    (hgs : ∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
      IsThrough (b.simplex κ) s.1 (g.app (op ⦋a + 0 + 1⦌) (joinChain κ.1 OrderHom.id)).1) :
    NerveCone.IsColimitOver (Limits.terminal.from (objectsIn k P : SSet.{max u v}))
      (nerveMap topCone ≫ nerveMap ofIndex ≫ g) := by
  intro r f w _ hf
  let R : (chainsWith (Misses.{max u v} (r := r + 1)) misses_anti : SSet.{max u v}) ⟶
      (NerveCone.rim UnderTop.{max u v} (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift (Subcomplex.ι _ ≫ nerveMap (ofPlaces (r + 1))) (by
      rintro d _ ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := x.2
      refine ⟨i, fun j hj => ?_⟩
      change (ofPlaces (r + 1)).obj
        ((x.1 : ComposableArrows (Places.{max u v} (r + 1)) _).obj j) = _ at hj
      obtain ⟨a, ha⟩ | ⟨l, hl⟩ := cases
        ((x.1 : ComposableArrows (Places.{max u v} (r + 1)) _).obj j)
      · rw [← ha] at hj
        exact nomatch hj
      · rw [← hl] at hj
        exact hi ⟨j, hl.symm.trans (congrArg high (Join.right.inj hj))⟩)
  have hR : ∀ {d : ℕ} (x : (nerve (Places.{max u v} 0)) _⦋d⦌)
      {x' : (nerve (Places.{max u v} (r + 1))) _⦋d⦌} (hx : Misses (Set.range x'.obj)),
      (nerveMap (atPlace 0)).app _ x = x' →
      (R ≫ f).app (op ⦋d⦌) ⟨x', hx⟩ = g.app _ x := by
    rintro d x _ hx rfl
    have e : R.app (op ⦋d⦌) ⟨_, hx⟩ =
        (NerveCone.toRim r).app _ ((nerveMap (ofPlaces 0)).app _ x) :=
      Subtype.ext (congrArg (fun F : Places.{max u v} 0 ⥤ _ =>
        (nerveMap F).app (op ⦋d⦌) x) (atPlace_ofPlaces (r := r)))
    have e' : (nerveMap (topCone ⋙ ofIndex)).app (op ⦋d⦌)
        ((nerveMap (ofPlaces 0)).app _ x) = x := by
      rw [topCone_ofIndex]
      refine nerve.ext_of_isThin (funext fun i => ?_)
      change (toPlaces 0).obj ((ofPlaces 0).obj (chainHom x i)) = chainHom x i
      obtain ⟨a, ha⟩ | ⟨l, hl⟩ := cases (chainHom x i)
      · rw [← ha]
        rfl
      · rw [← hl]
        rfl
    refine (congrArg (f.app (op ⦋d⦌)) e).trans ?_
    exact (congrArg (fun φ => φ.app (op ⦋d⦌) ((nerveMap (ofPlaces 0)).app _ x)) hf).trans
      (congrArg (g.app (op ⦋d⦌)) e')
  obtain ⟨G, hG⟩ := exists_extension_of_isStronglyInitial hb hs (R ≫ f)
    (fun {a} κ => (hR ((lows 0).app _ κ.1) _ rfl).trans
      (congrArg (fun φ => φ.app (op ⦋a⦌) κ) hg))
    fun a κ h => Eq.mpr (congrArg (IsThrough (b.simplex κ) s.1) (congrArg Subtype.val
      (hR (joinChain κ.1 OrderHom.id) h (nerveMap_atPlace_joinChain 0 κ.1)))) (hgs a κ)
  refine ⟨nerveMap (toPlaces (r + 1)) ≫ G, ?_, Limits.terminal.hom_ext _ _⟩
  ext ⟨⟨d⟩⟩ x
  have e : (nerveMap (ofPlaces (r + 1))).app (op ⦋d⦌)
      ((nerveMap (toPlaces (r + 1))).app (op ⦋d⦌) x.1) = x.1 :=
    congrArg (fun F : Join UnderTop.{max u v} (Fin (r + 2)) ⥤ _ => (nerveMap F).app (op ⦋d⦌) x.1)
      toPlaces_ofPlaces
  have hx : Misses (Set.range ((nerveMap (toPlaces (r + 1))).app (op ⦋d⦌) x.1).obj) := by
    obtain ⟨l, hl⟩ := x.2
    refine ⟨l, fun ⟨i, hi⟩ => hl i ?_⟩
    exact (Functor.congr_obj toPlaces_ofPlaces (x.1.obj i)).symm.trans
      (congrArg (ofPlaces (r + 1)).obj hi)
  refine (congrArg (fun φ => φ.app (op ⦋d⦌) ⟨_, hx⟩) hG).trans ?_
  exact congrArg (f.app (op ⦋d⦌)) (Subtype.ext e)

end FurtherNotions.StableExample.Places
