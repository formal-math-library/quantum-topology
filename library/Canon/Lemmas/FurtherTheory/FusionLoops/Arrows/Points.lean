import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HoPoint
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Homotopy categories of complete values and their categories on points

* `toPoints`: the homotopy category of a complete fold Segal space, on the points of its first
  direction.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- Classes of arrows of a complete fold Segal space are path components. -/
theorem isEquivalentObj_homSpace_iff (hX : IsCompleteNFoldSegal X) (x y : X.Obj)
    (a b : (X.homSpace x y).Obj) :
    IsEquivalentObj (X.homSpace x y) a b ↔
      (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) =
        SSet.π₀.mk b :=
  isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX x y) a b

/-- The homotopy category of a complete fold Segal space, on the points of its first direction. -/
noncomputable def toPoints (hX : IsCompleteNFoldSegal X) :
    hoCat X ⥤ HoPoint (isCompleteSegalSpace_zeroSlice hX).1 :=
  hoCat.lift (fun x => ⟨X.objZero x⟩)
    (fun x y => Quot.lift
      (fun a => (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))))
      fun a b h => (isEquivalentObj_homSpace_iff hX x y a b).1 h)
    (fun x => congrArg SSet.π₀.mk (X.idHom_eq_idPoint x))
    fun _ _ _ t => HoPoint.composite_eq _ ⟨t, rfl, rfl, rfl⟩

/-- The functor to points sends the class of an arrow to its component. -/
theorem toPoints_map_homMk (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (a : (X.homSpace x y).Obj) :
    (toPoints hX).map (hoCat.homMk a) =
      (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) :=
  hoCat.lift_map_homMk _ _ _ _ a

/-- The functor to points is an equivalence. -/
theorem isEquivalence_toPoints (hX : IsCompleteNFoldSegal X) :
    (toPoints hX).IsEquivalence := by
  have hS := (isCompleteSegalSpace_zeroSlice hX).1
  have hex : ∀ (x y z : X.Obj) (u : Quot (IsEquivalentObj (X.homSpace x y)))
      (v : Quot (IsEquivalentObj (X.homSpace y z))),
      ∃ t : (X.compSpace x y z).Obj, Quot.mk _ (objMap (X.compFirst x y z) t) = u ∧
        Quot.mk _ (objMap (X.compSecond x y z) t) = v := fun x y z u v => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep u
    obtain ⟨b, rfl⟩ := Quot.exists_rep v
    obtain ⟨w, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique hS
      (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
    exact ⟨t, hoCat.class_eq_of_π₀_mk_eq h₁, hoCat.class_eq_of_π₀_mk_eq h₂⟩
  obtain ⟨hF, hF'⟩ := hoCat.lift_full_and_faithful hex (fun x => (⟨X.objZero x⟩ : HoPoint hS))
    (fun x y => Quot.lift
      (fun a => (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))))
      fun a b h => (isEquivalentObj_homSpace_iff hX x y a b).1 h)
    (fun x => congrArg SSet.π₀.mk (X.idHom_eq_idPoint x))
    (fun _ _ _ t => HoPoint.composite_eq _ ⟨t, rfl, rfl, rfl⟩) fun x y =>
    ⟨fun p q => by
      obtain ⟨a, rfl⟩ := Quot.exists_rep p
      obtain ⟨b, rfl⟩ := Quot.exists_rep q
      exact fun h => hoCat.class_eq_of_π₀_mk_eq h,
    fun c => by
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
      exact ⟨Quot.mk _ a, rfl⟩⟩
  refine { full := hF, faithful := hF', essSurj := ⟨fun p => ?_⟩ }
  obtain ⟨x, hx⟩ := objZero_surjective X p.point
  exact ⟨hoCat.mk x, ⟨eqToIso (congrArg HoPoint.mk hx)⟩⟩

/-- The map of the levels `(l, 0, …, 0)` of a map. -/
def zeroSliceMap' (f : X ⟶ Y) : X.zeroSlice ⟶ Y.zeroSlice :=
  Functor.whiskerLeft (Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n).op f

/-- The functors to points commute with maps. -/
theorem toPoints_naturality (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (f : X ⟶ Y) :
    hoCat.map f ⋙ toPoints hY = toPoints hX ⋙ HoPoint.map (zeroSliceMap' f) := by
  have hobj : ∀ x : X.Obj, ((zeroSliceMap' f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) =
      Y.objZero (objMap f x) := fun x =>
    congrArg (fun t => t.app (op ⦋0⦌) x)
      (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  refine HoPoint.functor_ext (fun p => ?_) (fun {p q} g => ?_)
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    exact congrArg HoPoint.mk (hobj x).symm
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 g
    change HoPoint.arrow ((toPoints hY).map ((hoCat.map f).map (hoCat.homMk a))) =
      HoPoint.arrow ((HoPoint.map (zeroSliceMap' f)).map ((toPoints hX).map (hoCat.homMk a)))
    rw [hoCat.map_map_homMk, toPoints_map_homMk]
    have key : ∀ (x' y' : (Y.zeroSlice _⦋0⦌) _⦋0⦌)
        (hx : ((zeroSliceMap' f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = x')
        (hy : ((zeroSliceMap' f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero y) = y')
        (α : mapSpace X.zeroSlice (X.objZero x) (X.objZero y) ⟶ mapSpace Y.zeroSlice x' y'),
        (∃ h₁ h₂, α = hoPullback.map ((zeroSliceMap' f).app (op ⦋1⦌)) (𝟙 Δ[0])
          ((zeroSliceMap' f).app (op ⦋0⦌) ⊗ₘ (zeroSliceMap' f).app (op ⦋0⦌)) h₁ h₂) →
        (⟨x', y', SSet.mapπ₀ α (SSet.π₀.mk a)⟩ : HoArrow Y.zeroSlice) =
          ⟨_, _, SSet.mapπ₀ (mapSpace.map (zeroSliceMap' f) (X.objZero x) (X.objZero y))
            (SSet.π₀.mk a)⟩ := by
      rintro x' y' rfl rfl α ⟨h₁, h₂, rfl⟩
      rfl
    refine (congrArg HoPoint.arrow (toPoints_map_homMk hY _)).trans
      (Eq.trans ?_ (key _ _ (hobj x) (hobj y) ((homSpaceMap f x y).app (op (zeroIndex n)))
        ⟨by ext : 1 <;> simp, by ext : 1 <;> simp [SSet.const_comp, hobj], rfl⟩))
    rfl

end BraidedDualizability

end FurtherTheory.FusionLoops
