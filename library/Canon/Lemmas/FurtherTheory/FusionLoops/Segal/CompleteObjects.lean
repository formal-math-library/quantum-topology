import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NFold
import Canon.Lemmas.HigherCat.LoopingHybrid

/-!
# Equivalent objects of complete fold Segal spaces

* `isCompleteNFoldSegal_homSpace`: the arrows between two objects of a complete (n+1)-fold Segal
  space form a complete n-fold Segal space.
* `isEquivalentObj_iff_of_isCompleteNFoldSegal`: in a complete n-fold Segal space two objects are
  equivalent exactly when they lie in the same path component of the space of objects.
* `isEquivalentObj_trans_of_isCompleteNFoldSegal`: in a complete n-fold Segal space equivalence of
  objects is transitive.
* `isCompleteSegalSpace_zeroSlice`: the levels `X_{m, 0, …, 0}` of a complete (n+1)-fold Segal
  space form a complete Segal space.
* `isCompleteNFoldSegal_curry_obj`: the space of arrows at `⦋a⦌` in the first direction of a
  complete fold Segal space is complete.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open NUpleSimplicialSpace

/-! ### The spaces of arrows in all levels and all simplicial degrees -/

/-! ### The arrows of a constant diagram on a Kan complex are the paths -/

/-! ### The arrows of a fold Segal space -/

/-- The arrows between two objects of a complete (n+1)-fold Segal space form a complete n-fold
Segal space. -/
theorem isCompleteNFoldSegal_homSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) (x y : X.Obj) : IsCompleteNFoldSegal (X.homSpace x y) :=
  have h' : IsHybrid 0 (X.homSpace x y) :=
    IsHybrid.homSpace (m := 0) ⟨h.1, h.2.1, fun i _ => h.2.2 i, fun j hj => absurd hj (by omega)⟩
      x y
  ⟨h'.1, h'.2.1, fun i => h'.2.2.1 i (Nat.zero_le _)⟩

/-! ### The spaces of arrows are homotopy fibres -/

end HigherCat

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n : ℕ}

/-- Slicing in the first direction at the zero multi-index is the functor that puts a simplex
in the first place and the zero multi-index in the other places. -/
theorem sliceFunctor_zero_zeroIndex :
    sliceFunctor 0 (zeroIndex (n + 1)) =
      Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.cases rfl (fun i => ?_) i
  show (if i.succ = 0 then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj ⦋0⦌) = _
  rw [if_neg (Fin.succ_ne_zero i)]
  rfl

/-- The slice of an (n+1)-uple simplicial space in the first direction at the zero multi-index
is its simplicial space of the levels `X_{m, 0, …, 0}`. -/
theorem slice_zero_zeroIndex (X : NUpleSimplicialSpace.{u} (n + 1)) :
    X.slice 0 (zeroIndex (n + 1)) = X.zeroSlice := by
  show (sliceFunctor 0 (zeroIndex (n + 1))).op ⋙ X = _
  rw [sliceFunctor_zero_zeroIndex]
  rfl

/-- The levels `X_{m, 0, …, 0}` of a complete (n+1)-fold Segal space form a complete Segal
space. -/
theorem isCompleteSegalSpace_zeroSlice {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) : IsCompleteSegalSpace X.zeroSlice := by
  rw [← slice_zero_zeroIndex]
  exact ((isCompleteNFoldSegal_succ_iff_atFirstIndex X).1 h).2.2

/-- Two objects of an (n+1)-uple simplicial space lie in the same path component of the space
of objects exactly when they do as points of level `0` of the simplicial space of the levels
`X_{m, 0, …, 0}`: the two spaces are isomorphic. -/
theorem π₀_mk_objZero_eq_iff (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    (SSet.π₀.mk (X.objZero x) : SSet.π₀ (X.zeroSlice _⦋0⦌)) = SSet.π₀.mk (X.objZero y) ↔
      SSet.π₀.mk x = SSet.π₀.mk y := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have hg : g ≫ toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) = 𝟙 _ := hom_zeroIndex_ext _ _
  have hret : X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫ X.map g.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hg, op_id, X.map_id]
  have e : ∀ z : X.Obj,
      SSet.mapπ₀ (X.map g.op)
        (SSet.π₀.mk ((X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app
          (op ⦋0⦌) z)) = SSet.π₀.mk z := by
    intro z
    rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (congrArg (fun φ => φ.app (op ⦋0⦌) z) hret)
  constructor
  · intro h
    have h' := congrArg (SSet.mapπ₀ (X.map g.op)) h
    exact (e x).symm.trans (h'.trans (e y))
  · intro h
    exact congrArg (SSet.mapπ₀ (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)) h

/-- If arrows of an (n+1)-uple simplicial space `X` are equivalent exactly when they lie in the
same path component of the space of arrows, then two objects of `X` are equivalent exactly
when path components `u` and `v` of arrows between them, one in each direction, compose to the
components of the identity arrows in the simplicial space of the levels `X_{m, 0, …, 0}`. -/
theorem isEquivalentObj_iff_exists_isComposite_zeroSlice (X : NUpleSimplicialSpace.{u} (n + 1))
    (hq : ∀ (a b : X.Obj) (f g : (X.homSpace a b).Obj),
      (Quot.mk _ f : Quot (IsEquivalentObj (X.homSpace a b))) = Quot.mk _ g ↔
        (SSet.π₀.mk f : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) =
          SSet.π₀.mk g) (x y : X.Obj) :
    IsEquivalentObj X x y ↔
      ∃ (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)))
        (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero x))),
        IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero x) u v
            (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) ∧
          IsComposite X.zeroSlice (x := X.objZero y) (y := X.objZero x) (z := X.objZero y) v u
            (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero y))) := by
  constructor
  · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
    obtain ⟨f, rfl⟩ := Quot.exists_rep u
    obtain ⟨g, rfl⟩ := Quot.exists_rep v
    have e1 := (hq x y (objMap (X.compFirst x y x) t) f).1 h1
    have e2 := (hq y x (objMap (X.compSecond x y x) t) g).1 h2
    have e3 := ((hq x x (objMap (X.compComposite x y x) t) (X.idHom x)).1 h3).trans
      (congrArg SSet.π₀.mk (X.idHom_eq_idPoint x))
    have e1' := (hq y x (objMap (X.compFirst y x y) t') g).1 h1'
    have e2' := (hq x y (objMap (X.compSecond y x y) t') f).1 h2'
    have e3' := ((hq y y (objMap (X.compComposite y x y) t') (X.idHom y)).1 h3').trans
      (congrArg SSet.π₀.mk (X.idHom_eq_idPoint y))
    exact ⟨SSet.π₀.mk f, SSet.π₀.mk g, ⟨t, e1, e2, e3⟩, ⟨t', e1', e2', e3'⟩⟩
  · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective v
    have e1 := (hq x y (objMap (X.compFirst x y x) t) f).2 h1
    have e2 := (hq y x (objMap (X.compSecond x y x) t) g).2 h2
    have e3 := (hq x x (objMap (X.compComposite x y x) t) (X.idHom x)).2
      (h3.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint x)).symm)
    have e1' := (hq y x (objMap (X.compFirst y x y) t') g).2 h1'
    have e2' := (hq x y (objMap (X.compSecond y x y) t') f).2 h2'
    have e3' := (hq y y (objMap (X.compComposite y x y) t') (X.idHom y)).2
      (h3'.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint y)).symm)
    exact ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, e1, e2, e3⟩, ⟨t', e1', e2', e3'⟩⟩

/-- In a complete n-fold Segal space two objects are equivalent exactly when they lie in the
same path component of the space of objects. By induction on `n`: the spaces of arrows are
complete, so classes of arrows are path components of arrows, and the levels `X_{m, 0, …, 0}`
form a complete Segal space, where isomorphic objects lie in one path component. -/
theorem isEquivalentObj_iff_of_isCompleteNFoldSegal {X : NUpleSimplicialSpace.{u} n}
    (h : IsCompleteNFoldSegal X) (x y : X.Obj) :
    IsEquivalentObj X x y ↔ SSet.π₀.mk x = SSet.π₀.mk y := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    have ih' : ∀ (a b : X.Obj) (f g : (X.homSpace a b).Obj),
        IsEquivalentObj (X.homSpace a b) f g ↔ SSet.π₀.mk f = SSet.π₀.mk g := fun a b =>
      ih (isCompleteNFoldSegal_homSpace h a b)
    have hq : ∀ (a b : X.Obj) (f g : (X.homSpace a b).Obj),
        Quot.mk (IsEquivalentObj (X.homSpace a b)) f = Quot.mk _ g ↔
          SSet.π₀.mk f = SSet.π₀.mk g := fun a b f g =>
      ((⟨fun f => (ih' a b f f).2 rfl, fun h => (ih' a b _ _).2 ((ih' a b _ _).1 h).symm,
        fun h h' => (ih' a b _ _).2 (((ih' a b _ _).1 h).trans ((ih' a b _ _).1 h'))⟩ :
          Equivalence (IsEquivalentObj (X.homSpace a b))).quot_mk_eq_iff f g).trans
        (ih' a b f g)
    rw [isEquivalentObj_iff_exists_isComposite_zeroSlice X hq, ← isEquivalentObj_ofSimplicial_iff,
      isEquivalentObj_ofSimplicial_iff_of_isCompleteSegalSpace _
        (isCompleteSegalSpace_zeroSlice h)]
    exact π₀_mk_objZero_eq_iff X x y

/-- In a complete n-fold Segal space equivalence of objects is transitive. -/
theorem isEquivalentObj_trans_of_isCompleteNFoldSegal {X : NUpleSimplicialSpace.{u} n}
    (h : IsCompleteNFoldSegal X) {x y z : X.Obj} (hxy : IsEquivalentObj X x y)
    (hyz : IsEquivalentObj X y z) : IsEquivalentObj X x z :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal h x z).2
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal h x y).1 hxy).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal h y z).1 hyz))

end HigherCat

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace FusionFieldTheory.ZeroUniverse

open _root_.HigherCat HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The space of arrows at `⦋a⦌` in the first direction of a complete fold Segal space is
complete. -/
theorem isCompleteNFoldSegal_curry_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) (a : SimplexCategory) :
    IsCompleteNFoldSegal (X.curry.obj (op a)) :=
  ⟨h.1.curry_obj a, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj a⟩

end FusionFieldTheory.ZeroUniverse

end FurtherTheory.FusionLoops
