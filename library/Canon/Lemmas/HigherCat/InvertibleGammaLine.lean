import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.Monoidal.InvertibleTensor
import Canon.TensorCat.TC.Presentation

/-!
# Invertible arrows between invertible objects of a symmetric monoidal Segal space

Let `G` be a functor from Segal's category `Γ` to simplicial spaces that is a symmetric monoidal
Segal space.  In the symmetric monoidal homotopy category of `G⟨1⟩` an isomorphism through
invertible objects has isomorphisms as factors (Schommer-Pries, Tori detect invertibility, §2),
so the two short sides of a triangle of `G⟨1⟩` are invertible as soon as the long side and two
of the vertices are, and so are the two components of an arrow of `G⟨2⟩` with invertible fold
and invertible ends.  An object `x` is invertible when some object of `G⟨2⟩` has `x` as first
component and the unit as fold, up to paths.

## Main results

* `HigherCat.GammaLine.isInvertible_sides_of_isInvertible_δ_one`: triangles.
* `HigherCat.GammaLine.isInvertible_segalMorphism_of_fold`: pairs of arrows.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TensorCat

universe u

namespace HigherCat.GammaLine

open NUpleSimplicialSpace

/-- In the homotopy category of a Segal space `c` is the composite of `a` and `b` exactly when
its path component is the composite of theirs. -/
theorem homMk_comp_eq_iff {X : NUpleSimplicialSpace.{u} 1} (hX : IsSegalSpace X.zeroSlice)
    {x y z : X.Obj} (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj)
    (c : (X.homSpace x z).Obj) :
    hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c ↔
      IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
        (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) := by
  have key : ∀ t : (X.compSpace x y z).Obj,
      (SSet.π₀.mk (objMap (X.compFirst x y z) t) :
          SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) = SSet.π₀.mk a →
      (SSet.π₀.mk (objMap (X.compSecond x y z) t) :
          SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z))) = SSet.π₀.mk b →
      hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk (objMap (X.compComposite x y z) t) :=
    fun t ha hb => by
      rw [← hoCat.homMk_comp t, hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ha),
        hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hb)]
  refine ⟨fun h => ?_, fun ⟨t, ha, hb, hc⟩ => (key t ha hb).trans
    (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hc))⟩
  obtain ⟨_, ⟨t, ha, hb, -⟩, -⟩ := SegalComposition.existsUnique hX
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
  exact ⟨t, ha, hb, hoCat.π₀_mk_eq_of_homMk_eq hX ((key t ha hb).symm.trans h)⟩

/-- In a Segal space the class of an arrow in the homotopy category is an isomorphism exactly
when the arrow is invertible. -/
theorem isIso_homOfEdge_iff {X : NUpleSimplicialSpace.{u} 1} (hX : IsSegalSpace X.zeroSlice)
    {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice f = X.objZero x)
    (ht : edgeTarget X.zeroSlice f = X.objZero y) :
    IsIso (hoCat.homOfEdge f hs ht) ↔ IsInvertible X.zeroSlice f := by
  rw [← SegalPoint.isIso_arrowOf_iff hX (x := ⟨X.objZero x⟩) (y := ⟨X.objZero y⟩) f hs ht,
    hoCat.homOfEdge_eq_homMk]
  have hid : ∀ z : X.Obj, (SSet.π₀.mk (X.idHom z) :
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero z) (X.objZero z))) =
        SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero z)) := fun z =>
    congrArg SSet.π₀.mk (X.idHom_eq_idPoint z)
  constructor
  · rintro ⟨g, hg, hg'⟩
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hX g
    rw [← hoCat.homMk_idHom, homMk_comp_eq_iff hX, hid] at hg hg'
    exact ⟨SSet.π₀.mk b, (SegalPoint.comp_eq_iff _ _ _).2 hg,
      (SegalPoint.comp_eq_iff _ _ _).2 hg'⟩
  · rintro ⟨g, hg, hg'⟩
    obtain ⟨b, rfl⟩ : ∃ b : (X.homSpace y x).Obj, SSet.π₀.mk b = g := SSet.π₀.mk_surjective g
    refine ⟨hoCat.homMk (x := y) (y := x) b, ?_, ?_⟩
    · rw [← hoCat.homMk_idHom, homMk_comp_eq_iff hX, hid]
      exact (SegalPoint.comp_eq_iff _ _ _).1 hg
    · rw [← hoCat.homMk_idHom, homMk_comp_eq_iff hX, hid]
      exact (SegalPoint.comp_eq_iff _ _ _).1 hg'

/-- The image of the class of an arrow under the functor induced by a map into a Segal space is an
isomorphism exactly when the image of the arrow is invertible. -/
theorem isIso_map_homOfEdge_iff {X Y : NUpleSimplicialSpace.{u} 1} (φ : X ⟶ Y)
    (hY : IsSegalSpace Y.zeroSlice) {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    IsIso ((hoCat.map φ).map (hoCat.homOfEdge e hs ht)) ↔ IsInvertible Y.zeroSlice
      ((((curryMap φ).app (op ⦋1⦌)).app (op (zeroIndex 0))).app (op ⦋0⦌) e) := by
  let ψ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap φ) ((evaluation _ _).obj (op (zeroIndex 0)))
  have hz : ∀ z : X.Obj, (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero z) = Y.objZero (objMap φ z) :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
      (φ.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) z
  refine (Iff.of_eq (congrArg (fun v => IsIso v) ((hoCat.map_map_homMk φ _).trans ?_))).trans
    (isIso_homOfEdge_iff hY (x := objMap φ x) (y := objMap φ y) ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌) e)
      ((edgeSource_map ψ e).trans ((congrArg _ hs).trans (hz x)))
      ((edgeTarget_map ψ e).trans ((congrArg _ ht).trans (hz y))))
  refine congrArg (fun t => hoCat.homMk (x := objMap φ x) (y := objMap φ y) t) ?_
  dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

variable {G : SegalGamma ⥤ SimplicialObject SSet.{u}}

/-- An object that is, up to paths, the first component of an object over the unit has an inverse
in the homotopy category. -/
theorem exists_tensor_iso [MonoidalCategory (hoCat ((G ⋙ ofSimplicial).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((G ⋙ ofSimplicial).obj (1 : ℕ)))]
    (h : InducedComparisons (G ⋙ ofSimplicial)) {x : ((G.obj (1 : ℕ)) _⦋0⦌) _⦋0⦌}
    (hx : ∃ (P : ((G.obj (2 : ℕ)) _⦋0⦌) _⦋0⦌) (e : ((G.obj (0 : ℕ)) _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk (((G.map (SegalGamma.segalMorphism 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) P) =
          SSet.π₀.mk x ∧
        SSet.π₀.mk (((G.map foldMorphism).app (op ⦋0⦌)).app (op ⦋0⦌) P) =
          SSet.π₀.mk (((G.map unitMorphism).app (op ⦋0⦌)).app (op ⦋0⦌) e)) :
    ∃ w, Nonempty ((hoCat.mk x : hoCat ((G ⋙ ofSimplicial).obj (1 : ℕ))) ⊗ w ≅ 𝟙_ _) := by
  obtain ⟨P, e, h₀, h₁⟩ := hx
  obtain ⟨i₀⟩ := CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq
    (X := (G ⋙ ofSimplicial).obj (1 : ℕ)) h₀
  obtain ⟨i₁⟩ := CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq
    (X := (G ⋙ ofSimplicial).obj (1 : ℕ)) h₁
  have ef : (SegalGamma.ofFun ![1, 1] : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) =
      foldMorphism :=
    SegalGamma.hom_ext (by decide)
  have eu : SegalGamma.unitHom (1 : ℕ) = unitMorphism := SegalGamma.hom_zero_ext _ _
  refine ⟨(hoCat.map ((G ⋙ ofSimplicial).map (SegalGamma.segalMorphism 2 1))).obj (hoCat.mk P),
    ⟨whiskerRightIso i₀.symm _ ≪≫ h.tensorIso.app (hoCat.mk P) ≪≫ eqToIso (by rw [ef]; rfl) ≪≫
      i₁ ≪≫ eqToIso (by rw [eu]; rfl) ≪≫ (h.unitIso.app (hoCat.mk e)).symm⟩⟩

variable (hG : IsSymmetricMonoidal (G ⋙ ofSimplicial))
include hG

/-- If the long side of a triangle is invertible and its first two vertices are invertible
objects, both short sides are invertible. -/
theorem isInvertible_sides_of_isInvertible_δ_one (t : ((G.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌)
    (h₁ : IsInvertible (G.obj (1 : ℕ)) (((G.obj (1 : ℕ)).δ 1).app (op ⦋0⦌) t))
    (hv : ∀ i : Fin 2, ∃ (P : ((G.obj (2 : ℕ)) _⦋0⦌) _⦋0⦌) (e : ((G.obj (0 : ℕ)) _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk (((G.map (SegalGamma.segalMorphism 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) P) =
          SSet.π₀.mk (triangleVertex (G.obj (1 : ℕ)) t i.castSucc) ∧
        SSet.π₀.mk (((G.map foldMorphism).app (op ⦋0⦌)).app (op ⦋0⦌) P) =
          SSet.π₀.mk (((G.map unitMorphism).app (op ⦋0⦌)).app (op ⦋0⦌) e)) :
    IsInvertible (G.obj (1 : ℕ)) (((G.obj (1 : ℕ)).δ 2).app (op ⦋0⦌) t) ∧
      IsInvertible (G.obj (1 : ℕ)) (((G.obj (1 : ℕ)).δ 0).app (op ⦋0⦌) t) := by
  let := (hoSymmMonoidal hG).1
  let := (hoSymmMonoidal hG).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hG
  let X : NUpleSimplicialSpace.{u} 1 := ofSimplicial.obj (G.obj (1 : ℕ))
  have hX : IsSegalSpace X.zeroSlice := (isNFoldSegal_ofSimplicial_iff _).1 (hG.1 (1 : ℕ))
  have hvx : ∀ i : Fin 3,
      triangleVertex X.zeroSlice t i = X.objZero (triangleVertex (G.obj _) t i) :=
    fun i => (ofSimplicial_objZero _ _).symm
  have hc := hoCat.homOfEdge_comp_of_triangle X t (hvx 0) (hvx 1) (hvx 2)
  have := (isIso_homOfEdge_iff hX ((X.zeroSlice.δ 1).app (op ⦋0⦌) t)
    ((edgeSource_δ X.zeroSlice t 1).trans (hvx 0))
    ((edgeTarget_δ X.zeroSlice t 1).trans (hvx 2))).2 h₁
  rw [← hc] at this
  have hfg := isIso_and_isIso_of_isIso_comp_of_invertible (exists_tensor_iso h (hv 0))
    (exists_tensor_iso h (hv 1))
    (hoCat.homOfEdge (X := X) ((X.zeroSlice.δ 2).app (op ⦋0⦌) t)
      ((edgeSource_δ X.zeroSlice t 2).trans (hvx 0))
      ((edgeTarget_δ X.zeroSlice t 2).trans (hvx 1)))
    (hoCat.homOfEdge (X := X) ((X.zeroSlice.δ 0).app (op ⦋0⦌) t)
      ((edgeSource_δ X.zeroSlice t 0).trans (hvx 1))
      ((edgeTarget_δ X.zeroSlice t 0).trans (hvx 2)))
  exact ⟨(isIso_homOfEdge_iff hX _ _ _).1 hfg.1, (isIso_homOfEdge_iff hX _ _ _).1 hfg.2⟩

/-- If the fold of an arrow of `G⟨2⟩` is invertible and the ends of its two components are
invertible objects, both components are invertible. -/
theorem isInvertible_segalMorphism_of_fold (q : ((G.obj (2 : ℕ)) _⦋1⦌) _⦋0⦌)
    (hq : IsInvertible (G.obj (1 : ℕ)) (((G.map foldMorphism).app (op ⦋1⦌)).app (op ⦋0⦌) q))
    (hv : ∀ β i : Fin 2, ∃ (P : ((G.obj (2 : ℕ)) _⦋0⦌) _⦋0⦌)
      (e : ((G.obj (0 : ℕ)) _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk (((G.map (SegalGamma.segalMorphism 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) P) =
          SSet.π₀.mk (((G.map (SegalGamma.segalMorphism 2 β)).app (op ⦋0⦌)).app (op ⦋0⦌)
            (((G.obj (2 : ℕ)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) q)) ∧
        SSet.π₀.mk (((G.map foldMorphism).app (op ⦋0⦌)).app (op ⦋0⦌) P) =
          SSet.π₀.mk (((G.map unitMorphism).app (op ⦋0⦌)).app (op ⦋0⦌) e))
    (β : Fin 2) :
    IsInvertible (G.obj (1 : ℕ))
      (((G.map (SegalGamma.segalMorphism 2 β)).app (op ⦋1⦌)).app (op ⦋0⦌) q) := by
  let := (hoSymmMonoidal hG).1
  let := (hoSymmMonoidal hG).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hG
  let X : ℕ → NUpleSimplicialSpace.{u} 1 := fun m => ofSimplicial.obj (G.obj m)
  have hX : IsSegalSpace (X 1).zeroSlice := (isNFoldSegal_ofSimplicial_iff _).1 (hG.1 (1 : ℕ))
  let f := hoCat.homOfEdge (X := X 2) (x := edgeSource (G.obj (2 : ℕ)) q)
    (y := edgeTarget (G.obj (2 : ℕ)) q) q (ofSimplicial_objZero _ _).symm
    (ofSimplicial_objZero _ _).symm
  have key : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      IsIso ((hoCat.map ((G ⋙ ofSimplicial).map g)).map f) ↔
        IsInvertible (G.obj (1 : ℕ)) (((G.map g).app (op ⦋1⦌)).app (op ⦋0⦌) q) := fun g =>
    isIso_map_homOfEdge_iff ((G ⋙ ofSimplicial).map g) hX (x := edgeSource (G.obj (2 : ℕ)) q)
      (y := edgeTarget (G.obj (2 : ℕ)) q) q (ofSimplicial_objZero _ _).symm
      (ofSimplicial_objZero _ _).symm
  have ef : (SegalGamma.ofFun ![1, 1] : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) =
      foldMorphism :=
    SegalGamma.hom_ext (by decide)
  have := (key foldMorphism).2 hq
  rw [← ef] at this
  have : IsIso ((hoCat.map ((G ⋙ ofSimplicial).map (SegalGamma.segalMorphism 2 0))).map f ⊗ₘ
      (hoCat.map ((G ⋙ ofSimplicial).map (SegalGamma.segalMorphism 2 1))).map f) :=
    (NatIso.isIso_map_iff h.tensorIso f).2 this
  have hfg := @isIso_and_isIso_of_isIso_tensorHom _ _ _ _ _ _ _ _ (exists_tensor_iso h (hv 0 0))
    (exists_tensor_iso h (hv 0 1)) (exists_tensor_iso h (hv 1 0))
    ((hoCat.map ((G ⋙ ofSimplicial).map (SegalGamma.segalMorphism 2 0))).map f)
    ((hoCat.map ((G ⋙ ofSimplicial).map (SegalGamma.segalMorphism 2 1))).map f) this
  fin_cases β
  exacts [(key _).1 hfg.1, (key _).1 hfg.2]

end HigherCat.GammaLine
