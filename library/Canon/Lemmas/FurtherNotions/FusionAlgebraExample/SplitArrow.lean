/-
Triangles whose long edge becomes degenerate under a fully faithful map.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowIsoClass
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar

/-!
# Split arrows from triangles

* `FurtherNotions.FusionAlgebraExample.isSplitMono_homMk`: if the long edge of a triangle becomes
  degenerate, up to a path, under a map that reflects isomorphisms, then every arrow in the
  component of the image of the first edge under any other map gives a split monomorphism of the
  homotopy category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  FurtherTheory.FusionLoops

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherNotions.FusionAlgebraExample

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{0} (n + 1)}

/-- A map of fold Segal spaces that is a Dwyer–Kan equivalence on all spaces of arrows reflects the
isomorphisms of the homotopy categories. -/
theorem reflectsIsomorphisms_hoCatMap (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (f : X ⟶ Y)
    (hf : ∀ x y : X.Obj, IsDwyerKanEquivalence (homSpaceMap f x y)) :
    (hoCat.map f).ReflectsIsomorphisms := by
  have hbij : ∀ x y : X.Obj, Function.Bijective (Quot.map (objMap (homSpaceMap f x y))
      fun _ _ h => isEquivalentObj_objMap (homSpaceMap f x y) h) := fun x y =>
    (hf x y).bijective_quot_map (hX.homSpace x y) (hY.homSpace _ _)
  have : (hoCat.map f).Full := ⟨fun {p q} φ => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq hY.isSegalSpace_zeroSlice (x := objMap f x)
      (y := objMap f y) φ
    obtain ⟨v, hv⟩ := (hbij x y).2 (Quot.mk _ c)
    obtain ⟨a, rfl⟩ := Quot.exists_rep v
    exact ⟨hoCat.homMk a, (hoCat.map_map_homMk f a).trans (hoCat.homMk_congr hv)⟩⟩
  have : (hoCat.map f).Faithful := ⟨fun {p q} g₁ g₂ hg => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX.isSegalSpace_zeroSlice g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hX.isSegalSpace_zeroSlice g₂
    replace hg := (hoCat.map_map_homMk f a).symm.trans (hg.trans (hoCat.map_map_homMk f b))
    exact hoCat.homMk_congr ((hbij x y).1 (Quot.sound
      ((HigherCat.HoCatSanity.hoCat.homMk_eq_iff_of_isNFoldSegal hY _ _).1 hg)))⟩
  infer_instance

/-- The edge underneath the arrow of an edge with constant paths. -/
theorem homSpaceArrow_edgeArrow {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    objMap (homSpaceArrow X x y) (hoCat.edgeArrow X e hs ht) = e := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  exact (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e)

/-- The edges of a triangle underlie arrows that compose. -/
theorem exists_comp_of_triangle (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) :
    ∃ (x y z : X.Obj) (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj)
      (c : (X.homSpace x z).Obj), hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c ∧
        objMap (homSpaceArrow X x y) a = (X.zeroSlice.δ 2).app (op ⦋0⦌) t ∧
        objMap (homSpaceArrow X x z) c = (X.zeroSlice.δ 1).app (op ⦋0⦌) t := by
  obtain ⟨x, hx⟩ := ArrowIsoClass.exists_objZero_eq (triangleVertex X.zeroSlice t 0)
  obtain ⟨y, hy⟩ := ArrowIsoClass.exists_objZero_eq (triangleVertex X.zeroSlice t 1)
  obtain ⟨z, hz⟩ := ArrowIsoClass.exists_objZero_eq (triangleVertex X.zeroSlice t 2)
  exact ⟨x, y, z, _, _, _, hoCat.homOfEdge_comp_of_triangle X t hx.symm hy.symm hz.symm,
    homSpaceArrow_edgeArrow _ _ _, homSpaceArrow_edgeArrow _ _ _⟩

/-- A map sends the edge underneath an arrow to the one underneath its image. -/
theorem homSpaceArrow_objMap (φ : X ⟶ Y) {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    objMap (homSpaceArrow Y _ _) (objMap (homSpaceMap φ x y) a) =
      objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow X x y) a) :=
  congrArg (fun m => objMap m a) (SplitBar.homSpaceMap_comp_homSpaceArrow φ x y)

/-- A morphism isomorphic to a split monomorphism is one. -/
theorem isSplitMono_of_iso {C : Type*} [Category* C] {a b c d : C} {f : a ⟶ b} {g : c ⟶ d}
    (i : Arrow.mk f ≅ Arrow.mk g) (hg : IsSplitMono g) : IsSplitMono f := by
  have hw : f ≫ i.hom.right = i.hom.left ≫ g := i.hom.w.symm
  exact IsSplitMono.mk' ⟨i.hom.right ≫ retraction g ≫ i.inv.left, by
    rw [reassoc_of% hw, IsSplitMono.id_assoc]
    exact Arrow.hom_inv_id_left i⟩

/-- If the long edge of a triangle `t` becomes degenerate, up to a path, under a map `φ` that
reflects isomorphisms, and an arrow `f` lies in the component of the image of the first edge of `t`
under some map `ψ`, then the class of `f` is a split monomorphism. -/
theorem isSplitMono_homMk (φ : X ⟶ Y) [(hoCat.map φ).ReflectsIsomorphisms] (ψ : X ⟶ Z)
    (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) (q : Y.Obj)
    (h₁ : (SSet.π₀.mk (objMap ((curryMap φ).app (op ⦋1⦌)) ((X.zeroSlice.δ 1).app (op ⦋0⦌) t)) :
      SSet.π₀ (Y.zeroSlice _⦋1⦌)) = SSet.π₀.mk (objMap (homSpaceArrow Y q q) (Y.idHom q)))
    {x y : Z.Obj} (f : (Z.homSpace x y).Obj)
    (h₂ : (SSet.π₀.mk (objMap (homSpaceArrow Z x y) f) : SSet.π₀ (Z.zeroSlice _⦋1⦌)) =
      SSet.π₀.mk (objMap ((curryMap ψ).app (op ⦋1⦌)) ((X.zeroSlice.δ 2).app (op ⦋0⦌) t))) :
    IsSplitMono (hoCat.homMk f) := by
  obtain ⟨x₀, x₁, x₂, a, b, c, hc, ha, hc'⟩ := exists_comp_of_triangle t
  -- the long edge is an isomorphism
  have : IsIso (hoCat.homMk c) := by
    obtain ⟨i⟩ := nonempty_arrowIso_of_π₀_mk_eq (objMap (homSpaceMap φ x₀ x₂) c) (Y.idHom q)
      ((congrArg SSet.π₀.mk ((homSpaceArrow_objMap φ c).trans (congrArg _ hc'))).trans h₁)
    have : IsIso (hoCat.homMk (Y.idHom q)) := by
      rw [hoCat.homMk_idHom]
      infer_instance
    have : IsIso ((hoCat.map φ).map (hoCat.homMk c)) := by
      rw [hoCat.map_map_homMk]
      exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff i).2 this
    exact isIso_of_reflects_iso _ (hoCat.map φ)
  -- so the first edge is a split monomorphism, and its image too
  obtain ⟨i⟩ := nonempty_arrowIso_of_π₀_mk_eq f (objMap (homSpaceMap ψ x₀ x₁) a)
    (h₂.trans (congrArg SSet.π₀.mk ((homSpaceArrow_objMap ψ a).trans (congrArg _ ha))).symm)
  have : IsSplitMono (hoCat.homMk a) := IsSplitMono.mk' ⟨hoCat.homMk b ≫ inv (hoCat.homMk c), by
    rw [reassoc_of% hc, IsIso.hom_inv_id]⟩
  have : IsSplitMono ((hoCat.map ψ).map (hoCat.homMk a)) := inferInstance
  rw [hoCat.map_map_homMk] at this
  exact isSplitMono_of_iso i this

end FurtherNotions.FusionAlgebraExample
