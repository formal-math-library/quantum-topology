import Canon.HigherCat.LoopAction
import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherFusion.Ribbon.Examples.LoopExample

/-!
# Automorphisms in the truncation of the category of loops

The class of a loop of objects is an isomorphism of the homotopy category, and in the classifying
space of a group it is the identity only for the loop of the unit.  So the truncation of the
category of loops of a non-trivial abelian group has an automorphism other than an identity.

## Main results

* `HigherFusion.LoopExample.isIso_homOfPath_path`
* `HigherFusion.LoopExample.exists_iso_ne_id`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat MonoidalCategory
  CartesianMonoidalCategory NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.LoopExample

variable {X : NUpleSimplicialSpace.{0} (0 + 1)}

/-- The class of a path of objects is an isomorphism. -/
theorem isIso_homOfPath_path {x y : X.Obj} (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    IsIso (hoCat.homOfPath q h₀ h₁) := by
  let S := X.zeroSlice
  let s := (S.σ 0).app (op ⦋0⦌) (X.objZero x)
  let d := (S.σ 0).app (op ⦋0⦌) s
  let c : Δ[1] ⟶ S _⦋0⦌ := SSet.const (X.objZero x)
  have hd : ∀ j : Fin 3, triangleVertex S d j = X.objZero x := fun j => by
    have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [d, s, triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, h, op_id, S.map_id]
    rfl
  have q₀ : ∀ j : Fin 3, intervalVertex 0 ≫ q = SSet.const (triangleVertex S d j) := fun j => by
    rw [h₀, hd]
  have c₀ : ∀ j : Fin 3, intervalVertex 0 ≫ c = SSet.const (triangleVertex S d j) := fun j => by
    rw [SSet.comp_const, hd]
  have c₁ : intervalVertex 1 ≫ c = SSet.const (X.objZero x) := SSet.comp_const _ _
  have as : intervalVertex 0 ≫ q = SSet.const (edgeSource S s) := by
    rw [h₀, mapSpace.edgeSource_σ]
  have at' : intervalVertex 0 ≫ q = SSet.const (edgeTarget S s) := by
    rw [h₀, mapSpace.edgeTarget_σ]
  have bs : intervalVertex 0 ≫ c = SSet.const (edgeSource S s) := by
    rw [SSet.comp_const, mapSpace.edgeSource_σ]
  have bt : intervalVertex 0 ≫ c = SSet.const (edgeTarget S s) := by
    rw [SSet.comp_const, mapSpace.edgeTarget_σ]
  let back : (X.homSpace y x).Obj :=
    SSet.yonedaEquiv (mapSpace.pathPoint S s q c as h₁ bt c₁)
  let t : (compSpace S (X.objZero x) (X.objZero y) (X.objZero x)) _⦋0⦌ :=
    SSet.yonedaEquiv (compSpace.pathPoint S d c q c (c₀ 0) c₁ (q₀ 1) h₁ (c₀ 2) c₁)
  let t' : (compSpace S (X.objZero y) (X.objZero x) (X.objZero y)) _⦋0⦌ :=
    SSet.yonedaEquiv (compSpace.pathPoint S d q c q (q₀ 0) h₁ (c₀ 1) c₁ (q₀ 2) h₁)
  have f₁ : (compSpace.first S _ _ _).app (op ⦋0⦌) t =
      SSet.yonedaEquiv (mapSpace.pathPoint S s c q bs c₁ at' h₁) :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ _ 2) _ _ _ _ _ _ _ _)))
  have f₂ : (compSpace.second S _ _ _).app (op ⦋0⦌) t = back :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ _ 0) _ _ _ _ _ _ _ _)))
  have f₃ : (compSpace.composite S _ _ _).app (op ⦋0⦌) t = X.idHom x := by
    refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ _ 1) _ _ _ _ _ _ bs bt)))).trans ?_
    exact (mapSpace.yonedaEquiv_pathPoint_const S _ (mapSpace.edgeSource_σ S _)
      (mapSpace.edgeTarget_σ S _)).trans (X.idHom_eq_idPoint x).symm
  have g₁ : (compSpace.first S _ _ _).app (op ⦋0⦌) t' = back :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ _ 2) _ _ _ _ _ _ _ _)))
  have g₂ : (compSpace.second S _ _ _).app (op ⦋0⦌) t' =
      SSet.yonedaEquiv (mapSpace.pathPoint S s c q bs c₁ at' h₁) :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ _ 0) _ _ _ _ _ _ _ _)))
  have g₃ : (compSpace.composite S _ _ _).app (op ⦋0⦌) t' =
      SSet.yonedaEquiv (mapSpace.pathPoint S s q q as h₁ at' h₁) :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ _ 1) _ _ _ _ _ _ _ _)))
  have hE : Nonempty (SSet.Edge
      (SSet.yonedaEquiv (mapSpace.pathPoint S s q q as h₁ at' h₁))
      (mapSpace.idPoint S (X.objZero y))) :=
    ⟨edgeOfEndpoints (mapSpace.pathEdge S q h₁)
      (mapSpace.vertex_zero_comp_pathEdge S q h₀ h₁) (mapSpace.vertex_one_comp_pathEdge S q h₁)⟩
  have hi : (X.idHom y : (mapSpace S (X.objZero y) (X.objZero y)) _⦋0⦌) =
      mapSpace.idPoint S (X.objZero y) := X.idHom_eq_idPoint y
  rw [← hi] at hE
  have g₃' : objMap (X.compComposite y x y) t' =
      SSet.yonedaEquiv (mapSpace.pathPoint S s q q as h₁ at' h₁) := g₃
  have e : hoCat.homMk (objMap (X.compComposite y x y) t') = 𝟙 (hoCat.mk y) := by
    rw [g₃']
    exact (hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge
      (X.homSpace y y) hE)).trans (hoCat.homMk_idHom y)
  refine ⟨hoCat.homMk back, ?_, ?_⟩
  · have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := x) t
    rw [show objMap (X.compFirst x y x) t = _ from f₁, show objMap (X.compSecond x y x) t = _
        from f₂,
      show objMap (X.compComposite x y x) t = _ from f₃, hoCat.homMk_idHom] at k
    exact k
  · have k := hoCat.homMk_comp (X := X) (x := y) (y := x) (z := y) t'
    rw [show objMap (X.compFirst y x y) t' = _ from g₁, show objMap (X.compSecond y x y) t' = _
        from g₂,
      e] at k
    exact k

/-- The class of a constant path is the identity. -/
theorem homOfPath_constPath (x : X.Obj)
    (h₀ : intervalVertex 0 ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      SSet.const (X.objZero x)) :
    hoCat.homOfPath (x := x) (y := x) (SSet.const (X.objZero x)) h₀ h₁ = 𝟙 (hoCat.mk x) := by
  refine Eq.trans ?_ (hoCat.homMk_idHom x)
  refine congrArg hoCat.homMk ?_
  exact (mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice _ (mapSpace.edgeSource_σ _ _)
    (mapSpace.edgeTarget_σ _ _)).trans
    ((mapSpace.idPoint_eq_point _ _).symm.trans (X.idHom_eq_idPoint x).symm)

/-! ### The loops of a classifying space -/

section Classifying

variable {H : Type} [Group H]

/-- The constant simplicial space on the classifying space. -/
abbrev constClassifying (H : Type) [Group H] : NUpleSimplicialSpace.{0} (0 + 1) :=
  NUpleSimplicialSpace.const 1 (nerve (SingleObj H))

/-- Its object. -/
abbrev basePoint : (constClassifying H).Obj :=
  ComposableArrows.mk₀ (SingleObj.star H)

/-- The loop of an element. -/
abbrev elementLoop (g : H) : Δ[1] ⟶ (constClassifying H).zeroSlice _⦋0⦌ :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) g)

/-- The arrow of the loop of an element, with the constant path at its source. -/
abbrev elementArrow (g : H) :
    ((constClassifying H).homSpace (basePoint (H := H)) basePoint).Obj :=
  SSet.yonedaEquiv (mapSpace.pathPoint (constClassifying H).zeroSlice
    (((constClassifying H).zeroSlice.σ 0).app (op ⦋0⦌) ((constClassifying H).objZero basePoint))
    (SSet.const ((constClassifying H).objZero basePoint)) (elementLoop g)
    (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)
    (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _))

/-- The class of the loop of an element other than the unit is not the identity. -/
theorem homOfPath_elementLoop_ne {g : H} (hg : g ≠ 1) :
    hoCat.homOfPath (x := basePoint) (y := basePoint) (elementLoop g)
      (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _) ≠
        𝟙 (hoCat.mk (basePoint (H := H))) := by
  intro h
  have hS : IsSegalSpace (constClassifying H).zeroSlice :=
    @isSegalSpace_const _ (kanComplex_nerve_of_groupoid (SingleObj H))
  have e : (SSet.const ((constClassifying H).objZero basePoint) :
      Δ[1] ⟶ (constClassifying H).zeroSlice _⦋0⦌) = elementLoop 1 :=
    (GroupNerve.hom_interval_eq _).trans (congrArg _ (congrArg _
      (GroupNerve.elt_app_of_factors (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.const ((constClassifying H).objZero basePoint)) intervalEdge)))
  have k : ∀ (q : Δ[1] ⟶ (constClassifying H).zeroSlice _⦋0⦌)
      (_ : SSet.const ((constClassifying H).objZero basePoint) = q) b₀ b₁,
      hoCat.homOfPath (x := basePoint) (y := basePoint) q b₀ b₁ =
        𝟙 (hoCat.mk (basePoint (H := H))) := by
    rintro q rfl _ _
    exact homOfPath_constPath _ _ _
  have h1 := k _ e (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)
  have h₂ : hoCat.homMk (elementArrow g) = hoCat.homMk (elementArrow (1 : H)) := h.trans h1.symm
  have e' := congrArg (GroupNerve.arrowClass (G := H) _)
    (hoCat.π₀_mk_eq_of_homMk_eq (a := elementArrow g) (b := elementArrow (1 : H)) hS h₂)
  exact hg ((GroupNerve.arrowElt_loopPoint _ g).symm.trans
    (e'.trans (GroupNerve.arrowElt_loopPoint _ (1 : H))))

end Classifying

/-! ### The truncation -/

variable (A : Type) [AddCommGroup A]

/-- The first two indices of the level `(1, 1, •)`. -/
theorem init_index (k : Fin 1 → SimplexCategory) :
    (initFunctor 2).obj ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, k))) = fun _ => ⦋1⦌ :=
  funext fun i => by fin_cases i <;> rfl

/-- The level `(1, 1, •)` is the classifying space of the labellings of the square. -/
def squareLevelIso : (firstDirection (category A) ⦋1⦌).obj (op ⦋1⦌) ≅
    constClassifying (Multiplicative (labels A fun _ => ⦋1⦌)) :=
  NatIso.ofComponents
    (fun k => (bisimplicial A).mapIso (eqToIso (congrArg op (init_index k.unop))))
    fun {k k'} θ => by
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine ((bisimplicial A).map_comp _ _).symm.trans (congrArg (bisimplicial A).map ?_)
      refine Quiver.Hom.unop_inj (funext fun i => ?_)
      have hx : ∀ {x y : Fin 2 → SimplexCategory} (h : x = y) (j : Fin 2),
          (eqToIso (congrArg op h)).hom.unop j = eqToHom (congrFun h j).symm := by
        rintro x _ rfl j
        rfl
      refine (congrArg₂ (· ≫ ·) (hx (init_index k'.unop) i) rfl).trans
        (Eq.trans ?_ (hx (init_index k.unop) i).symm)
      fin_cases i <;> exact (Category.id_comp _).trans rfl

/-- All objects of the truncation are equal. -/
theorem truncation_eq (p q : BraidedTruncation (category A)) : p = q :=
  congrArg hoCat.mk ((subsingleton_vertices A _).elim _ _ : p.as = q.as)

/-- The truncation of the category of loops of a non-trivial group has an automorphism other
than an identity, at every object. -/
theorem exists_iso_ne_id [Nontrivial A] (p : BraidedTruncation (category A)) :
    ∃ u : p ≅ p, u.hom ≠ 𝟙 p := by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  let H := Multiplicative (labels A fun _ => ⦋1⦌)
  let g : H := Multiplicative.ofAdd ⟨(barSet.ofCube A x).1, (barSet.ofCube A x).2⟩
  have hg : g ≠ 1 := fun h => hx <| ((barSet.cubeEquiv (k := 2) A).apply_symm_apply x).symm.trans
    (congrArg (fun a : H => (Multiplicative.toAdd a).1 (fun _ => 0) fun _ => 1) h)
  let w := hoCat.homOfPath (X := constClassifying H) (x := basePoint) (y := basePoint)
    (elementLoop g) (GroupNerve.hom_point_ext _ _) (GroupNerve.hom_point_ext _ _)
  have : IsIso w := isIso_homOfPath_path _ _ _
  let J := hoCat.map (squareLevelIso A).inv
  let v := J.mapIso (asIso w)
  refine ⟨eqToIso (truncation_eq A p _) ≪≫ v ≪≫ eqToIso (truncation_eq A _ p), fun h => ?_⟩
  have hv : v.hom = 𝟙 _ := by
    have h' := congrArg (fun f => eqToHom (truncation_eq A (J.obj (hoCat.mk basePoint)) p) ≫ f ≫
      eqToHom (truncation_eq A p (J.obj (hoCat.mk basePoint)))) h
    simpa using h'
  have hF : J ⋙ hoCat.map (squareLevelIso A).hom = 𝟭 _ := by
    rw [← hoCat.map_comp, Iso.inv_hom_id, hoCat.map_id]
  have e := Functor.congr_hom hF w
  have e' : (J ⋙ hoCat.map (squareLevelIso A).hom).map w = 𝟙 _ :=
    (congrArg (hoCat.map (squareLevelIso A).hom).map hv).trans (CategoryTheory.Functor.map_id _ _)
  rw [e'] at e
  refine homOfPath_elementLoop_ne hg ?_
  have e₂ := congrArg (fun f => eqToHom (Functor.congr_obj hF (hoCat.mk basePoint)).symm ≫ f ≫
    eqToHom (Functor.congr_obj hF (hoCat.mk basePoint))) e
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Functor.id_map, eqToHom_trans] at e₂
  exact e₂.symm

end HigherFusion.LoopExample

end
