import Canon.HigherFusion.Condensation.Proofs.Calculus.Products
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Arrows
import Canon.Lemmas.HigherFusion.Condensation.Proofs.Whiskering

/-!
# Classes of arrows and their composition

In an (n+1)-fold Segal space the path components of the spaces of arrows compose: two classes are
the short edges of a composition witness, whose long edge is unique up to a path.

## Main definitions

* `HigherFusion.Condensation.ArrowClass X a b`: the path components of the arrows from `a` to `b`.
* `HigherFusion.Condensation.arrowComp hX p q`: the composite of two classes, `p` first.
* `HigherFusion.Condensation.arrowMap f ha hb`: the action of a map.
* `HigherFusion.Condensation.edgeClass σ h₀ h₁`: the class of a point of the level `(1, 0, …, 0)`.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {a b c d : X.Obj}

/-- The path components of the arrows from `a` to `b`. -/
abbrev ArrowClass (X : NUpleSimplicialSpace.{u} (n + 1)) (a b : X.Obj) : Type u :=
  SSet.π₀ ((X.homSpace a b).obj (op (zeroIndex n)))

/-- The composite of two classes of arrows exists and is unique. -/
theorem existsUnique_arrowComp (hX : IsNFoldSegal X) (p : ArrowClass X a b)
    (q : ArrowClass X b c) : ∃! r : ArrowClass X a c, ∃ t : (X.compSpace a b c).Obj,
      SSet.π₀.mk (objMap (X.compFirst a b c) t) = p ∧
      SSet.π₀.mk (objMap (X.compSecond a b c) t) = q ∧
      SSet.π₀.mk (objMap (X.compComposite a b c) t) = r := by
  obtain ⟨p, rfl⟩ := p.mk_surjective
  obtain ⟨q, rfl⟩ := q.mk_surjective
  obtain ⟨t, h₁, h₂⟩ := exists_compSpace_π₀_mk_eq hX p q
  refine ⟨_, ⟨t, h₁, h₂, rfl⟩, ?_⟩
  rintro r ⟨t', h₁', h₂', rfl⟩
  exact π₀_mk_compComposite_congr hX t' t (h₁'.trans h₁.symm) (h₂'.trans h₂.symm)

/-- The composite of two classes of arrows. -/
noncomputable def arrowComp (hX : IsNFoldSegal X) (p : ArrowClass X a b) (q : ArrowClass X b c) :
    ArrowClass X a c :=
  (existsUnique_arrowComp hX p q).choose

/-- The composite is given by a composition witness. -/
theorem arrowComp_spec (hX : IsNFoldSegal X) (p : ArrowClass X a b) (q : ArrowClass X b c) :
    ∃ t : (X.compSpace a b c).Obj, SSet.π₀.mk (objMap (X.compFirst a b c) t) = p ∧
      SSet.π₀.mk (objMap (X.compSecond a b c) t) = q ∧
      SSet.π₀.mk (objMap (X.compComposite a b c) t) = arrowComp hX p q :=
  (existsUnique_arrowComp hX p q).choose_spec.1

/-- A composition witness gives the composite. -/
theorem arrowComp_mk (hX : IsNFoldSegal X) (t : (X.compSpace a b c).Obj) :
    arrowComp hX (SSet.π₀.mk (objMap (X.compFirst a b c) t))
      (SSet.π₀.mk (objMap (X.compSecond a b c) t)) =
        SSet.π₀.mk (objMap (X.compComposite a b c) t) :=
  (existsUnique_arrowComp hX _ _).unique (arrowComp_spec hX _ _) ⟨t, rfl, rfl, rfl⟩

/-- Composition of classes is associative. -/
theorem arrowComp_assoc (hX : IsNFoldSegal X) (p : ArrowClass X a b) (q : ArrowClass X b c)
    (r : ArrowClass X c d) :
    arrowComp hX (arrowComp hX p q) r = arrowComp hX p (arrowComp hX q r) := by
  obtain ⟨tP, p₁, p₂, p₃⟩ := arrowComp_spec hX p q
  obtain ⟨tQ, q₁, q₂, q₃⟩ := arrowComp_spec hX (arrowComp hX p q) r
  obtain ⟨tR, r₁, r₂, r₃⟩ := arrowComp_spec hX q r
  obtain ⟨tS, s₁, s₂, s₃⟩ := arrowComp_spec hX p (arrowComp hX q r)
  rw [← q₃, ← s₃]
  exact (π₀_mk_compComposite_assoc hX tP tQ tR tS (q₁.trans p₃.symm) (p₂.trans r₁.symm)
    (q₂.trans r₂.symm) (s₁.trans p₁.symm) (s₂.trans r₃.symm)).symm

/-- The identity is a right unit. -/
theorem arrowComp_id (hX : IsNFoldSegal X) (p : ArrowClass X a b) :
    arrowComp hX p (SSet.π₀.mk (X.idHom b)) = p := by
  obtain ⟨p, rfl⟩ := p.mk_surjective
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_compSpace_idHom_right hX p
  exact (existsUnique_arrowComp hX _ _).unique (arrowComp_spec hX _ _) ⟨t, h₁, h₂, h₃⟩

/-- The action of a map on classes of arrows, with names for the images of the objects. -/
noncomputable def arrowMap (f : X ⟶ Y) {a' b' : Y.Obj} (ha : objMap f a = a')
    (hb : objMap f b = b') : ArrowClass X a b → ArrowClass Y a' b' :=
  SSet.mapπ₀ ((homSpaceMapOfEq f ha hb).app (op (zeroIndex n)))

/-- The action on the class of an arrow. -/
theorem arrowMap_mk (f : X ⟶ Y) {a' b' : Y.Obj} (ha : objMap f a = a') (hb : objMap f b = b')
    (p : (X.homSpace a b).Obj) :
    arrowMap f ha hb (SSet.π₀.mk p) = SSet.π₀.mk (objMap (homSpaceMapOfEq f ha hb) p) :=
  SSet.mapπ₀_mk _ _

/-- The action of a composite. -/
theorem arrowMap_comp {Z : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (g : Y ⟶ Z)
    {a' b' : Y.Obj} {a'' b'' : Z.Obj} (ha : objMap f a = a') (hb : objMap f b = b')
    (ha' : objMap g a' = a'') (hb' : objMap g b' = b'') (ha'' : objMap (f ≫ g) a = a'')
    (hb'' : objMap (f ≫ g) b = b'') (p : ArrowClass X a b) :
    arrowMap (f ≫ g) ha'' hb'' p = arrowMap g ha' hb' (arrowMap f ha hb p) := by
  unfold arrowMap
  rw [homSpaceMapOfEq_comp f g ha hb ha' hb' ha'' hb'', NatTrans.comp_app, SSet.mapπ₀_comp_apply]

/-- Maps carry composites to composites. -/
theorem arrowMap_arrowComp (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (f : X ⟶ Y)
    {a' b' c' : Y.Obj} (ha : objMap f a = a') (hb : objMap f b = b') (hc : objMap f c = c')
    (p : ArrowClass X a b) (q : ArrowClass X b c) :
    arrowMap f ha hc (arrowComp hX p q) =
      arrowComp hY (arrowMap f ha hb p) (arrowMap f hb hc q) := by
  obtain ⟨t, rfl, rfl, h⟩ := arrowComp_spec hX p q
  rw [← h, arrowMap_mk, arrowMap_mk, arrowMap_mk]
  refine Eq.trans ?_ (Eq.trans (arrowComp_mk hY (objMap (compSpaceMapOfEq f ha hb hc) t)).symm ?_)
  · exact congrArg (fun g => SSet.π₀.mk (objMap g t))
      (compSpaceMapOfEq_comp_compComposite f ha hb hc).symm
  · exact congrArg₂ (arrowComp hY)
      (congrArg (fun g => SSet.π₀.mk (objMap g t)) (compSpaceMapOfEq_comp_compFirst f ha hb hc))
      (congrArg (fun g => SSet.π₀.mk (objMap g t)) (compSpaceMapOfEq_comp_compSecond f ha hb hc))

/-- The values of a composite of functors to spaces of arrows are the composites of the values. -/
theorem evalAt_compClass_eq (hX : IsNFoldSegal X) {A : NUpleSimplicialSpace.{u} n} (x : A.Obj)
    (φ : SSet.π₀ (coherentNat A (X.homSpace a b))) (ψ : SSet.π₀ (coherentNat A (X.homSpace b c))) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) (compClass hX φ ψ) =
      arrowComp hX (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) φ)
        (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) ψ) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := arrowComp_spec hX
    (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) φ)
    (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) x) ψ)
  exact (evalAt_compClass hX x φ ψ t h₁ h₂).trans h₃

section Edges

variable {a' b' : Y.Obj}

/-- The class of the arrow given by a point of the level `(1, 0, …, 0)` with ends `a` and `b`. -/
noncomputable def edgeClass (σ : (X.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌)
    (h₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ = a)
    (h₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ = b) : ArrowClass X a b :=
  SSet.π₀.mk (objMap (homTo X a b) (strictArrow σ h₀ h₁))

/-- The class depends only on the point. -/
theorem edgeClass_congr {σ σ' : (X.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌} (h : σ = σ')
    (h₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ = a)
    (h₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ = b)
    (h₀' : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ' = a)
    (h₁' : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ' = b) :
    edgeClass σ h₀ h₁ = edgeClass σ' h₀' h₁' := by
  subst h
  rfl

/-- A map carries the arrow of a point to the arrow of its image. -/
theorem arrowMap_edgeClass (f : X ⟶ Y) (ha : objMap f a = a') (hb : objMap f b = b')
    (σ : (X.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌) {σ' : (Y.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌}
    (hσ : (f.app _).app (op ⦋0⦌) σ = σ')
    (h₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ = a)
    (h₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ = b)
    (h₀' : (Y.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ' = a')
    (h₁' : (Y.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ' = b') :
    arrowMap f ha hb (edgeClass σ h₀ h₁) = edgeClass σ' h₀' h₁' := by
  subst ha hb hσ
  refine (arrowMap_mk _ _ _ _).trans (congrArg SSet.π₀.mk ?_)
  refine (congrArg (fun t => objMap t (strictArrow σ h₀ h₁))
    (mapHom_comp_homTo f a b)).symm.trans ?_
  refine congrArg (objMap (homTo Y _ _)) (Subtype.ext ?_)
  have h : (sliceIso X).inv.app (op ⦋1⦌) ≫ Canon.MultiSimplicialSpace.sliceMap f (op ⦋1⦌) =
      (curryMap f).app (op ⦋1⦌) ≫ (sliceIso Y).inv.app (op ⦋1⦌) := by
    ext k : 2
    exact f.naturality _
  exact congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) σ) h

/-- The long edge of a triangle is the composite of the short ones. -/
theorem arrowComp_edgeClass (hX : IsNFoldSegal X) (τ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌)
    (h₀ : (X.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ = a)
    (h₁ : (X.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) τ = b)
    (h₂ : (X.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) τ = c) :
    arrowComp hX
        (edgeClass _ (map_firstVertex_firstHom τ 2 0 rfl h₀)
          (map_firstVertex_firstHom τ 2 1 rfl h₁))
        (edgeClass _ (map_firstVertex_firstHom τ 0 0 rfl h₁)
          (map_firstVertex_firstHom τ 0 1 rfl h₂)) =
      edgeClass _ (map_firstVertex_firstHom τ 1 0 rfl h₀)
        (map_firstVertex_firstHom τ 1 1 rfl h₂) := by
  refine Eq.trans ?_ ((arrowComp_mk hX (objMap (triTo a b c) (strictTriangle τ h₀ h₁ h₂))).trans
    (congrArg SSet.π₀.mk (objMap_compComposite_strictTriangle τ h₀ h₁ h₂)))
  refine congrArg₂ (arrowComp hX) (congrArg SSet.π₀.mk ?_) (congrArg SSet.π₀.mk ?_)
  · exact ((congrArg (fun g => objMap g (strictTriangle τ h₀ h₁ h₂))
      (triTo_comp_compFirst a b c)).trans
        (congrArg (objMap (homTo X a b)) (objMap_triFace₂_triObj _ _))).symm
  · exact ((congrArg (fun g => objMap g (strictTriangle τ h₀ h₁ h₂))
      (triTo_comp_compSecond a b c)).trans
        (congrArg (objMap (homTo X b c)) (objMap_triFace₀_triObj _ _))).symm

end Edges

end HigherFusion.Condensation
