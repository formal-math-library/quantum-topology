/-
Gluing maps of cylinders and of manifolds with collars.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutConditions
import Canon.Lemmas.FurtherProofs.BlobGluing.GluingMaps
import Canon.Lemmas.StatementNotions.OneBall.Affine

/-!
# Gluing cylinders and collars

Adjacent cylinders, and a manifold with a collar and an adjacent cylinder, have gluing maps.  They
commute with homeomorphisms of intervals, and glue product fields to product fields.

## Main results

* `PLBlob.LocalRelations.exists_isGluingMap_cylinder`,
  `PLBlob.LocalRelations.exists_isGluingMap_right`,
  `PLBlob.LocalRelations.exists_isGluingMap_left`: existence.
* `PLBlob.LocalRelations.isNatural_cylinder`, `PLBlob.LocalRelations.isNatural_right`,
  `PLBlob.LocalRelations.isNatural_left`: naturality.
-/

open Set Function PLTopology CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields OneBall

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} (U : LocalRelations S K)
  {Y : Manifold n} {d : S.Field Y.bdry} (x y z : {x : S.Field Y // S.Restricts Y.bdryIncl x d})
  {a b c : ℝ} (hab : a < b) (hbc : b < c)

theorem exists_splits_homeo {X X' : Manifold (n + 1)} {C : Set (S.Field X.boundary)}
    {C' : Set (S.Field X'.boundary)} (e : X.Homeo X') (h : ∀ c ∈ C, S.map e.boundary c ∈ C')
    (u : S.Field X) (hu : S.bd u ∈ C) : ∃ w, S.Splits (.homeo e) w u ∧ S.bd w ∈ C' :=
  ⟨S.map e u, S.restricts_map e u, S.bd_map e u ▸ h _ hu⟩

/-- Adjacent cylinders have a gluing map. -/
theorem exists_isGluingMap_cylinder :
    ∃ m : (U.cylinderComplex d x y).obj (.mk hab) ⊗ (U.cylinderComplex d y z).obj (.mk hbc) ⟶
      (U.cylinderComplex d x z).obj (.mk (hab.trans hbc)),
      U.IsGluingMap (Y.cylinderIncl (subset_left hab hbc)) (Y.cylinderIncl (subset_right hab hbc))
        m := by
  obtain ⟨e, e', he, he', h⟩ := Y.exists_isCover_cylinder hab hbc
  obtain ⟨_, _, -, -, hd⟩ := Y.bdry.exists_isCover_cylinder hab hbc
  obtain ⟨f⟩ := nonempty_hom (.mk hab) (.mk (hab.trans hbc))
  refine U.exists_isGluingMap h (fun u v hu hv => ⟨y.1, ?_, ?_⟩) fun w u v hwu hwv hu hv => ?_
  · exact he ▸ hu.2.1.restricts
  · exact he' ▸ hv.1.restricts
  · exact bd_mem_boundaryConditions f hd (Y.cylinderHomeo f) rfl rfl rfl
      ((Y.isPL_cylinderIncl (subset_left hab hbc)).comp (Y.isPL_cylinderStart _))
      ((Y.isPL_cylinderIncl (subset_right hab hbc)).comp (Y.isPL_cylinderEnd _))
      (Y.isPL_cylinderSide _)
      (fun p => Y.mem_range_cylinder_incl.2 (.inl ⟨p, rfl⟩))
      (fun p => Y.mem_range_cylinder_incl.2 (.inr (.inl ⟨p, rfl⟩))) hwu hwv hu hv

variable {U x y z}

/-- Gluing maps of cylinders are natural. -/
theorem isNatural_cylinder
    {m : GluingMap (U.cylinderComplex d x y) (U.cylinderComplex d y z) (U.cylinderComplex d x z)}
    (hm : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c), U.IsGluingMap
      (Y.cylinderIncl (subset_left hab hbc)) (Y.cylinderIncl (subset_right hab hbc)) (m hab hbc)) :
    GluingMap.IsNatural m := fun hab hbc hab' hbc' f g h hf hg =>
  (hm hab hbc).natural (hm hab' hbc') (e := .homeo (Y.cylinderHomeo h))
    (f := .homeo (Y.cylinderHomeo f)) (g := .homeo (Y.cylinderHomeo g))
    (funext fun q => Subtype.ext <| congrArg (fun t : ℝ =>
      (Fin.cons t (Fin.tail q.1) : Fin (Y.ambientDim + 1) → ℝ))
        (hf (Y.cylinderHeight _ q) _ rfl).symm)
    (funext fun q => Subtype.ext <| congrArg (fun t : ℝ =>
      (Fin.cons t (Fin.tail q.1) : Fin (Y.ambientDim + 1) → ℝ))
        (hg (Y.cylinderHeight _ q) _ rfl).symm)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions g)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions h)

section Product

/-- The boundary value of a product field. -/
theorem bd_product_mem {J : OneBall} {e : S.Field (Y.cylinder J)}
    (he : S.Restricts (Y.cylinderProj J) x.1 e) :
    S.bd e ∈ S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J)
      x.1 x.1 d := by
  obtain ⟨z, hz⟩ := S.exists_restricts_product (by omega : n - 1 < n + 1)
    (.inl (Y.bdry.isProduct_cylinderProj J)) d
  exact bd_mem_cylinder_iff.2 ⟨S.restricts_of_comp (Y.isPL_cylinderStart _) he (S.restricts_id x.1),
    S.restricts_of_comp (Y.isPL_cylinderEnd _) he (S.restricts_id x.1), z, hz,
    S.restricts_of_comp (Y.isPL_cylinderSide _) he (S.restricts_comp (f := Y.bdryIncl) x.2 hz)⟩

variable {J J' : OneBall} {e : S.Field (Y.cylinder J)} {e' : S.Field (Y.cylinder J')}
  (he : S.Restricts (Y.cylinderProj J) x.1 e) (he' : S.Restricts (Y.cylinderProj J') x.1 e')
include he he'

variable (U) in
/-- Homeomorphisms of intervals preserve product fields. -/
theorem ofField_product_map (f : J ⟶ J') :
    U.ofField _ e ≫ (U.cylinderComplex d x x).map f = U.ofField _ e' :=
  ofField_push (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f) (bd_product_mem he)
    (S.restricts_of_comp (PLHomeo.isPL (Manifold.cylinderHomeo f Y)) he' he)

omit he he' in
/-- Product fields on adjacent cylinders form a product field. -/
theorem ofField_product_comp
    {m : (U.cylinderComplex d x x).obj (.mk hab) ⊗ (U.cylinderComplex d x x).obj (.mk hbc) ⟶
      (U.cylinderComplex d x x).obj (.mk (hab.trans hbc))}
    (hm : U.IsGluingMap (Y.cylinderIncl (subset_left hab hbc))
      (Y.cylinderIncl (subset_right hab hbc)) m) {e e' e''}
    (he : S.Restricts (Y.cylinderProj (.mk hab)) x.1 e)
    (he' : S.Restricts (Y.cylinderProj (.mk hbc)) x.1 e')
    (he'' : S.Restricts (Y.cylinderProj (.mk (hab.trans hbc))) x.1 e'') :
    (λ_ _).inv ≫ (U.ofField _ e ⊗ₘ U.ofField _ e') ≫ m = U.ofField _ e'' :=
  hm.ofField (bd_product_mem he) (bd_product_mem he')
    (S.restricts_of_comp (Y.isPL_cylinderIncl _) he'' he)
    (S.restricts_of_comp (Y.isPL_cylinderIncl _) he'' he')

end Product

section Modules

open BlobCategory

variable {M : Manifold (n + 1)} (p : BoundaryPart M Y) (r : S.Field p.rest)

variable (U x y) in
/-- A manifold with a collar at the right and an adjacent cylinder have a gluing map. -/
theorem exists_isGluingMap_right :
    ∃ m : (rightComplex U d p r x).obj (.mk hab) ⊗ (U.cylinderComplex d x y).obj (.mk hbc) ⟶
      (rightComplex U d p r y).obj (.mk (hab.trans hbc)),
      U.IsGluingMap (p.collarIncl (hm' := .inl rfl) (subset_left hab hbc))
        (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) m := by
  obtain ⟨e, e', he, he', h⟩ := p.exists_isCover_collar_right hab hbc
  obtain ⟨_, _, -, -, hd⟩ := Y.bdry.exists_isCover_cylinder hab hbc
  obtain ⟨f⟩ := nonempty_hom (.mk hab) (.mk (hab.trans hbc))
  refine U.exists_isGluingMap h (fun u v hu hv => ⟨x.1, ?_, ?_⟩) fun w u v hwu hwv hu hv => ?_
  · exact he ▸ hu.2.1.restricts
  · exact he' ▸ hv.1.restricts
  · exact bd_mem_boundaryConditions
      (i' := p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) f hd
      (p.rightHomeo f) rfl rfl rfl ((p.isPL_collarIncl _).comp (p.isPL_collarRest _ _))
      (((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderIncl _)).comp (Y.isPL_cylinderEnd _))
      ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderSide _))
      (fun q => p.mem_range_collar_right_incl.2 (.inl ⟨q, rfl⟩))
      (fun q => p.mem_range_collar_right_incl.2 (.inr (.inl ⟨q, rfl⟩))) hwu hwv hu hv

variable (U x y) in
/-- A cylinder and an adjacent manifold with a collar at the left have a gluing map. -/
theorem exists_isGluingMap_left :
    ∃ m : (U.cylinderComplex d x y).obj (.mk hab) ⊗ (leftComplex U d p r y).obj (.mk hbc) ⟶
      (leftComplex U d p r x).obj (.mk (hab.trans hbc)),
      U.IsGluingMap (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc))
        (p.collarIncl (hm' := .inr rfl) (subset_right hab hbc)) m := by
  obtain ⟨e, e', he, he', h⟩ := p.exists_isCover_collar_left hab hbc
  obtain ⟨_, _, -, -, hd⟩ := Y.bdry.exists_isCover_cylinder hab hbc
  obtain ⟨f⟩ := nonempty_hom (.mk hbc) (.mk (hab.trans hbc))
  refine U.exists_isGluingMap h (fun u v hu hv => ⟨y.1, ?_, ?_⟩) fun w u v hwu hwv hu hv => ?_
  · exact he ▸ hu.2.1.restricts
  · exact he' ▸ hv.2.1.restricts
  · exact bd_mem_boundaryConditions
      (i' := p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc)) f hd.symm
      (p.leftHomeo f) rfl rfl rfl ((p.isPL_collarIncl _).comp (p.isPL_collarRest _ _))
      (((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderIncl _)).comp (Y.isPL_cylinderStart _))
      ((p.isPL_collarCylinder _ _).comp (Y.isPL_cylinderSide _))
      (fun q => p.mem_range_collar_left_incl.2 (.inl ⟨q, rfl⟩))
      (fun q => p.mem_range_collar_left_incl.2 (.inr (.inl ⟨q, rfl⟩))) hwv hwu hv
      ⟨hu.2.1, hu.1, hu.2.2⟩

variable {p r}

/-- Gluing cylinders to a collar at the right is natural. -/
theorem isNatural_right
    {m : GluingMap (rightComplex U d p r x) (U.cylinderComplex d x y) (rightComplex U d p r y)}
    (hm : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
      U.IsGluingMap (p.collarIncl (hm' := .inl rfl) (subset_left hab hbc))
        (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) (m hab hbc)) :
    GluingMap.IsNatural m := fun hab hbc hab' hbc' f g h hf hg =>
  (hm hab hbc).natural (hm hab' hbc') (e := .homeo (p.rightHomeo h))
    (f := .homeo (p.rightHomeo f)) (g := .homeo (Y.cylinderHomeo g))
    (funext fun q => Subtype.ext <| congrArg (fun t : ℝ =>
      (Fin.cons t (Fin.tail q.1) : Fin (M.ambientDim + 1) → ℝ))
        (hf ⟨q.1 (0 : Fin (M.ambientDim + 1)), BoundaryPart.height_mem q.2⟩ _ rfl).symm)
    (funext fun q => Subtype.ext <| congrArg (fun t : ℝ =>
      (Fin.cons t (M.incl (p.incl (Y.cylinderProj _ q))).1 : Fin (M.ambientDim + 1) → ℝ))
        (hg (Y.cylinderHeight _ q) _ rfl).symm)
    (exists_splits_homeo _ fun _ => p.map_rightHomeo_mem f)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions g)
    (exists_splits_homeo _ fun _ => p.map_rightHomeo_mem h)

/-- Gluing cylinders to a collar at the left is natural. -/
theorem isNatural_left
    {m : GluingMap (U.cylinderComplex d x y) (leftComplex U d p r y) (leftComplex U d p r x)}
    (hm : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
      U.IsGluingMap (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc))
        (p.collarIncl (hm' := .inr rfl) (subset_right hab hbc)) (m hab hbc)) :
    GluingMap.IsNatural m := fun hab hbc hab' hbc' f g h hf hg =>
  (hm hab hbc).natural (hm hab' hbc') (e := .homeo (p.leftHomeo h))
    (f := .homeo (Y.cylinderHomeo f)) (g := .homeo (p.leftHomeo g))
    (funext fun q => Subtype.ext <| congrArg (fun t : ℝ =>
      (Fin.cons t (M.incl (p.incl (Y.cylinderProj _ q))).1 : Fin (M.ambientDim + 1) → ℝ))
        (hf (Y.cylinderHeight _ q) _ rfl).symm)
    (funext fun q => Subtype.ext <| congrArg (fun t : ℝ =>
      (Fin.cons t (Fin.tail q.1) : Fin (M.ambientDim + 1) → ℝ))
        (hg ⟨q.1 (0 : Fin (M.ambientDim + 1)), BoundaryPart.height_mem q.2⟩ _ rfl).symm)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f)
    (exists_splits_homeo _ fun _ => p.map_leftHomeo_mem g)
    (exists_splits_homeo _ fun _ => p.map_leftHomeo_mem h)

end Modules

end PLBlob.LocalRelations
