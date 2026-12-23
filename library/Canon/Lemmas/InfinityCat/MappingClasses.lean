import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.Quasicategory.MapSpace

/-!
# Homotopy classes of maps into mapping spaces

For vertices `x` and `y` of a quasicategory `C` and a simplicial set `K`, the homotopy classes of
maps `K ⟶ C(x, y)` are the morphisms from the constant map at `x` to the constant map at `y` in
the homotopy category of the maps `K ⟶ C`.  Hence a functor is fully faithful as soon as
composition with it is bijective on these morphisms, for every `K`.

## Main results

* `InfinityCat.MappingClass.cls_eq_cls_iff`: two maps into a mapping space have the same class
  exactly when they are homotopic.
* `InfinityCat.MappingClass.exists_cls_eq`: every class comes from a map.
* `InfinityCat.MappingClass.bijective_of_isHomotopyEquivalence`: at a pair of objects where the
  map of mapping spaces is a homotopy equivalence, composition is bijective on classes.
* `InfinityCat.isFullyFaithful_of_bijective`: the criterion for full faithfulness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  SimplicialCategory

namespace InfinityCat

/-- Precomposition of a homotopy, with the composites of its ends named. -/
theorem nonempty_homotopy_precomp {K A B : SSet.{u}} (a : K ⟶ A) {f f' : A ⟶ B}
    (H : SSet.Homotopy f f') {k k' : K ⟶ B} (hk : a ≫ f = k) (hk' : a ≫ f' = k') :
    Nonempty (SSet.Homotopy k k') :=
  ⟨{ h := (a ▷ Δ[1]) ≫ H.h
     h₀ := by rw [ι₀_comp_assoc, SSet.Homotopy.h₀]; exact hk
     h₁ := by rw [ι₁_comp_assoc, SSet.Homotopy.h₁]; exact hk'
     rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }⟩

/-- A map of simplicial sets is a homotopy equivalence when composition with it reflects
homotopy and reaches every map up to homotopy, from every simplicial set. -/
theorem isHomotopyEquivalence_of_homotopy {A B : SSet.{u}} (f : A ⟶ B)
    (inj : ∀ (K : SSet.{u}) (g g' : K ⟶ A), Nonempty (SSet.Homotopy (g ≫ f) (g' ≫ f)) →
      Nonempty (SSet.Homotopy g g'))
    (surj : ∀ (K : SSet.{u}) (h : K ⟶ B), ∃ g, Nonempty (SSet.Homotopy (g ≫ f) h)) :
    InfinityFoundations.IsHomotopyEquivalence f := by
  obtain ⟨g, ⟨H⟩⟩ := surj B (𝟙 B)
  exact ⟨g, inj A _ _ (nonempty_homotopy_precomp f H (Category.assoc _ _ _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)), ⟨H⟩⟩

/-- Conjugation by equalities of objects is bijective. -/
theorem eqToHom_conj_bijective {A : Type*} [Category A] {a b a' b' : A} (ha : a' = a)
    (hb : b = b') : Function.Bijective (fun m : a ⟶ b => eqToHom ha ≫ m ≫ eqToHom hb) := by
  subst ha hb
  simp [Function.bijective_iff_existsUnique]

namespace MappingClass

open MapEdge (mapVertex)

variable {C D K : SSet.{u}} {x y : C _⦋0⦌}

/-- The homotopy between constant maps given by a map into the mapping space. -/
noncomputable def cylinder (g : K ⟶ C.mapSpace x y) : K ⊗ Δ[1] ⟶ C :=
  (β_ K Δ[1]).hom ≫ mapSpace.arrows g

/-- The homotopy of a map into a mapping space starts at the source. -/
theorem ι₀_cylinder (g : K ⟶ C.mapSpace x y) : ι₀ ≫ cylinder g = SSet.const x := by
  refine Eq.trans ?_ (mapSpace.lift_const_zero_comp_arrows g)
  rw [cylinder, ← Category.assoc]
  rfl

/-- The homotopy of a map into a mapping space ends at the target. -/
theorem ι₁_cylinder (g : K ⟶ C.mapSpace x y) : ι₁ ≫ cylinder g = SSet.const y := by
  refine Eq.trans ?_ (mapSpace.lift_const_one_comp_arrows g)
  rw [cylinder, ← Category.assoc]
  rfl

/-- The class of a map into a mapping space. -/
noncomputable def cls (g : K ⟶ C.mapSpace x y) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K C))
        (mapVertex (SSet.const x)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex (SSet.const y)) :=
  MapEdge.cls (cylinder g) (ι₀_cylinder g) (ι₁_cylinder g)

variable [Quasicategory C]

/-- Every class comes from a map into the mapping space. -/
theorem exists_cls_eq
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K C))
        (mapVertex (SSet.const x)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex (SSet.const y))) :
    ∃ g : K ⟶ C.mapSpace x y, cls g = m := by
  obtain ⟨h, h₀, h₁, rfl⟩ := MapEdge.exists_cls_eq m
  refine ⟨mapSpace.ofArrows ((β_ Δ[1] K).hom ≫ h) ?_ ?_, ?_⟩
  · rw [← h₀, ← Category.assoc]
    rfl
  · rw [← h₁, ← Category.assoc]
    rfl
  · have e : cylinder (mapSpace.ofArrows (x := x) (y := y) ((β_ Δ[1] K).hom ≫ h)
        (by rw [← h₀, ← Category.assoc]; rfl) (by rw [← h₁, ← Category.assoc]; rfl)) = h := by
      rw [cylinder, mapSpace.arrows_ofArrows, ← Category.assoc, SymmetricCategory.symmetry,
        Category.id_comp]
    unfold cls
    congr 1

/-- Homotopic maps into a mapping space have the same class. -/
theorem cls_eq_cls_of_homotopy {g g' : K ⟶ C.mapSpace x y} (H : SSet.Homotopy g g') :
    cls g = cls g' := by
  have ends : ∀ z : C _⦋0⦌, ι₀ ≫ fst K Δ[1] ≫ (SSet.const z : K ⟶ C) = SSet.const z ∧
      ι₁ ≫ fst K Δ[1] ≫ (SSet.const z : K ⟶ C) = SSet.const z :=
    fun z => ⟨by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc]⟩
  have e := MapEdge.cls_square (cylinder H.h) (fst K Δ[1] ≫ SSet.const x) (cylinder g')
    (cylinder g) (fst K Δ[1] ≫ SSet.const y)
    (ends x).1 (ends x).2 (ι₀_cylinder g') (ι₁_cylinder g') (ι₀_cylinder g) (ι₁_cylinder g)
    (ends y).1 (ends y).2
    ((ι₀_cylinder H.h).trans (comp_const _ _).symm)
    (by
      rw [cylinder, cylinder, BraidedCategory.braiding_naturality_left_assoc,
        ← mapSpace.arrows_comp, SSet.Homotopy.h₁])
    (by
      rw [cylinder, cylinder, BraidedCategory.braiding_naturality_left_assoc,
        ← mapSpace.arrows_comp, SSet.Homotopy.h₀])
    ((ι₁_cylinder H.h).trans (comp_const _ _).symm)
  rw [MapEdge.cls_fst, MapEdge.cls_fst, Category.id_comp, Category.comp_id] at e
  exact e.symm

/-- The map `Δ¹ × Δ¹ ⟶ Δ²` that sends `(s, t)` to `t` for `s = 0` and to `2` for `s = 1`. -/
noncomputable def collapse : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app d := ↾fun p => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i => if stdSimplex.asOrderHom p.1 i = 1 then (2 : Fin 3)
        else (stdSimplex.asOrderHom p.2 i).castSucc
      monotone' := fun i j hij => by
        have key : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
            (if a = 1 then (2 : Fin 3) else b.castSucc) ≤
              if a' = 1 then (2 : Fin 3) else b'.castSucc := by decide
        exact key _ _ _ _ ((stdSimplex.asOrderHom p.1).monotone hij)
          ((stdSimplex.asOrderHom p.2).monotone hij) })
  naturality c d θ := by
    ext p
    rfl

/-- Maps into a mapping space with the same class are homotopic. -/
theorem nonempty_homotopy_of_cls_eq {g g' : K ⟶ C.mapSpace x y} (e : cls g = cls g') :
    Nonempty (SSet.Homotopy g g') := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff (fst K Δ[1] ≫ SSet.const x) (cylinder g')
    (cylinder g) (ι₀_fst_assoc K _) (ι₁_fst_assoc K _) (ι₀_cylinder g') (ι₁_cylinder g')
    (ι₀_cylinder g) (ι₁_cylinder g)).1 (by
      rw [MapEdge.cls_fst, Category.id_comp]
      exact e.symm)
  let φ : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ C :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ collapse) ≫ σ
  have face : ∀ {d} (i : Fin 3) (r : (Δ[1] : SSet.{u}).obj d)
      (s t : (Δ[1] : SSet.{u}).obj d),
      (∀ l, (if stdSimplex.asOrderHom s l = 1 then (2 : Fin 3)
        else (stdSimplex.asOrderHom t l).castSucc) = i.succAbove (stdSimplex.asOrderHom r l)) →
      collapse.app d (s, t) = (stdSimplex.δ (n := 1) i).app d r :=
    fun i r s t h => stdSimplex.ext _ _ h
  have φ₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ = SSet.const x := by
    ext d q
    refine (congrArg (fun r => σ.app d (q.1, r)) (face 2 q.2 _ q.2 fun l => ?_)).trans ?_
    · refine (if_neg (show ¬ (0 : Fin 2) = 1 by decide)).trans ?_
      exact (Fin.succAbove_last_apply _).symm
    · exact congrArg (fun k : K ⊗ Δ[1] ⟶ C => k.app d q) h₂
  have φ₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ φ = SSet.const y := by
    ext d q
    refine (congrArg (fun r => σ.app d (q.1, r)) (face 0
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⊗ Δ[1] ⟶ Δ[1]).app d q) _ q.2
      fun l => ?_)).trans ?_
    · rw [if_pos (by rfl)]
      rfl
    · refine (congrArg (fun k : K ⊗ Δ[1] ⟶ C =>
        k.app d (q.1, (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⊗ Δ[1] ⟶ Δ[1]).app d q))
        h₀).trans ?_
      exact congrArg (fun k : K ⟶ C => k.app d q.1) (ι₁_cylinder g')
  refine ⟨{
    h := mapSpace.ofArrows φ φ₀ φ₁
    h₀ := mapSpace.hom_ext ?_
    h₁ := mapSpace.hom_ext ?_
    rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }⟩
  · rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    ext d q
    refine (congrArg (fun r => σ.app d (q.2, r)) (face 1 q.1 q.1 _ fun l => ?_)).trans ?_
    · have key : ∀ a : Fin 2, (if a = 1 then (2 : Fin 3) else (0 : Fin 2).castSucc) =
          (1 : Fin 3).succAbove a := by decide
      exact key _
    · exact congrArg (fun k : K ⊗ Δ[1] ⟶ C => k.app d (q.2, q.1)) h₁
  · rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    ext d q
    refine (congrArg (fun r => σ.app d (q.2, r)) (face 0 q.1 q.1 _ fun l => ?_)).trans ?_
    · have key : ∀ a : Fin 2, (if a = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) =
          (0 : Fin 3).succAbove a := by decide
      exact key _
    · exact congrArg (fun k : K ⊗ Δ[1] ⟶ C => k.app d (q.2, q.1)) h₀

/-- Two maps into a mapping space have the same class exactly when they are homotopic. -/
theorem cls_eq_cls_iff {g g' : K ⟶ C.mapSpace x y} :
    cls g = cls g' ↔ Nonempty (SSet.Homotopy g g') :=
  ⟨nonempty_homotopy_of_cls_eq, fun ⟨H⟩ => cls_eq_cls_of_homotopy H⟩

/-- Composition with a functor, on the simplicial sets of maps out of `K`. -/
def postcomp (F : C ⟶ D) : sHom K C ⟶ sHom K D :=
  (ihom K).map F

omit [Quasicategory C] in
/-- A functor sends the constant map at a vertex to the constant map at its image, as objects of
the homotopy categories of maps. -/
theorem obj_mk_const (F : C ⟶ D) (z : C _⦋0⦌) :
    (Truncated.mapHomotopyCategory ((truncation 2).map (postcomp (K := K) F))).obj
        (Truncated.HomotopyCategory.mk (mapVertex (SSet.const z))) =
      Truncated.HomotopyCategory.mk (mapVertex (SSet.const (F.app _ z))) := by
  refine congrArg (fun v => Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K D)) v) ?_
  apply Functor.functorHom_ext
  intro d p
  ext k
  exact (NatTrans.naturality_apply F _ z)

omit [Quasicategory C] in
/-- The class of the image of a map into a mapping space is the image of its class. -/
theorem cls_comp_mapSpaceMap (F : C ⟶ D) (g : K ⟶ C.mapSpace x y) :
    eqToHom (obj_mk_const F x).symm ≫
      (Truncated.mapHomotopyCategory ((truncation 2).map (postcomp F))).map (cls g) ≫
        eqToHom (obj_mk_const F y) = cls (g ≫ mapSpaceMap F x y) := by
  refine TwoCells.eqToHom_homMk_eqToHom (E := sHom K D) _ _ ?_ _ _
  change (postcomp F).app _ (TwoCells.funSimplex (cylinder g)) =
    TwoCells.funSimplex (cylinder (g ≫ mapSpaceMap F x y))
  rw [cylinder, cylinder, arrows_comp_mapSpaceMap]
  apply Functor.functorHom_ext
  intro d p
  rfl

variable [Quasicategory D]

/-- If a functor induces a homotopy equivalence of the mapping spaces at `x` and `y`, composition
with it is bijective on the classes of maps from every simplicial set to that mapping space. -/
theorem bijective_of_isHomotopyEquivalence (F : C ⟶ D)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y)) :
    Function.Bijective
      (fun m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K C))
          (mapVertex (SSet.const x)) ⟶
        Truncated.HomotopyCategory.mk (mapVertex (SSet.const y)) =>
        (Truncated.mapHomotopyCategory ((truncation 2).map (postcomp F))).map m) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  have hconj := eqToHom_conj_bijective (obj_mk_const (K := K) F x).symm (obj_mk_const F y)
  have hl : ∀ a : K ⟶ C.mapSpace x y, cls ((a ≫ mapSpaceMap F x y) ≫ g) = cls a := fun a =>
    cls_eq_cls_iff.2
      (nonempty_homotopy_precomp a H₁ (Category.assoc _ _ _).symm (Category.comp_id _))
  have hr : ∀ a, cls ((a ≫ g) ≫ mapSpaceMap F x y) = cls (a : K ⟶ D.mapSpace _ _) := fun a =>
    cls_eq_cls_iff.2
      (nonempty_homotopy_precomp a H₂ (Category.assoc _ _ _).symm (Category.comp_id _))
  refine ⟨fun m m' e => ?_, fun n => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_cls_eq m
    obtain ⟨a', rfl⟩ := exists_cls_eq m'
    have e' : cls (a ≫ mapSpaceMap F x y) = cls (a' ≫ mapSpaceMap F x y) :=
      (cls_comp_mapSpaceMap F a).symm.trans
        ((congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) e).trans (cls_comp_mapSpaceMap F a'))
    obtain ⟨H⟩ := nonempty_homotopy_of_cls_eq e'
    refine (hl a).symm.trans (Eq.trans (cls_eq_cls_of_homotopy ?_) (hl a'))
    exact
      { h := H.h ≫ g
        h₀ := by rw [← Category.assoc, H.h₀]; rfl
        h₁ := by rw [← Category.assoc, H.h₁]; rfl
        rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  · obtain ⟨b, hb⟩ := exists_cls_eq (eqToHom (obj_mk_const F x).symm ≫ n ≫
      eqToHom (obj_mk_const F y))
    refine ⟨cls (b ≫ g), hconj.1 ?_⟩
    exact (cls_comp_mapSpaceMap F (b ≫ g)).trans ((hr b).trans hb)

end MappingClass

open MappingClass in
/-- A functor of quasicategories is fully faithful when, for every simplicial set `K`,
composition with it is bijective on the morphisms between constant maps in the homotopy category
of the maps out of `K`. -/
theorem isFullyFaithful_of_bijective {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D)
    (h : ∀ (K : SSet.{u}) (x y : C _⦋0⦌), Function.Bijective
      (fun m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K C))
          (MapEdge.mapVertex (SSet.const x)) ⟶
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const y)) =>
        (Truncated.mapHomotopyCategory ((truncation 2).map (postcomp F))).map m)) :
    IsFullyFaithful F := isFullyFaithful_iff.2 fun x y => by
  refine isHomotopyEquivalence_of_homotopy _ (fun K g g' hg => ?_) (fun K k => ?_)
  · have e : cls (g ≫ mapSpaceMap F x y) = cls (g' ≫ mapSpaceMap F x y) := cls_eq_cls_iff.2 hg
    exact cls_eq_cls_iff.1 ((h K x y).1
      ((eqToHom_conj_bijective (obj_mk_const F x).symm (obj_mk_const F y)).1
        ((cls_comp_mapSpaceMap F g).trans (e.trans (cls_comp_mapSpaceMap F g').symm))))
  · obtain ⟨m', hm'⟩ :=
      (eqToHom_conj_bijective (obj_mk_const F x).symm (obj_mk_const F y)).2 (cls k)
    obtain ⟨m, rfl⟩ := (h K x y).2 m'
    obtain ⟨g, rfl⟩ := exists_cls_eq m
    exact ⟨g, cls_eq_cls_iff.1 ((cls_comp_mapSpaceMap F g).symm.trans hm')⟩

end InfinityCat
