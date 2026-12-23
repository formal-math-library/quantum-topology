import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Subdiagrams of diagrams in a coherent nerve

Let `p` be a diagram of any shape in the coherent nerve of a simplicial category.  A family of
morphisms into the values of `p` at the vertices, along which every simplex of a mapping object
that occurs in `p` lifts in exactly one way, gives a diagram whose values are the sources of the
morphisms, the subdiagram of the family, and a homotopy from it to `p`.

Subdiagrams restrict along maps of shapes on the nose, and where the morphisms are identities
the subdiagram is `p` itself.

## Main definitions and results

* `CoherentNerve.Subdiagram.Family`, `CoherentNerve.Subdiagram.Family.IsClosed`.
* `CoherentNerve.Subdiagram.diagramMap`, with `comp_diagramMap` and `diagramMap_eq_self`.
* `CoherentNerve.Subdiagram.cylinder`: the homotopy to `p`.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet

noncomputable section

namespace CoherentNerve.Subdiagram

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K L : SSet.{max u v}}
  (p : K ⟶ SimplicialNerve C)

/-- The object that a diagram assigns to a vertex of its shape. -/
abbrev objAt (a : K _⦋0⦌) : C :=
  EnrichedFunctor.obj
    (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C from p.app _ a)
    ⟨ULift.up 0⟩

/-- The simplicial functor that a diagram assigns to a simplex of its shape. -/
abbrev valueAt {n : SimplexCategoryᵒᵖ} (σ : K.obj n) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C :=
  p.app n σ

/-- A vertex of a simplex. -/
abbrev vert {K : SSet.{w}} {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (i : ULift.{v} (Fin (n.unop.len + 1))) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ n.unop i.down).op σ

theorem valueAt_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (σ : K.obj n) :
    valueAt p (K.map θ σ) =
      (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet (valueAt p σ) :=
  NatTrans.naturality_apply p θ σ

/-- A vertex of a face is the vertex of the simplex. -/
theorem vert_map {K : SSet.{w}} {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (σ : K.obj n)
    (i : ULift.{v} (Fin (n'.unop.len + 1))) :
    vert (K.map θ σ) i = vert σ (θ.unop.toOrderHom.uliftMap i : ULift.{v} _) := by
  change K.map _ (K.map θ σ) = K.map _ σ
  rw [← Functor.map_comp_apply]
  congr 2

/-- The vertex of a vertex is that vertex. -/
theorem vert_zero {K : SSet.{w}} (a : K _⦋0⦌) (i : ULift.{v} (Fin 1)) : vert (n := op ⦋0⦌) a i = a := by
  change K.map _ a = a
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ i.down).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id_apply]

/-- The objects of the value at a simplex are the objects at its vertices. -/
theorem valueAt_obj {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (i : ULift.{v} (Fin (n.unop.len + 1))) : (valueAt p σ).obj ⟨i⟩ = objAt p (vert σ i) :=
  (congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C =>
    S.obj ⟨ULift.up 0⟩) (valueAt_map p (SimplexCategory.const ⦋0⦌ n.unop i.down).op σ)).symm

/-- The simplex of a mapping object between the objects at two vertices that a diagram assigns
to a chain of paths. -/
def arrowValue {n : SimplexCategoryᵒᵖ} (σ : K.obj n) (i j : ULift.{v} (Fin (n.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    (sHom (objAt p (vert σ i)) (objAt p (vert σ j))).obj d :=
  sCast (valueAt_obj p σ i) (valueAt_obj p σ j) (((valueAt p σ).map ⟨i⟩ ⟨j⟩).app d w)

theorem mk_arrowValue {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (i j : ULift.{v} (Fin (n.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    (⟨_, _, arrowValue p σ i j w⟩ : Σ X Y : C, (sHom X Y).obj d) =
      chainValue (valueAt p σ) d ⟨i, j, w⟩ :=
  mk_sCast _ _ _

theorem mk_arrowValue_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (σ : K.obj n)
    (i j : ULift.{v} (Fin (n'.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    (⟨_, _, arrowValue p (K.map θ σ) i j w⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, arrowValue p σ _ _ (Chains.push θ.unop.toOrderHom.uliftMap w)⟩ :=
  (mk_arrowValue p _ i j w).trans ((congrArg (fun S => chainValue S d ⟨i, j, w⟩)
    (valueAt_map p θ σ)).trans (mk_arrowValue p σ _ _ _).symm)

/-- A family of morphisms into the values of a diagram at the vertices. -/
structure Family where
  /-- The sources. -/
  obj : K _⦋0⦌ → C
  /-- The morphisms. -/
  hom (a : K _⦋0⦌) : obj a ⟶ objAt p a

variable {p}

/-- The family restricted along a map of shapes. -/
abbrev Family.comap (F : Family p) (g : L ⟶ K) : Family (g ≫ p) where
  obj a := F.obj (g.app _ a)
  hom a := F.hom (g.app _ a)

/-- The value of a diagram lifts along the morphisms of the family. -/
def IsLift (F : Family p) {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (i j : ULift.{v} (Fin (n.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d)
    (y : (sHom (F.obj (vert σ i)) (F.obj (vert σ j))).obj d) : Prop :=
  sComp y (constSimplex (F.hom (vert σ j)) d) =
    sComp (constSimplex (F.hom (vert σ i)) d) (arrowValue p σ i j w)

/-- Every value of the diagram lifts along the morphisms of the family, in one way. -/
structure Family.IsClosed (F : Family p) : Prop where
  cancel : ∀ (a : K _⦋0⦌) (X : C) (d : SimplexCategoryᵒᵖ) (y y' : (sHom X (F.obj a)).obj d),
    sComp y (constSimplex (F.hom a) d) = sComp y' (constSimplex (F.hom a) d) → y = y'
  exists_lift : ∀ (n : SimplexCategoryᵒᵖ) (σ : K.obj n)
    (i j : ULift.{v} (Fin (n.unop.len + 1))) (d : SimplexCategoryᵒᵖ) (w : (Chains i j).obj d),
    ∃ y, IsLift F σ i j w y

/-- Lifts of equal simplices along equal morphisms are equal. -/
theorem sigma_eq_of_lift {X Y X' Y' P Q P' Q' : C} {ι : X ⟶ P} {κ : Y ⟶ Q} {ι' : X' ⟶ P'}
    {κ' : Y' ⟶ Q'} (hι : (⟨X, P, ι⟩ : Σ A B : C, A ⟶ B) = ⟨X', P', ι'⟩)
    (hκ : (⟨Y, Q, κ⟩ : Σ A B : C, A ⟶ B) = ⟨Y', Q', κ'⟩) {d : SimplexCategoryᵒᵖ}
    {x : (sHom P Q).obj d} {x' : (sHom P' Q').obj d}
    (hx : (⟨P, Q, x⟩ : Σ A B : C, (sHom A B).obj d) = ⟨P', Q', x'⟩)
    (cancel : ∀ y₁ y₂ : (sHom X Y).obj d,
      sComp y₁ (constSimplex κ d) = sComp y₂ (constSimplex κ d) → y₁ = y₂)
    {y : (sHom X Y).obj d} {y' : (sHom X' Y').obj d}
    (hy : sComp y (constSimplex κ d) = sComp (constSimplex ι d) x)
    (hy' : sComp y' (constSimplex κ' d) = sComp (constSimplex ι' d) x') :
    (⟨X, Y, y⟩ : Σ A B : C, (sHom A B).obj d) = ⟨X', Y', y'⟩ := by
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 hι
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
  obtain ⟨rfl, k₁⟩ := Sigma.mk.inj_iff.1 hκ
  obtain ⟨rfl, k₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq k₁)
  cases eq_of_heq h₂
  cases eq_of_heq k₂
  cases eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hx).2)).2
  rw [cancel y y' (hy.trans hy'.symm)]

/-- Lifts exist along morphisms equal to morphisms along which they exist. -/
theorem exists_lift_congr {X Y P Q X' Y' P' Q' : C} {ι : X ⟶ P} {κ : Y ⟶ Q} {ι' : X' ⟶ P'}
    {κ' : Y' ⟶ Q'} (hι : (⟨X, P, ι⟩ : Σ A B : C, A ⟶ B) = ⟨X', P', ι'⟩)
    (hκ : (⟨Y, Q, κ⟩ : Σ A B : C, A ⟶ B) = ⟨Y', Q', κ'⟩) {d : SimplexCategoryᵒᵖ}
    {x : (sHom P Q).obj d} {x' : (sHom P' Q').obj d}
    (hx : (⟨P, Q, x⟩ : Σ A B : C, (sHom A B).obj d) = ⟨P', Q', x'⟩)
    (h : ∃ y, sComp y (constSimplex κ' d) = sComp (constSimplex ι' d) x') :
    ∃ y, sComp y (constSimplex κ d) = sComp (constSimplex ι d) x := by
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 hι
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
  obtain ⟨rfl, k₁⟩ := Sigma.mk.inj_iff.1 hκ
  obtain ⟨rfl, k₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq k₁)
  cases eq_of_heq h₂
  cases eq_of_heq k₂
  cases eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hx).2)).2
  exact h

variable {F : Family p} (hF : F.IsClosed)

/-- The lift. -/
def lift {n : SimplexCategoryᵒᵖ} (σ : K.obj n) (i j : ULift.{v} (Fin (n.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    (sHom (F.obj (vert σ i)) (F.obj (vert σ j))).obj d :=
  (hF.exists_lift n σ i j d w).choose

theorem isLift_lift {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (i j : ULift.{v} (Fin (n.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    IsLift F σ i j w (lift hF σ i j w) :=
  (hF.exists_lift n σ i j d w).choose_spec

/-- The lifts form a coherent diagram. -/
def diagram {n : SimplexCategoryᵒᵖ} (σ : K.obj n) :
    Diagram fun i : ULift.{v} (Fin (n.unop.len + 1)) => F.obj (vert σ i) where
  app i j _ w := lift hF σ i j w
  app_map i j d d' θ w := by
    refine hF.cancel _ _ _ _ _ ((isLift_lift hF σ i j _).trans ?_)
    have h := congrArg ((sHom _ _).map θ) (isLift_lift hF σ i j w)
    rw [sComp_map, sComp_map, map_constSimplex, map_constSimplex] at h
    refine Eq.trans ?_ h.symm
    refine congrArg (sComp _) ?_
    exact (congrArg (sCast _ _) (NatTrans.naturality_apply ((valueAt p σ).map ⟨i⟩ ⟨j⟩) θ w)).trans
      (sCast_map _ _ θ _).symm
  app_id i d := by
    refine hF.cancel _ _ _ _ _ ((isLift_lift hF σ i i _).trans ?_)
    rw [show arrowValue p σ i i (Chains.id i d) = sId _ d from
      (congrArg (sCast _ _) (map_app_id (valueAt p σ) i d)).trans (sCast_sId _ d), sComp_id,
      sId_comp]
  app_comp i k j d s t := by
    refine hF.cancel _ _ _ _ _ ((isLift_lift hF σ i j _).trans ?_)
    rw [show arrowValue p σ i j (Chains.comp s t) =
        sComp (arrowValue p σ i k s) (arrowValue p σ k j t) from
      (congrArg (sCast _ _) (map_app_comp (valueAt p σ) s t)).trans (sComp_sCast _ _ _ _ _).symm,
      sComp_assoc, isLift_lift hF σ k j t, ← sComp_assoc, ← sComp_assoc, isLift_lift hF σ i k s]

/-- The subdiagram of a closed family. -/
def diagramMap : K ⟶ SimplicialNerve C where
  app n := ↾fun σ => (diagram hF σ).toFunctor
  naturality n n' θ := by
    ext σ
    refine enrichedFunctor_ext_of_sigma (K := SimplicialThickening (ULift.{v} (Fin _)))
      fun i j d w => ?_
    refine sigma_eq_of_lift (congrArg (fun a => (⟨_, _, F.hom a⟩ : Σ A B : C, A ⟶ B))
        (vert_map θ σ i.as)) (congrArg (fun a => (⟨_, _, F.hom a⟩ : Σ A B : C, A ⟶ B))
        (vert_map θ σ j.as)) (mk_arrowValue_map p θ σ i.as j.as w) (hF.cancel _ _ d)
      (isLift_lift hF _ i.as j.as w) (isLift_lift hF σ _ _ _)

/-- The object of the subdiagram at a vertex. -/
theorem objAt_diagramMap (a : K _⦋0⦌) : objAt (diagramMap hF) a = F.obj a :=
  congrArg F.obj (vert_zero a _)

/-- The value of a diagram after a map of shapes. -/
theorem mk_arrowValue_comp (g : L ⟶ K) {n : SimplexCategoryᵒᵖ} (σ : L.obj n)
    (i j : ULift.{v} (Fin (n.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    (⟨_, _, arrowValue (g ≫ p) σ i j w⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, arrowValue p (g.app n σ) i j w⟩ :=
  (mk_arrowValue (g ≫ p) σ i j w).trans (mk_arrowValue p (g.app n σ) i j w).symm

include hF in
/-- A restricted closed family is closed. -/
theorem Family.IsClosed.comap (g : L ⟶ K) : (F.comap g).IsClosed where
  cancel _ := hF.cancel _
  exists_lift n σ i j d w :=
    exists_lift_congr
      (congrArg (fun a => (⟨_, _, F.hom a⟩ : Σ A B : C, A ⟶ B))
        (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ n.unop i.down).op σ))
      (congrArg (fun a => (⟨_, _, F.hom a⟩ : Σ A B : C, A ⟶ B))
        (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ n.unop j.down).op σ))
      (mk_arrowValue_comp g σ i j w) (hF.exists_lift n (g.app n σ) i j d w)

/-- Subdiagrams restrict along maps of shapes. -/
theorem comp_diagramMap (g : L ⟶ K) : g ≫ diagramMap hF = diagramMap (hF.comap g) := by
  ext n σ
  refine enrichedFunctor_ext_of_sigma (K := SimplicialThickening (ULift.{v} (Fin _)))
    fun i j d w => ?_
  refine sigma_eq_of_lift (congrArg (fun a => (⟨_, _, F.hom a⟩ : Σ A B : C, A ⟶ B))
      (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ n.unop i.as.down).op σ).symm)
    (congrArg (fun a => (⟨_, _, F.hom a⟩ : Σ A B : C, A ⟶ B))
      (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ n.unop j.as.down).op σ).symm)
    (mk_arrowValue_comp g σ i.as j.as w).symm (hF.cancel _ _ d)
    (isLift_lift hF (g.app n σ) i.as j.as w) (isLift_lift (hF.comap g) σ i.as j.as w)

/-- Where all morphisms of the family are identities the subdiagram is the diagram. -/
theorem diagramMap_eq_self
    (h : ∀ a, (⟨F.obj a, objAt p a, F.hom a⟩ : Σ A B : C, A ⟶ B) = ⟨_, _, 𝟙 (objAt p a)⟩) :
    diagramMap hF = p := by
  ext n σ
  refine enrichedFunctor_ext_of_sigma (K := SimplicialThickening (ULift.{v} (Fin _)))
    fun i j d w => ?_
  refine (sigma_eq_of_lift (h _) (h _) rfl (hF.cancel _ _ d) (isLift_lift hF σ i.as j.as w)
    (y' := arrowValue p σ i.as j.as w) ?_).trans (mk_arrowValue p σ i.as j.as w)
  rw [constSimplex_id, constSimplex_id, sComp_id, sId_comp]

/-- Equal families give equal subdiagrams. -/
theorem diagramMap_congr {q : K ⟶ SimplicialNerve C} {G : Family q} (hG : G.IsClosed)
    (hpq : p = q)
    (h : ∀ a, (⟨F.obj a, objAt p a, F.hom a⟩ : Σ A B : C, A ⟶ B) = ⟨_, _, G.hom a⟩) :
    diagramMap hF = diagramMap hG := by
  subst hpq
  ext n σ
  refine enrichedFunctor_ext_of_sigma (K := SimplicialThickening (ULift.{v} (Fin _)))
    fun i j d w => ?_
  exact sigma_eq_of_lift (h _) (h _) rfl (hF.cancel _ _ d) (isLift_lift hF σ i.as j.as w)
    (isLift_lift hG σ i.as j.as w)

/-- The family on the cylinder that is `F` at the first end and the identities at the second. -/
def cylinderFamily (F : Family p) : Family (fst K (Δ[1] : SSet.{max u v}) ≫ p) where
  obj a := if stdSimplex.obj₀Equiv a.2 = 0 then F.obj a.1 else objAt p a.1
  hom a :=
    if h : stdSimplex.obj₀Equiv a.2 = 0 then eqToHom (if_pos h) ≫ F.hom a.1
    else eqToHom (if_neg h)

theorem mk_cylinderFamily_hom_zero (F : Family p) (a : K _⦋0⦌) (t : (Δ[1] : SSet.{max u v}) _⦋0⦌)
    (h : stdSimplex.obj₀Equiv t = 0) :
    (⟨_, _, (cylinderFamily F).hom (a, t)⟩ : Σ A B : C, A ⟶ B) = ⟨F.obj a, objAt p a, F.hom a⟩ := by
  have h₁ : (cylinderFamily F).obj (a, t) = F.obj a := if_pos h
  have key : ∀ {A A' B : C} (e : A = A') (f : A' ⟶ B) (g : A ⟶ B), g = eqToHom e ≫ f →
      (⟨A, B, g⟩ : Σ A B : C, A ⟶ B) = ⟨A', B, f⟩ := fun e f g hg => by
    subst e hg; rw [eqToHom_refl, Category.id_comp]
  exact key h₁ (F.hom a) _ (dif_pos (c := stdSimplex.obj₀Equiv t = 0) h)

theorem mk_cylinderFamily_hom_one (F : Family p) (a : K _⦋0⦌) (t : (Δ[1] : SSet.{max u v}) _⦋0⦌)
    (h : stdSimplex.obj₀Equiv t ≠ 0) :
    (⟨_, _, (cylinderFamily F).hom (a, t)⟩ : Σ A B : C, A ⟶ B) = ⟨objAt p a, _, 𝟙 _⟩ := by
  have h₁ : (cylinderFamily F).obj (a, t) = objAt p a := if_neg h
  have key : ∀ {A A' : C} (e : A = A') (g : A ⟶ A'), g = eqToHom e →
      (⟨A, A', g⟩ : Σ A B : C, A ⟶ B) = ⟨A', A', 𝟙 A'⟩ := fun e g hg => by
    subst e hg; rw [eqToHom_refl]
  exact key h₁ _ (dif_neg (c := stdSimplex.obj₀Equiv t = 0) h)

include hF in
/-- The family on the cylinder is closed. -/
theorem Family.IsClosed.cylinder : (cylinderFamily F).IsClosed where
  cancel := by
    rintro ⟨a, t⟩
    have key : ∀ {A P A' P' : C} {g : A ⟶ P} {g' : A' ⟶ P'},
        (⟨A, P, g⟩ : Σ A B : C, A ⟶ B) = ⟨A', P', g'⟩ →
        (∀ (X : C) d (y y' : (sHom X A').obj d),
          sComp y (constSimplex g' d) = sComp y' (constSimplex g' d) → y = y') →
        ∀ (X : C) d (y y' : (sHom X A).obj d),
          sComp y (constSimplex g d) = sComp y' (constSimplex g d) → y = y' := by
      intro A P A' P' g g' h
      obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
      cases eq_of_heq h₂
      exact id
    by_cases h : stdSimplex.obj₀Equiv t = 0
    · exact key (mk_cylinderFamily_hom_zero F a t h) (hF.cancel a)
    · refine key (mk_cylinderFamily_hom_one F a t h) fun X d y y' hy => ?_
      rwa [constSimplex_id, sComp_id, sComp_id] at hy
  exists_lift n σ i j d w := by
    have hx := mk_arrowValue_comp (p := p) (fst K Δ[1]) σ i j w
    have hle : stdSimplex.obj₀Equiv (vert σ i).2 ≤ stdSimplex.obj₀Equiv (vert σ j).2 :=
      (stdSimplex.asOrderHom σ.2).monotone (Chains.le_of_chain w : i ≤ j)
    by_cases hi : stdSimplex.obj₀Equiv (vert σ i).2 = 0 <;>
      by_cases hj : stdSimplex.obj₀Equiv (vert σ j).2 = 0
    · exact exists_lift_congr (mk_cylinderFamily_hom_zero F _ _ hi)
        (mk_cylinderFamily_hom_zero F _ _ hj) hx (hF.exists_lift n σ.1 i j d w)
    · exact exists_lift_congr (mk_cylinderFamily_hom_zero F _ _ hi)
        (mk_cylinderFamily_hom_one F _ _ hj) hx
        ⟨sComp (constSimplex (F.hom (vert σ.1 i)) d) (arrowValue p σ.1 i j w),
          (congrArg (sComp _) (constSimplex_id _ d)).trans (sComp_id _)⟩
    · exact absurd (le_antisymm (hj ▸ hle) (Fin.zero_le _)) hi
    · exact exists_lift_congr (mk_cylinderFamily_hom_one F _ _ hi)
        (mk_cylinderFamily_hom_one F _ _ hj) hx
        ⟨arrowValue p σ.1 i j w, ((congrArg (sComp _) (constSimplex_id _ d)).trans (sComp_id _)).trans
          ((congrArg (fun z => sComp z _) (constSimplex_id _ d)).trans (sId_comp _)).symm⟩

/-- The homotopy from a subdiagram to the diagram. -/
def cylinder : K ⊗ Δ[1] ⟶ SimplicialNerve C :=
  diagramMap hF.cylinder

/-- The homotopy starts at the subdiagram. -/
theorem ι₀_cylinder : ι₀ ≫ cylinder hF = diagramMap hF :=
  (comp_diagramMap hF.cylinder ι₀).trans (diagramMap_congr _ hF rfl fun a =>
    mk_cylinderFamily_hom_zero F a (stdSimplex.obj₀Equiv.symm 0) (Equiv.apply_symm_apply _ _))

/-- The homotopy ends at the diagram. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder hF = p :=
  (comp_diagramMap hF.cylinder ι₁).trans (diagramMap_eq_self _ fun a =>
    mk_cylinderFamily_hom_one F a (stdSimplex.obj₀Equiv.symm 1)
      fun h => absurd ((Equiv.apply_symm_apply stdSimplex.obj₀Equiv 1).symm.trans h) (by decide))

end CoherentNerve.Subdiagram

end
