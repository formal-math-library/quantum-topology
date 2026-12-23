import Canon.Lemmas.BraidedDualizability.FramedMonodromy.PathArrows
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.EdgeValuesExtension
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.PathImage

/-!
# The homotopy category and levelwise weak equivalences

A levelwise weak equivalence `f : X ⟶ Y` of simplicial spaces gives an equivalence of homotopy
categories, whether or not the levels of `X` and `Y` are Kan complexes. So the homotopy category,
whose morphisms are classes of points of the spaces of arrows between two objects, does not change
when the levels are replaced by Kan complexes.

For Kan complexes as levels of `Y`, the classes of the paths of objects and of the arrows of `X`
extend to values on `Y` (`HigherCat.EdgeValues.exists_extension`), which give a functor back to the
homotopy category of `X`. Two functors on the homotopy category of `Y` that agree after `f` are
isomorphic, as natural morphisms extend uniquely along weak equivalences, so this functor is an
inverse. In general, `Y` has a map to a simplicial space with Kan complexes as levels that is a
weak equivalence at every level.

## Main definitions

* `HigherCat.hoCat.edgeValues`: the classes of the paths of objects and of the arrows.

## Main results

* `HigherCat.hoCat.isEquivalence_map_of_levelwise`: levelwise weak equivalences give equivalences
  of homotopy categories.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {X Y : NUpleSimplicialSpace.{u} 1}

/-- The objects of a simplicial space are the points of its level zero. -/
noncomputable def NUpleSimplicialSpace.objEquiv (X : NUpleSimplicialSpace.{u} 1) :
    X.Obj ≃ (X.zeroSlice _⦋0⦌) _⦋0⦌ :=
  Equiv.ofBijective X.objZero X.bijective_objZero

/-- The object of a point of level zero has this point. -/
theorem NUpleSimplicialSpace.objZero_objEquiv_symm (a : (X.zeroSlice _⦋0⦌) _⦋0⦌) :
    X.objZero (X.objEquiv.symm a) = a :=
  X.objEquiv.apply_symm_apply a

/-- A path of points of level zero starts at the object of its first point. -/
theorem NUpleSimplicialSpace.comp_symm_start {x : (X.zeroSlice _⦋0⦌) _⦋0⦌}
    {p : (X.zeroSlice _⦋0⦌) _⦋1⦌} (h : (X.zeroSlice _⦋0⦌).δ 1 p = x) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm p = SSet.const (X.objZero (X.objEquiv.symm x)) :=
  (intervalVertex_zero_comp_edge (SSet.Edge.mk p h rfl)).trans
    (congrArg SSet.const (objZero_objEquiv_symm x).symm)

/-- A path of points of level zero ends at the object of its last point. -/
theorem NUpleSimplicialSpace.comp_symm_end {x : (X.zeroSlice _⦋0⦌) _⦋0⦌}
    {p : (X.zeroSlice _⦋0⦌) _⦋1⦌} (h : (X.zeroSlice _⦋0⦌).δ 0 p = x) :
    intervalVertex 1 ≫ SSet.yonedaEquiv.symm p = SSet.const (X.objZero (X.objEquiv.symm x)) :=
  (intervalVertex_one_comp_edge (SSet.Edge.mk p rfl h)).trans
    (congrArg SSet.const (objZero_objEquiv_symm x).symm)

/-- The classes of the paths of objects and of the arrows of a simplicial space. -/
noncomputable def hoCat.edgeValues (X : NUpleSimplicialSpace.{u} 1) :
    EdgeValues X.zeroSlice (hoCat X) where
  obj a := hoCat.mk (X.objEquiv.symm a)
  path x y p h₀ h₁ := hoCat.pathClass (SSet.yonedaEquiv.symm p) (comp_symm_start h₀)
    (comp_symm_end h₁)
  isIso_path _ _ _ _ _ := hoCat.isIso_pathClass ..
  arrow x y a hx hy := hoCat.homOfEdge a (hx.trans (objZero_objEquiv_symm x).symm)
    (hy.trans (objZero_objEquiv_symm y).symm)
  path_triangle x y z t hx hy hy' hz hx' hz' := by
    have h : ∀ i : Fin 3, SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm t =
        SSet.yonedaEquiv.symm ((X.zeroSlice _⦋0⦌).δ i t) := fun i => by
      rw [Equiv.eq_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact BraidedDualizability.FFT.homOfPath_comp (SSet.yonedaEquiv.symm t) _ _ _ (h 2) (h 0) (h 1)
      (comp_symm_start hx) (comp_symm_end hy) (comp_symm_start hy') (comp_symm_end hz)
      (comp_symm_start hx') (comp_symm_end hz')
  arrow_path x y x' y' A hx hy hx' hy' hs hs' ht ht' := by
    refine hoCat.homOfEdge_comp_pathClass (A := SSet.yonedaEquiv.symm A)
      (intervalVertex_zero_comp_edge (SSet.Edge.mk' A))
      (intervalVertex_one_comp_edge (SSet.Edge.mk' A)) ?_ ?_ _ _ _ _ (comp_symm_start hs)
      (comp_symm_end hs') (comp_symm_start ht) (comp_symm_end ht')
    · rw [Equiv.eq_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        ← SimplexCategory.δ_one_eq_const]
      rfl
    · rw [Equiv.eq_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        ← SimplexCategory.δ_zero_eq_const]
      rfl
  arrow_degenerate x h h' := hoCat.homOfEdge_σ X (X.objEquiv.symm x) x _ _
  arrow_comp x y z t hx hy hy' hz hx' hz' := hoCat.homOfEdge_comp_of_triangle X t
    ((edgeSource_δ X.zeroSlice t 2).symm.trans (hx.trans (objZero_objEquiv_symm x).symm))
    ((edgeSource_δ X.zeroSlice t 0).symm.trans (hy'.trans (objZero_objEquiv_symm y).symm))
    ((edgeTarget_δ X.zeroSlice t 0).symm.trans (hz.trans (objZero_objEquiv_symm z).symm))

/-- Functors that agree on the classes of the paths of objects and of the arrows are isomorphic. -/
theorem hoCat.nonempty_iso_of_edgeValues {D : Type*} [Category* D] {F G : hoCat X ⥤ D}
    (φ : ∀ a, F.obj ((edgeValues X).obj a) ≅ G.obj ((edgeValues X).obj a))
    (path : ∀ x y p h₀ h₁, F.map ((edgeValues X).path x y p h₀ h₁) ≫ (φ y).hom =
      (φ x).hom ≫ G.map ((edgeValues X).path x y p h₀ h₁))
    (arrow : ∀ x y a hx hy, F.map ((edgeValues X).arrow x y a hx hy) ≫ (φ y).hom =
      (φ x).hom ≫ G.map ((edgeValues X).arrow x y a hx hy)) : Nonempty (F ≅ G) := by
  obtain ⟨ψ, h⟩ : ∃ ψ : ∀ x : X.Obj, F.obj (hoCat.mk x) ≅ G.obj (hoCat.mk x),
      ∀ a, ψ (X.objEquiv.symm a) = φ a :=
    ⟨X.objEquiv.symm.piCongrLeft (fun x => F.obj (hoCat.mk x) ≅ G.obj (hoCat.mk x)) φ,
      Equiv.piCongrLeft_apply_apply _ _ _⟩
  refine hoCat.nonempty_iso_of_classes ψ (fun x y a hs ht => ?_) fun {x y} p h₀ h₁ => ?_
  · obtain ⟨x, rfl⟩ := X.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := X.objEquiv.symm.surjective y
    rw [h, h]
    exact arrow x y a (hs.trans (objZero_objEquiv_symm x)) (ht.trans (objZero_objEquiv_symm y))
  · obtain ⟨x, rfl⟩ := X.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := X.objEquiv.symm.surjective y
    obtain ⟨p, rfl⟩ := SSet.yonedaEquiv.symm.surjective p
    rw [h, h]
    have k₀ := δ_one_yonedaEquiv h₀
    have k₁ := δ_zero_yonedaEquiv h₁
    rw [Equiv.apply_symm_apply, objZero_objEquiv_symm] at k₀ k₁
    exact path x y p k₀ k₁

/-- Equal paths between equal objects have classes that differ by the equalities. -/
theorem hoCat.pathClass_comp_eqToIso {x y x' y' : X.Obj} (hx : x = x') (hy : y = y')
    {p p' : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (hp : p = p') (h₀ h₁ h₀' h₁') :
    hoCat.pathClass (x := x) (y := y) p h₀ h₁ ≫ (eqToIso (congrArg hoCat.mk hy)).hom =
      (eqToIso (congrArg hoCat.mk hx)).hom ≫ hoCat.pathClass (x := x') (y := y') p' h₀' h₁' := by
  subst hx hy hp
  simp

/-- The functor of a map sends the classes of paths and of arrows to those of their images. -/
theorem hoCat.exists_map_edgeValues (f : X ⟶ Y) :
    ∃ j : ∀ a, (hoCat.map f).obj ((edgeValues X).obj a) ≅
        (edgeValues Y).obj (((zeroSliceHom f).app (op ⦋0⦌)).app (op ⦋0⦌) a),
      (∀ x y p h₀ h₁ h₀' h₁', (hoCat.map f).map ((edgeValues X).path x y p h₀ h₁) ≫ (j y).hom =
        (j x).hom ≫ (edgeValues Y).path _ _
          (((zeroSliceHom f).app (op ⦋0⦌)).app (op ⦋1⦌) p) h₀' h₁') ∧
      ∀ x y a hx hy hx' hy', (hoCat.map f).map ((edgeValues X).arrow x y a hx hy) ≫ (j y).hom =
        (j x).hom ≫ (edgeValues Y).arrow _ _
          (((zeroSliceHom f).app (op ⦋1⦌)).app (op ⦋0⦌) a) hx' hy' := by
  have e : ∀ a, objMap f (X.objEquiv.symm a) =
      Y.objEquiv.symm (((zeroSliceHom f).app (op ⦋0⦌)).app (op ⦋0⦌) a) := fun a =>
    (Equiv.eq_symm_apply _).2 ((zeroSliceHom_objZero f _).symm.trans
      (congrArg _ (objZero_objEquiv_symm a)))
  refine ⟨fun a => eqToIso (congrArg hoCat.mk (e a)), fun x y p h₀ h₁ h₀' h₁' => ?_,
    fun x y a hx hy hx' hy' => ?_⟩
  · obtain ⟨g₀, g₁, h⟩ := hoCat.exists_map_pathClass_eq f (SSet.yonedaEquiv.symm p)
      (comp_symm_start h₀) (comp_symm_end h₁)
    refine (congrArg (· ≫ _) h).trans (hoCat.pathClass_comp_eqToIso (e x) (e y) ?_ _ _
      (comp_symm_start h₀') (comp_symm_end h₁'))
    rw [Equiv.eq_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · obtain ⟨hs, ht, h⟩ := hoCat.exists_map_homOfEdge_eq f a
      (hx.trans (objZero_objEquiv_symm x).symm) (hy.trans (objZero_objEquiv_symm y).symm)
    exact (congrArg (· ≫ _) h).trans (hoCat.homOfEdge_comp_eqToIso (e x) (e y) rfl _ _ _ _)

/-- The functor of values sends the class of a path of objects to its value. -/
theorem EdgeValues.functor_map_pathClass {D : Type*} [Category* D] (V : EdgeValues X.zeroSlice D)
    {x y : X.Obj} (γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ h₁) :
    V.functor.map (hoCat.pathClass (x := x) (y := y) γ h₀ h₁) = V.pathMap γ h₀ h₁ := by
  refine (hoCat.lift_map_homMk (fun x => V.obj (X.objZero x)) V.classValue V.classValue_idHom
    V.classValue_comp _).trans ((V.value_pathPoint _ _ _ _ _ _ _).trans ?_)
  rw [V.spanMap_eq_comp (mapSpace.edgeSource_σ ..) (mapSpace.edgeTarget_σ ..) _ _ _ _
    (SSet.comp_const _ _) h₀, V.arrow_degenerate, IsIso.inv_comp_eq, V.pathMap_const]

/-- Values with other names of their ends differ by the equalities. -/
theorem EdgeValues.path_comp_eqToIso {D : Type*} [Category* D] {S : SimplicialObject SSet.{u}}
    (V : EdgeValues S D) {x y x' y' : (S _⦋0⦌) _⦋0⦌} (hx : x = x') (hy : y = y')
    {p p' : (S _⦋0⦌) _⦋1⦌} (hp : p = p') (h₀ h₁ h₀' h₁') :
    V.path x y p h₀ h₁ ≫ (eqToIso (congrArg V.obj hy)).hom =
      (eqToIso (congrArg V.obj hx)).hom ≫ V.path x' y' p' h₀' h₁' := by
  subst hx hy hp
  simp

/-- Values with other names of their ends differ by the equalities. -/
theorem EdgeValues.arrow_comp_eqToIso {D : Type*} [Category* D] {S : SimplicialObject SSet.{u}}
    (V : EdgeValues S D) {x y x' y' : (S _⦋0⦌) _⦋0⦌} (hx : x = x') (hy : y = y') (a : (S _⦋1⦌) _⦋0⦌)
    (hs ht hs' ht') :
    V.arrow x y a hs ht ≫ (eqToIso (congrArg V.obj hy)).hom =
      (eqToIso (congrArg V.obj hx)).hom ≫ V.arrow x' y' a hs' ht' := by
  subst hx hy
  simp

/-- The functor of values sends the classes of paths and of arrows to their values. -/
theorem EdgeValues.exists_functor_values {D : Type*} [Category* D] (V : EdgeValues X.zeroSlice D) :
    ∃ j : ∀ a, V.functor.obj ((hoCat.edgeValues X).obj a) ≅ V.obj a,
      (∀ x y p h₀ h₁, V.functor.map ((hoCat.edgeValues X).path x y p h₀ h₁) ≫ (j y).hom =
        (j x).hom ≫ V.path x y p h₀ h₁) ∧
      ∀ x y a hx hy, V.functor.map ((hoCat.edgeValues X).arrow x y a hx hy) ≫ (j y).hom =
        (j x).hom ≫ V.arrow x y a hx hy := by
  refine ⟨fun a => eqToIso (congrArg V.obj (objZero_objEquiv_symm a)), fun x y p h₀ h₁ => ?_,
    fun x y a hx hy => ?_⟩
  · exact (congrArg (· ≫ _) (V.functor_map_pathClass _ (comp_symm_start h₀)
      (comp_symm_end h₁))).trans (V.path_comp_eqToIso (objZero_objEquiv_symm x)
        (objZero_objEquiv_symm y) (SSet.yonedaEquiv.apply_symm_apply p)
        (δ_one_yonedaEquiv (comp_symm_start h₀)) (δ_zero_yonedaEquiv (comp_symm_end h₁)) _ _)
  · exact (congrArg (· ≫ _) (V.functor_map_homOfEdge a (hx.trans (objZero_objEquiv_symm x).symm)
      (hy.trans (objZero_objEquiv_symm y).symm))).trans (V.arrow_comp_eqToIso
        (objZero_objEquiv_symm x) (objZero_objEquiv_symm y) a _ _ _ _)

/-- Three squares of morphisms side by side. -/
theorem comp_three_squares {C E : Type*} [Category* C] [Category* E] {G : C ⥤ E} {A B A' B' : C}
    {P Q P' Q' : E} {a : A ⟶ B} {j : A ≅ A'} {j' : B ≅ B'} {b : A' ⟶ B'} {l : G.obj A' ≅ P}
    {l' : G.obj B' ≅ Q} {c : P ⟶ Q} {h : P ≅ P'} {h' : Q ≅ Q'} {d : P' ⟶ Q'}
    (h₁ : a ≫ j'.hom = j.hom ≫ b) (h₂ : G.map b ≫ l'.hom = l.hom ≫ c)
    (h₃ : c ≫ h'.hom = h.hom ≫ d) :
    G.map a ≫ (G.mapIso j' ≪≫ l' ≪≫ h').hom = (G.mapIso j ≪≫ l ≪≫ h).hom ≫ d := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← G.map_comp_assoc, h₁, G.map_comp_assoc, reassoc_of% h₂, h₃]

/-- The homotopy category of a simplicial space is a retract, up to isomorphism, of that of a
levelwise weakly equivalent one with Kan complexes as levels. -/
theorem hoCat.exists_map_comp_iso_id {f : X ⟶ Y} (hf : ∀ K, IsWeakEquivalence (f.app K))
    (hY : ∀ K, SSet.KanComplex (Y.obj K)) :
    ∃ G : hoCat Y ⥤ hoCat X, Nonempty (hoCat.map f ⋙ G ≅ 𝟭 _) := by
  obtain ⟨V, h, hp, ha⟩ := (edgeValues X).exists_extension (φ := zeroSliceHom f) (fun n => hf _)
    fun n => hY _
  obtain ⟨j, jp, ja⟩ := hoCat.exists_map_edgeValues f
  obtain ⟨l, lp, la⟩ := V.exists_functor_values
  refine ⟨V.functor, hoCat.nonempty_iso_of_edgeValues
    (fun a => V.functor.mapIso (j a) ≪≫ l _ ≪≫ h a) (fun x y p h₀ h₁ => ?_) fun x y a hx hy => ?_⟩
  · have h₀' := (SSet.δ_naturality_apply ((zeroSliceHom f).app (op ⦋0⦌)) 1 p).symm.trans
      (congrArg _ h₀)
    have h₁' := (SSet.δ_naturality_apply ((zeroSliceHom f).app (op ⦋0⦌)) 0 p).symm.trans
      (congrArg _ h₁)
    exact comp_three_squares (jp x y p h₀ h₁ h₀' h₁') (lp _ _ _ h₀' h₁') (hp x y p h₀ h₁ h₀' h₁')
  · have hx' := (edgeSource_map (zeroSliceHom f) a).trans (congrArg _ hx)
    have hy' := (edgeTarget_map (zeroSliceHom f) a).trans (congrArg _ hy)
    exact comp_three_squares (ja x y a hx hy hx' hy') (la _ _ _ hx' hy') (ha x y a hx hy hx' hy')

/-- Two squares of morphisms around the component of a natural isomorphism. -/
theorem comp_natural_square {C E D : Type*} [Category* C] [Category* E] [Category* D] {Q : C ⥤ E}
    {A B : E ⥤ D} (θ : Q ⋙ A ≅ Q ⋙ B) {x y : C} {a : x ⟶ y} {x' y' : E} {j : Q.obj x ≅ x'}
    {j' : Q.obj y ≅ y'} {b : x' ⟶ y'} (h : Q.map a ≫ j'.hom = j.hom ≫ b) :
    A.map b ≫ A.map j'.inv ≫ θ.hom.app y ≫ B.map j'.hom =
      (A.map j.inv ≫ θ.hom.app x ≫ B.map j.hom) ≫ B.map b := by
  have h' : b ≫ j'.inv = j.inv ≫ Q.map a := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have k := θ.hom.naturality_assoc a (B.map j'.hom)
  simp only [Functor.comp_map] at k
  rw [← A.map_comp_assoc, h', A.map_comp_assoc, k, ← B.map_comp, h, B.map_comp]
  simp only [Category.assoc]

/-- Functors on the homotopy category of a simplicial space with Kan complexes as levels are
isomorphic if they are so after the functor of a levelwise weak equivalence. -/
theorem hoCat.nonempty_iso_of_comp_map {D : Type*} [Category* D] {f : X ⟶ Y}
    (hf : ∀ K, IsWeakEquivalence (f.app K)) (hY : ∀ K, SSet.KanComplex (Y.obj K))
    {A B : hoCat Y ⥤ D} (θ : hoCat.map f ⋙ A ≅ hoCat.map f ⋙ B) : Nonempty (A ≅ B) := by
  have : SSet.KanComplex (Y.zeroSlice _⦋0⦌) := hY _
  have : SSet.KanComplex (Y.zeroSlice _⦋1⦌) := hY _
  obtain ⟨j, jp, ja⟩ := hoCat.exists_map_edgeValues f
  have iW := (edgeValues Y).isIso_path
  let k : ∀ {a b : (Y.zeroSlice _⦋0⦌) _⦋0⦌}, (Y.zeroSlice _⦋0⦌).Edge a b →
      ((edgeValues Y).obj a ≅ (edgeValues Y).obj b) :=
    fun e => asIso ((edgeValues Y).path _ _ e.edge e.src_eq e.tgt_eq)
  have hk : ∀ {a b c : (Y.zeroSlice _⦋0⦌) _⦋0⦌} {e : (Y.zeroSlice _⦋0⦌).Edge a b}
      {e' : (Y.zeroSlice _⦋0⦌).Edge b c} {e'' : (Y.zeroSlice _⦋0⦌).Edge a c},
      e.CompStruct e' e'' → (k e).hom ≫ (k e').hom = (k e'').hom :=
    fun {_ _ _ e e' e''} t => (edgeValues Y).path_comp t.d₂ t.d₀ t.d₁ e.src_eq e.tgt_eq e'.src_eq
      e'.tgt_eq e''.src_eq e''.tgt_eq
  have hk' : ∀ (C : hoCat Y ⥤ D) {a b c : (Y.zeroSlice _⦋0⦌) _⦋0⦌}
      {e : (Y.zeroSlice _⦋0⦌).Edge a b} {e' : (Y.zeroSlice _⦋0⦌).Edge b c}
      {e'' : (Y.zeroSlice _⦋0⦌).Edge a c}, e.CompStruct e' e'' →
      (C.mapIso (k e)).hom ≫ (C.mapIso (k e')).hom = (C.mapIso (k e'')).hom :=
    fun C _ _ _ _ _ _ t => (C.map_comp _ _).symm.trans (congrArg C.map (hk t))
  obtain ⟨α, hα, hα'⟩ := IsWeakEquivalence.exists_natural_extension
    (i := (zeroSliceHom f).app (op ⦋0⦌)) (hf _) (f := fun e => A.mapIso (k e))
    (g := fun e => B.mapIso (k e)) (hk' A) (hk' B)
    (fun b => A.map (j b).inv ≫ θ.hom.app _ ≫ B.map (j b).hom)
    fun {b b'} e => comp_natural_square θ (jp b b' e.edge e.src_eq e.tgt_eq
      (e.map ((zeroSliceHom f).app (op ⦋0⦌))).src_eq (e.map ((zeroSliceHom f).app (op ⦋0⦌))).tgt_eq)
  have iα : ∀ a, IsIso (α a) := fun a => by
    obtain ⟨b, ⟨e⟩⟩ := IsWeakEquivalence.exists_edge (i := (zeroSliceHom f).app (op ⦋0⦌)) (hf _) a
    have h := hα' e
    have : IsIso (α (((zeroSliceHom f).app (op ⦋0⦌)).app (op ⦋0⦌) b)) := by
      rw [hα]
      infer_instance
    rw [show α a = (A.mapIso (k e)).inv ≫ α _ ≫ (B.mapIso (k e)).hom by
      rw [← h, Iso.inv_hom_id_assoc]]
    infer_instance
  refine hoCat.nonempty_iso_of_edgeValues (fun a => asIso (α a))
    (fun x y p h₀ h₁ => hα' (SSet.Edge.mk p h₀ h₁)) fun x y a hx hy => ?_
  let s : Y.zeroSlice _⦋1⦌ ⟶ Y.zeroSlice _⦋0⦌ :=
    Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let t : Y.zeroSlice _⦋1⦌ ⟶ Y.zeroSlice _⦋0⦌ :=
    Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  let w : ∀ a : (Y.zeroSlice _⦋1⦌) _⦋0⦌,
      (edgeValues Y).obj (s.app _ a) ⟶ (edgeValues Y).obj (t.app _ a) :=
    fun a => (edgeValues Y).arrow _ _ a rfl rfl
  have hw : ∀ {a a'} (e : (Y.zeroSlice _⦋1⦌).Edge a a'),
      w a ≫ (k (e.map t)).hom = (k (e.map s)).hom ≫ w a' := fun e =>
    (edgeValues Y).arrow_edge e rfl rfl rfl rfl rfl rfl (e.map s).src_eq (e.map s).tgt_eq
      (e.map t).src_eq (e.map t).tgt_eq
  have key : (fun a => A.map (w a) ≫ α (t.app _ a)) = fun a => α (s.app _ a) ≫ B.map (w a) := by
    refine IsWeakEquivalence.natural_ext (i := (zeroSliceHom f).app (op ⦋1⦌)) (hf _)
      (F := fun a => A.obj ((edgeValues Y).obj (s.app _ a)))
      (G := fun a => B.obj ((edgeValues Y).obj (t.app _ a)))
      (f := fun e => A.mapIso (k (e.map s))) (g := fun e => B.mapIso (k (e.map t)))
      (fun {a b} e => ?_) (fun {a b} e => ?_) fun b => ?_
    · rw [Category.assoc, ← hα' (e.map t)]
      simp only [Functor.mapIso_hom, ← A.map_comp_assoc, hw]
    · rw [← Category.assoc, hα' (e.map s), Category.assoc, Category.assoc]
      simp only [Functor.mapIso_hom, ← B.map_comp, hw]
    · have h := comp_natural_square θ (ja _ _ b rfl rfl (edgeSource_map (zeroSliceHom f) b)
        (edgeTarget_map (zeroSliceHom f) b))
      rw [← hα, ← hα] at h
      have rename : ∀ {x y x' y' : (Y.zeroSlice _⦋0⦌) _⦋0⦌} {b : (Y.zeroSlice _⦋1⦌) _⦋0⦌}
          (hx hy hx' hy'), x = x' → y = y' → A.map ((edgeValues Y).arrow x y b hx hy) ≫ α y =
            α x ≫ B.map ((edgeValues Y).arrow x y b hx hy) →
          A.map ((edgeValues Y).arrow x' y' b hx' hy') ≫ α y' =
            α x' ≫ B.map ((edgeValues Y).arrow x' y' b hx' hy') := by
        rintro x y _ _ b hx hy hx' hy' rfl rfl h
        exact h
      exact rename _ _ _ _ (edgeSource_map (zeroSliceHom f) b).symm
        (edgeTarget_map (zeroSliceHom f) b).symm h
  subst hx hy
  exact congrFun key a

/-- A levelwise weak equivalence to a simplicial space with Kan complexes as levels gives an
equivalence of homotopy categories. -/
theorem hoCat.isEquivalence_map_of_kanComplex {f : X ⟶ Y} (hf : ∀ K, IsWeakEquivalence (f.app K))
    (hY : ∀ K, SSet.KanComplex (Y.obj K)) : (hoCat.map f).IsEquivalence := by
  obtain ⟨G, ⟨i⟩⟩ := hoCat.exists_map_comp_iso_id hf hY
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_comp_map hf hY (A := G ⋙ hoCat.map f) (B := 𝟭 _)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.leftUnitor _ ≪≫
      (Functor.rightUnitor _).symm)
  exact (CategoryTheory.Equivalence.mk (hoCat.map f) G i.symm j).isEquivalence_functor

/-- **A levelwise weak equivalence of simplicial spaces gives an equivalence of homotopy
categories**, whether or not the levels are Kan complexes. -/
theorem hoCat.isEquivalence_map_of_levelwise {f : X ⟶ Y} (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    (hoCat.map f).IsEquivalence := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  let g : Y ⟶ Y ⋙ R := Functor.whiskerLeft Y η
  have hg : (hoCat.map g).IsEquivalence :=
    isEquivalence_map_of_kanComplex (fun K => hη (Y.obj K)) fun K => hR (Y.obj K)
  have hfg : (hoCat.map (f ≫ g)).IsEquivalence :=
    isEquivalence_map_of_kanComplex (fun K => (hf K).comp (hη (Y.obj K))) fun K => hR (Y.obj K)
  rw [hoCat.map_comp] at hfg
  exact Functor.isEquivalence_of_comp_right (hoCat.map f) (hoCat.map g)

end HigherCat
