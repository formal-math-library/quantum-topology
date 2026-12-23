/-
Arrows whose ends may move in a contractible source.
-/
import Canon.Lemmas.HigherCat.LoopTransport
import Canon.Lemmas.HigherCat.PathIsomorphisms

/-!
# Arrows whose ends may move in a contractible source

Let `v : U ⟶ X` be a map of simplicial spaces and `U` levelwise contractible.  An arrow of `X`
between images of objects of `U` has a component among the arrows with both ends in `U`, and there
arrows between different objects can be compared.  This file says what the comparison is in the
homotopy category of `X`: paths in `U` identify the images of all objects with that of one, and two
arrows have the same component exactly when the identifications carry one to the other.

## Main results

* `HigherCat.ContractibleEnds.exists_iso_forall_component_eq_iff`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat.ContractibleEnds

open NUpleSimplicialSpace

/-- A square of morphisms between equal objects. -/
theorem comp_eq_of_square {C : Type*} [Category C] {p p' q q' x x' y : C} (e₀ : p = x)
    (e₁ : p' = x') (e₀' : q = y) (e₁' : q' = y) {t : p ⟶ q} {t' : p' ⟶ q'} {f : x ⟶ x'} {s : y ⟶ y}
    (h : (eqToHom e₀ ≫ f ≫ eqToHom e₁.symm) ≫ t' = t ≫ eqToHom e₀' ≫ s ≫ eqToHom e₁'.symm) :
    f ≫ eqToHom e₁.symm ≫ t' ≫ eqToHom e₁' = (eqToHom e₀.symm ≫ t ≫ eqToHom e₀') ≫ s := by
  subst e₀ e₁ e₀' e₁'
  simpa using h

variable {U X : NUpleSimplicialSpace.{u} 1}

/-- The component of an arrow between images of objects among the arrows with both ends in the
source. -/
def component (v : U ⟶ X) (d₀ d₁ : U.Obj) (a : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj) :
    SSet.π₀ ((relHom v).obj (op (zeroIndex 0))) :=
  SSet.π₀.mk (objMap (homSpaceToRelHom v d₀ d₁) a)

/-- The maps to arrows with both ends in the source are natural. -/
theorem homSpaceMapOfEq_comp_toRelHom {U' X' : NUpleSimplicialSpace.{u} 1} (v : U ⟶ X)
    (v' : U' ⟶ X') (f : U ⟶ U') (g : X ⟶ X') (h : v ≫ g = f ≫ v') (d₀ d₁ : U.Obj)
    (h₀ : objMap g (objMap v d₀) = objMap v' (objMap f d₀))
    (h₁ : objMap g (objMap v d₁) = objMap v' (objMap f d₁)) :
    homSpaceMapOfEq g h₀ h₁ ≫ homSpaceToRelHom v' (objMap f d₀) (objMap f d₁) =
      homSpaceToRelHom v d₀ d₁ ≫ relHomMap f g h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · simp
  · ext : 1 <;> simp [objPoint_comp_curryMap]
  · simp

/-- Commuting squares carry components to those of the images. -/
theorem mapπ₀_component {U' X' : NUpleSimplicialSpace.{u} 1} (v : U ⟶ X) (v' : U' ⟶ X')
    (f : U ⟶ U') (g : X ⟶ X') (h : v ≫ g = f ≫ v') (d₀ d₁ : U.Obj) {d₀' d₁' : U'.Obj}
    (hd₀ : objMap f d₀ = d₀') (hd₁ : objMap f d₁ = d₁')
    (h₀ : objMap g (objMap v d₀) = objMap v' d₀') (h₁ : objMap g (objMap v d₁) = objMap v' d₁')
    (a : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj) :
    SSet.mapπ₀ ((relHomMap f g h).app (op (zeroIndex 0))) (component v d₀ d₁ a) =
      component v' d₀' d₁' (objMap (homSpaceMapOfEq g h₀ h₁) a) := by
  subst hd₀ hd₁
  exact (SSet.mapπ₀_mk _ _).trans (congrArg (fun t => SSet.π₀.mk (objMap t a))
    (homSpaceMapOfEq_comp_toRelHom v v' f g h d₀ d₁ h₀ h₁).symm)

variable (v : U ⟶ X) (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))

include kU kX

/-- Between two given objects the component is the class in the homotopy category. -/
theorem component_eq_iff (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (hX : IsSegalSpace X.zeroSlice) (d₀ d₁ : U.Obj)
    (a b : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj) :
    component v d₀ d₁ a = component v d₀ d₁ b ↔ hoCat.homMk a = hoCat.homMk b := by
  have hb := (isWeakEquivalence_homSpaceToRelHom_app v d₀ d₁ kU kX cU
    (op (zeroIndex 0))).bijective_mapπ₀
  have key : ∀ c, SSet.mapπ₀ ((homSpaceToRelHom v d₀ d₁).app (op (zeroIndex 0))) (SSet.π₀.mk c) =
      component v d₀ d₁ c := SSet.mapπ₀_mk _
  rw [← key, ← key]
  exact ⟨fun h => hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (hb.1 h)),
    fun h => congrArg _ (hoCat.π₀_mk_eq_of_homMk_eq hX h)⟩

/-- The two evaluations of paths agree on components: both are inverse to the constant paths. -/
theorem mapπ₀_relHomMap_ev_zero_eq_one
    (z : SSet.π₀ ((relHom (pathUple.map v)).obj (op (zeroIndex 0)))) :
    SSet.mapπ₀ ((relHomMap (pathUple.ev U 0) (pathUple.ev X 0) (pathUple.map_ev v 0)).app
        (op (zeroIndex 0))) z =
      SSet.mapπ₀ ((relHomMap (pathUple.ev U 1) (pathUple.ev X 1) (pathUple.map_ev v 1)).app
        (op (zeroIndex 0))) z := by
  have hc : v ≫ pathUple.const X = pathUple.const U ≫ pathUple.map v :=
    NatTrans.ext (funext fun M => (pathSpace.const_map (v.app M)).symm)
  obtain ⟨y, rfl⟩ := (isWeakEquivalence_relHomMap_app _ _ hc kU kX (kanComplex_pathUple kU)
    (kanComplex_pathUple kX) (fun _ => isWeakEquivalence_pathSpace_const _)
    (fun _ => isWeakEquivalence_pathSpace_const _) (op (zeroIndex 0))).bijective_mapπ₀.2 z
  have key : ∀ i, SSet.mapπ₀ ((relHomMap (pathUple.ev U i) (pathUple.ev X i)
        (pathUple.map_ev v i)).app (op (zeroIndex 0))) (SSet.mapπ₀ ((relHomMap _ _ hc).app
          (op (zeroIndex 0))) y) = y := fun i => by
    have e : relHomMap _ _ hc ≫ relHomMap (pathUple.ev U i) (pathUple.ev X i)
        (pathUple.map_ev v i) = 𝟙 (relHom v) :=
      (relHomMap_comp _ _ hc _ _ _).symm.trans ((relHomMap_congr _ (pathUple.const_ev U i)
        (pathUple.const_ev X i)).trans (relHomMap_id v))
    rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, e, NatTrans.id_app, SSet.mapπ₀_id_apply]
  exact (key 0).trans (key 1).symm

omit kU in
/-- The two evaluations of paths are isomorphic on homotopy categories. -/
theorem nonempty_map_ev_zero_iso_one (hX : IsSegalSpace X.zeroSlice) :
    Nonempty (hoCat.map (pathUple.ev X 0) ≅ hoCat.map (pathUple.ev X 1)) := by
  have hc : ∀ i, hoCat.map (pathUple.const X) ⋙ hoCat.map (pathUple.ev X i) = 𝟭 _ := fun i => by
    rw [← hoCat.map_comp, pathUple.const_ev, hoCat.map_id]
  have : (hoCat.map (pathUple.const X)).IsEquivalence :=
    BraidedDualizability.FFT.isEquivalence_hoCatMap _
      (fun _ => isWeakEquivalence_pathSpace_const _) kX (kanComplex_pathUple kX) hX
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (hoCat.map (pathUple.const X))).preimageIso
    (eqToIso ((hc 0).trans (hc 1).symm))⟩

omit kX in
/-- Any two objects of a contractible space are the ends of a path. -/
theorem exists_pathUple (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (d₀ d₁ : U.Obj) :
    ∃ γ : (pathUple U).Obj,
      objMap (pathUple.ev U 0) γ = d₀ ∧ objMap (pathUple.ev U 1) γ = d₁ := by
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u})) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]⟩
  exact exists_pathUple_of_π₀_mk_eq kU
    ((cU (op (zeroIndex 1))).bijective_mapπ₀.1 (Subsingleton.elim _ _))

/-- An endomorphism at the common end of two paths in the source is the end of an arrow between the
paths, and the start of that arrow has its component. -/
theorem exists_component_eq (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (hX : IsSegalSpace X.zeroSlice)
    (θ : hoCat.map (pathUple.ev X 0) ≅ hoCat.map (pathUple.ev X 1)) {γ₀ γ₁ : (pathUple U).Obj}
    {d₀ d₁ d : U.Obj} (h₀ : objMap (pathUple.ev U 0) γ₀ = d₀)
    (h₀' : objMap (pathUple.ev U 1) γ₀ = d) (h₁ : objMap (pathUple.ev U 0) γ₁ = d₁)
    (h₁' : objMap (pathUple.ev U 1) γ₁ = d)
    (e₀ : objMap (pathUple.ev X 0) (objMap (pathUple.map v) γ₀) = objMap v d₀)
    (e₀' : objMap (pathUple.ev X 1) (objMap (pathUple.map v) γ₀) = objMap v d)
    (e₁ : objMap (pathUple.ev X 0) (objMap (pathUple.map v) γ₁) = objMap v d₁)
    (e₁' : objMap (pathUple.ev X 1) (objMap (pathUple.map v) γ₁) = objMap v d)
    (b : (X.homSpace (objMap v d) (objMap v d)).Obj) :
    ∃ a : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj, component v d₀ d₁ a = component v d d b ∧
      hoCat.homMk a ≫ eqToHom (congrArg hoCat.mk e₁.symm) ≫ θ.hom.app (hoCat.mk _) ≫
          eqToHom (congrArg hoCat.mk e₁') =
        (eqToHom (congrArg hoCat.mk e₀.symm) ≫ θ.hom.app (hoCat.mk _) ≫
          eqToHom (congrArg hoCat.mk e₀')) ≫ hoCat.homMk b := by
  have := isEquivalence_hoCatMap_pathUple_ev kX hX 1
  obtain ⟨g, hg⟩ := (hoCat.map (pathUple.ev X 1)).map_surjective
    (X := hoCat.mk (objMap (pathUple.map v) γ₀)) (Y := hoCat.mk (objMap (pathUple.map v) γ₁))
    (eqToHom (congrArg hoCat.mk e₀') ≫ hoCat.homMk b ≫ eqToHom (congrArg hoCat.mk e₁'.symm))
  obtain ⟨g, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_pathUple kX hX) g
  have hb : hoCat.homMk (objMap (homSpaceMapOfEq (pathUple.ev X 1) e₀' e₁') g) = hoCat.homMk b :=
    (cancel_mono _).1 ((cancel_epi _).1 ((hoCat.map_map_homMk_of_eq _ e₀' e₁' g).symm.trans hg))
  refine ⟨objMap (homSpaceMapOfEq (pathUple.ev X 0) e₀ e₁) g, ?_, ?_⟩
  · exact ((mapπ₀_component _ v _ _ (pathUple.map_ev v 0) γ₀ γ₁ h₀ h₁ e₀ e₁ g).symm.trans
      (mapπ₀_relHomMap_ev_zero_eq_one v kU kX _)).trans
      ((mapπ₀_component _ v _ _ (pathUple.map_ev v 1) γ₀ γ₁ h₀' h₁' e₀' e₁' g).trans
        ((component_eq_iff v kU kX cU hX d d _ b).2 hb))
  · have h := θ.hom.naturality (hoCat.homMk g)
    rw [hg, hoCat.map_map_homMk_of_eq _ e₀ e₁ g] at h
    exact comp_eq_of_square (congrArg hoCat.mk e₀) (congrArg hoCat.mk e₁)
      (congrArg hoCat.mk e₀') (congrArg hoCat.mk e₁') h

/-- **Arrows with both ends in a contractible source.**  The images of the objects of the source are
identified with the image of an object `d`, such that an arrow between two of them has the component
of an endomorphism `b` exactly when the identifications carry it to `b`. -/
theorem exists_iso_forall_component_eq_iff (d : U.Obj)
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hX : IsSegalSpace X.zeroSlice) :
    ∃ j : ∀ d₀ : U.Obj, hoCat.mk (objMap v d₀) ≅ hoCat.mk (objMap v d),
      ∀ (d₀ d₁ : U.Obj) (a : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj)
        (b : (X.homSpace (objMap v d) (objMap v d)).Obj),
        component v d₀ d₁ a = component v d d b ↔
          hoCat.homMk a ≫ (j d₁).hom = (j d₀).hom ≫ hoCat.homMk b := by
  choose γ hγ₀ hγ₁ using fun d₀ => exists_pathUple kU cU d₀ d
  have h₀ : ∀ d₀, objMap (pathUple.ev X 0) (objMap (pathUple.map v) (γ d₀)) = objMap v d₀ :=
    fun d₀ => (congrArg (fun t => objMap t (γ d₀)) (pathUple.map_ev v 0)).trans
      (congrArg (objMap v) (hγ₀ d₀))
  have h₁ : ∀ d₀, objMap (pathUple.ev X 1) (objMap (pathUple.map v) (γ d₀)) = objMap v d :=
    fun d₀ => (congrArg (fun t => objMap t (γ d₀)) (pathUple.map_ev v 1)).trans
      (congrArg (objMap v) (hγ₁ d₀))
  obtain ⟨θ⟩ := nonempty_map_ev_zero_iso_one kX hX
  refine ⟨fun d₀ => eqToIso (congrArg hoCat.mk (h₀ d₀).symm) ≪≫
    θ.app (hoCat.mk (objMap (pathUple.map v) (γ d₀))) ≪≫ eqToIso (congrArg hoCat.mk (h₁ d₀)),
    fun d₀ d₁ a b => ?_⟩
  obtain ⟨a', ha', h⟩ := exists_component_eq v kU kX cU hX θ (hγ₀ d₀) (hγ₁ d₀) (hγ₀ d₁) (hγ₁ d₁)
    (h₀ d₀) (h₁ d₀) (h₀ d₁) (h₁ d₁) b
  rw [← ha', component_eq_iff v kU kX cU hX]
  exact ⟨fun e => e ▸ h, fun e => (cancel_mono _).1 (e.trans h.symm)⟩

end HigherCat.ContractibleEnds
