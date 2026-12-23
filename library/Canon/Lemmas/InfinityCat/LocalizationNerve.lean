import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.NerveValuedHomotopy
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Localization.Construction

/-!
# The homotopy category of a localisation of a nerve

Let a map `L : N A ⟶ C` to a quasicategory exhibit `C` as the localisation of the nerve of a
category at a class `W` of morphisms.

* Every functor out of `A` that inverts `W` extends to `C` up to natural isomorphism
  (`InfinityCat.exists_extension_of_isLocalizationAt`).
* Morphisms with one class in the localised category have homotopic images in `C`
  (`InfinityCat.homotopicL_of_Q_map_eq`).
* When every morphism of the localised category between two objects is the class of a morphism,
  every edge of `C` between their images is homotopic to the image of one
  (`InfinityCat.exists_homotopicL_of_surjective`).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

/-! ### Classes of edges -/

open Truncated in
/-- In a quasicategory, edges with one class in the homotopy category are homotopic. -/
theorem homotopicL_of_homMk_eq {C : SSet.{u}} [Quasicategory C] {x y : C _⦋0⦌} {e e' : Edge x y}
    (h : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated) :
    HomotopicL e.toTruncated e'.toTruncated := by
  have := quasicategory₂_truncation (E := C)
  let Φ : ((truncation 2).obj C).HomotopyCategory ⥤
      HomotopyCategory₂ ((truncation 2).obj C) :=
    HomotopyCategory.lift HomotopyCategory₂.mk (fun f => HomotopyCategory₂.homMk f)
      (fun _ => rfl) (fun s => s.homotopyCategory₂_fac)
  have key : ∀ f : Edge x y, Φ.map (HomotopyCategory.homMk f.toTruncated) =
      HomotopyCategory₂.homMk f.toTruncated :=
    fun f => HomotopyCategory.lift_map_homMk _ _ _ _ _
  exact Quotient.exact ((key e).symm.trans ((congrArg Φ.map h).trans (key e')))

/-- A map from a simplicial set to the nerve of its homotopy category that sends each edge to
its class. -/
theorem exists_toNerve_homotopyCategory (C : SSet.{u}) :
    ∃ η : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory,
      ∀ {x y : C _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
        Arrow.mk (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  let φ := Truncated.HomotopyCategory.homToNerveMk
    (𝟭 ((truncation 2).obj C).HomotopyCategory)
  let Y : SSet.{u} := nerve ((truncation 2).obj C).HomotopyCategory
  have hY : IsIso ((SSet.coskAdj 2).unit.app Y) :=
    (SimplicialObject.isCoskeletal_iff_isIso (X := Y) 2).1 inferInstance
  let η : C ⟶ Y := (SSet.coskAdj 2).homEquiv _ _ φ ≫ inv ((SSet.coskAdj 2).unit.app Y)
  have hη : (SSet.truncation 2).map η = φ := by
    apply ((SSet.coskAdj 2).homEquiv C _).injective
    rw [Adjunction.homEquiv_unit]
    refine ((SSet.coskAdj 2).unit.naturality η).symm.trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))
  refine ⟨η, fun {x y} e => ?_⟩
  have happ : η.app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (Truncated.HomotopyCategory.homMk e.toTruncated) :=
    (congrArg (fun t => t.app (op ⟨⦋1⦌, by simp⟩) e.edge) hη).trans
      (Truncated.HomotopyCategory.homToNerveMk_app_edge _ e.toTruncated)
  have h₁ : ComposableArrows.mk₁ (nerve.homEquiv (e.map η)) = η.app (op ⦋1⦌) e.edge :=
    (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  exact ComposableArrows.arrowEquiv.symm.injective (h₁.trans happ)

/-! ### Maps between nerves -/

section Nerves

variable {A : Type (u + 1)} [Category.{u} A] {D : Type (u + 1)} [Category.{u + 1} D]

/-- The map of nerves of a functor between categories whose homs lie in different universes. -/
def nerveMapUp (G : A ⥤ D) : nerve A ⟶ nerve D where
  app _ := ↾fun s => s ⋙ G
  naturality _ _ _ := rfl

/-- The functor of the map of nerves of a functor is that functor. -/
def functorOfMapNerveMapUpIso (G : A ⥤ D) : functorOfMap (nerveMapUp G) ≅ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have h : ComposableArrows.mk₁ (nerve.homEquiv ((nerve.edgeMk f).map (nerveMapUp G))) =
        ComposableArrows.mk₁ (G.map f) :=
      ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    obtain ⟨_, _, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1
      (ComposableArrows.arrowEquiv.symm.injective (a₁ := Arrow.mk _) (a₂ := Arrow.mk _) h)
    exact h₂.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Every map between nerves is the nerve of its functor. -/
theorem eq_nerveMapUp (P : nerve A ⟶ nerve D) : P = nerveMapUp (functorOfMap P) := by
  refine hom_ext_of_app_one fun s => ?_
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  have h₁ : ComposableArrows.mk₁ (nerve.homEquiv ((nerve.edgeMk f).map P)) =
      P.app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  exact h₁.symm.trans (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The value of the vertex of a map between nerves is the value of its functor. -/
theorem valueObj_diagramVertex (P : nerve A ⟶ nerve D) (a : A) :
    valueObj (nerveEquiv.symm a) (diagramVertex P) = (functorOfMap P).obj a :=
  congrArg nerveEquiv (evalAt_app_diagramVertex P _)

/-- Evaluation at a vertex sends the vertex of a map of nerves to the value of its functor. -/
theorem valueFunctor_obj_diagramVertex (P : nerve A ⟶ nerve D) (a : A) :
    (valueFunctor (nerveEquiv.symm a)).obj (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj ((ihom (nerve A)).obj (nerve D))) (diagramVertex P)) =
      (functorOfMap P).obj a :=
  valueObj_diagramVertex P a

/-- A natural transformation between the functors of two maps of nerves is a homotopy between
the maps with the same components. -/
theorem exists_homotopy_of_natTrans {P R : nerve A ⟶ nerve D}
    (θ : functorOfMap P ⟶ functorOfMap R) :
    ∃ H : nerve A ⊗ Δ[1] ⟶ nerve D, ι₀ ≫ H = P ∧ ι₁ ≫ H = R ∧ ∀ a : A,
      yonedaEquiv (lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ H) =
        ComposableArrows.mk₁ (θ.app a) := by
  let ν : nerve A ⟶ nerve (AsSmall.{u + 1} A) :=
    { app := fun _ => ↾fun s => s ⋙ AsSmall.up
      naturality := fun _ _ _ => rfl }
  let θ' : AsSmall.down ⋙ functorOfMap P ⟶ AsSmall.down ⋙ functorOfMap R :=
    Functor.whiskerLeft (AsSmall.down : AsSmall.{u + 1} A ⥤ A) θ
  have hι : ∀ (i : Fin 2) (j : Fin 2 → (nerve A ⟶ nerve A ⊗ Δ[1]))
      (j' : Fin 2 → (nerve (AsSmall.{u + 1} A) ⟶ nerve (AsSmall.{u + 1} A) ⊗ Δ[1])),
      j i ≫ fst _ _ = 𝟙 _ → j i ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      j' i ≫ fst _ _ = 𝟙 _ → j' i ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      j i ≫ ν ▷ _ ≫ nerveHomotopy θ' = ν ≫ j' i ≫ nerveHomotopy θ' := by
    intro i j j' h₁ h₂ h₁' h₂'
    rw [← Category.assoc, ← Category.assoc ν]
    refine congrArg (· ≫ nerveHomotopy θ') ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, reassoc_of% h₁, Category.assoc, h₁', Category.comp_id]
    · rw [Category.assoc, whiskerRight_snd, h₂, Category.assoc, h₂', SSet.comp_const]
  refine ⟨ν ▷ _ ≫ nerveHomotopy θ', ?_, ?_, fun a => ?_⟩
  · refine (hι 0 (fun _ => ι₀) (fun _ => ι₀) (ι₀_fst _) (ι₀_snd _) (ι₀_fst _) (ι₀_snd _)).trans ?_
    exact (congrArg (ν ≫ ·) (ι₀_nerveHomotopy θ')).trans (eq_nerveMapUp P).symm
  · refine (hι 1 (fun _ => ι₁) (fun _ => ι₁) (ι₁_fst _) (ι₁_snd _) (ι₁_fst _) (ι₁_snd _)).trans ?_
    exact (congrArg (ν ≫ ·) (ι₁_nerveHomotopy θ')).trans (eq_nerveMapUp R).symm
  · rw [← Category.assoc, lift_whiskerRight]
    refine Eq.trans ?_ (component_nerveHomotopy θ' (AsSmall.up.obj a))
    exact congrArg (fun t => yonedaEquiv (lift t (𝟙 Δ[1]) ≫ nerveHomotopy θ'))
      ((SSet.const_comp (X := Δ[1]) _ ν).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))

end Nerves

/-- A homotopy between two maps is an edge of the functor complex between their vertices, with
the same components. -/
theorem exists_edge_of_homotopy {K X : SSet.{u}} {p q : K ⟶ X} (H : K ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = p) (h₁ : ι₁ ≫ H = q) :
    ∃ e : Edge (X := (ihom K).obj X) (diagramVertex p) (diagramVertex q), ∀ k : K _⦋0⦌,
      (evalAt X k).app _ e.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
  let E : SSet.{u} := (ihom K).obj X
  have hδ : ∀ j : Fin 2, E.δ j (yonedaEquiv (curry H)) =
      yonedaEquiv (curry ((K ◁ stdSimplex.δ j) ≫ H)) := fun j => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left]
  have e₀ : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ H = fst K Δ[0] ≫ p := by
    rw [← h₀, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const]
      exact (congrArg _ stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
  have e₁ : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ H = fst K Δ[0] ≫ q := by
    rw [← h₁, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const]
      exact (congrArg _ stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
  refine ⟨Edge.mk (yonedaEquiv (curry H)) ((hδ 1).trans (by rw [e₀]; rfl))
    ((hδ 0).trans (by rw [e₁]; rfl)), fun k => ?_⟩
  refine (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv ?_)
  rw [evalAt, ← Category.assoc]
  conv_rhs => rw [← uncurry_curry H, uncurry_eq, ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev K).app X) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, whiskerLeft_fst, lift_fst]
  · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, Category.id_comp]

section Nerves

variable {A : Type (u + 1)} [Category.{u} A] {D : Type (u + 1)} [Category.{u + 1} D]

/-- A natural transformation between the functors of two maps of nerves is a morphism of the
homotopy category of the functor complex between their vertices, with the same values. -/
theorem exists_hom_of_natTrans {P R : nerve A ⟶ nerve D} (θ : functorOfMap P ⟶ functorOfMap R) :
    ∃ m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom (nerve A)).obj (nerve D)))
        (diagramVertex P) ⟶ Truncated.HomotopyCategory.mk (diagramVertex R),
      ∀ a, (valueFunctor (nerveEquiv.symm a)).map m = eqToHom (valueObj_diagramVertex P a) ≫
        θ.app a ≫ eqToHom (valueObj_diagramVertex R a).symm := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_natTrans θ
  obtain ⟨h, hh⟩ := exists_edge_of_homotopy H h₀ h₁
  refine ⟨Truncated.HomotopyCategory.homMk h.toTruncated, fun a => ?_⟩
  refine (valueFunctor_map_homMk _ h.toTruncated).trans ?_
  have hedge : ComposableArrows.mk₁ (nerve.homEquiv
      (h.map (evalAt (nerve D) (nerveEquiv.symm a)))) = ComposableArrows.mk₁ (θ.app a) :=
    ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans
      ((hh _).trans (hH a))
  obtain ⟨_, _, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1
    (ComposableArrows.arrowEquiv.symm.injective (a₁ := Arrow.mk _) (a₂ := Arrow.mk _) hedge)
  exact h₂

/-- The natural transformation of an edge at the vertex of a map is the value of the map. -/
theorem edgeNatTrans_app_diagramVertex (P : nerve A ⟶ nerve D) {a b : A} (f : a ⟶ b) :
    (edgeNatTrans (nerve.edgeMk f)).app (Truncated.HomotopyCategory.mk (diagramVertex P)) =
      eqToHom (valueFunctor_obj_diagramVertex P a) ≫ (functorOfMap P).map f ≫
        eqToHom (valueFunctor_obj_diagramVertex P b).symm := by
  refine (edgeNatTrans_app _ _).trans ?_
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (show Arrow.mk
      (nerve.homEquiv (valueEdge (nerve.edgeMk f) (diagramVertex P))) =
      Arrow.mk ((functorOfMap P).map f) by
    apply ComposableArrows.arrowEquiv.symm.injective
    refine ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans ?_
    change _ = ComposableArrows.mk₁ (nerve.homEquiv ((nerve.edgeMk f).map P))
    exact ((congrArg (fun P' : nerve A ⟶ nerve D => P'.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
        (homOfVertex_diagramVertex_eq P)).trans
          ((nerve.mk₁_homEquiv_apply ((nerve.edgeMk f).map P)).trans
            (ComposableArrows.mk₁_hom _)).symm))
  exact h

/-- Two functors that are the values at two isomorphic objects of a family of functors, natural
in the index, are naturally isomorphic. -/
theorem nonempty_iso_of_natural_family {B D' E : Type*} [Category B] [Category D'] [Category E]
    (V : B → E ⥤ D') (τ : ∀ {a b : B}, (a ⟶ b) → (V a ⟶ V b)) {x y : E} (P R : B ⥤ D')
    (hP : ∀ a, (V a).obj x = P.obj a) (hR : ∀ a, (V a).obj y = R.obj a)
    (hτP : ∀ {a b : B} (f : a ⟶ b),
      (τ f).app x = eqToHom (hP a) ≫ P.map f ≫ eqToHom (hP b).symm)
    (hτR : ∀ {a b : B} (f : a ⟶ b),
      (τ f).app y = eqToHom (hR a) ≫ R.map f ≫ eqToHom (hR b).symm)
    (ψ : x ≅ y) : Nonempty (P ≅ R) :=
  ⟨NatIso.ofComponents (fun a => eqToIso (hP a).symm ≪≫ (V a).mapIso ψ ≪≫ eqToIso (hR a))
    fun {a b} f => by
      have h := (τ f).naturality ψ.hom
      rw [hτP, hτR] at h
      simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc]
      have h' := congrArg (fun t => eqToHom (hP a).symm ≫ t ≫ eqToHom (hR b)) h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id] at h'
      exact h'.symm⟩

/-- An isomorphism in the homotopy category between the vertices of two maps of nerves gives a
natural isomorphism of their functors. -/
theorem nonempty_iso_of_hoIso {P R : nerve A ⟶ nerve D}
    (ψ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom (nerve A)).obj (nerve D)))
        (diagramVertex P) ≅ Truncated.HomotopyCategory.mk (diagramVertex R)) :
    Nonempty (functorOfMap P ≅ functorOfMap R) := by
  refine nonempty_iso_of_natural_family
    (E := ((truncation 2).obj ((ihom (nerve A)).obj (nerve D))).HomotopyCategory)
    (x := Truncated.HomotopyCategory.mk (diagramVertex P))
    (y := Truncated.HomotopyCategory.mk (diagramVertex R))
    (fun a => valueFunctor (nerveEquiv.symm a))
    (fun f => edgeNatTrans (nerve.edgeMk f)) (functorOfMap P) (functorOfMap R)
    (fun a => valueFunctor_obj_diagramVertex P a)
    (fun a => valueFunctor_obj_diagramVertex R a) ?_ ?_ ψ
  · intro a b f
    exact edgeNatTrans_app_diagramVertex P f
  · intro a b f
    exact edgeNatTrans_app_diagramVertex R f

end Nerves

/-! ### Edges of nerves and vertices of functor complexes -/

section Values

variable {X Y : SSet.{u}} {D : Type u} [Category.{u} D]

/-- Edges of a nerve with one underlying simplex are one morphism. -/
theorem arrowMk_homEquiv_eq_of_edge_eq {x y x' y' : (nerve D) _⦋0⦌} (e : (nerve D).Edge x y)
    (e' : (nerve D).Edge x' y') (h : e.edge = e'.edge) :
    Arrow.mk (nerve.homEquiv e) = Arrow.mk (nerve.homEquiv e') := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  rw [Edge.ext h]

/-- The functor of homotopy categories of restriction along `j`, followed by evaluation at `x`,
is evaluation at `j x`. -/
theorem map_pre_comp_valueFunctor (j : X ⟶ Y) (x : X _⦋0⦌) :
    (hoFunctor.map ((pre j).app (nerve D))).toFunctor ⋙ valueFunctor x =
      valueFunctor (j.app _ x) := by
  have key : (pre j).app (nerve D) ≫ evalAt (nerve D) x = evalAt (nerve D) (j.app _ x) := by
    have h : lift (SSet.const x) ((pre j).app (nerve D)) =
        lift (SSet.const x) (𝟙 _) ≫ X ◁ (pre j).app (nerve D) := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [evalAt, evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id, h,
      Category.assoc, id_tensor_pre_app_comp_ev, ← Category.assoc, lift_whiskerRight,
      SSet.const_comp]
  refine Truncated.HomotopyCategory.functor_ext
    (fun v => congrArg nerveEquiv (congrArg (fun φ => φ.app (op ⦋0⦌) v) key)) fun v v' e => ?_
  refine Eq.trans ?_ (congrArg (fun t => _ ≫ t ≫ _) (valueFunctor_map_homMk _ e).symm)
  refine Eq.trans (valueFunctor_map_homMk x (e.map _)) ?_
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrowMk_homEquiv_eq_of_edge_eq
    ((Edge.ofTruncated (X := (ihom X).obj (nerve D)) (e.map
      ((SSet.truncation 2).map ((pre j).app (nerve D))))).map (evalAt (nerve D) x))
    ((Edge.ofTruncated (X := (ihom Y).obj (nerve D)) e).map (evalAt (nerve D) (j.app _ x)))
    (congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) key))
  exact h

/-- The value of the functor of a map of nerves on a morphism, as the edge that it is. -/
theorem arrowMk_map_nerveMap {D' : Type u} [Category.{u} D'] (G : D ⥤ D')
    {x y : (nerve D) _⦋0⦌} (e : (nerve D).Edge x y) :
    Arrow.mk (nerve.homEquiv (e.map (nerveMap G))) = Arrow.mk (G.map (nerve.homEquiv e)) := by
  apply ComposableArrows.arrowEquiv.symm.injective
  change ComposableArrows.mk₁ (nerve.homEquiv (e.map (nerveMap G))) =
    ComposableArrows.mk₁ (G.map (nerve.homEquiv e))
  refine ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans ?_
  have h : e.edge = ComposableArrows.mk₁ (nerve.homEquiv e) :=
    ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).symm
  refine (congrArg (fun s => (nerveMap G).app (op ⦋1⦌) s) h).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The transformation of an edge at the vertex of a map is the value of the map on the edge. -/
theorem arrowMk_edgeNatTrans_app (P : X ⟶ nerve D) {x x' : X _⦋0⦌} (e : Edge x x') :
    Arrow.mk ((edgeNatTrans e).app (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj ((ihom X).obj (nerve D))) (diagramVertex P))) =
      Arrow.mk (nerve.homEquiv (e.map P)) := by
  refine (congrArg Arrow.mk (edgeNatTrans_app e (diagramVertex P))).trans
    (arrowMk_homEquiv_eq_of_edge_eq _ _ ?_)
  exact congrArg (fun P' : X ⟶ nerve D => P'.app (op ⦋1⦌) e.edge)
    (homOfVertex_diagramVertex_eq P)

/-- A functor forgets identifications of the ends of a morphism. -/
theorem arrowMk_map_eqToHom_comp {E E' : Type*} [Category E] [Category E'] (V : E ⥤ E')
    {p p' q q' : E} (h : p = q) (h' : q' = p') (t : q ⟶ q') :
    Arrow.mk (V.map (eqToHom h ≫ t ≫ eqToHom h')) = Arrow.mk (V.map t) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Identifications of the ends do not change an arrow. -/
theorem arrowMk_eqToHom_comp {E : Type*} [Category E] {p p' q q' : E} (h : p = q) (h' : q' = p')
    (t : q ⟶ q') : Arrow.mk (eqToHom h ≫ t ≫ eqToHom h') = Arrow.mk t :=
  arrowMk_map_eqToHom_comp (𝟭 E) h h' t

/-- A commutative square stays one when its sides are identified with other arrows. -/
theorem comp_eq_comp_of_arrowMk {E : Type*} [Category E] {x y y' z a b b' c : E} {f : x ⟶ y}
    {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z} {F : a ⟶ b} {G : b ⟶ c} {F' : a ⟶ b'} {G' : b' ⟶ c}
    (hF : Arrow.mk f = Arrow.mk F) (hG : Arrow.mk g = Arrow.mk G) (hF' : Arrow.mk f' = Arrow.mk F')
    (hG' : Arrow.mk g' = Arrow.mk G') (h : f ≫ g = f' ≫ g') : F ≫ G = F' ≫ G' := by
  obtain ⟨rfl, rfl, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 hF
  obtain ⟨_, rfl, hg⟩ := (Arrow.mk_eq_mk_iff _ _).1 hG
  obtain ⟨_, rfl, hf'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hF'
  obtain ⟨_, _, hg'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hG'
  simpa [hf, hg, hf', hg'] using h

/-- A preimage under restriction along `j` has at `j x` the value at `x` of what it lifts. -/
theorem arrowMk_valueFunctor_map_of_map_eq (j : X ⟶ Y) (x : X _⦋0⦌)
    {v v' : ((truncation 2).obj ((ihom Y).obj (nerve D))).HomotopyCategory} (φ : v ⟶ v')
    {w w' : ((truncation 2).obj ((ihom X).obj (nerve D))).HomotopyCategory}
    (hw : (hoFunctor.map ((pre j).app (nerve D))).toFunctor.obj v = w)
    (hw' : w' = (hoFunctor.map ((pre j).app (nerve D))).toFunctor.obj v') (m : w ⟶ w')
    (h : (hoFunctor.map ((pre j).app (nerve D))).toFunctor.map φ =
      eqToHom hw ≫ m ≫ eqToHom hw') :
    Arrow.mk ((valueFunctor (j.app _ x)).map φ) = Arrow.mk ((valueFunctor x).map m) := by
  rw [← map_pre_comp_valueFunctor j x]
  exact (congrArg (fun t => Arrow.mk ((valueFunctor x).map t)) h).trans
    (arrowMk_map_eqToHom_comp (valueFunctor x) hw hw' m)

end Values

section Comp

variable {A : Type (u + 1)} [Category.{u} A] {D D' : Type (u + 1)} [Category.{u + 1} D]
  [Category.{u + 1} D']

/-- The functor of a map of nerves followed by the nerve of a functor is the composite functor. -/
theorem exists_iso_functorOfMap_comp_nerveMap (P : nerve A ⟶ nerve D) (G : D ⥤ D') :
    Nonempty (functorOfMap (P ≫ nerveMap G) ≅ functorOfMap P ⋙ G) ∧ ∀ {a b : A} (f : a ⟶ b),
      Arrow.mk ((functorOfMap (P ≫ nerveMap G)).map f) =
        Arrow.mk (G.map ((functorOfMap P).map f)) := by
  have key : ∀ {a b : A} (f : a ⟶ b), Arrow.mk ((functorOfMap (P ≫ nerveMap G)).map f) =
      Arrow.mk (G.map ((functorOfMap P).map f)) := fun {a b} f =>
    (arrowMk_homEquiv_eq_of_edge_eq ((nerve.edgeMk f).map (P ≫ nerveMap G))
      (((nerve.edgeMk f).map P).map (nerveMap G)) rfl).trans (arrowMk_map_nerveMap G _)
  refine ⟨⟨NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => ?_⟩, key⟩
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (key f)
  exact (Category.comp_id _).trans
    ((h.trans ((Category.id_comp _).trans (Category.comp_id _))).trans (Category.id_comp _).symm)

end Comp

/-! ### Localisations -/

section Localisation

variable {A : Type (u + 1)} [Category.{u} A] {W : MorphismProperty A} {C : SSet.{u + 1}}
  {L : nerve A ⟶ C}

/-- A functor out of `A` that inverts `W` extends along a localisation of the nerve of `A` at `W`,
up to natural isomorphism. -/
theorem exists_extension_of_isLocalizationAt
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L)
    {D : Type (u + 1)} [Category.{u + 1} D] (G : A ⥤ D) (hG : W.IsInvertedBy G) :
    ∃ F : C ⟶ nerve D, Nonempty (functorOfMap (L ≫ F) ≅ G) := by
  obtain ⟨-, -, hess⟩ := hL.2 (nerve D) inferInstance
  have hinv : ∀ e, W (e : ComposableArrows A 1).hom → (nerve D).IsInvertibleEdge
      ((homOfVertex (diagramVertex (nerveMapUp G))).app _ e) := fun e he => by
    rw [homOfVertex_diagramVertex_eq]
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso (G.map f) := hG f he
    have hedge : (nerveMapUp G).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (nerve.edgeMk (G.map f)).edge :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hedge]
    refine (SSet.isInvertibleEdge_iff_isIso_homMk (E := nerve D) (nerve.edgeMk (G.map f))).2 ?_
    refine ⟨Truncated.HomotopyCategory.homMk (nerve.edgeMk (inv (G.map f))).toTruncated, ?_, ?_⟩
    · refine (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
        ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id (G.map f))).some.toTruncated
        ).trans ?_
      rw [nerve.edgeMk_id]
      exact SSet.Truncated.HomotopyCategory.homMk_id _
    · refine (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
        ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id (G.map f))).some.toTruncated
        ).trans ?_
      rw [nerve.edgeMk_id]
      exact SSet.Truncated.HomotopyCategory.homMk_id _
  obtain ⟨v, ⟨ψ⟩⟩ := (hess (diagramVertex (nerveMapUp G))).2 hinv
  obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective v
  have hv : ((pre L).app (nerve D)).app (op ⦋0⦌) w = diagramVertex (L ≫ homOfVertex w) :=
    (diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex (homOfVertex_pre_app_vertex L w))
  let ψ' : Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom (nerve A)).obj (nerve D)))
      (diagramVertex (L ≫ homOfVertex w)) ≅
        Truncated.HomotopyCategory.mk (diagramVertex (nerveMapUp G)) :=
    eqToIso (congrArg Truncated.HomotopyCategory.mk hv.symm) ≪≫ ψ
  obtain ⟨θ⟩ := nonempty_iso_of_hoIso ψ'
  exact ⟨homOfVertex w, ⟨θ ≪≫ functorOfMapNerveMapUpIso G⟩⟩

open Truncated in
/-- The functor from `A` to the homotopy category of `C` that a map out of the nerve gives. -/
theorem exists_functor_homotopyCategory [Quasicategory C]
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) :
    ∃ η : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory,
      (∀ {x y : C _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
        Arrow.mk (HomotopyCategory.homMk e.toTruncated)) ∧
      (∀ {a b : A} (f : a ⟶ b), Arrow.mk ((functorOfMap (L ≫ η)).map f) =
        Arrow.mk (HomotopyCategory.homMk ((nerve.edgeMk f).map L).toTruncated)) ∧
      W.IsInvertedBy (functorOfMap (L ≫ η)) := by
  obtain ⟨η, hη⟩ := exists_toNerve_homotopyCategory C
  have hmap : ∀ {a b : A} (f : a ⟶ b), Arrow.mk ((functorOfMap (L ≫ η)).map f) =
      Arrow.mk (HomotopyCategory.homMk ((nerve.edgeMk f).map L).toTruncated) := fun {a b} f =>
    (arrowMk_homEquiv_eq_of_edge_eq ((nerve.edgeMk f).map (L ≫ η))
      (((nerve.edgeMk f).map L).map η) rfl).trans (hη _)
  refine ⟨η, hη, hmap, fun a b f hf => ?_⟩
  have : IsIso (HomotopyCategory.homMk ((nerve.edgeMk f).map L).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (hL.1 (ComposableArrows.mk₁ f) hf)
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hmap f)
  rw [h]
  infer_instance

/-- In a localisation of a nerve, morphisms with one class in the localised category have
homotopic images. -/
theorem homotopicL_of_Q_map_eq [Quasicategory C]
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) {a b : A} {p q : a ⟶ b}
    (h : W.Q.map p = W.Q.map q) :
    Truncated.HomotopicL ((nerve.edgeMk p).map L).toTruncated
      ((nerve.edgeMk q).map L).toTruncated := by
  obtain ⟨η, -, hmap, hinv⟩ := exists_functor_homotopyCategory hL
  refine homotopicL_of_homMk_eq ?_
  have h' : (functorOfMap (L ≫ η)).map p = (functorOfMap (L ≫ η)).map q := by
    have hfac := Localization.Construction.fac _ hinv
    have e := congrArg (fun φ => (Localization.Construction.lift _ hinv).map φ) h
    have e' := ((Functor.congr_hom hfac p).symm.trans e).trans (Functor.congr_hom hfac q)
    exact (cancel_mono (eqToHom _)).1 ((cancel_epi (eqToHom _)).1 e')
  have h'' := ((hmap p).symm.trans (congrArg Arrow.mk h')).trans (hmap q)
  obtain ⟨h₁, h₂, h₃⟩ := (Arrow.mk_eq_mk_iff _ _).1 h''
  exact h₃.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- If every morphism of the localised category between `a` and `b` is the class of a morphism,
every edge between their images in the localisation is homotopic to the image of one. -/
theorem exists_homotopicL_of_surjective [Quasicategory C]
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) {a b : A}
    (hs : ∀ φ : W.Q.obj a ⟶ W.Q.obj b, ∃ p : a ⟶ b, W.Q.map p = φ)
    (e : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm a)) (L.app (op ⦋0⦌) (nerveEquiv.symm b))) :
    ∃ p : a ⟶ b, Truncated.HomotopicL ((nerve.edgeMk p).map L).toTruncated e.toTruncated := by
  obtain ⟨η, hη, hmap, hinv⟩ := exists_functor_homotopyCategory hL
  obtain ⟨F, ⟨ψ⟩⟩ := exists_extension_of_isLocalizationAt hL W.Q
    (fun _ _ _ hf => Localization.inverts W.Q W _ hf)
  let G := Localization.Construction.lift _ hinv
  let K : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory := F ≫ nerveMap G
  have hG : W.Q ⋙ G = functorOfMap (L ≫ η) := Localization.Construction.fac _ hinv
  obtain ⟨⟨κ⟩, hκ⟩ := exists_iso_functorOfMap_comp_nerveMap (L ≫ F) G
  let θ : functorOfMap (L ≫ K) ≅ functorOfMap (L ≫ η) :=
    eqToIso (congrArg functorOfMap (Category.assoc L F (nerveMap G)).symm) ≪≫ κ ≪≫
      Functor.isoWhiskerRight ψ G ≪≫ eqToIso hG
  obtain ⟨m, hm⟩ := exists_hom_of_natTrans θ.hom
  obtain ⟨hfull, -, -⟩ := hL.2 (nerve ((truncation 2).obj C).HomotopyCategory) inferInstance
  let V := (hoFunctor.map ((pre L).app (nerve ((truncation 2).obj C).HomotopyCategory))).toFunctor
  have hk : ∀ P : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory,
      V.obj (Truncated.HomotopyCategory.mk (diagramVertex P)) =
        Truncated.HomotopyCategory.mk
          (V := (truncation 2).obj ((ihom (nerve A)).obj
            (nerve ((truncation 2).obj C).HomotopyCategory))) (diagramVertex (L ≫ P)) :=
    fun P => congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
      ((ihom (nerve A)).obj (nerve ((truncation 2).obj C).HomotopyCategory))))
      (pre_app_diagramVertex L P)
  have : V.Full := hfull
  let ψ₂ := V.preimage (eqToHom (hk K) ≫ m ≫ eqToHom (hk η).symm)
  have hval : ∀ x : A, Arrow.mk ((valueFunctor (L.app (op ⦋0⦌) (nerveEquiv.symm x))).map ψ₂) =
      Arrow.mk (θ.hom.app x) := fun x =>
    (arrowMk_valueFunctor_map_of_map_eq L (nerveEquiv.symm x) ψ₂ (hk K) (hk η).symm m
      (V.map_preimage _)).trans ((congrArg Arrow.mk (hm x)).trans (arrowMk_eqToHom_comp _ _ _))
  obtain ⟨p, hp⟩ := hs (ψ.inv.app a ≫ nerve.homEquiv (e.map F) ≫ ψ.hom.app b)
  have hF : (functorOfMap (L ≫ F)).map p = nerve.homEquiv (e.map F) :=
    (cancel_mono (ψ.hom.app b)).1 ((ψ.hom.naturality p).trans
      ((congrArg (ψ.hom.app a ≫ ·) hp).trans (Iso.hom_inv_id_app_assoc ψ a _)))
  have hY : Arrow.mk (nerve.homEquiv (e.map K)) = Arrow.mk ((functorOfMap (L ≫ K)).map p) := by
    refine (arrowMk_homEquiv_eq_of_edge_eq (e.map K) ((e.map F).map (nerveMap G)) rfl).trans
      ((arrowMk_map_nerveMap G (e.map F)).trans ?_)
    refine Eq.trans (congrArg (fun t => Arrow.mk (G.map t)) hF.symm) ?_
    exact (hκ p).symm.trans (arrowMk_homEquiv_eq_of_edge_eq _ _ rfl)
  have hsq := (edgeNatTrans e).naturality ψ₂
  have hsq' : θ.hom.app a ≫ nerve.homEquiv (e.map η) =
      (functorOfMap (L ≫ K)).map p ≫ θ.hom.app b :=
    comp_eq_comp_of_arrowMk (hval a) (arrowMk_edgeNatTrans_app η e)
      ((arrowMk_edgeNatTrans_app K e).trans hY) (hval b) hsq
  have hη' : (functorOfMap (L ≫ η)).map p = nerve.homEquiv (e.map η) :=
    (cancel_epi (θ.hom.app a)).1 ((θ.hom.naturality p).symm.trans hsq'.symm)
  refine ⟨p, homotopicL_of_homMk_eq ?_⟩
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1
    ((hmap p).symm.trans ((congrArg Arrow.mk hη').trans (hη e)))
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

end Localisation

end InfinityCat
