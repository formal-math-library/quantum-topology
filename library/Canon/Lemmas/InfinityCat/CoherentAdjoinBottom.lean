import Canon.InfinityCat.SimplicialSubcategory
import Canon.Lemmas.InfinityCat.CoherentBottom
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.SSet.CommaNerve
import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# Adjoining an object below a simplicial category

For an object `o` of a simplicial category `C` the simplicial category `Obj o` has the objects of
`C` and a further object with one endomorphism, the maps from it to an object `y` being those
from `o` to `y`, and no maps to it.  A map `L ⟶ N C` that is constant at `o` over `0` for some
`τ : L ⟶ Δ[1]` lifts uniquely to the nerve of `Obj o` with the new object over `0`.  A map
`f : r ⟶ s` gives a simplicial functor `Obj s ⟶ Obj r`, by precomposition, which is a Kan
fibration on mapping objects when precomposition with `f` is one.

## Main definitions and results

* `CoherentNerve.AdjoinBottom.Obj o`, `incl o`, `restrict f`;
* `CoherentNerve.AdjoinBottom.IsMarked`, `existsUnique_lift`: the lifts;
* `CoherentNerve.AdjoinBottom.existsUnique_pairing`: a strict fibre product of the precomposition
  maps gives one of the nerves.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CoherentNerve.AdjoinBottom

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The identity simplices of an object. -/
def identities (o : C) : (sHom o o).Subcomplex where
  obj d := {s | s = sId o d}
  map {d d'} θ := by
    rintro s rfl
    change (sHom o o).map θ (sId o d) = sId o d'
    rw [← constSimplex_id, map_constSimplex, constSimplex_id]

/-- The objects of `C` and a further object below them, as a simplicial subcategory. -/
noncomputable def subcategory (o : C) : InfinityCat.SimplicialSubcategory C (Option C) where
  obj x := x.getD o
  hom
    | some _, some _ => ⊤
    | none, some _ => ⊤
    | none, none => identities o
    | some _, none => ⊥
  id_mem
    | some _ => trivial
    | none => homEquiv'_id o
  comp_mem {x y z d a b} ha hb := by
    match x, y, z with
    | some _, _, some _ => trivial
    | none, _, some _ => trivial
    | none, none, none =>
      obtain rfl : a = sId o d := ha
      obtain rfl : b = sId o d := hb
      exact sId_comp _
    | some _, none, _ => exact ha.elim
    | _, some _, none => exact hb.elim

/-- The objects of `C` and a further object below them. -/
abbrev Obj (o : C) : Type u :=
  (subcategory o).Obj

/-- The further object is sent to `o`. -/
noncomputable abbrev incl (o : C) : EnrichedFunctor SSet.{v} (Obj o) C :=
  (subcategory o).inclusion

theorem incl_injective (o : C) (x y : Obj o) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (((incl o).map x y).app d) :=
  fun _ _ h => Subtype.ext h

/-- An isomorphism is a Kan fibration. -/
theorem fibration_of_isIso {X Y : SSet.{v}} (p : X ⟶ Y) [IsIso p] : Fibration p :=
  (HomotopicalAlgebra.fibration_iff p).2 (MorphismProperty.of_isIso _ p)

/-- A simplicial set isomorphic to a Kan complex is one. -/
theorem kanComplex_of_isIso {X Y : SSet.{v}} (p : X ⟶ Y) [IsIso p] [SSet.KanComplex Y] :
    SSet.KanComplex X := by
  have := fibration_of_isIso p
  exact isFibrant_of_fibration p

variable {r s : C} (f : r ⟶ s)

/-- Precomposition with `f` on one mapping object. -/
noncomputable def restrictApp : ∀ (x y : Option C) (d : SimplexCategoryᵒᵖ),
    (((subcategory s).hom x y).obj d → ((subcategory r).hom x y).obj d) := fun x y d z =>
  match x, y, d, z with
  | some _, some _, _, z => z
  | none, some _, d, z => ⟨sComp (constSimplex f d) z.1, trivial⟩
  | none, none, d, _ => ⟨sId r d, rfl⟩
  | some _, none, _, z => z.2.elim

theorem restrictApp_map : ∀ (x y : Option C) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (z : ((subcategory s).hom x y).obj d),
    (restrictApp f x y d' ⟨(sHom _ _).map θ z.1, ((subcategory s).hom x y).map θ z.2⟩ =
      ⟨(sHom _ _).map θ (restrictApp f x y d z).1,
        ((subcategory r).hom x y).map θ (restrictApp f x y d z).2⟩) := fun x y d d' θ z =>
  match x, y, d, d', θ, z with
  | some _, some _, _, _, _, _ => rfl
  | none, some _, _, _, θ, z => Subtype.ext <| by
    change sComp (constSimplex f _) ((sHom s _).map θ z.1) = (sHom r _).map θ _
    exact (congrArg (sComp · _) (map_constSimplex f θ).symm).trans (sComp_map θ _ _).symm
  | none, none, d, d', θ, _ => Subtype.ext <| by
    change sId r d' = (sHom r r).map θ (sId r d)
    rw [← constSimplex_id, ← constSimplex_id, map_constSimplex]
  | some _, none, _, _, _, z => z.2.elim

theorem restrictApp_comp : ∀ (x y z : Option C) {d : SimplexCategoryᵒᵖ}
    (a : ((subcategory s).hom x y).obj d) (b : ((subcategory s).hom y z).obj d),
    ((restrictApp f x z d ⟨sComp a.1 b.1, (subcategory s).comp_mem a.2 b.2⟩).1 =
      sComp (restrictApp f x y d a).1 (restrictApp f y z d b).1) := fun x y z d a b =>
  match x, y, z, d, a, b with
  | some _, some _, some _, _, _, _ => rfl
  | none, some _, some _, _, _, _ => (sComp_assoc _ _ _).symm
  | none, none, some _, d, a, b => by
    change sComp (constSimplex f d) (sComp a.1 b.1) = sComp (sId r d) (sComp (constSimplex f d) b.1)
    rw [show a.1 = sId s d from a.2]
    exact (congrArg (sComp _) (sId_comp _)).trans (sId_comp _).symm
  | none, none, none, d, _, _ => (sId_comp (sId r d)).symm
  | some _, none, _, _, a, _ => a.2.elim
  | _, some _, none, _, _, b => b.2.elim

/-- Precomposition with `f` below, the identity on `C`. -/
noncomputable def restrict : EnrichedFunctor SSet.{v} (Obj s) (Obj r) where
  obj x := x
  map x y :=
    { app := fun d => ↾(restrictApp f x y d)
      naturality := fun _ _ θ => by
        ext z
        exact restrictApp_map f x y θ z }
  map_id x := by
    ext d ⟨⟩
    refine Subtype.ext ?_
    match x with
    | some _ => rfl
    | none =>
      change sId r d = (sHom r r).map (d.unop.const ⦋0⦌ 0).op (homEquiv' r r (𝟙 r))
      rw [← constSimplex_id]
      rfl
  map_comp x y z := by
    ext d ⟨a, b⟩
    exact Subtype.ext (restrictApp_comp f x y z a b)

theorem restrict_none_some (y : C) {d : SimplexCategoryᵒᵖ}
    (z : ((subcategory s).hom none (some y)).obj d) :
    (((restrict f).map none (some y)).app d z).1 = sComp (constSimplex f d) z.1 :=
  rfl

/-- Precompositions compose. -/
theorem restrict_comp {m : C} (g : s ⟶ m) :
    (restrict g).comp SSet (restrict f) = restrict (f ≫ g) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun x y => (Category.comp_id _).trans ?_
  ext d z
  refine Subtype.ext ?_
  match x, y with
  | some _, some _ => rfl
  | none, some _ =>
    exact (sComp_assoc _ _ _).symm.trans (congrArg (sComp · z.1) (sComp_constSimplex f g d))
  | none, none => rfl
  | some _, none => exact z.2.elim

/-- Precomposition is a Kan fibration on mapping objects when it is one below. -/
theorem fibration_restrict_map [hf : ∀ y : C, Fibration (sPrecomp f y)] (x y : Obj s) :
    Fibration ((restrict f).map x y) := by
  match x, y with
  | some _, some _ => exact fibration_of_isIso (𝟙 _)
  | none, some y =>
    let e : ∀ o : C, (((subcategory o).hom none (some y) : SSet.{v})) ⟶ sHom o y :=
      fun o => ((subcategory o).hom none (some y)).ι
    have he : ∀ o : C, IsIso (e o) := fun o => inferInstanceAs (IsIso (⊤ : (sHom o y).Subcomplex).ι)
    have := he r
    have := he s
    have key : ∀ ρ : ((subcategory s).hom none (some y) : SSet.{v}) ⟶
        ((subcategory r).hom none (some y) : SSet.{v}),
        ρ ≫ e r = e s ≫ sPrecomp f y → Fibration ρ := fun ρ hρ => by
      rw [(IsIso.eq_comp_inv (e r)).2 hρ]
      exact inferInstanceAs (Fibration ((e s ≫ sPrecomp f y) ≫ inv (e r)))
    exact key _ rfl
  | none, none =>
    have : IsIso ((restrict f).map none none) := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => (isIso_iff_bijective _).2 ?_
      refine ⟨fun a b _ => Subtype.ext ((show a.1 = sId s d from a.2).trans
        (show b.1 = sId s d from b.2).symm), fun b => ⟨⟨sId s d, rfl⟩, Subtype.ext ?_⟩⟩
      exact (show b.1 = sId r d from b.2).symm
    exact fibration_of_isIso _
  | some a, none =>
    have : IsIso ((restrict f).map (some a) none) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => (isIso_iff_bijective _).2
        ⟨fun a => a.2.elim, fun b => b.2.elim⟩
    exact fibration_of_isIso _

/-- The mapping objects are Kan complexes when those of `C` are. -/
theorem kanComplex_hom [∀ X Y : C, SSet.KanComplex (sHom X Y)] (o : C) (x y : Obj o) :
    SSet.KanComplex (sHom x y) := by
  match x, y with
  | some a, some b =>
    have h : SSet.KanComplex ((⊤ : (sHom a b).Subcomplex) : SSet.{v}) :=
      kanComplex_of_isIso (⊤ : (sHom a b).Subcomplex).ι
    exact h
  | none, some b =>
    have h : SSet.KanComplex ((⊤ : (sHom o b).Subcomplex) : SSet.{v}) :=
      kanComplex_of_isIso (⊤ : (sHom o b).Subcomplex).ι
    exact h
  | none, none =>
    let p : ((identities o : (sHom o o).Subcomplex) : SSet.{v}) ⟶ Δ[0] :=
      SSet.stdSimplex.isTerminalObj₀.from _
    have : IsIso p := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d =>
      (isIso_iff_bijective _).2 ⟨fun a b _ => Subtype.ext (a.2.trans b.2.symm),
        fun z => ⟨⟨sId o d, rfl⟩, SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩⟩
    have : IsFibrant (Δ[0] : SSet.{v}) :=
      (isFibrant_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2 (fibration_of_isIso _)
    have h : SSet.KanComplex ((identities o : (sHom o o).Subcomplex) : SSet.{v}) :=
      kanComplex_of_isIso p
    exact h
  | some _, none => exact SSet.kanComplex_of_isEmpty_vertices ⟨fun a => a.2.elim⟩

section Pairing

variable {ι : Type w} {σ : ι → C} {m : C} {f : ∀ i, r ⟶ σ i} {g : r ⟶ m} {p : ∀ i, σ i ⟶ m}
  (hp : ∀ (y : C) (d : SimplexCategoryᵒᵖ) (z : (sHom r y).obj d) (w : ∀ i, (sHom (σ i) y).obj d),
    (∀ i, sComp (constSimplex (f i) d) (w i) = z) →
      ∃! x : (sHom m y).obj d,
        sComp (constSimplex g d) x = z ∧ ∀ i, sComp (constSimplex (p i) d) x = w i)

include hp in
/-- Compatible members of the mapping objects are restrictions of exactly one. -/
theorem existsUnique_restrictApp (x y : Option C) {d : SimplexCategoryᵒᵖ}
    (z : ((subcategory r).hom x y).obj d) (w : ∀ i, ((subcategory (σ i)).hom x y).obj d)
    (hw : ∀ i, restrictApp (f i) x y d (w i) = z) :
    ∃! t, restrictApp g x y d t = z ∧ ∀ i, restrictApp (p i) x y d t = w i := by
  match x, y with
  | some a, some b => exact ⟨z, ⟨rfl, fun i => (hw i).symm⟩, fun t ht => ht.1⟩
  | none, none =>
    refine ⟨⟨sId m d, rfl⟩, ⟨Subtype.ext z.2.symm, fun i => Subtype.ext (w i).2.symm⟩, fun t _ => ?_⟩
    exact Subtype.ext t.2
  | some _, none => exact z.2.elim
  | none, some b =>
    obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := hp b d z.1 (fun i => (w i).1) fun i => congrArg Subtype.val (hw i)
    exact ⟨⟨t, trivial⟩, ⟨Subtype.ext ht, fun i => Subtype.ext (ht' i)⟩, fun t' ht'' =>
      Subtype.ext (hu t'.1 ⟨congrArg Subtype.val ht''.1, fun i => congrArg Subtype.val (ht''.2 i)⟩)⟩

variable {J : Type v} [LinearOrder J]

include hp in
/-- Compatible coherent diagrams are restrictions of exactly one. -/
theorem existsUnique_functor
    (T₀ : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj r))
    (Ts : ∀ i, EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj (σ i)))
    (hT : ∀ i, (Ts i).comp SSet (restrict (f i)) = T₀) :
    ∃! T : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj m),
      T.comp SSet (restrict g) = T₀ ∧ ∀ i, T.comp SSet (restrict (p i)) = Ts i := by
  have hobj : ∀ i a, (Ts i).obj ⟨a⟩ = T₀.obj ⟨a⟩ := fun i a =>
    congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj r) => S.obj ⟨a⟩) (hT i)
  have key : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d),
      ∃! t : (sHom (show Obj m from T₀.obj ⟨a⟩) (show Obj m from T₀.obj ⟨b⟩)).obj d,
        restrictApp g (T₀.obj ⟨a⟩) (T₀.obj ⟨b⟩) d t = (T₀.map ⟨a⟩ ⟨b⟩).app d v ∧
          ∀ i, restrictApp (p i) (T₀.obj ⟨a⟩) (T₀.obj ⟨b⟩) d t =
            sCast (C := Obj (σ i)) (hobj i a) (hobj i b) (((Ts i).map ⟨a⟩ ⟨b⟩).app d v) := by
    intro a b d v
    refine existsUnique_restrictApp hp _ _ _ _ fun i => ?_
    have hv := (mk_sCast (C := Obj r) (hobj i a) (hobj i b)
      (((restrict (f i)).map _ _).app d (((Ts i).map ⟨a⟩ ⟨b⟩).app d v))).trans
        (congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj r) =>
          (⟨S.obj ⟨a⟩, S.obj ⟨b⟩, (S.map ⟨a⟩ ⟨b⟩).app d v⟩ :
            Σ A B : Obj r, (sHom A B).obj d)) (hT i))
    exact (map_app_sCast (restrict (f i)) _ _ _).trans
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hv).2)).2)
  choose app happ huniq using key
  let F : Diagram (C := Obj m) (fun a => (T₀.obj ⟨a⟩ : Obj m)) :=
    { app := app
      app_map := fun a b d d' θ v => (huniq a b d' _ _ ⟨?_, fun i => ?_⟩).symm
      app_id := fun a d => (huniq a a d _ _ ⟨?_, fun i => ?_⟩).symm
      app_comp := fun a c b d v v' => (huniq a b d _ _ ⟨?_, fun i => ?_⟩).symm }
  rotate_left
  · exact ((NatTrans.naturality_apply ((restrict g).map _ _) θ (app a b d v))).trans
      ((congrArg _ (happ a b d v).1).trans (NatTrans.naturality_apply (T₀.map ⟨a⟩ ⟨b⟩) θ v).symm)
  · exact ((NatTrans.naturality_apply ((restrict (p i)).map _ _) θ (app a b d v))).trans
      ((congrArg _ ((happ a b d v).2 i)).trans ((sCast_map _ _ θ _).trans (congrArg (sCast _ _)
        (NatTrans.naturality_apply ((Ts i).map ⟨a⟩ ⟨b⟩) θ v).symm)))
  · exact (congrArg (fun φ => φ.app d PUnit.unit) ((restrict g).map_id (T₀.obj ⟨a⟩))).trans
      (map_app_id T₀ a d).symm
  · exact (congrArg (fun φ => φ.app d PUnit.unit) ((restrict (p i)).map_id (T₀.obj ⟨a⟩))).trans
      ((sCast_sId (hobj i a) d).symm.trans (congrArg (sCast _ _) (map_app_id (Ts i) a d).symm))
  · exact (map_app_sComp (restrict g) _ _).trans ((congrArg₂ sComp (happ a c d v).1
      (happ c b d v').1).trans (map_app_comp T₀ v v').symm)
  · exact (map_app_sComp (restrict (p i)) _ _).trans ((congrArg₂ sComp ((happ a c d v).2 i)
      ((happ c b d v').2 i)).trans ((sComp_sCast _ _ _ _ _).trans
        (congrArg (sCast _ _) (map_app_comp (Ts i) v v').symm)))
  refine ⟨F.toFunctor, ⟨functor_ext_values (fun _ => rfl) fun a b d v => (happ a b d v).1,
    fun i => functor_ext_values (fun a => (hobj i a).symm) fun a b d v => ?_⟩, fun T' hT' => ?_⟩
  · exact (congrArg (sCast (C := Obj (σ i)) (hobj i a).symm (hobj i b).symm)
      ((happ a b d v).2 i)).trans (sCast_sCast ..)
  have hobj' : ∀ a, T'.obj ⟨a⟩ = T₀.obj ⟨a⟩ := fun a =>
    congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj r) => S.obj ⟨a⟩) hT'.1
  refine functor_ext_values hobj' fun a b d v => huniq a b d v _ ⟨?_, fun i => ?_⟩
  · refine (map_app_sCast (restrict g) _ _ _).trans ?_
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj ((mk_sCast (C := Obj r) _ _ _).trans
      (congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj r) =>
        (⟨S.obj ⟨a⟩, S.obj ⟨b⟩, (S.map ⟨a⟩ ⟨b⟩).app d v⟩ :
          Σ A B : Obj r, (sHom A B).obj d)) hT'.1))).2)).2
  · refine (map_app_sCast (restrict (p i)) _ _ _).trans ?_
    refine eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj ((mk_sCast (C := Obj (σ i)) _ _ _).trans
      ((congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj (σ i)) =>
        (⟨S.obj ⟨a⟩, S.obj ⟨b⟩, (S.map ⟨a⟩ ⟨b⟩).app d v⟩ :
          Σ A B : Obj (σ i), (sHom A B).obj d)) (hT'.2 i)).trans (mk_sCast _ _ _).symm))).2)).2

variable {L : SSet.{max u v}}

include hp in
/-- Compatible maps to the nerves are restrictions of exactly one, with the same marking. -/
theorem existsUnique_pairing (z : L ⟶ SimplicialNerve (Obj r))
    (ws : ∀ i, L ⟶ SimplicialNerve (Obj (σ i)))
    (hw : ∀ i, ws i ≫ mapOfEnriched (restrict (f i)) = z) :
    ∃! e : L ⟶ SimplicialNerve (Obj m), e ≫ mapOfEnriched (restrict g) = z ∧
      ∀ i, e ≫ mapOfEnriched (restrict (p i)) = ws i := by
  choose T hT huniq using fun (d : SimplexCategoryᵒᵖ) (x : L.obj d) =>
    existsUnique_functor hp (z.app d x) (fun i => (ws i).app d x) fun i =>
      congrArg (fun φ : L ⟶ SimplicialNerve (Obj r) => φ.app d x) (hw i)
  let e : L ⟶ SimplicialNerve (Obj m) :=
    { app := fun d => ↾(T d)
      naturality := fun d d' θ => by
        ext x
        refine (huniq d' _ _ ⟨?_, fun i => ?_⟩).symm
        · exact (NatTrans.naturality_apply (mapOfEnriched (restrict g)) θ _).trans
            ((congrArg _ (hT d x).1).trans (NatTrans.naturality_apply z θ x).symm)
        · exact (NatTrans.naturality_apply (mapOfEnriched (restrict (p i))) θ _).trans
            ((congrArg _ ((hT d x).2 i)).trans (NatTrans.naturality_apply (ws i) θ x).symm) }
  refine ⟨e, ⟨?_, fun i => ?_⟩, fun e' he' => ?_⟩
  · ext d x
    exact (hT d x).1
  · ext d x
    exact (hT d x).2 i
  · ext d x
    exact huniq d x _ ⟨congrArg (fun φ : L ⟶ SimplicialNerve (Obj r) => φ.app d x) he'.1,
      fun i => congrArg (fun φ : L ⟶ SimplicialNerve (Obj (σ i)) => φ.app d x) (he'.2 i)⟩

end Pairing

section Lifts

variable {L : SSet.{max u v}} {o : C} (τ : L ⟶ Δ[1])

/-- The further object is the value exactly over `0`. -/
def IsMarked (h : L ⟶ SimplicialNerve (Obj o)) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (a : ULift.{v} (Fin (d.unop.len + 1))),
    (h.app d x).obj ⟨a⟩ = none ↔ thr.{v, max u v} τ x a = 0

/-- Markings restrict. -/
theorem IsMarked.comp {L' : SSet.{max u v}} {h : L ⟶ SimplicialNerve (Obj o)}
    (hh : IsMarked τ h) (i : L' ⟶ L) : IsMarked (i ≫ τ) (i ≫ h) :=
  fun d x a => hh d (i.app d x) a

/-- Precomposition keeps markings. -/
theorem IsMarked.restrict {h : L ⟶ SimplicialNerve (Obj s)} (hh : IsMarked τ h) :
    IsMarked τ (h ≫ mapOfEnriched (AdjoinBottom.restrict f)) :=
  fun d x a => hh d x a

/-- Marked functors with the same composite in `C` are equal. -/
theorem eq_of_marked {J : Type v} [LinearOrder J] (t : J →o Fin 2)
    {T T' : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Obj o)}
    (hT : ∀ a, T.obj ⟨a⟩ = none ↔ t a = 0) (hT' : ∀ a, T'.obj ⟨a⟩ = none ↔ t a = 0)
    (e : T.comp SSet (incl o) = T'.comp SSet (incl o)) : T = T' := by
  have hobj : ∀ a, T.obj ⟨a⟩ = T'.obj ⟨a⟩ := fun a => by
    have h₃ : (T.obj ⟨a⟩).getD o = (T'.obj ⟨a⟩).getD o :=
      congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C => S.obj ⟨a⟩) e
    have h₁ := hT a
    have h₂ := hT' a
    revert h₁ h₂ h₃
    generalize T.obj ⟨a⟩ = X, T'.obj ⟨a⟩ = Y
    rcases X with _ | y <;> rcases Y with _ | y' <;> intro h₃ h₁ h₂
    · rfl
    · exact absurd (h₂.2 (h₁.1 rfl)) (by simp)
    · exact absurd (h₁.2 (h₂.1 rfl)) (by simp)
    · exact congrArg some h₃
  refine functor_ext_values hobj fun a b d v => incl_injective o _ _ d ?_
  rw [map_app_sCast]
  have hv := (mk_sCast (congrArg (incl o).obj (hobj a)) (congrArg (incl o).obj (hobj b))
    (((incl o).map _ _).app d ((T.map ⟨a⟩ ⟨b⟩).app d v))).trans
      (congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C =>
        (⟨S.obj ⟨a⟩, S.obj ⟨b⟩, (S.map ⟨a⟩ ⟨b⟩).app d v⟩ : Σ A B : C, (sHom A B).obj d)) e)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hv).2)).2

variable {τ} in
/-- Marked maps with the same composite in `C` are equal. -/
theorem IsMarked.eq {h h' : L ⟶ SimplicialNerve (Obj o)} (hh : IsMarked τ h)
    (hh' : IsMarked τ h') (e : h ≫ mapOfEnriched (incl o) = h' ≫ mapOfEnriched (incl o)) :
    h = h' := by
  ext d x
  exact eq_of_marked (thr τ x) (hh d x) (hh' d x)
    (congrArg (fun φ : L ⟶ SimplicialNerve C => φ.app d x) e)

/-- The object over a vertex. -/
def markObj (ε : Fin 2) (y : C) : Option C :=
  if ε = 0 then none else some y

omit [Category.{v} C] [SimplicialCategory C] in
theorem markObj_eq_none {ε : Fin 2} {y : C} : markObj ε y = none ↔ ε = 0 := by
  unfold markObj
  split_ifs with h <;> simp [h]

/-- A map that is constant at `o` over `0` lifts uniquely with the further object over `0`. -/
theorem existsUnique_lift (G : L ⟶ SimplicialNerve C)
    (H : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 0) →
      G.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf o)) :
    ∃! h : L ⟶ SimplicialNerve (Obj o), IsMarked τ h ∧ h ≫ mapOfEnriched (incl o) = G := by
  have key : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d),
      ∃ T : (SimplicialNerve (Obj o)).obj d,
        (∀ a, T.obj ⟨a⟩ = none ↔ thr.{v, max u v} τ x a = 0) ∧
          T.comp SSet (incl o) = G.app d x := by
    intro d x
    let obj : ULift.{v} (Fin (d.unop.len + 1)) → Obj o :=
      fun a => markObj (thr τ x a) ((G.app d x).obj ⟨a⟩)
    have hobj : ∀ a, (G.app d x).obj ⟨a⟩ = (incl o).obj (obj a) := fun a => by
      change _ = (markObj _ _).getD o
      unfold markObj
      split_ifs with ha
      · exact congrArg Sigma.fst (BottomTransfer.sigma_of_bot H x a a d (Chains.id a d) ha)
      · rfl
    obtain ⟨T, hTobj, hT⟩ := exists_comp_eq_with_obj (G := incl o) (incl_injective o) (G.app d x) obj hobj
      fun a b e v => by
      have hab : thr τ x a ≤ thr τ x b :=
        (thr τ x).monotone (SimplicialThickening.Path.le (v.obj 0))
      suffices hm : sCast (hobj a) (hobj b) (((G.app d x).map ⟨a⟩ ⟨b⟩).app e v) ∈
          ((subcategory o).hom (obj a) (obj b)).obj e from ⟨⟨_, hm⟩, rfl⟩
      by_cases hb : thr τ x b = 0
      · have ha : thr τ x a = 0 := le_antisymm (hb ▸ hab) (Fin.zero_le _)
        have hs := (mk_sCast (hobj a) (hobj b) _).trans (BottomTransfer.sigma_of_bot H x a b e v hb)
        generalize sCast (hobj a) (hobj b) _ = z at hs ⊢
        revert z
        rw [show obj a = none from markObj_eq_none.2 ha,
          show obj b = none from markObj_eq_none.2 hb]
        intro z hz
        exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hz).2)).2
      · generalize sCast (hobj a) (hobj b) _ = z
        revert z
        rw [show obj b = some ((G.app d x).obj ⟨b⟩) from if_neg hb]
        rcases obj a with _ | _ <;> exact fun _ => trivial
    refine ⟨T, fun a => ?_, hT⟩
    rw [hTobj a]
    exact markObj_eq_none
  choose T hT hTG using key
  let h : L ⟶ SimplicialNerve (Obj o) :=
    { app := fun d => ↾(T d)
      naturality := fun d d' θ => by
        ext x
        refine eq_of_marked (thr.{v, max u v} τ (L.map θ x)) (hT d' _) (fun a => ?_) ?_
        · exact (hT d x _).trans (Iff.of_eq (congrArg (fun t : ULift.{v} (Fin (d'.unop.len + 1)) →o
            Fin 2 => t a = 0) (thr_map.{v, max u v, v} τ θ x)).symm)
        · exact (hTG d' _).trans ((NatTrans.naturality_apply G θ x).trans
            (congrArg ((SimplicialNerve C).map θ) (hTG d x)).symm) }
  have hG : h ≫ mapOfEnriched (incl o) = G := by
    ext d x
    exact hTG d x
  exact ⟨h, ⟨fun d x a => hT d x a, hG⟩, fun h' hh' =>
    IsMarked.eq hh'.1 (fun d x a => hT d x a) (hh'.2.trans hG.symm)⟩

end Lifts

end CoherentNerve.AdjoinBottom
