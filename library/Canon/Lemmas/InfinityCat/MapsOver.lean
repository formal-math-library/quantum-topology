import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Infinity-categories of maps over a base

For simplicial sets `O` and `P` over `B` and a set `A` of maps from `O` to `P` there is the
simplicial set of maps over `B` whose vertices belong to `A`.  Composition with maps over `B` on
both sides makes it a functor.

## Main definitions

* `InfinityCat.mapsOver p q A`: the maps from `p` to `q` over `B` that belong to `A`.
* `InfinityCat.mapsOverMap`: composition on both sides.
* `InfinityCat.mapsOverFunctor`: the functor for diagrams of simplicial sets over `B`.
* `InfinityCat.mapsOverNatTrans`: natural maps between such functors.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {B O O' O'' P P' P'' Q : SSet.{u}}

/-- The infinity-category of the maps from `O` to `P` over `B` that belong to the set `A`: inside
the simplicial set of all maps, it consists of the simplices over `B` all of whose vertices lie in
`A`. -/
abbrev mapsOver (p : O ⟶ B) (q : P ⟶ B) (A : Set (O ⟶ P)) : ((ihom O).obj P).Subcomplex :=
  sectionsWith q p (· ∈ A)

/-- Composition on both sides, between simplicial sets of maps. -/
abbrev ihomMap (F : O' ⟶ O) (G : P ⟶ P') : (ihom O).obj P ⟶ (ihom O').obj P' :=
  (MonoidalClosed.pre F).app P ≫ (ihom O').map G

theorem ihomMap_id : ihomMap (𝟙 O) (𝟙 P) = 𝟙 _ := by
  rw [ihomMap, MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

theorem ihomMap_comm (F : O' ⟶ O) {φ : P ⟶ P'} {φ' : P' ⟶ P''} {ψ : P ⟶ Q} {ψ' : Q ⟶ P''}
    (h : φ ≫ φ' = ψ ≫ ψ') : ihomMap F φ ≫ (ihom O').map φ' = (ihom O).map ψ ≫ ihomMap F ψ' := by
  rw [ihomMap, Category.assoc, ← (ihom O').map_comp, h, (ihom O').map_comp,
    ← (MonoidalClosed.pre F).naturality_assoc]

theorem ihomMap_comp (F : O' ⟶ O) (G : P ⟶ P') (F' : O'' ⟶ O') (G' : P' ⟶ P'') :
    ihomMap (F' ≫ F) (G ≫ G') = ihomMap F G ≫ ihomMap F' G' :=
  rfl

section

variable {p : O ⟶ B} {q : P ⟶ B} {A : Set (O ⟶ P)} {p' : O' ⟶ B} {q' : P' ⟶ B}
  {A' : Set (O' ⟶ P')} {F : O' ⟶ O} {G : P ⟶ P'}

theorem range_mapsOver_le (hF : F ≫ p = p') (hG : G ≫ q' = q) (h : ∀ a ∈ A, F ≫ a ≫ G ∈ A') :
    Subcomplex.range ((mapsOver p q A).ι ≫ ihomMap F G) ≤ mapsOver p' q' A' := by
  subst hF hG
  refine le_inf ?_ (range_le_fullSubcomplex _ fun x => ?_)
  · refine le_trans ?_ (range_fibreOver_le ((MonoidalClosed.pre F).app B) (ihomMap F G)
      (π := (ihom O).map (G ≫ q')) (π' := (ihom O').map q') ?_ (homVertexEquiv O B p))
    · rintro Δ _ ⟨x, rfl⟩
      exact ⟨⟨x.1, x.2.1⟩, rfl⟩
    · rw [Category.assoc, ← (ihom O').map_comp, (MonoidalClosed.pre F).naturality]
  · exact h _ ((vertex_mem_fullSubcomplex_iff _).1 x.2.2)

/-- Composition on both sides, between infinity-categories of maps over `B`. -/
def mapsOverMap (F : O' ⟶ O) (G : P ⟶ P') (hF : F ≫ p = p') (hG : G ≫ q' = q)
    (h : ∀ a ∈ A, F ≫ a ≫ G ∈ A') : (mapsOver p q A : SSet.{u}) ⟶ (mapsOver p' q' A' : SSet.{u}) :=
  Subcomplex.lift ((mapsOver p q A).ι ≫ ihomMap F G) (range_mapsOver_le hF hG h)

@[reassoc (attr := simp)]
theorem mapsOverMap_ι (hF : F ≫ p = p') (hG : G ≫ q' = q) (h : ∀ a ∈ A, F ≫ a ≫ G ∈ A') :
    mapsOverMap F G hF hG h ≫ (mapsOver p' q' A').ι = (mapsOver p q A).ι ≫ ihomMap F G :=
  rfl

end

variable {D : Type v} [Category.{w} D] {S S' : Dᵒᵖ ⥤ SSet.{u}} {T T' : D ⥤ SSet.{u}}

/-- The simplicial sets of maps between two diagrams, the first contravariant and the second
covariant, as a functor. -/
def ihomDiagram (S : Dᵒᵖ ⥤ SSet.{u}) (T : D ⥤ SSet.{u}) : D ⥤ SSet.{u} where
  obj d := (ihom (S.obj (op d))).obj (T.obj d)
  map f := ihomMap (S.map f.op) (T.map f)
  map_id d := by rw [op_id, S.map_id, T.map_id, ihomMap_id]
  map_comp f g := by rw [op_comp, S.map_comp, T.map_comp, ihomMap_comp]

/-- Composition with a natural map, between diagrams of simplicial sets of maps. -/
def ihomDiagramMap (S : Dᵒᵖ ⥤ SSet.{u}) (φ : T ⟶ T') : ihomDiagram S T ⟶ ihomDiagram S T' where
  app d := (ihom (S.obj (op d))).map (φ.app d)
  naturality _ _ f := ihomMap_comm _ (φ.naturality f)

/-- For diagrams `S` and `T` of simplicial sets over `B`, contravariant and covariant, and for sets
`A d` of maps from `S d` to `T d`, preserved by composition with the maps of the diagrams: the
infinity-categories of the maps over `B` that belong to `A d`, as a functor of `d`. -/
def mapsOverFunctor (p : S ⟶ (Functor.const _).obj B) (q : T ⟶ (Functor.const _).obj B)
    (A : ∀ d, Set (S.obj (op d) ⟶ T.obj d))
    (hA : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), ∀ a ∈ A d, S.map f.op ≫ a ≫ T.map f ∈ A d') :
    D ⥤ SSet.{u} where
  obj d := (mapsOver (p.app (op d)) (q.app d) (A d) : SSet.{u})
  map f := mapsOverMap (S.map f.op) (T.map f) ((p.naturality _).trans (Category.comp_id _))
    ((q.naturality _).trans (Category.comp_id _)) (hA f)
  map_id d := by
    rw [← cancel_mono (Subcomplex.ι _), mapsOverMap_ι, op_id, S.map_id, T.map_id, ihomMap_id]
    rfl
  map_comp f g := by
    rw [← cancel_mono (Subcomplex.ι _), mapsOverMap_ι, op_comp, S.map_comp, T.map_comp,
      ihomMap_comp]
    rfl

section

variable {p : S ⟶ (Functor.const _).obj B} {q : T ⟶ (Functor.const _).obj B}
  {A : ∀ d, Set (S.obj (op d) ⟶ T.obj d)}
  {hA : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), ∀ a ∈ A d, S.map f.op ≫ a ≫ T.map f ∈ A d'}

variable (p q A hA) in
/-- The infinity-categories of maps over `B`, inside the simplicial sets of all maps. -/
def mapsOverFunctorι : mapsOverFunctor p q A hA ⟶ ihomDiagram S T where
  app d := (mapsOver (p.app (op d)) (q.app d) (A d)).ι
  naturality _ _ _ := rfl

theorem mono_mapsOverFunctorι (d : D) : Mono ((mapsOverFunctorι p q A hA).app d) :=
  inferInstanceAs (Mono (mapsOver (p.app (op d)) (q.app d) (A d)).ι)

/-- Natural maps on both sides give a natural map between infinity-categories of maps over `B`. -/
def mapsOverNatTrans {p' : S' ⟶ (Functor.const _).obj B} {q' : T' ⟶ (Functor.const _).obj B}
    {A' : ∀ d, Set (S'.obj (op d) ⟶ T'.obj d)}
    {hA' : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), ∀ a ∈ A' d, S'.map f.op ≫ a ≫ T'.map f ∈ A' d'}
    (F : S' ⟶ S) (G : T ⟶ T') (hF : F ≫ p = p') (hG : G ≫ q' = q)
    (h : ∀ d, ∀ a ∈ A d, F.app (op d) ≫ a ≫ G.app d ∈ A' d) :
    mapsOverFunctor p q A hA ⟶ mapsOverFunctor p' q' A' hA' where
  app d := mapsOverMap (F.app (op d)) (G.app d) (NatTrans.congr_app hF _) (NatTrans.congr_app hG _)
    (h d)
  naturality d d' f := by
    refine (cancel_mono (mapsOver (p'.app (op d')) (q'.app d') (A' d')).ι).1 ?_
    have e := congrArg₂ ihomMap (F.naturality f.op).symm (G.naturality f)
    rw [ihomMap_comp, ihomMap_comp] at e
    exact congrArg ((mapsOver (p.app (op d)) (q.app d) (A d)).ι ≫ ·) e

end

end InfinityCat
