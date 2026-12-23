import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoherentOver
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Coherent nerves over the product of a coherent nerve and a nerve

Let `G` be a simplicial functor and `H` an ordinary functor, constant on edges, out of a
simplicial category `C`.  Together they give a map from the coherent nerve of `C` to the product
of the coherent nerve of the target of `G` and the nerve of the target `F` of `H`.  That product
is the coherent nerve of the simplicial category whose objects are the pairs and in which the
maps of `F` form discrete mapping objects, and so the criteria for simplicial functors apply.

## Main definitions and results

* `CoherentNerve.Indexed D F`: the simplicial category of pairs.
* `CoherentNerve.IsStrictlyCoCartesianPair`: morphisms strictly coCartesian for a pair `(G, H)`.
* `CoherentNerve.innerFibration_pairing`, `CoherentNerve.isCoCartesianEdge_pairing`,
  `CoherentNerve.isCoCartesianFibration_pairing`.
-/

universe v u w₁ w₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CoherentNerve

/-- A pair of an object of a simplicial category and an object of a category. -/
structure Indexed (D : Type w₁) (F : Type w₂) : Type max w₁ w₂ where
  /-- The object of the simplicial category. -/
  fst : D
  /-- The object of the category. -/
  snd : F

namespace Indexed

variable {D : Type w₁} [Category.{v} D] [SimplicialCategory D]
  {F : Type w₂} [Category.{0} F]

/-- A morphism of pairs is a pair of morphisms. -/
instance category : Category.{v} (Indexed D F) where
  Hom a b := (a.fst ⟶ b.fst) × (a.snd ⟶ b.snd)
  id a := (𝟙 _, 𝟙 _)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)

/-- The discrete simplicial set of the morphisms between two objects of `F`. -/
abbrev homSet (i j : F) : SSet.{v} :=
  (Functor.const _).obj (ULift.{v} (i ⟶ j))

/-- The composition of discrete mapping objects. -/
def homSetComp (i j l : F) : homSet.{v} i j ⊗ homSet.{v} j l ⟶ homSet.{v} i l where
  app _ := ↾fun p => ⟨p.1.down ≫ p.2.down⟩

/-- The mapping objects of pairs: those of `D` times the discrete ones of `F`. -/
noncomputable instance simplicialCategory : SimplicialCategory (Indexed D F) where
  Hom a b := sHom a.fst b.fst ⊗ homSet.{v} a.snd b.snd
  id a := (SSet.unitHomEquiv _).symm
    (homEquiv' a.fst a.fst (𝟙 _), (⟨𝟙 a.snd⟩ : ULift.{v} (a.snd ⟶ a.snd)))
  comp a b c :=
    { app := fun d => ↾fun p =>
        (sComp p.1.1 p.2.1, (homSetComp.{v} a.snd b.snd c.snd).app d (p.1.2, p.2.2))
      naturality := fun d d' θ => by
        ext p
        exact Prod.ext (sComp_map θ p.1.1 p.2.1).symm rfl }
  id_comp a b := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Prod.ext ?_ (ULift.down_injective ?_)
    swap
    · exact Category.id_comp _
    exact (congrArg (fun x => sComp x p.1) (constSimplex_id a.fst d)).trans (sId_comp p.1)
  comp_id a b := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Prod.ext ?_ (ULift.down_injective ?_)
    swap
    · exact Category.comp_id _
    exact (congrArg (sComp p.1) (constSimplex_id b.fst d)).trans (sComp_id p.1)
  assoc a b c e := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    obtain ⟨x, y, z⟩ := p
    refine Prod.ext (sComp_assoc x.1 y.1 z.1) (ULift.down_injective ?_)
    exact Category.assoc _ _ _
  homEquiv {a b} :=
    (((homEquiv' a.fst b.fst).prodCongr Equiv.ulift.symm) :
      (a ⟶ b) ≃ (sHom a.fst b.fst ⊗ homSet.{v} a.snd b.snd : SSet.{v}) _⦋0⦌).trans
        (SSet.unitHomEquiv (sHom a.fst b.fst ⊗ homSet.{v} a.snd b.snd : SSet.{v})).symm
  homEquiv_id _ := rfl
  homEquiv_comp {a b c} f g := by
    apply (SSet.unitHomEquiv _).injective
    refine ((SSet.unitHomEquiv
      (sHom a.fst c.fst ⊗ homSet.{v} a.snd c.snd : SSet.{v})).apply_symm_apply _).trans ?_
    refine Prod.ext ((homEquiv'_comp f.1 g.1).trans ?_) rfl
    refine congrArg₂ sComp ?_ ?_
    · exact (congrArg Prod.fst ((SSet.unitHomEquiv
        (sHom a.fst b.fst ⊗ homSet.{v} a.snd b.snd)).apply_symm_apply
          (homEquiv' _ _ f.1, ⟨f.2⟩))).symm
    · exact (congrArg Prod.fst ((SSet.unitHomEquiv
        (sHom b.fst c.fst ⊗ homSet.{v} b.snd c.snd)).apply_symm_apply
          (homEquiv' _ _ g.1, ⟨g.2⟩))).symm

variable (D F) in
/-- The first projection of pairs. -/
noncomputable def fstFunctor : EnrichedFunctor SSet.{v} (Indexed D F) D where
  obj a := a.fst
  map a b := CartesianMonoidalCategory.fst (sHom a.fst b.fst) (homSet.{v} a.snd b.snd)
  map_id a := by
    ext d ⟨⟩
    change constSimplex (𝟙 a.fst) d = sId a.fst d
    exact constSimplex_id a.fst d
  map_comp _ _ _ := rfl

variable (D F) in
/-- The second projection of pairs. -/
def sndFunctor : Indexed D F ⥤ F where
  obj a := a.snd
  map f := f.2

/-- The second projection of pairs is constant on edges. -/
theorem isConstantOnEdges_sndFunctor : IsConstantOnEdges (sndFunctor D F) := by
  intro X Y e
  exact congrArg ULift.down (rfl :
    (show (sHom X.fst Y.fst ⊗ homSet.{v} X.snd Y.snd : SSet.{v}) _⦋0⦌
      from (sHom X Y).δ 1 e).2 = _)

end Indexed

variable {C D : Type max u v} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {F : Type max u v} [Category.{0} F]
  (G : EnrichedFunctor SSet.{v} C D) (H : C ⥤ F) (hH : IsConstantOnEdges H)

/-- The value of `H` at the first vertex of a simplex of a mapping object. -/
noncomputable def vertexValue {X Y : C} {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d) :
    H.obj X ⟶ H.obj Y :=
  H.map ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s))

include hH in
/-- All vertices of a simplex have the same value under a functor constant on edges. -/
theorem map_vertex_eq {X Y : C} {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d)
    (l : Fin (d.unop.len + 1)) :
    H.map ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop l).op s)) =
      vertexValue H s := by
  have h := hH ((sHom X Y).map
    (SimplexCategory.mkOfLe (n := d.unop.len) 0 l (Fin.zero_le _)).op s)
  unfold SimplicialObject.δ at h
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h
  have h1 : SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe 0 l (Fin.zero_le _) =
      SimplexCategory.const ⦋0⦌ d.unop 0 := by
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    rfl
  have h0 : SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe 0 l (Fin.zero_le _) =
      SimplexCategory.const ⦋0⦌ d.unop l := by
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    rfl
  rw [h1, h0] at h
  exact h.symm

include hH in
/-- The value at the first vertex commutes with the simplicial operators. -/
theorem vertexValue_map {X Y : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (sHom X Y).obj d) : vertexValue H ((sHom X Y).map θ s) = vertexValue H s := by
  refine Eq.trans ?_ (map_vertex_eq H hH s (θ.unop.toOrderHom 0))
  unfold vertexValue
  rw [← Functor.map_comp_apply]
  rfl

/-- The value at the first vertex of a composite is the composite of the values. -/
theorem vertexValue_sComp {X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) :
    vertexValue H (sComp x y) = vertexValue H x ≫ vertexValue H y := by
  unfold vertexValue
  rw [sComp_map, ← H.map_comp]
  refine congrArg H.map ((homEquiv' X Z).symm_apply_eq.2 ?_)
  rw [homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The value at the first vertex of the constant simplex at a morphism. -/
theorem vertexValue_constSimplex {X Y : C} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    vertexValue H (constSimplex f d) = H.map f := by
  unfold vertexValue
  rw [map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply]

/-- The value at the first vertex of the identity simplex. -/
theorem vertexValue_sId (X : C) (d : SimplexCategoryᵒᵖ) :
    vertexValue H (sId X d) = 𝟙 (H.obj X) := by
  rw [← constSimplex_id, vertexValue_constSimplex, H.map_id]

/-- The simplicial functor to pairs given by a simplicial functor and a functor constant on
edges. -/
noncomputable def pairFunctor : EnrichedFunctor SSet.{v} C (Indexed D F) where
  obj X := ⟨G.obj X, H.obj X⟩
  map X Y :=
    { app := fun d => ↾fun s => ((G.map X Y).app d s, ⟨vertexValue H s⟩)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine Prod.ext ?_ (ULift.down_injective ?_)
        · change (G.map X Y).app d' ((sHom X Y).map θ s) = (sHom _ _).map θ ((G.map X Y).app d s)
          exact NatTrans.naturality_apply (G.map X Y) θ s
        · change vertexValue H ((sHom X Y).map θ s) = vertexValue H s
          exact vertexValue_map H hH θ s }
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    refine Prod.ext ?_ (ULift.ext _ _ (vertexValue_sId H X d))
    exact (congrArg (fun φ => φ.app d PUnit.unit) (G.map_id X)).trans
      (constSimplex_id (G.obj X) d).symm
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact Prod.ext (map_app_sComp G p.1 p.2) (ULift.ext _ _ (vertexValue_sComp H p.1 p.2))

/-- The morphism `e : X ⟶ Y` is strictly coCartesian for the pair `(G, H)`: a simplex of the
mapping object from `Y` to `Z` over a morphism `β` is the same as a simplex `g` of the mapping
object from `G Y` to `G Z` and a simplex of the mapping object from `X` to `Z` over the
composites of `G e` with `g` and of `H e` with `β`. -/
def IsStrictlyCoCartesianPair {X Y : C} (e : X ⟶ Y) : Prop :=
  ∀ (Z : C) (d : SimplexCategoryᵒᵖ) (x : (sHom X Z).obj d)
    (g : (sHom (G.obj Y) (G.obj Z)).obj d) (β : H.obj Y ⟶ H.obj Z),
    (G.map X Z).app d x = sComp (constSimplex ((underlying G).map e) d) g →
    vertexValue H x = H.map e ≫ β →
    ∃! y : (sHom Y Z).obj d,
      ((G.map Y Z).app d y = g ∧ vertexValue H y = β) ∧ sComp (constSimplex e d) y = x

/-- The underlying functor of the functor to pairs. -/
theorem underlying_pairFunctor_map {X Y : C} (e : X ⟶ Y) :
    (underlying (pairFunctor G H hH)).map e = ((underlying G).map e, H.map e) := by
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  change ((G.map X Y).app _ (homEquiv' X Y e), _) = _
  refine Eq.trans ?_ ((SSet.unitHomEquiv (sHom (G.obj X) (G.obj Y) ⊗
    Indexed.homSet.{v} (H.obj X) (H.obj Y) : SSet.{v})).apply_symm_apply
      (homEquiv' _ _ ((underlying G).map e), ⟨H.map e⟩)).symm
  refine Prod.ext ?_ ?_
  · rw [underlying_map]
    exact ((homEquiv' _ _).apply_symm_apply _).symm
  · exact ULift.ext _ _ ((congrArg (vertexValue H) (constSimplex_zero e).symm).trans
      (vertexValue_constSimplex H e _))

/-- A morphism strictly coCartesian for a pair is strictly coCartesian relative to the functor
to pairs. -/
theorem IsStrictlyCoCartesianPair.rel {X Y : C} {e : X ⟶ Y}
    (he : IsStrictlyCoCartesianPair G H e) :
    IsStrictlyCoCartesianRel (pairFunctor G H hH) e := by
  intro Z d x g hx
  have hc : constSimplex ((underlying (pairFunctor G H hH)).map e) d =
      (constSimplex ((underlying G).map e) d, ⟨H.map e⟩) := by
    refine (map_app_constSimplex (pairFunctor G H hH) e d).symm.trans ?_
    exact Prod.ext (map_app_constSimplex G e d) (ULift.ext _ _ (vertexValue_constSimplex H e d))
  rw [hc] at hx
  obtain ⟨y, ⟨⟨hyG, hyH⟩, hyx⟩, huniq⟩ := he Z d x g.1 g.2.down (congrArg Prod.fst hx)
    (congrArg (fun p => p.2.down) hx)
  refine ⟨y, ⟨Prod.ext hyG (ULift.ext _ _ hyH), hyx⟩, fun y' hy' => huniq y'
    ⟨⟨congrArg Prod.fst hy'.1, congrArg (fun p => p.2.down) hy'.1⟩, hy'.2⟩⟩

/-- A morphism over composites with a strictly coCartesian morphism factors through it. -/
theorem IsStrictlyCoCartesianPair.exists_comp_eq {X Y Z : C} {e : X ⟶ Y}
    (he : IsStrictlyCoCartesianPair G H e) (m : X ⟶ Z) {g : G.obj Y ⟶ G.obj Z}
    {β : H.obj Y ⟶ H.obj Z} (hg : (underlying G).map m = (underlying G).map e ≫ g)
    (hβ : H.map m = H.map e ≫ β) :
    ∃ m' : Y ⟶ Z, (underlying G).map m' = g ∧ H.map m' = β ∧ e ≫ m' = m := by
  have hv : ∀ {P Q : C} (f : P ⟶ Q), vertexValue H (homEquiv' P Q f) = H.map f := fun f =>
    (congrArg (vertexValue H) (constSimplex_zero f).symm).trans (vertexValue_constSimplex H f _)
  have hG : ∀ {P Q : C} (f : P ⟶ Q), (G.map P Q).app _ (homEquiv' P Q f) =
      homEquiv' _ _ ((underlying G).map f) := fun f =>
    (((homEquiv' _ _).apply_symm_apply _).symm.trans
      (congrArg (homEquiv' _ _) (underlying_map G f).symm) :)
  obtain ⟨y, ⟨⟨hy, hyβ⟩, hym⟩, -⟩ := he Z (op ⦋0⦌) (homEquiv' X Z m) (homEquiv' _ _ g) β
    (by
      refine (hG m).trans ((congrArg (homEquiv' _ _) hg).trans ?_)
      refine (homEquiv'_comp ((underlying G).map e) g).trans ?_
      rw [constSimplex_zero]
      rfl)
    ((hv m).trans hβ)
  obtain ⟨m', rfl⟩ := (homEquiv' Y Z).surjective y
  refine ⟨m', (homEquiv' _ _).injective ((hG m').symm.trans hy), (hv m').symm.trans hyβ,
    (homEquiv' X Z).injective ?_⟩
  rw [constSimplex_zero] at hym
  exact (homEquiv'_comp e m').trans hym

/-- If the maps of `G` on mapping objects are Kan fibrations, so are those of the functor to
pairs. -/
theorem fibration_pairFunctor_map (hG : ∀ X Y : C, Fibration (G.map X Y)) (P Q : C) :
    Fibration ((pairFunctor G H hH).map P Q) := by
  have := hG P Q
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  obtain ⟨n, hn⟩ : ∃ n, MorphismProperty.ofHoms
      (fun (j : Fin (n + 2)) => Λ[n + 1, j].ι) i := by
    simpa [J, MorphismProperty.iSup_iff] using hi
  obtain ⟨j⟩ := hn
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  have sq' : CommSq σ₀ Λ[n + 1, j].ι (G.map P Q) (τ ≫ CartesianMonoidalCategory.fst _ _) :=
    ⟨congrArg (fun φ => φ ≫ CartesianMonoidalCategory.fst _ _) sq.w⟩
  refine ⟨⟨{ l := sq'.lift, fac_left := sq'.fac_left, fac_right := ?_ }⟩⟩
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine Prod.ext (congrArg (fun φ => φ.app d s) sq'.fac_right) (ULift.ext _ _ ?_)
  let t : (Λ[n + 1, j] : SSet.{v}) _⦋0⦌ := ⟨stdSimplex.const (n + 1) j (op ⦋0⦌), by
    rw [mem_horn_iff]
    intro h
    obtain ⟨c, hc⟩ := exists_ne j
    have : c ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.const.{v} (n + 1) j (op ⦋0⦌))) ∪ {j} := h ▸ Set.mem_univ c
    rcases this with ⟨_, rfl⟩ | rfl
    · exact hc rfl
    · exact hc rfl⟩
  have hτ : ∀ (e : SimplexCategoryᵒᵖ) (r : (Δ[n + 1] : SSet.{v}).obj e),
      (τ.app e r).2 = (τ.app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 _))).2 := fun e r =>
    congrArg Prod.snd ((congrArg (τ.app e) (by
      rw [← stdSimplex.objEquiv.symm_apply_apply r]
      exact (congrArg stdSimplex.objEquiv.symm (Category.comp_id _).symm) :
      r = (Δ[n + 1] : SSet.{v}).map (stdSimplex.objEquiv r).op
        (stdSimplex.objEquiv.symm (𝟙 _)))).trans
      (NatTrans.naturality_apply τ (stdSimplex.objEquiv r).op _))
  have hl : ∀ (e : SimplexCategoryᵒᵖ) (r : (Δ[n + 1] : SSet.{v}).obj e),
      vertexValue H (sq'.lift.app e r) = vertexValue H
        (sq'.lift.app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 _))) := fun e r =>
    (congrArg (vertexValue H) ((congrArg (sq'.lift.app e) (by
      rw [← stdSimplex.objEquiv.symm_apply_apply r]
      exact (congrArg stdSimplex.objEquiv.symm (Category.comp_id _).symm) :
      r = (Δ[n + 1] : SSet.{v}).map (stdSimplex.objEquiv r).op
        (stdSimplex.objEquiv.symm (𝟙 _)))).trans
      (NatTrans.naturality_apply sq'.lift (stdSimplex.objEquiv r).op _))).trans
      (vertexValue_map H hH _ _)
  change vertexValue H (sq'.lift.app d s) = (τ.app d s).2.down
  rw [hl d s, hτ d s]
  refine (hl _ t.1).symm.trans (Eq.trans ?_ (congrArg ULift.down (hτ _ t.1)))
  refine Eq.trans ?_ (congrArg (fun φ => (φ.app (op ⦋0⦌) t).2.down) sq.w)
  exact congrArg (fun φ => vertexValue H (φ.app (op ⦋0⦌) t)) sq'.fac_left

section Comparison

variable (D F) in
/-- The map from the coherent nerve of pairs to the product of the coherent nerve of `D` with
the nerve of `F`. -/
noncomputable def indexedComparison :
    SimplicialNerve (Indexed D F) ⟶ SimplicialNerve D ⊗ nerve F where
  app d := ↾fun S => ((mapOfEnriched (Indexed.fstFunctor D F)).app d S,
    toNerveApp Indexed.isConstantOnEdges_sndFunctor d.unop.len S)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    exact Prod.ext rfl (toNerveApp_naturality Indexed.isConstantOnEdges_sndFunctor θ.unop S)

/-- The simplicial functor to pairs given by one to `D` and a chain of maps of `F`. -/
noncomputable def indexedOf {m : ℕ}
    (T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) D)
    (x : ComposableArrows F m) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1))))
      (Indexed D F) where
  obj i := ⟨T.obj i, x.obj i.as.down⟩
  map i j :=
    { app := fun d => ↾fun s => ((T.map i j).app d s,
        ⟨x.map (homOfLE (show i.as.down ≤ j.as.down from
          Chains.le_of_chain (J := ULift.{v} (Fin (m + 1))) s))⟩)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine Prod.ext ?_ rfl
        change (T.map i j).app d' ((i ⟶[SSet] j).map θ s) =
          (sHom _ _).map θ ((T.map i j).app d s)
        exact NatTrans.naturality_apply (T.map i j) θ s }
  map_id i := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    refine Prod.ext ?_ (ULift.ext _ _ (x.map_id _))
    exact (map_app_chainsId T i.as d).trans (constSimplex_id _ d).symm
  map_comp i j l := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Prod.ext (map_app_chainsComp T (show (Chains i.as j.as).obj d from p.1)
      (show (Chains j.as l.as).obj d from p.2)) (ULift.ext _ _ ?_)
    exact (congrArg x.map (Subsingleton.elim _ _)).trans (x.map_comp _ _)

variable (D F) in
/-- The comparison is bijective on simplices. -/
theorem indexedComparison_app_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((indexedComparison D F).app d) := by
  have key : ∀ S : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) (Indexed D F),
      S = indexedOf (S.comp SSet (Indexed.fstFunctor D F))
        (toNerveApp Indexed.isConstantOnEdges_sndFunctor d.unop.len S) := by
    intro S
    refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
    refine congrArg (fun p => (⟨S.obj i, S.obj j, p⟩ :
      Σ X Y : Indexed D F, (sHom X Y).obj e)) (Prod.ext rfl (ULift.down_injective ?_))
    have hs : ((S.map i j).app e s).2 =
        ((S.map i j).app (op ⦋0⦌) ((i ⟶[SSet] j).map
          (SimplexCategory.const ⦋0⦌ e.unop 0).op s)).2 :=
      (congrArg Prod.snd (NatTrans.naturality_apply (S.map i j)
        (SimplexCategory.const ⦋0⦌ e.unop 0).op s)).symm
    rw [hs]
    exact map_app_vertex_eq_map_edgePath Indexed.isConstantOnEdges_sndFunctor S
      (Chains.le_of_chain (show (Chains i.as j.as).obj e from s))
      (show (Chains i.as j.as).obj (op ⦋0⦌) from _)
  refine ⟨fun S S' h => ?_, fun p => ⟨indexedOf p.1 p.2, Prod.ext
    (enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl) ?_⟩⟩
  · have h' : (EnrichedFunctor.comp SSet S (Indexed.fstFunctor D F),
        toNerveApp Indexed.isConstantOnEdges_sndFunctor d.unop.len S) =
      (EnrichedFunctor.comp SSet S' (Indexed.fstFunctor D F),
        toNerveApp Indexed.isConstantOnEdges_sndFunctor d.unop.len S') := h
    exact (key S).trans ((congrArg (fun q => indexedOf q.1 q.2) h').trans (key S').symm)
  · refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    change ((underlying (indexedOf p.1 p.2)).map
      (edgePath ⟨i⟩ ⟨j⟩ (show (ULift.up i : ULift.{v} (Fin _)) ≤ ⟨j⟩ from
        (show i ≤ j from leOfHom f)))).2 =
        (p.2 : ComposableArrows F _).map f
    rw [underlying_map]
    exact congrArg p.2.map (Subsingleton.elim _ _)

instance isIso_indexedComparison : IsIso (indexedComparison D F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun d => (isIso_iff_bijective _).2 (indexedComparison_app_bijective D F d)

end Comparison

variable (q : SimplicialNerve C ⟶ SimplicialNerve D ⊗ nerve F)
  (hq : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
    q.app d S = ((mapOfEnriched G).app d S, toNerveApp hH d.unop.len S))

include hq in
/-- The map given by a pair is the map of coherent nerves of the functor to pairs followed by
the comparison. -/
theorem mapOfEnriched_pairFunctor_comp :
    mapOfEnriched (pairFunctor G H hH) ≫ indexedComparison D F = q := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_)
  refine Eq.trans ?_ (hq d S).symm
  refine Prod.ext ?_ ?_
  · exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
  · refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    let T : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C := S
    change ((underlying (T.comp SSet (pairFunctor G H hH))).map
      (edgePath ⟨i⟩ ⟨j⟩ (show (ULift.up i : ULift.{v} (Fin _)) ≤ ⟨j⟩ from
        (show i ≤ j from leOfHom f)))).2 =
        H.map ((underlying T).map _)
    rw [underlying_comp_map, underlying_pairFunctor_map]
    rfl

include hq in
/-- The square by which the map given by a pair is a base change of a map of coherent nerves. -/
theorem isPullback_pairing :
    IsPullback (𝟙 _) q (mapOfEnriched (pairFunctor G H hH))
      (inv (indexedComparison D F)) :=
  IsPullback.of_horiz_isIso ⟨by
    rw [← mapOfEnriched_pairFunctor_comp G H hH q hq, Category.id_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]⟩

include hH hq in
/-- A pair whose simplicial functor has Kan fibrations on mapping objects gives an inner
fibration. -/
theorem innerFibration_pairing (hG : ∀ X Y : C, Fibration (G.map X Y)) : InnerFibration q :=
  ⟨MorphismProperty.of_isPullback (isPullback_pairing G H hH q hq)
    (innerFibration_mapOfEnriched _ (fibration_pairFunctor_map G H hH hG)).mem⟩

include hH hq in
/-- A morphism strictly coCartesian for a pair gives a coCartesian edge over the product. -/
theorem isCoCartesianEdge_pairing (hG : ∀ X Y : C, Fibration (G.map X Y)) {X Y : C} (e : X ⟶ Y)
    (he : IsStrictlyCoCartesianPair G H e) :
    InfinityCat.IsCoCartesianEdge q ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) :=
  InfinityCat.IsCoCartesianEdge.of_isPullback (isPullback_pairing G H hH q hq)
    (isCoCartesianEdge_mapOfEnriched _ (fibration_pairFunctor_map G H hH hG) e
      (he.rel G H hH))

include hH hq in
/-- A pair with Kan fibrations on mapping objects, in which every pair of morphisms out of the
image of an object lifts to a strictly coCartesian morphism, gives a coCartesian fibration over
the product of the coherent nerve and the nerve. -/
theorem isCoCartesianFibration_pairing (hG : ∀ X Y : C, Fibration (G.map X Y))
    (hlift : ∀ (X : C) (Z : D) (i : F) (φ : G.obj X ⟶ Z) (α : H.obj X ⟶ i),
      ∃ (Y : C) (e : X ⟶ Y) (hG' : G.obj Y = Z) (hH' : H.obj Y = i),
        (underlying G).map e ≫ eqToHom hG' = φ ∧ H.map e ≫ eqToHom hH' = α ∧
          IsStrictlyCoCartesianPair G H e) :
    InfinityCat.IsCoCartesianFibration q := by
  refine InfinityCat.IsCoCartesianFibration.of_isPullback (isPullback_pairing G H hH q hq)
    (isCoCartesianFibration_mapOfEnriched _ (fibration_pairFunctor_map G H hH hG)
      fun X Z φ => ?_)
  obtain ⟨Z, i⟩ := Z
  obtain ⟨Y, e, rfl, rfl, h1, h2, he⟩ := hlift X Z i φ.1 φ.2
  refine ⟨Y, e, rfl, ?_, he.rel G H hH⟩
  exact (Category.comp_id _).trans ((underlying_pairFunctor_map G H hH e).trans
    (Prod.ext ((Category.comp_id _).symm.trans h1) ((Category.comp_id _).symm.trans h2)))

end CoherentNerve
