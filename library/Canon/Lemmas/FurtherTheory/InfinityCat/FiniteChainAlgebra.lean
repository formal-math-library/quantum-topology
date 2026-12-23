import Canon.InfinityCat.PrLModules
import Canon.Lemmas.FurtherTheory.InfinityCat.MarkedTruthModule
import Canon.Lemmas.InfinityCat.SectionEdges

/-!
# Finite chains as commutative algebras among presentable infinity-categories

The nerve of a finite chain with least and greatest element is presentable, and minima of
finitely many elements preserve least upper bounds in each variable, so it is a commutative
algebra among presentable infinity-categories.  A map of finite chains that keeps minima, the
greatest element and least upper bounds gives a map of algebras.

## Main definitions and results

* `FurtherTheory.ChainAlgebra.algebra`: the algebra of a finite chain.
* `FurtherTheory.ChainAlgebra.exists_edge`: the map of algebras of a map of chains.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

noncomputable section

namespace FurtherTheory.ChainAlgebra

variable {L : Type u} [LinearOrder L]

/-- Maps to the nerve of a chain are determined by their values at vertices. -/
theorem hom_ext_vertices {A : SSet.{u}} {f g : A ⟶ nerve L}
    (h : ∀ v : A _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  refine NatTrans.ext (funext fun ⟨d⟩ => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine CategoryTheory.Functor.ext
    (F := ((f.app _ s : (nerve L).obj (op d)) : ComposableArrows L d.len))
    (fun i => ?_) fun i j _ => Subsingleton.elim _ _
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ d i).op s
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ d i).op s
  exact congrArg (fun t : ComposableArrows L 0 => t.obj 0) (hf.symm.trans ((h _).trans hg))

variable [BoundedOrder L] [Fintype L] [Small.{w} L]

variable (L) in
/-- Its nerve is presentable. -/
theorem isPresentable_nerve : InfinityCat.IsPresentable.{w} (nerve L) := by
  refine isPresentable_nerve_of_forall_exists_le (fun S => ?_) fun x S b hne hb hx => ?_
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, isLUB_empty⟩
    · obtain ⟨b, hb, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
      exact ⟨b, hmax, fun c hc => hc hb⟩
  · obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
    exact ⟨y, hy, hx.trans (hb.2 hmax)⟩

variable (L) in
/-- The chain as a presentable infinity-category. -/
def chain : PresentableObj.{w, u} :=
  ⟨nerve L, inferInstance, isPresentable_nerve L⟩

/-- The least of a family of elements. -/
def least {ι : Type} [Fintype ι] : piSSet (fun _ : ι => nerve L) ⟶ nerve L where
  app _ := ↾fun x => Monotone.functor (f := fun t => Finset.univ.inf fun i => (x i).obj t)
    fun _ _ hst => Finset.le_inf fun i _ =>
      (Finset.inf_le (Finset.mem_univ i)).trans (leOfHom ((x i).map (homOfLE hst)))
  naturality _ _ _ := rfl

omit [Fintype L] [Small.{w} L] in
/-- What lies below the least of a family. -/
theorem le_least_iff {ι : Type} [Fintype ι] (x : (piSSet (fun _ : ι => nerve L)) _⦋0⦌) (c : L) :
    c ≤ nerveEquiv (least.app _ x) ↔ ∀ i, c ≤ nerveEquiv (x i) :=
  Finset.le_inf_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

omit [Small.{w} L] in
/-- The least of a family preserves small colimits in each variable. -/
theorem preservesColimitsSeparately_least {ι : Type} [Fintype ι] [DecidableEq ι] :
    PreservesColimitsSeparately.{w} (least (L := L) (ι := ι)) := by
  intro i x
  let r : L := Finset.univ.inf fun q : {i' // i' ≠ i} => nerveEquiv (x q.1 q.2)
  have hg : Monotone fun v : L => v ⊓ r := fun a b h => inf_le_inf_right r h
  have e : piSSetInsert (X := fun _ : ι => nerve L) i x ≫ least = nerveMap hg.functor := by
    refine hom_ext_vertices fun v => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_least_iff _ c).trans (Iff.trans ?_ (show c ≤ nerveEquiv v ∧
      (∀ q : {i' // i' ≠ i}, c ≤ nerveEquiv (x q.1 q.2)) ↔ c ≤ nerveEquiv v ⊓ r from
        (le_inf_iff.trans (and_congr_right' (Finset.le_inf_iff.trans
          ⟨fun h q => h q (Finset.mem_univ q), fun h q _ => h q⟩))).symm))
    have hself := ConcreteCategory.congr_hom (congr_app
      (piSSetInsert_proj_self (X := fun _ : ι => nerve L) i x) (op ⦋0⦌)) v
    have hne : ∀ i' (h : i' ≠ i),
        ((piSSetInsert (X := fun _ : ι => nerve L) i x).app (op ⦋0⦌) v) i' = x i' h :=
      fun i' h => (ConcreteCategory.congr_hom (congr_app
        (piSSetInsert_proj_of_ne (X := fun _ : ι => nerve L) i x h) (op ⦋0⦌)) v).trans
          (InitialVertex.const_app_zero _ _)
    refine ⟨fun h => ⟨(h i).trans_eq (congrArg nerveEquiv hself), fun q =>
      (h q.1).trans_eq (congrArg nerveEquiv (hne q.1 q.2))⟩, fun h i' => ?_⟩
    by_cases hi : i' = i
    · subst hi
      exact h.1.trans_eq (congrArg nerveEquiv hself).symm
    · exact (h.2 ⟨i', hi⟩).trans_eq (congrArg nerveEquiv (hne i' hi)).symm
  rw [e]
  refine OrderedMonoidModule.preservesSmallColimits_nerveMap hg fun S b hb => ?_
  refine ⟨?_, fun c hc => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact inf_le_inf_right r (hb.1 hs)
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · exact le_trans inf_le_left ((isLUB_empty_iff.1 hb) c)
    · obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
      exact le_trans (inf_le_inf_right r (hb.2 hmax)) (hc ⟨y, hy, rfl⟩)

variable (L) in
/-- The families of copies of the chain with the least elements as operations. -/
def functor : FinPtd.{u + 1} ⥤ PresentableFamily.subcategory.{w, u}.Obj where
  obj n := ⟨n.card, fun _ => chain L⟩
  map {m n} f := PrLTensor.familyHom (fun _ => chain L) (fun _ => chain L) f
    (fun j => least (ι := {i // (show Fin m.card → Option (Fin n.card) from f) i = some j}))
    fun _ => preservesColimitsSeparately_least
  map_id n := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_id (PresentableFamily.toCatFamily
        (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n.card, fun _ => chain L⟩)) j).symm)
    refine hom_ext_vertices fun x => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_least_iff x c).trans ⟨fun h => h ⟨j, rfl⟩, ?_⟩
    rintro h ⟨i, hi⟩
    obtain rfl : i = j := Option.some.inj hi
    exact h
  map_comp {l m n} f g := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_comp
        (PrLTensor.familyHom (fun _ => chain.{w} L) (fun _ => chain L)
          (show Fin l.card → Option (Fin m.card) from f) (fun _ => least)
          fun _ => preservesColimitsSeparately_least).1
        (PrLTensor.familyHom (fun _ => chain.{w} L) (fun _ => chain L)
          (show Fin m.card → Option (Fin n.card) from g) (fun _ => least)
          fun _ => preservesColimitsSeparately_least).1 k).symm)
    refine hom_ext_vertices fun x => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_least_iff x c).trans (Iff.trans ?_ (le_least_iff _ c).symm)
    constructor
    · exact fun h p => (le_least_iff _ c).2 fun q =>
        h ⟨q.1, Option.bind_eq_some_iff.2 ⟨p.1, q.2, p.2⟩⟩
    · intro h i
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
      exact (le_least_iff _ c).1 (h ⟨j, hk⟩) ⟨i.1, hj⟩

variable (L) in
/-- The section of the operad given by the least elements. -/
def sectionMap : NFin.{u + 1} ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun x => (x : (nerve FinPtd.{u + 1}).obj d) ⋙ functor.{w} L
     naturality := fun _ _ _ => rfl } :
    NFin.{u + 1} ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

/-- The section lies over pointed finite sets. -/
theorem sectionMap_proj : sectionMap.{w} L ≫ PrLTensor.proj = 𝟙 _ := by
  ext d x
  refine (Conjunction.proj_app d _).trans ?_
  exact (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans rfl

/-- Over an inert map the least elements are strictly coCartesian. -/
theorem isStrictlyCoCartesian_map {m n : FinPtd.{u + 1}} (f : m ⟶ n) (hf : FinPtd.IsInert f) :
    CoherentNerve.IsStrictlyCoCartesian Conjunction.index.{w, u} ((functor.{w} L).map f) := by
  choose s hs _ using fun j => hf j
  have e : (functor.{w} L).map f = FurtherTheory.inertProjection (fun _ => chain L)
      (show Fin m.card → Option (Fin n.card) from f) hf s hs := by
    unfold FurtherTheory.inertProjection
    dsimp only [functor]
    congr 1
    funext j
    refine hom_ext_vertices fun x => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_least_iff x c).trans ⟨fun h => h ⟨s j, hs j⟩, ?_⟩
    rintro hx ⟨i, hi⟩
    obtain rfl : i = s j := (hf j).unique hi (hs j)
    exact hx
  exact e ▸ FurtherTheory.isStrictlyCoCartesian_inertProjection _ _ hf s hs

/-- The section is a map of operads. -/
theorem isOperadMap_sectionMap :
    IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj (sectionMap.{w} L) := by
  refine ⟨sectionMap_proj, fun e he => ⟨?_, ?_⟩⟩
  · have h := ConcreteCategory.congr_hom (congr_app (sectionMap_proj.{w} (L := L)) (op ⦋1⦌)) e
    exact h.symm ▸ he.1
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf : FinPtd.IsInert f := he.1
    have h := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ Conjunction.index
      Conjunction.isConstantOnEdges_index PrLTensor.proj.{w, u} Conjunction.proj_app _
      (isStrictlyCoCartesian_map (L := L) f hf)
    have e' : (sectionMap.{w} L).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((functor.{w} L).map f)) :=
      congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact e'.symm ▸ h

variable (L) in
/-- The commutative algebra of a finite chain. -/
def algebra :
    (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
  sectionVertex (π := PrLTensor.proj.{w, u}) (m := 𝟙 NFin.{u + 1})
    (P := IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u})
    (sectionMap L) sectionMap_proj isOperadMap_sectionMap

/-- Evaluation of a curried map is the map on the vertex. -/
theorem curry_evalVertex {O X Z : SSet.{u}} (G : O ⊗ Z ⟶ X) (a : O _⦋0⦌) :
    MonoidalClosed.curry G ≫ evalVertex X a = lift (SSet.const a) (𝟙 Z) ≫ G := by
  rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp (MonoidalClosed.curry G), ← lift_whiskerLeft_assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

section Edge

variable {L' : Type u} [LinearOrder L'] [BoundedOrder L'] [Fintype L'] [Small.{w} L']
  {φ : L → L'} (hφ : Monotone φ) (hbot : φ ⊥ = ⊥) (htop : φ ⊤ = ⊤)

omit [Small.{w} L] [Fintype L'] [Small.{w} L'] in
include hbot in
/-- A monotone map of finite chains that keeps the least element preserves small colimits. -/
theorem preservesSmallColimits_nerveMap :
    SSet.PreservesSmallColimits.{w} (nerveMap hφ.functor) := by
  refine OrderedMonoidModule.preservesSmallColimits_nerveMap hφ fun S b hb => ?_
  refine ⟨hφ.mem_upperBounds_image hb.1, fun c hc => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [eq_bot_iff.2 ((isLUB_empty_iff.1 hb) ⊥), hbot]
    exact bot_le
  · obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
    exact (hφ (hb.2 hmax)).trans (hc ⟨y, hy, rfl⟩)

/-- The monotone map as a transformation of families. -/
def transformation : functor.{w} L ⟶ functor.{w} L' where
  app n := PrLTensor.familyHom (fun _ => chain L) (fun _ => chain L') some
    (fun j => piSSetProj (X := fun _ : {i : Fin n.card // some i = some j} => nerve L) ⟨j, rfl⟩ ≫
      nerveMap hφ.functor)
    fun j i x => by
      obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some.inj i.2)
      exact ((congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap hφ.functor) (piSSetInsert_proj_self _ x)).trans
          (Category.id_comp _))))).mpr (preservesSmallColimits_nerveMap hφ hbot)
  naturality m n f := by
    refine Subtype.ext
      (CatFamily.mapObj_ext (funext fun i => Option.bind_fun_some _) fun k c g z => ?_)
    refine CategoryTheory.Functor.ext (fun t => ?_) fun _ _ _ => Subsingleton.elim _ _
    let f' : Fin m.card → Option (Fin n.card) := f
    let i₀ : Fin n.card := k
    have hbind : ∀ i, ((some : Fin m.card → Option (Fin m.card)) i).bind f' = f' i := fun _ => rfl
    refine Eq.trans ?_ ((Finset.apply_inf_eq_inf_comp φ (fun a b => hφ.map_inf a b) htop
      (s := (Finset.univ : Finset {i : Fin m.card // f' i = some i₀}))
      (f := fun q => (z ⟨q.1, (hbind q.1).trans q.2⟩).obj t)).trans ?_)
    · rfl
    · rfl

/-- The monotone map as a functor out of the interval. -/
def interval : Fin 2 × FinPtd.{u + 1} ⥤ PresentableFamily.subcategory.{w, u}.Obj :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (transformation hφ hbot htop))

/-- It lies over pointed finite sets. -/
theorem interval_index :
    interval.{w} hφ hbot htop ⋙ Conjunction.index = CategoryTheory.Prod.snd _ _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · obtain ⟨a, n⟩ := x
    fin_cases a <;> rfl
  · obtain ⟨a, n⟩ := x
    obtain ⟨b, m⟩ := y
    obtain ⟨g, f⟩ := f
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd (leOfHom g) (show ¬ ((1 : Fin 2) ≤ 0) by decide)
      | exact funext fun i => (Option.bind_fun_some _).symm

/-- The transformation of the sections of the two algebras. -/
def homotopy : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun x =>
        Functor.prod' ((stdSimplex.objEquiv x.2).toOrderHom.monotone.functor)
          (x.1 : (nerve FinPtd.{u + 1}).obj d) ⋙ interval hφ hbot htop
     naturality := fun _ _ _ => rfl } :
    NFin.{u + 1} ⊗ Δ[1] ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

/-- It lies over pointed finite sets. -/
theorem homotopy_proj : homotopy.{w} hφ hbot htop ≫ PrLTensor.proj = fst _ _ ≫ 𝟙 _ := by
  ext d x
  refine (Conjunction.proj_app d _).trans ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans ?_
  exact congrArg (Functor.prod' ((stdSimplex.objEquiv x.2).toOrderHom.monotone.functor)
    (x.1 : (nerve FinPtd.{u + 1}).obj d) ⋙ ·) (interval_index hφ hbot htop)

/-- It starts at the algebra of the first chain. -/
theorem ι₀_homotopy : ι₀ ≫ homotopy.{w} hφ hbot htop = sectionMap L := by
  ext d x
  refine congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app d) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j f => ?_)
  refine (Category.id_comp _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- It ends at the algebra of the second chain. -/
theorem ι₁_homotopy : ι₁ ≫ homotopy.{w} hφ hbot htop = sectionMap L' := by
  ext d x
  refine congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app d) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j f => ?_)
  refine (Category.id_comp _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The category of the algebra of a chain is the first power of its nerve. -/
theorem category_eq (K : Type u) [LinearOrder K] [BoundedOrder K] [Fintype K] [Small.{w} K] :
    PrLTensor.moduleCategory (algebra.{w} K) (regularModule PrLTensor.proj (algebra.{w} K)) =
      piSSet fun _ : Fin 1 => nerve K := by
  have e : algebraSection PrLTensor.proj.{w, u} (algebra.{w} K) = sectionMap K :=
    homVertexEquiv_symm_sectionVertex _ _ _
  change
    (CatInfty.obj ((PrLTensor.algebraDiagram (algebra.{w} K)).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj = _
  rw [PrLTensor.algebraDiagram, e]
  rfl

/-- The object of an element of a chain. -/
def object {K : Type u} [LinearOrder K] [BoundedOrder K] [Fintype K] [Small.{w} K] (a : K) :
    (PrLTensor.moduleCategory (algebra.{w} K)
      (regularModule PrLTensor.proj (algebra.{w} K))) _⦋0⦌ :=
  (eqToHom (category_eq.{w} K).symm).app (op ⦋0⦌) fun _ => nerveEquiv.symm a

omit [BoundedOrder L] [Fintype L] [Small.{w} L] in
/-- A vertex read through an equality is a copy of itself. -/
theorem eqToHom_app_heq {X Y : SSet.{u}} (e : X = Y) (v : X _⦋0⦌) :
    HEq ((eqToHom e).app (op ⦋0⦌) v) v := by
  subst e
  rfl

include hφ hbot htop in
/-- A monotone map of finite chains that keeps the ends gives a map of algebras whose functor
takes the object of each element to that of its image. -/
theorem exists_edge_algebraFunctor :
    ∃ h : Edge (algebra.{w} L) (algebra.{w} L'),
      ∀ a, (PrLTensor.algebraFunctor h).app (op ⦋0⦌) (object a) = object (φ a) := by
  obtain ⟨h, hh⟩ := exists_sectionEdge (π := PrLTensor.proj.{w, u}) (m := 𝟙 NFin.{u + 1})
    (P := IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u}) (x := algebra.{w} L)
    (y := algebra.{w} L') (homotopy hφ hbot htop) (homotopy_proj hφ hbot htop)
    ((ι₀_homotopy hφ hbot htop).trans (homVertexEquiv_symm_sectionVertex _ _ _).symm)
    ((ι₁_homotopy hφ hbot htop).trans (homVertexEquiv_symm_sectionVertex _ _ _).symm)
  refine ⟨h, fun a => ?_⟩
  let τ := (transformation hφ hbot htop).app (FinPtd.of 1)
  let e : CatInftyTimes.{u} _⦋1⦌ := PrLTensor.inclusion.app _
    ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _
      (ComposableArrows.mk₁ τ))
  have hι : ((InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u}).ι).app _ h.edge =
      SSet.yonedaEquiv (MonoidalClosed.curry (homotopy hφ hbot htop)) := by
    rw [← hh]
    change _ = SSet.yonedaEquiv (MonoidalClosed.curry (MonoidalClosed.uncurry _))
    rw [MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hev : (evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1)).app (op ⦋1⦌)
      (((InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u}).ι).app _ h.edge) =
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ τ) := by
    refine (congrArg _ hι).trans ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (curry_evalVertex (homotopy hφ hbot htop) _)).trans ?_))
    refine congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _) ?_
    exact ComposableArrows.ext₁ rfl rfl
      ((congrArg (τ ≫ ·) ((functor.{w} L').map_id _)).trans
        ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have he : (h.map PrLTensor.forgetAlgebra).edge = CatInftyTimes.product.app (op ⦋1⦌) e :=
    congrArg (fun z => CatInftyTimes.product.app (op ⦋1⦌) (PrLTensor.inclusion.app (op ⦋1⦌) z)) hev
  have hf : ((CoherentNerve.underlying e).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) = τ.1 :=
    (CoherentNerve.underlying_comp_map _ _ _).trans
      ((congrArg (CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion).map
        (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans rfl)
  have key : ∀ y, HEq y ((fun _ => nerveEquiv.symm a) : (piSSet fun _ : Fin 1 => nerve L) _⦋0⦌) →
      HEq ((CatInfty.functor (h.map PrLTensor.forgetAlgebra)).hom.app (op ⦋0⦌) y)
        ((fun _ => nerveEquiv.symm (φ a)) : (piSSet fun _ : Fin 1 => nerve L') _⦋0⦌) := by
    intro y hy
    have key' : ∀ {P P' Q Q' : SSet.QCat.{u}} (h₀ : P = P') (G : P' ⟶ Q') (h₁ : Q' = Q)
        (y : P.obj _⦋0⦌) {T T' : Type u} {v : T} {t : T'}, HEq y v →
          (∀ z' : P'.obj _⦋0⦌, HEq z' v → HEq (G.hom.app (op ⦋0⦌) z') t) →
          HEq ((eqToHom h₀ ≫ G ≫ eqToHom h₁).hom.app (op ⦋0⦌) y) t := by
      intro P P' Q Q' h₀ G h₁ y T T' v t hy hG
      subst h₀ h₁
      rw [eqToHom_refl, eqToHom_refl]
      erw [Category.id_comp, Category.comp_id]
      exact hG y hy
    unfold CatInfty.functor
    refine key' _ _ _ y hy ?_
    rw [he]
    intro z' hz
    obtain rfl := eq_of_heq hz
    refine heq_of_eq ?_
    rw [CatInftyTimes.mapOf_product]
    refine (congrArg (fun F => (CatFamily.productHom F).app (op ⦋0⦌)
      (fun _ => nerveEquiv.symm a)) hf).trans ?_
    funext j
    exact ComposableArrows.ext₀ rfl
  unfold PrLTensor.algebraFunctor
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine eq_of_heq ((eqToHom_app_heq _ _).trans ((key _ ?_).trans
    (eqToHom_app_heq (category_eq.{w} L').symm _).symm))
  exact (eqToHom_app_heq _ _).trans (eqToHom_app_heq _ _)

end Edge

end FurtherTheory.ChainAlgebra
