import Canon.Lemmas.InfinityCat.CoherentBottomAction
import Canon.Lemmas.InfinityCat.CoherentHomotopyCoCartesian
import Canon.Lemmas.InfinityCat.CoherentUniversalMorphisms
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal morphisms to a simplicial functor are universal arrows

Let `G` be a simplicial functor and `η : Y ⟶ G X` a morphism such that applying `G` and composing
with `η` is bijective on all simplices of mapping objects.  A coherent diagram under `Y` whose
other values come from the source of `G` is then the composite with `η` of the image of exactly one
coherent diagram under `X`.  So the edge of `η` is a universal arrow to the functor of coherent
nerves that `G` gives.

## Main results

* `CoherentNerve.IsUniversalHom.nerveMap`: the coherent diagrams under `X`.
* `CoherentNerve.IsUniversalHom.isUniversalArrow`: the edge of `η` is a universal arrow.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet

noncomputable section

namespace CoherentNerve

variable {A B : Type u} [Category.{v} A] [SimplicialCategory A] [Category.{v} B]
  [SimplicialCategory B] {G : EnrichedFunctor SSet.{v} A B} {Y : B} {X : A} {η : Y ⟶ G.obj X}

namespace IsUniversalHom

variable (hη : IsUniversalHom G η) {Z : A} {d : SimplexCategoryᵒᵖ}

/-- The simplex of maps out of `X` that a simplex of maps out of `Y` corresponds to. -/
def transpose (s : (sHom Y (G.obj Z)).obj d) : (sHom X Z).obj d :=
  (Equiv.ofBijective _ (hη Z d)).symm s

theorem comp_transpose (s : (sHom Y (G.obj Z)).obj d) :
    sComp (constSimplex η d) ((G.map X Z).app d (hη.transpose s)) = s :=
  (Equiv.ofBijective _ (hη Z d)).apply_symm_apply s

theorem transpose_eq {s : (sHom Y (G.obj Z)).obj d} {t : (sHom X Z).obj d}
    (h : sComp (constSimplex η d) ((G.map X Z).app d t) = s) : hη.transpose s = t :=
  (Equiv.symm_apply_eq _).2 h.symm

theorem transpose_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (sHom Y (G.obj Z)).obj d) :
    hη.transpose ((sHom Y (G.obj Z)).map θ s) = (sHom X Z).map θ (hη.transpose s) := by
  refine hη.transpose_eq ?_
  rw [NatTrans.naturality_apply, ← map_constSimplex η θ, ← sComp_map, comp_transpose]

theorem transpose_sComp {Z' : A} (s : (sHom Y (G.obj Z)).obj d) (t : (sHom Z Z').obj d) :
    hη.transpose (sComp s ((G.map Z Z').app d t)) = sComp (hη.transpose s) t := by
  refine hη.transpose_eq ?_
  rw [map_app_sComp, ← sComp_assoc, comp_transpose]

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

/-- The functor `F` is constant at `Y` on the part marked `0` and the image of `U` on the part
marked `1`. -/
structure IsLiftedAbove (G : EnrichedFunctor SSet.{v} A B) (Y : B)
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) B)
    (U : EnrichedFunctor SSet.{v} (SimplicialThickening J) A) (t : J →o Fin 2) : Prop where
  bot : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), t a = 0 → t b = 0 →
    (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d v⟩ : Σ P Q : B, (sHom P Q).obj d) =
      ⟨Y, Y, sId Y d⟩
  top : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), t a = 1 → t b = 1 →
    (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d v⟩ : Σ P Q : B, (sHom P Q).obj d) =
      ⟨G.obj (U.obj ⟨a⟩), G.obj (U.obj ⟨b⟩),
        (G.map _ _).app d ((U.map ⟨a⟩ ⟨b⟩).app d v)⟩

variable {F : EnrichedFunctor SSet.{v} (SimplicialThickening J) B}
  {U : EnrichedFunctor SSet.{v} (SimplicialThickening J) A} {t : J →o Fin 2}

theorem IsLiftedAbove.obj_bot (h : IsLiftedAbove G Y F U t) {a : J} (ha : t a = 0) :
    F.obj ⟨a⟩ = Y :=
  congrArg Sigma.fst (h.bot a a (op ⦋0⦌) (Chains.id a _) ha ha)

theorem IsLiftedAbove.obj_top (h : IsLiftedAbove G Y F U t) {a : J} (ha : t a = 1) :
    F.obj ⟨a⟩ = G.obj (U.obj ⟨a⟩) :=
  congrArg Sigma.fst (h.top a a (op ⦋0⦌) (Chains.id a _) ha ha)

/-- The values of the functor between the two parts. -/
def IsLiftedAbove.leg (h : IsLiftedAbove G Y F U t) {a b : J} (ha : t a = 0) (hb : t b = 1)
    {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) : (sHom Y (G.obj (U.obj ⟨b⟩))).obj d :=
  sCast (h.obj_bot ha) (h.obj_top hb) ((F.map ⟨a⟩ ⟨b⟩).app d v)

/-- The coherent diagram with the bottom `X`. -/
def diagram (h : IsLiftedAbove G Y F U t) :
    Diagram fun a => BottomTransfer.bottomObj X (t a) (U.obj ⟨a⟩) where
  app a b d v := (BottomTransfer.self X).bottomApp (t a) (t b)
    (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
    (fun ha hb _ => hη.transpose (h.leg ha hb v)) (fun _ _ => (U.map ⟨a⟩ ⟨b⟩).app d v)
  app_map a b d d' θ v := by
    refine (BottomTransfer.self X).bottomApp_map (t a) (t b) _ θ _ _ _ _ (fun ha hb i => ?_)
      fun _ _ => NatTrans.naturality_apply (U.map ⟨a⟩ ⟨b⟩) θ v
    rw [← transpose_map, IsLiftedAbove.leg, IsLiftedAbove.leg, sCast_map]
    exact congrArg _ (congrArg _ (NatTrans.naturality_apply (F.map ⟨a⟩ ⟨b⟩) θ v))
  app_id a d := (BottomTransfer.self X).bottomApp_id _ _ _ fun _ _ => map_app_id _ _ _
  app_comp a c b d v w := by
    refine (BottomTransfer.self X).bottomApp_comp _ _ _
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      (t.monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)))
      _ _ _ _ _ _ (fun ha hc hb i => ?_) (fun ha hc hb i => ?_) fun _ _ _ => map_app_comp _ _ _
    · refine congrArg hη.transpose ?_
      unfold IsLiftedAbove.leg
      rw [map_app_comp, ← sComp_sCast _ (h.obj_bot hc),
        sCast_eq_of_sigma_eq (h.obj_bot ha) (h.obj_bot hc) rfl rfl _ _ (h.bot a c d v ha hc)]
      exact sId_comp _
    · refine Eq.trans (congrArg hη.transpose ?_) (hη.transpose_sComp _ _)
      unfold IsLiftedAbove.leg
      rw [map_app_comp, ← sComp_sCast _ (h.obj_top hc),
        sCast_eq_of_sigma_eq (h.obj_top hc) (h.obj_top hb) rfl rfl _ _ (h.top c b d w hc hb)]
      rfl

/-- The simplicial functor with the bottom `X`. -/
def functor (h : IsLiftedAbove G Y F U t) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) A :=
  (hη.diagram h).toFunctor

theorem functor_comap (h : IsLiftedAbove G Y F U t) (f : K →o J)
    (h' : IsLiftedAbove G Y ((SimplicialThickening.functor f).comp SSet F)
      ((SimplicialThickening.functor f).comp SSet U) (t.comp f)) :
    hη.functor h' = (SimplicialThickening.functor f).comp SSet (hη.functor h) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun P Q => ?_)
  refine (Category.comp_id _).trans ?_
  rfl

/-! ### Maps to the coherent nerves -/

variable {L L' : SSet.{max u v}}

/-- The map `g` is constant at `Y` over `0` and the image of `u` over `1`. -/
structure IsLiftOver (G : EnrichedFunctor SSet.{v} A B) (Y : B) (g : L ⟶ SimplicialNerve B)
    (u : L ⟶ SimplicialNerve A) (τ : L ⟶ Δ[1]) : Prop where
  bot : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 0) →
    g.app d x = (SimplicialNerve B).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf Y)
  top : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 1) →
    g.app d x = (u ≫ mapOfEnriched G).app d x

variable {g : L ⟶ SimplicialNerve B} {u : L ⟶ SimplicialNerve A} {τ : L ⟶ Δ[1]}

theorem IsLiftOver.isLiftedAbove (h : IsLiftOver G Y g u τ) (x : L.obj d) :
    IsLiftedAbove G Y (g.app d x) (u.app d x) (thr τ x) :=
  ⟨fun a b d' v _ hb => BottomTransfer.sigma_of_bot h.bot x a b d' v hb,
    fun a b d' v ha _ => BottomTransfer.sigma_of_top h.top x a b d' v ha⟩

/-- The map to the nerve of `A` with the bottom `X`. -/
def nerveMap (h : IsLiftOver G Y g u τ) : L ⟶ SimplicialNerve A where
  app d := ↾fun x => hη.functor (h.isLiftedAbove x)
  naturality d d' θ := by
    ext x
    have key : ∀ (F' : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) B)
        (U' : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) A)
        (t' : ULift.{v} (Fin (d'.unop.len + 1)) →o Fin 2) (p : IsLiftedAbove G Y F' U' t'),
        F' = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet (g.app d x) →
        U' = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet (u.app d x) →
        t' = (thr τ x).comp θ.unop.toOrderHom.uliftMap →
        hη.functor p = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
          (hη.functor (h.isLiftedAbove x)) := by
      rintro F' U' t' p rfl rfl rfl
      exact hη.functor_comap (h.isLiftedAbove x) _ p
    exact key _ _ _ _ (NatTrans.naturality_apply g θ x) (NatTrans.naturality_apply u θ x)
      (thr_map τ θ x)

theorem nerveMap_sigma (h : IsLiftOver G Y g u τ) (x : L.obj d)
    (a b : ULift.{v} (Fin (d.unop.len + 1))) (hab : thr τ x a ≤ thr τ x b)
    {d' : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d') :
    (⟨((hη.nerveMap h).app d x).obj ⟨a⟩, ((hη.nerveMap h).app d x).obj ⟨b⟩,
      (((hη.nerveMap h).app d x).map ⟨a⟩ ⟨b⟩).app d' v⟩ : Σ P Q : A, (sHom P Q).obj d') =
      ⟨_, _, (BottomTransfer.self X).bottomApp (thr τ x a) (thr τ x b) hab
        (fun ha hb _ => hη.transpose ((h.isLiftedAbove x).leg ha hb v))
        (fun _ _ => ((u.app d x).map ⟨a⟩ ⟨b⟩).app d' v)⟩ :=
  rfl

/-- The map with the bottom `X` is constant at `X` over `0`. -/
theorem nerveMap_app_of_zero (h : IsLiftOver G Y g u τ) (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 0) :
    (hη.nerveMap h).app d x =
      (SimplicialNerve A).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf X) := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (hη.nerveMap_sigma h x i j ((thr τ x).monotone (SimplicialThickening.Path.le
    ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  refine ((BottomTransfer.self X).sigma_bottomApp_zero (hx _) (hx _) _ _ _).trans ?_
  exact (vertexOf_sigma X _ _
    (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm

/-- The map with the bottom `X` is the given one over `1`. -/
theorem nerveMap_app_of_one (h : IsLiftOver G Y g u τ) (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 1) : (hη.nerveMap h).app d x = u.app d x := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (hη.nerveMap_sigma h x i j ((thr τ x).monotone (SimplicialThickening.Path.le
    ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  exact (BottomTransfer.self X).sigma_bottomApp_one (hx _) (hx _) _ _ _

/-- Precomposition with a morphism, on families of one member. -/
def _root_.CoherentNerve.BottomTransfer.precomp {W m : B} (ξ : W ⟶ m) :
    BottomTransfer (fun _ : PUnit.{1} => m) W where
  map s := sComp (constSimplex ξ _) (s ⟨⟩)
  map_map θ s := by rw [sComp_map, map_constSimplex]
  map_sComp s t := (sComp_assoc _ _ _).symm

/-- The image of the map with the bottom `X`. -/
theorem isConstantAtZero_nerveMap (h : IsLiftOver G Y g u τ) :
    BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => G.obj X) ⟨⟩
      (fun _ => hη.nerveMap h ≫ mapOfEnriched G) τ :=
  ⟨fun _ d x hx => (congrArg ((mapOfEnriched G).app d) (hη.nerveMap_app_of_zero h x hx)).trans
    ((NatTrans.naturality_apply (mapOfEnriched G) _ _).trans
      (congrArg _ (eq_vertexOf_obj ((mapOfEnriched G).app _ (vertexOf X))))), fun _ _ _ _ => rfl⟩

/-- Applying the functor and precomposing with the universal morphism gives back the map. -/
theorem precomp_nerveMap (h : IsLiftOver G Y g u τ) :
    (BottomTransfer.precomp η).nerveMap (hη.isConstantAtZero_nerveMap h) = g := by
  refine BottomTransfer.nerveMap_eq _ _ _ h.bot (fun d x hx => ?_) fun d x a b ha hb d' v => ?_
  · exact (congrArg ((mapOfEnriched G).app d) (hη.nerveMap_app_of_one h x hx)).trans
      (h.top d x hx).symm
  · have hsc : ∀ {Q Q' : B} {z : (sHom (G.obj X) Q).obj d'} {z' : (sHom (G.obj X) Q').obj d'},
        (⟨G.obj X, Q, z⟩ : Σ P Q : B, (sHom P Q).obj d') = ⟨G.obj X, Q', z'⟩ →
          (⟨Y, Q, sComp (constSimplex η d') z⟩ : Σ P Q : B, (sHom P Q).obj d') =
            ⟨Y, Q', sComp (constSimplex η d') z'⟩ := by
      intro Q Q' z z' h
      obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
      rw [eq_of_heq h]
    have hK := (hη.nerveMap_sigma h x a b (ha ▸ Fin.zero_le _) v).trans
      ((BottomTransfer.self X).sigma_bottomApp_zero_one ha hb _ _ _)
    refine (hsc ((mk_sCast _ _ _).trans (congrArg (fun t : Σ P Q : A, (sHom P Q).obj d' =>
      (⟨G.obj t.1, G.obj t.2.1, (G.map _ _).app d' t.2.2⟩ : Σ P Q : B, (sHom P Q).obj d'))
        hK))).trans ?_
    exact (congrArg (fun z => (⟨Y, _, z⟩ : Σ P Q : B, (sHom P Q).obj d'))
      (hη.comp_transpose _)).trans (mk_sCast _ _ _)

/-- The map with the bottom `X` commutes with maps into its source. -/
theorem _root_.CoherentNerve.IsUniversalHom.IsLiftOver.comp (h : IsLiftOver G Y g u τ)
    (f : L' ⟶ L) : IsLiftOver G Y (f ≫ g) (f ≫ u) (f ≫ τ) :=
  ⟨fun d x hx => h.bot d (f.app d x) hx, fun d x hx => h.top d (f.app d x) hx⟩

theorem comp_nerveMap (h : IsLiftOver G Y g u τ) (f : L' ⟶ L) :
    f ≫ hη.nerveMap h = hη.nerveMap (h.comp f) :=
  rfl

/-- The value of the edge of a morphism at a chain from `0` to `1`. -/
theorem _root_.CoherentNerve.sigma_edge_ofNerve {W m : B} (ξ : W ⟶ m) {T : SSet.{max u v}}
    {d : SimplexCategoryᵒᵖ} (x : (T ⊗ Δ[1] : SSet.{max u v}).obj d)
    (a b : ULift.{v} (Fin (d.unop.len + 1))) (ha : thr (snd T Δ[1]) x a = 0)
    (hb : thr (snd T Δ[1]) x b = 1) {d' : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d')
    (F : (SimplicialNerve B).obj d)
    (hF : F = (snd T Δ[1] ≫ SSet.yonedaEquiv.symm
      ((ofNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁ ξ))).app d x) :
    (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d' v⟩ : Σ P Q : B, (sHom P Q).obj d') =
      ⟨W, m, constSimplex ξ d'⟩ := by
  subst hF
  have key : ∀ (i j : Fin 2) (hij : i ≤ j), i = 0 → j = 1 →
      (⟨(ComposableArrows.mk₁ ξ).obj i, (ComposableArrows.mk₁ ξ).obj j,
        constSimplex ((ComposableArrows.mk₁ ξ).map (homOfLE hij)) d'⟩ :
          Σ P Q : B, (sHom P Q).obj d') = ⟨W, m, constSimplex ξ d'⟩ := by
    rintro _ _ _ rfl rfl
    rfl
  exact key (thr (snd T Δ[1]) x a) (thr (snd T Δ[1]) x b)
    ((thr (snd T Δ[1]) x).monotone (SimplicialThickening.Path.le (v.obj 0))) ha hb

theorem transpose_constSimplex (d : SimplexCategoryᵒᵖ) :
    hη.transpose (constSimplex η d) = sId X d :=
  hη.transpose_eq ((congrArg (sComp _)
    (congrArg (fun φ => φ.app d PUnit.unit) (G.map_id X))).trans (sComp_id _))

/-- The family of the universal morphism corresponds to the constant one. -/
theorem nerveMap_edge {T : SSet.{max u v}} {g : T ⊗ Δ[1] ⟶ SimplicialNerve B}
    {u : T ⊗ Δ[1] ⟶ SimplicialNerve A} {τ : T ⊗ Δ[1] ⟶ Δ[1]} (h : IsLiftOver G Y g u τ)
    (hτ : τ = snd T Δ[1])
    (hg : g = snd T Δ[1] ≫ SSet.yonedaEquiv.symm
      ((ofNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁ η)))
    (hu : u = SSet.const (vertexOf X)) : hη.nerveMap h = SSet.const (vertexOf X) := by
  subst hτ hg hu
  ext d x
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' v => ?_
  have hab : thr (snd T Δ[1]) x a ≤ thr (snd T Δ[1]) x b :=
    (thr (snd T Δ[1]) x).monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0))
  have hc := vertexOf_sigma X _ _
    (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap v)
  refine (hη.nerveMap_sigma h x a b hab v).trans (Eq.trans ?_ hc.symm)
  rcases Fin.exists_fin_two.1 ⟨thr (snd T Δ[1]) x b, rfl⟩ with hb | hb
  · exact (BottomTransfer.self X).sigma_bottomApp_zero (le_antisymm (hb ▸ hab) (Fin.zero_le _)) hb
      _ _ _
  · rcases Fin.exists_fin_two.1 ⟨thr (snd T Δ[1]) x a, rfl⟩ with ha | ha
    · refine ((BottomTransfer.self X).sigma_bottomApp_zero_one ha hb _ _ _).trans ?_
      refine congrArg (fun z => (⟨X, X, z⟩ : Σ P Q : A, (sHom P Q).obj d'))
        ((congrArg hη.transpose ?_).trans (hη.transpose_constSimplex d'))
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj ((mk_sCast _ _ _).trans
        (sigma_edge_ofNerve η x a b ha hb v _ rfl))).2)).2
    · exact ((BottomTransfer.self X).sigma_bottomApp_one ha hb _ _ _).trans hc

section UnderObjects

open InfinityCat

variable {T T' : SSet.{max u v}}

/-- The family of arrows of a map to the objects under `Y` along the functor. -/
theorem isLiftOver_homotopy (f : T ⟶ underObjects (mapOfEnriched G) (vertexOf Y)) :
    IsLiftOver G Y (underObjects.homotopy f) (fst T Δ[1] ≫ f ≫ underObjects.base _ _)
      (snd T Δ[1]) := by
  refine ⟨fun d x hx => ?_, fun d x hx => ?_⟩
  · rw [eq_ι₀_app_of_forall_eq_zero x fun l => hx ⟨l⟩]
    exact congrArg (fun φ : T ⟶ SimplicialNerve B => φ.app d x.1)
      (underObjects.homotopy_ends f).1
  · rw [eq_ι₁_app_of_forall_eq_one x fun l => hx ⟨l⟩]
    exact congrArg (fun φ : T ⟶ SimplicialNerve B => φ.app d x.1)
      (underObjects.homotopy_ends f).2

/-- The map to the objects under `X` that a map to the objects under `Y` along the functor
corresponds to. -/
def toUnder (f : T ⟶ underObjects (mapOfEnriched G) (vertexOf Y)) :
    T ⟶ underObjects (𝟙 (SimplicialNerve A)) (vertexOf X) :=
  underObjects.mk (f ≫ underObjects.base _ _) (hη.nerveMap (isLiftOver_homotopy f))
    (by
      ext d x
      exact hη.nerveMap_app_of_zero (isLiftOver_homotopy f) (ι₀.app d x) fun _ => rfl)
    (by
      ext d x
      exact hη.nerveMap_app_of_one (isLiftOver_homotopy f) (ι₁.app d x) fun _ => rfl)

variable [∀ P Q : A, KanComplex (sHom P Q)] [∀ P Q : B, KanComplex (sHom P Q)]

include hη in
/-- **The edge of a universal morphism is a universal arrow.** -/
theorem isUniversalArrow (e : SSet.Edge (vertexOf Y) ((mapOfEnriched G).app _ (vertexOf X)))
    (he : e.edge = (ofNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁ η)) :
    IsUniversalArrow (mapOfEnriched G) e := by
  have : Quasicategory (SimplicialNerve A) := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve B) := CoherentNerve.quasicategory_simplicialNerve
  refine underObjects.isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  obtain ⟨ρ, hρ⟩ := underObjects.isStronglyInitial_mk_const (vertexOf X) n (hη.toUnder σ) (by
    let i := SSet.yonedaEquiv.symm (boundaryVertex n 0)
    have hi : i ≫ σ = underObjects.mk (SSet.const (vertexOf X))
        (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (ι₀_snd_edge e _)
        ((ι₁_snd_edge e _).trans (const_comp _ _).symm) :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hσ]
        rfl)
    have hv : (hη.toUnder σ).app _ (boundaryVertex n 0) = SSet.yonedaEquiv (i ≫ hη.toUnder σ) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hv]
    refine congrArg _ (underObjects.hom_ext ?_ ?_)
    · rw [Category.assoc, toUnder, underObjects.mk_base, underObjects.mk_base, ← Category.assoc,
        hi, underObjects.mk_base]
    · rw [underObjects.homotopy_comp, toUnder, underObjects.homotopy_mk, underObjects.homotopy_mk]
      refine (hη.comp_nerveMap _ _).trans (hη.nerveMap_edge _ (whiskerRight_snd _ _) ?_ ?_)
      · rw [← underObjects.homotopy_comp, hi, underObjects.homotopy_mk, he]
      · rw [whiskerRight_fst_assoc, ← Category.assoc i, hi, underObjects.mk_base, comp_const])
  have hc : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => G.obj X) ⟨⟩
      (fun _ => underObjects.homotopy ρ ≫ mapOfEnriched G) (snd _ Δ[1]) := by
    refine ⟨fun _ d x hx => ?_, fun _ _ _ _ => rfl⟩
    rw [eq_ι₀_app_of_forall_eq_zero x fun l => hx ⟨l⟩]
    refine (congrArg (fun φ : Δ[n + 1] ⟶ SimplicialNerve A => (mapOfEnriched G).app d (φ.app d x.1))
      (underObjects.homotopy_ends ρ).1).trans ?_
    exact (NatTrans.naturality_apply (mapOfEnriched G) _ _).trans
      (congrArg _ (eq_vertexOf_obj ((mapOfEnriched G).app _ (vertexOf X))))
  refine ⟨underObjects.mk (ρ ≫ underObjects.base _ _) ((BottomTransfer.precomp η).nerveMap hc)
    ?_ ?_, underObjects.hom_ext ?_ ?_⟩
  · ext d x
    exact (BottomTransfer.precomp η).nerveMap_app_of_zero hc (ι₀.app d x) fun _ => rfl
  · ext d x
    refine ((BottomTransfer.precomp η).nerveMap_app_of_one hc (ι₁.app d x) fun _ => rfl).trans ?_
    exact congrArg (fun φ : Δ[n + 1] ⟶ SimplicialNerve A => (mapOfEnriched G).app d (φ.app d x))
      (underObjects.homotopy_ends ρ).2
  · rw [Category.assoc, underObjects.mk_base, ← Category.assoc, hρ, toUnder, underObjects.mk_base]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk]
    have key : ∀ (K : (∂Δ[n + 1] : SSet.{max u v}) ⊗ Δ[1] ⟶ SimplicialNerve A) (τ : _ ⟶ Δ[1])
        (hK : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => G.obj X) ⟨⟩
          (fun _ => K ≫ mapOfEnriched G) τ),
        K = hη.nerveMap (isLiftOver_homotopy σ) → τ = snd _ Δ[1] →
          (BottomTransfer.precomp η).nerveMap hK = underObjects.homotopy σ := by
      rintro _ _ hK rfl rfl
      exact hη.precomp_nerveMap _
    refine key ((∂Δ[n + 1].ι ▷ Δ[1]) ≫ underObjects.homotopy ρ) _ (hc.comp _) ?_
      (whiskerRight_snd _ _)
    rw [← underObjects.homotopy_comp, hρ, toUnder, underObjects.homotopy_mk]

end UnderObjects

end IsUniversalHom

end CoherentNerve
