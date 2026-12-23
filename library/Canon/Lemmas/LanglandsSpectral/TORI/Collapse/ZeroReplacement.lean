import Canon.Lemmas.DerivedGeometry.DG.ZeroTuples

/-!
# Replacing the first tuples of a simplex by zero modules

In a simplex of tuples of modules whose maps of positions have a position over every position of
their ends, the tuples at the vertices up to some level can be replaced by zero modules, the maps
out of them by zero maps.  This is a homotopy, over the algebras and positions, from the zero
modules to the simplices themselves.

## Main definitions and results

* `LanglandsSpectral.coveredSimplices`: the simplices with a position over every position;
* `LanglandsSpectral.zeroReplacement`: the homotopy, with `zeroReplacement_proj`,
  `ι₀_zeroReplacement`, `ι₁_zeroReplacement` and `zeroReplacement_zeroTuples`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- A multilinear map vanishes on a tuple with a zero member among its inputs. -/
theorem multilinearMap_eq_zero {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ}
    {M : Fin p → DGModule A} {S : Finset (Fin p)} {N : DGModule B}
    (g : MultilinearMap φ M S N) {a : Fin p} (ha : a ∈ S) (y : ∀ b, (M b).Homog)
    (h : (y a).val = 0) : g.toFun y = 0 := by
  refine Eq.trans (g.congr' fun b _ => ?_) (map_zero (g.inSlot ha y (y a).degree))
  obtain rfl | hb := eq_or_ne b a
  · simp only [DGModule.slot, Function.update_self]
    exact DGModule.Homog.ext rfl h
  · simp only [DGModule.slot, Function.update_of_ne hb]

/-- The map of tuples of modules that is zero at every position. -/
def zeroHom {W Z : ModuleTuple.{u} k} (χ : W.alg ⟶ Z.alg) (α : W.index ⟶ Z.index) :
    W ⟶ Z where
  algHom := χ
  indexHom := α
  maps _ :=
    { toFun := fun _ => 0
      mem' := fun _ => zero_mem _
      congr' := fun _ => rfl
      map_add' := fun _ _ _ _ _ _ _ => (add_zero 0).symm
      map_smul' := fun _ _ _ _ _ => ((congrArg _ (smul_zero _)).trans (smul_zero _)).symm
      d_apply' := fun _ => (map_zero _).trans
        (Finset.sum_eq_zero fun _ _ => smul_zero _).symm }

/-- A map followed by a zero map is zero. -/
theorem comp_zeroHom {W Y Z : ModuleTuple.{u} k} (f : W ⟶ Y) (χ : Y.alg ⟶ Z.alg)
    (α : Y.index ⟶ Z.index) :
    f ≫ zeroHom χ α = zeroHom (f.algHom ≫ χ) (f.indexHom ≫ α) :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => smul_zero _

/-- A zero map followed by a map with an input at every position is zero. -/
theorem zeroHom_comp {W Y Z : ModuleTuple.{u} k} (χ : W.alg ⟶ Y.alg) (α : W.index ⟶ Y.index)
    (g : Y ⟶ Z) (hg : ∀ j, (fibre g.indexHom j).Nonempty) :
    zeroHom χ α ≫ g = zeroHom (χ ≫ g.algHom) (α ≫ g.indexHom) :=
  ModuleTuple.Hom.ext rfl rfl fun j _ =>
    (congrArg (_ • ·) (multilinearMap_eq_zero (g.maps j) (hg j).choose_spec _ rfl)).trans
      (smul_zero _)

/-- The tuple itself, or the zero modules at its positions over its algebra. -/
abbrev replacedTuple (a : Fin 2) (X : SemifreeTuple k) : SemifreeTuple k :=
  ⟨X.alg, FinPtd.of X.index.card,
    (match a with
      | 0 => fun _ => zeroSemifree X.alg
      | 1 => X.obj : Fin X.index.card → SemifreeModule X.alg.1.obj)⟩

variable {X Y Z : SemifreeTuple k} {n n' n'' : SimplexCategoryᵒᵖ}

/-- A map of tuples, or the zero map when its source is replaced. -/
def replacedMap {a b : Fin 2} (h : a ≤ b) (f : X.level n ⟶ Y.level n') :
    (replacedTuple a X).level n ⟶ (replacedTuple b Y).level n' :=
  match a, b, h with
  | 0, _, _ => zeroHom f.algHom f.indexHom
  | 1, 1, _ => f
  | 1, 0, h => absurd h (by decide)

/-- It has the same map of algebras. -/
theorem replacedMap_algHom {a b : Fin 2} (h : a ≤ b) (f : X.level n ⟶ Y.level n') :
    (replacedMap h f).algHom = f.algHom := by
  match a, b, h with
  | 0, _, _ => rfl
  | 1, 1, _ => rfl

/-- It has the same map of positions. -/
theorem replacedMap_indexHom {a b : Fin 2} (h : a ≤ b) (f : X.level n ⟶ Y.level n') :
    (replacedMap h f).indexHom = f.indexHom := by
  match a, b, h with
  | 0, _, _ => rfl
  | 1, 1, _ => rfl

/-- The replaced identity is the identity. -/
theorem replacedMap_id (a : Fin 2) :
    replacedMap (le_refl a) (𝟙 (X.level n)) = 𝟙 ((replacedTuple a X).level n) := by
  match a with
  | 0 => exact hom_zeroTupleAt_ext (S := X.alg) (I := FinPtd.of X.index.card) rfl rfl
  | 1 => rfl

/-- Replacement is functorial on maps with an input at every position. -/
theorem replacedMap_comp {a b c : Fin 2} (h : a ≤ b) (h' : b ≤ c) (f : X.level n ⟶ Y.level n')
    (g : Y.level n' ⟶ Z.level n'') (hg : ∀ j, (fibre g.indexHom j).Nonempty) :
    replacedMap (h.trans h') (f ≫ g) = replacedMap h f ≫ replacedMap h' g := by
  match a, b, c, h, h' with
  | 0, 0, 0, h, h' => with_unfolding_all rfl
  | 0, 0, 1, h, _ => exact (comp_zeroHom (replacedMap h f) g.algHom g.indexHom).symm
  | 0, 1, 1, _, _ => exact (zeroHom_comp _ _ g hg).symm
  | 1, 1, 1, _, _ => rfl

/-- The pullbacks along maps of simplices are replaced by themselves. -/
theorem replacedMap_levelMap (a : Fin 2) (f : n ⟶ n') :
    replacedMap (le_refl a) (X.levelMap f) = (replacedTuple a X).levelMap f := by
  match a with
  | 0 => exact hom_zeroTupleAt_ext (S := X.alg) (I := FinPtd.of X.index.card) rfl rfl
  | 1 => rfl

/-- Every position has one over it along a pullback along a map of simplices. -/
theorem fibre_levelMap_nonempty (f : n ⟶ n') (j : Fin X.index.card) :
    (fibre (X.levelMap f).indexHom j).Nonempty :=
  ⟨j, (ModuleTuple.fibre_id j).symm ▸ Finset.mem_singleton_self j⟩

/-- A simplex of maps of tuples has an input at every position. -/
def IsCovered {d : SimplexCategoryᵒᵖ} (G : (tupleMaps X Y : SSet.{u}).obj d) : Prop :=
  ∀ n θ j, (fibre (G.1.app n θ).indexHom j).Nonempty

/-- A simplex of maps of forms of tuples, or of zero maps. -/
def replacedHom {a b : Fin 2} (h : a ≤ b) {d : SimplexCategoryᵒᵖ}
    (G : (tupleMaps X Y : SSet.{u}).obj d) (hG : IsCovered G) :
    (SimplicialCategory.sHom (replacedTuple a X).forms (replacedTuple b Y).forms).obj d where
  app n θ := replacedMap h (G.1.app n θ)
  naturality {n n'} f θ := by
    have e₁ := replacedMap_comp (le_refl a) h (X.levelMap f) _
      (hG n' ((((coyoneda.rightOp.obj d).unop).map f) θ))
    have e₂ := replacedMap_comp h (le_refl b) (G.1.app n θ) (Y.levelMap f)
      (fibre_levelMap_nonempty f)
    rw [replacedMap_levelMap] at e₁ e₂
    exact (e₁.symm.trans (congrArg (replacedMap h) (G.1.naturality f θ))).trans e₂

/-- A simplex of maps of tuples, or of zero maps. -/
def replacedSimplex {a b : Fin 2} (h : a ≤ b) {d : SimplexCategoryᵒᵖ}
    (G : (tupleMaps X Y : SSet.{u}).obj d) (hG : IsCovered G) :
    (tupleMaps (replacedTuple a X) (replacedTuple b Y) : SSet.{u}).obj d :=
  ⟨replacedHom h G hG, by
    have e : (algebraPart (replacedTuple a X) (replacedTuple b Y)).app d (replacedHom h G hG) =
        (algebraPart X Y).app d G.1 :=
      Functor.functorHom_ext fun n θ => replacedMap_algHom h _
    exact Eq.subst (motive := fun z => z ∈ (mapsUnderForms X.alg.1 Y.alg.1).obj d) e.symm G.2⟩

variable (k)

/-- The simplices of tuples all of whose maps have a position over every position. -/
def coveredSimplices : (moduleFamily k).Subcomplex where
  obj _ := {F | ∀ i j (d : SimplexCategoryᵒᵖ) p, IsCovered
    (((show EnrichedFunctor SSet.{u} _ (moduleTuples k).Obj from F).map i j).app d p)}
  map g _ hF := fun i j d p => hF _ _ d
    (((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).map i j).app d p)

variable {k}

/-- A path joins two vertices in their order. -/
theorem path_le {m : ℕ} {i j : SimplicialThickening (ULift.{u} (Fin (m + 1)))}
    {d : SimplexCategoryᵒᵖ} (p : (i ⟶[SSet] j).obj d) : i.as.down ≤ j.as.down :=
  SimplicialThickening.Path.le (i := i.as) (j := j.as)
    ((show ComposableArrows (i ⟶ j) d.unop.len from p).obj 0)

/-- The tuples of a simplex, replaced by zero modules where a map to the interval is zero. -/
def replacedFunctor {m : ℕ}
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (moduleTuples k).Obj)
    (t : Fin (m + 1) →o Fin 2) (hF : ∀ i j {d} p, IsCovered ((F.map i j).app d p)) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (moduleTuples k).Obj where
  obj i := replacedTuple (t i.as.down) (F.obj i)
  map i j :=
    { app := fun d => ↾fun p =>
        replacedSimplex (t.monotone (path_le p)) ((F.map i j).app d p) (hF i j p)
      naturality := fun d d' g => ConcreteCategory.hom_ext _ _ fun p => by
        refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
        exact congrArg (fun z => replacedMap (t.monotone (path_le p)) (z.1.app n θ))
          (ConcreteCategory.congr_hom ((F.map i j).naturality g) p) }
  map_id i := by
    ext d x
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    exact (congrArg (fun z => replacedMap (le_refl (t i.as.down)) (z.1.app n θ))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id i) d) x)).trans
        (replacedMap_id _)
  map_comp i j l := by
    ext d x
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    exact (congrArg (fun z => replacedMap ((t.monotone (path_le x.1)).trans
        (t.monotone (path_le x.2))) (z.1.app n θ))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp i j l) d) x)).trans
        (replacedMap_comp (t.monotone (path_le x.1)) (t.monotone (path_le x.2)) _ _
          (hF j l x.2 n θ))

/-- **Replacement by zero modules**: a homotopy from zero modules to the covered simplices. -/
def zeroReplacement : (coveredSimplices k : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleFamily k where
  app d := ↾fun x => replacedFunctor x.1.1 (SSet.stdSimplex.asOrderHom x.2)
    fun i j {d} p => x.1.2 i j d p
  naturality d d' g := ConcreteCategory.hom_ext _ _ fun x => by
    refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ?_
    rfl

/-- All components of the maps of a simplex of tuples have the maps of its chain of pointed
sets. -/
theorem indexHom_eq_orderFunctor {m : ℕ}
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (moduleTuples k).Obj)
    {i j : SimplicialThickening (ULift.{u} (Fin (m + 1)))} {d : SimplexCategoryᵒᵖ}
    (p : (i ⟶[SSet] j).obj d) (n : SimplexCategoryᵒᵖ) (θ) :
    (((F.map i j).app d p).1.app n θ).indexHom =
      (CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) m F).map
        (homOfLE (path_le p)) := by
  let p₀ : i ⟶ j := (show ComposableArrows (i ⟶ j) d.unop.len from p).obj 0
  have h₁ := indexHom_restrict k ((F.map i j).app d p).1 (𝟙 d) θ
  have h₂ := indexHom_restrict k ((F.map i j).app d p).1 (𝟙 d)
    (SimplexCategory.const ⦋0⦌ d.unop 0).op
  rw [Category.id_comp] at h₁ h₂
  have h₃ : CoherentNerve.edgePath i.as j.as (SimplicialThickening.Path.le p₀) ⟶ p₀ := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro t (rfl | rfl)
    · exact p₀.left
    · exact p₀.right
  have h₄ := CoherentNerve.map_underlying_eq_of_hom (isConstantOnEdges_moduleTuplesToFinPtd k)
    F h₃
  refine (h₁.trans h₂.symm).trans (Eq.trans ?_ h₄.symm)
  have h₅ : (F.map i j).app (op ⦋0⦌) (homEquiv' i j p₀) =
      (sHom (F.obj i) (F.obj j)).map (SimplexCategory.const ⦋0⦌ d.unop 0).op
        ((F.map i j).app d p) :=
    (congrArg _ (ComposableArrows.ext₀ rfl)).trans
      (NatTrans.naturality_apply (F.map i j) (SimplexCategory.const ⦋0⦌ d.unop 0).op p)
  rw [Functor.comp_map, CoherentNerve.underlying_map, h₅]
  rfl

/-- The replacement lies over the algebras and the positions. -/
theorem zeroReplacement_proj :
    zeroReplacement (k := k) ≫ moduleFamilyProj k =
      fst _ _ ≫ (coveredSimplices k).ι ≫ moduleFamilyProj k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext d x
    refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ?_
    ext e p
    exact Subtype.ext (Functor.functorHom_ext fun n θ => replacedMap_algHom _ _)
  · ext d x
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact replacedMap_indexHom _ _

/-- It starts at the zero modules. -/
theorem ι₀_zeroReplacement :
    SSet.ι₀ ≫ zeroReplacement (k := k) =
      (coveredSimplices k).ι ≫ moduleFamilyProj k ≫ zeroTuples k := by
  ext d x
  refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext e p
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  refine ModuleTuple.Hom.ext ?_ ?_ fun a y =>
    (subsingleton_zeroTupleAt_level
      (R := ((show EnrichedFunctor SSet.{u} _ (moduleTuples k).Obj from x.1).obj j).alg)
      (FinPtd.of ((show EnrichedFunctor SSet.{u} _ (moduleTuples k).Obj from x.1).obj j).index.card)
      n a).elim _ _
  · rfl
  · exact indexHom_eq_orderFunctor _ p n θ

/-- It ends at the simplices themselves. -/
theorem ι₁_zeroReplacement :
    SSet.ι₁ ≫ zeroReplacement (k := k) = (coveredSimplices k).ι := by
  ext d x
  refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  rfl

/-- Simplices of zero modules over the same algebras and positions are equal. -/
theorem eq_of_proj_eq {m : ℕ}
    (F G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (moduleTuples k).Obj)
    (hF : ∀ i, ∃ R I, F.obj i = zeroTupleAt R I)
    (hG : ∀ i, ∃ R I, G.obj i = zeroTupleAt R I)
    (h : EnrichedFunctor.comp SSet F (moduleTuplesToAlgebras k) =
      EnrichedFunctor.comp SSet G (moduleTuplesToAlgebras k))
    (h' : CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) m F =
      CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) m G) : F = G := by
  have hobj : F.obj = G.obj := funext fun i => by
    obtain ⟨R, I, e⟩ := hF i
    obtain ⟨R', I', e'⟩ := hG i
    have hR : R = R' := (congrArg SemifreeTuple.alg e).symm.trans
      ((congrArg (fun Z : EnrichedFunctor SSet.{u} _ (semifreeAlgebras k).Obj => Z.obj i) h).trans
        (congrArg SemifreeTuple.alg e'))
    have hI : I.card = I'.card := (congrArg (fun Z : SemifreeTuple k => Z.index.card) e).symm.trans
      ((congrArg (fun Z : ComposableArrows FinPtd.{u + 1} m => (Z.obj i.as.down).card) h').trans
        (congrArg (fun Z : SemifreeTuple k => Z.index.card) e'))
    rw [e, e', hR]
    change (⟨R', FinPtd.of I.card, fun _ => zeroSemifree R'⟩ : SemifreeTuple k) = _
    rw [hI]
  have hn : ∀ {i j : SimplicialThickening (ULift.{u} (Fin (m + 1)))} {d : SimplexCategoryᵒᵖ}
      (p : (i ⟶[SSet] j).obj d) n θ,
      HEq (((F.map i j).app d p).1.app n θ).indexHom (((G.map i j).app d p).1.app n θ).indexHom :=
    fun p n θ => (heq_of_eq (indexHom_eq_orderFunctor F p n θ)).trans
      ((congr_arg_heq (fun Z : ComposableArrows FinPtd.{u + 1} m =>
        Z.map (homOfLE (path_le p))) h').trans
          (heq_of_eq (indexHom_eq_orderFunctor G p n θ).symm))
  obtain ⟨Fo, Fm, _, _⟩ := F
  obtain ⟨Go, Gm, _, _⟩ := G
  obtain rfl : Fo = Go := hobj
  obtain rfl : Fm = Gm := funext fun i => funext fun j => by
    ext d p
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    have hA : EnrichedFunctor.map (EnrichedFunctor.comp SSet
        ⟨Fo, Fm, by assumption, by assumption⟩
        (moduleTuplesToAlgebras k)) i j = EnrichedFunctor.map (EnrichedFunctor.comp SSet
          ⟨Fo, Gm, by assumption, by assumption⟩ (moduleTuplesToAlgebras k)) i j :=
      eq_of_heq (congr_arg_heq (fun Z : EnrichedFunctor SSet.{u} _ (semifreeAlgebras k).Obj =>
        Z.map i j) h)
    have ha := congrArg (fun z => z.1.app n θ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA d) p)
    refine ModuleTuple.Hom.ext ha (eq_of_heq (hn p n θ)) fun a _ => ?_
    obtain ⟨R, I, e⟩ := hF j
    change Fo j = _ at e
    have hs : ∀ (Z : SemifreeTuple k), Z = zeroTupleAt R I →
        ∀ b : Fin Z.index.card, Subsingleton ((Z.level n).obj b).carrier := by
      rintro _ rfl b
      exact subsingleton_zeroTupleAt_level I n b
    exact (hs _ e a).elim _ _
  rfl

/-- A simplex of zero modules is replaced by itself. -/
theorem replacedFunctor_eq_self {m : ℕ}
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (moduleTuples k).Obj)
    (t : Fin (m + 1) →o Fin 2) (hF : ∀ i j {d} p, IsCovered ((F.map i j).app d p))
    (hz : ∀ i, ∃ R I, F.obj i = zeroTupleAt R I) : replacedFunctor F t hF = F := by
  refine eq_of_proj_eq _ _ (fun i => ?_) hz ?_ ?_
  · obtain ⟨R, I, e⟩ := hz i
    refine ⟨R, I, ?_⟩
    have key : ∀ (a : Fin 2), replacedTuple a (zeroTupleAt R I) = zeroTupleAt R I := fun a =>
      match a with
      | 0 => rfl
      | 1 => rfl
    exact (congrArg (replacedTuple (t i.as.down)) e).trans (key _)
  · refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ?_
    ext e p
    exact Subtype.ext (Functor.functorHom_ext fun n θ => replacedMap_algHom _ _)
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact replacedMap_indexHom _ _

/-- Zero modules are replaced by themselves. -/
theorem zeroReplacement_zeroTuples {C : SSet.{u + 1}} (b : C ⟶ DGAlgebra k ⊗ NFin.{u + 1})
    (s : C ⟶ (coveredSimplices k : SSet.{u + 1}))
    (hs : s ≫ (coveredSimplices k).ι = b ≫ zeroTuples k) (κ : C ⟶ Δ[1]) :
    lift s κ ≫ zeroReplacement (k := k) = b ≫ zeroTuples k := by
  rw [← hs]
  ext d x
  refine replacedFunctor_eq_self (s.app d x).1 (SSet.stdSimplex.asOrderHom (κ.app d x))
    (fun i j {d'} p => (s.app d x).2 i j d' p) fun i => ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hs d) x
  exact ⟨_, _, congrArg (fun Z : EnrichedFunctor SSet.{u} _ (moduleTuples k).Obj => Z.obj i) e⟩

/-- A simplex whose chain of pointed sets has a position over every position is covered. -/
theorem mem_coveredSimplices {d : SimplexCategoryᵒᵖ} (F : (moduleFamily k).obj d)
    (h : ∀ (a b : Fin (d.unop.len + 1)) (hab : a ≤ b) j, (fibre
      ((CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len F).map
        (homOfLE hab)) j).Nonempty) :
    F ∈ (coveredSimplices k).obj d := fun _ _ _ p n θ j =>
  (indexHom_eq_orderFunctor F p n θ).symm ▸ h _ _ (path_le p) j

end LanglandsSpectral

end
