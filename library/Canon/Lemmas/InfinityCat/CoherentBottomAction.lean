import Canon.Lemmas.InfinityCat.CoherentBottom

/-!
# Precomposing the bottom of simplices of a coherent nerve with a family of maps

Let a simplicial functor from a simplicial thickening be constant at `m` on a lower part, and let
every simplex of that part give a simplex of maps `m' ⟶ m`, naturally.  The functor becomes one
that is constant at `m'` on the lower part: a chain from the lower to the upper part is sent to
the old value composed with the simplex at the greatest elements of its sets in the lower part.
Hence a map `h : L ⟶ N C` that is constant at the vertex of `m` over `0` and a map from `L` to
the mapping object from `m'` to `m` give a map `L ⟶ N C` constant at the vertex of `m'` over `0`.
This is composition of a map into the coherent nerve with a family of edges, with no choices.

## Main definitions and results

* `CoherentNerve.Action J m' m`: simplices of maps `m' ⟶ m` indexed by the simplices of `J`.
* `CoherentNerve.BottomAction.nerveMap`: the map with the precomposed bottom.
* `CoherentNerve.BottomAction.nerveMap_eq`: the criterion for a map to be that map.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The transfer that changes nothing. -/
noncomputable def BottomTransfer.self (m : C) : BottomTransfer (fun _ : PUnit.{1} => m) m where
  map s := s ⟨⟩
  map_map _ _ := rfl
  map_sComp _ _ := rfl

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

/-- A simplex of maps `m' ⟶ m` for each simplex of the nerve of `J`, naturally. -/
structure Action (J : Type v) [LinearOrder J] (m' m : C) where
  /-- The simplex of maps at a monotone map. -/
  app : ∀ {d : SimplexCategoryᵒᵖ}, (Fin (d.unop.len + 1) →o J) → (sHom m' m).obj d
  app_map : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (f : Fin (d.unop.len + 1) →o J),
    app (f.comp θ.unop.toOrderHom) = (sHom m' m).map θ (app f)

namespace Action

variable {m' m : C}

@[ext]
theorem ext {A B : Action J m' m}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (f : Fin (d.unop.len + 1) →o J), A.app f = B.app f) :
    A = B := by
  obtain ⟨a, ha⟩ := A
  obtain ⟨b, hb⟩ := B
  obtain rfl : @a = @b := funext fun d => funext fun f => h d f
  rfl

/-- An action restricted along a monotone map. -/
def comap (A : Action J m' m) (g : K →o J) : Action K m' m where
  app f := A.app (g.comp f)
  app_map θ f := A.app_map θ (g.comp f)

end Action

namespace BottomAction

/-! ### The greatest elements in the lower part -/

variable [Finite J] [Finite K] (t : J →o Fin 2)

/-- The greatest element of a path from `a` to `b` marked `0`, for `a` marked `0`. -/
noncomputable def lastZero {a b : J} (ha : t a = 0)
    (I : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) : J :=
  (({x | x ∈ I.I ∧ t x = 0} : Set J).toFinite.toFinset).max'
    ⟨a, (Set.Finite.mem_toFinset _).2 ⟨I.left, ha⟩⟩

theorem isGreatest_lastZero {a b : J} (ha : t a = 0)
    (I : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) :
    IsGreatest {x | x ∈ I.I ∧ t x = 0} (lastZero t ha I) :=
  ⟨(Set.Finite.mem_toFinset _).1 (Finset.max'_mem _ _),
    fun _ hx => Finset.le_max' _ _ ((Set.Finite.mem_toFinset _).2 hx)⟩

theorem lastZero_eq {a b : J} (ha : t a = 0)
    (I : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) {s : J}
    (hs : IsGreatest {x | x ∈ I.I ∧ t x = 0} s) : lastZero t ha I = s :=
  (isGreatest_lastZero t ha I).unique hs

/-- The greatest elements marked `0` of the sets of a chain. -/
noncomputable def lastZeros {a b : J} (ha : t a = 0) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) : Fin (d.unop.len + 1) →o J where
  toFun k := lastZero t ha (v.obj k)
  monotone' k l hkl := (isGreatest_lastZero t ha (v.obj l)).2
    ⟨(v.map (homOfLE hkl)).1.1.1 (isGreatest_lastZero t ha (v.obj k)).1.1,
      (isGreatest_lastZero t ha (v.obj k)).1.2⟩

theorem lastZeros_map {a b : J} (ha : t a = 0) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (v : (Chains a b).obj d) :
    lastZeros t ha ((Chains a b).map θ v) = (lastZeros t ha v).comp θ.unop.toOrderHom :=
  rfl

theorem lastZeros_comp_left {a c b : J} (ha : t a = 0) (hc : t c = 0) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a c).obj d) (w : (Chains c b).obj d) :
    lastZeros t ha (Chains.comp v w) = lastZeros t hc w := by
  refine OrderHom.ext _ _ (funext fun k => lastZero_eq t ha _ ⟨?_, ?_⟩)
  · exact ⟨Or.inr (isGreatest_lastZero t hc (w.obj k)).1.1,
      (isGreatest_lastZero t hc (w.obj k)).1.2⟩
  · rintro x ⟨hx | hx, hx₀⟩
    · exact ((v.obj k).le_right x hx).trans
        ((w.obj k).left_le _ (isGreatest_lastZero t hc (w.obj k)).1.1)
    · exact (isGreatest_lastZero t hc (w.obj k)).2 ⟨hx, hx₀⟩

theorem lastZeros_comp_right {a c b : J} (ha : t a = 0) (hc : t c = 1) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a c).obj d) (w : (Chains c b).obj d) :
    lastZeros t ha (Chains.comp v w) = lastZeros t ha v := by
  refine OrderHom.ext _ _ (funext fun k => lastZero_eq t ha _ ⟨?_, ?_⟩)
  · exact ⟨Or.inl (isGreatest_lastZero t ha (v.obj k)).1.1,
      (isGreatest_lastZero t ha (v.obj k)).1.2⟩
  · rintro x ⟨hx | hx, hx₀⟩
    · exact (isGreatest_lastZero t ha (v.obj k)).2 ⟨hx, hx₀⟩
    · have h := t.monotone ((w.obj k).left_le x hx)
      rw [hc, hx₀] at h
      exact absurd h (by decide)

theorem lastZeros_push (f : K →o J) {a b : K} (ha : t (f a) = 0) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) :
    lastZeros t ha (Chains.push f v) = f.comp (lastZeros (t.comp f) ha v) := by
  refine OrderHom.ext _ _ (funext fun k => lastZero_eq t ha _ ⟨?_, ?_⟩)
  · exact ⟨⟨_, (isGreatest_lastZero (t.comp f) ha (v.obj k)).1.1, rfl⟩,
      (isGreatest_lastZero (t.comp f) ha (v.obj k)).1.2⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx₀⟩
    exact f.monotone ((isGreatest_lastZero (t.comp f) ha (v.obj k)).2 ⟨hx, hx₀⟩)

/-! ### The simplicial functor -/

variable {t} {m' m : C} {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
  (A : Action J m' m)
  (hσ : BottomTransfer.IsBottomed (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => σ) t)

/-- The coherent diagram with the precomposed bottom. -/
noncomputable def diagram : Diagram fun a => BottomTransfer.bottomObj m' (t a) (σ.obj ⟨a⟩) where
  app a b d v := (BottomTransfer.self m').bottomApp (t a) (t b)
    (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
    (fun ha hb _ => sComp (A.app (lastZeros t ha v)) (hσ.leg ha hb v ⟨⟩))
    (fun _ _ => (σ.map ⟨a⟩ ⟨b⟩).app d v)
  app_map a b d d' θ v := by
    refine (BottomTransfer.self m').bottomApp_map (t a) (t b) _ θ _ _ _ _ (fun ha hb i => ?_)
      fun _ _ => NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v
    rw [sComp_map, lastZeros_map, A.app_map, BottomTransfer.IsBottomed.leg,
      BottomTransfer.IsBottomed.leg, sCast_map]
    exact congrArg _ (congrArg _ (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v))
  app_id a d := (BottomTransfer.self m').bottomApp_id _ _ _ fun _ _ => map_app_id _ _ _
  app_comp a c b d v w := by
    refine (BottomTransfer.self m').bottomApp_comp _ _ _
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      (t.monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)))
      _ _ _ _ _ _ (fun ha hc hb i => ?_) (fun ha hc hb i => ?_) fun _ _ _ => map_app_comp _ _ _
    · have h := sCast_eq_of_sigma_eq (hσ.obj_bot i a ha) (hσ.obj_bot i c hc)
        rfl rfl _ _ (hσ.bot i a c d v ha hc)
      rw [lastZeros_comp_left t ha hc]
      refine congrArg (sComp _) ?_
      unfold BottomTransfer.IsBottomed.leg
      rw [map_app_comp, ← sComp_sCast _ (hσ.obj_bot i c hc), h]
      exact sId_comp _
    · have h := sCast_eq_of_sigma_eq (hσ.obj_top i c hc) (hσ.obj_top i b hb)
        rfl rfl _ _ (hσ.top i c b d w hc hb)
      rw [lastZeros_comp_right t ha hc, sComp_assoc]
      refine congrArg (sComp _) ?_
      unfold BottomTransfer.IsBottomed.leg
      rw [map_app_comp, ← sComp_sCast _ (hσ.obj_top i c hc), h]
      rfl

/-- The simplicial functor with the precomposed bottom. -/
noncomputable def functor : EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  (diagram A hσ).toFunctor

/-- The value of the functor with the precomposed bottom, with its source and target. -/
theorem functor_sigma (a b : J) (h : t a ≤ t b) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) :
    (⟨(functor A hσ).obj ⟨a⟩, (functor A hσ).obj ⟨b⟩,
        ((functor A hσ).map ⟨a⟩ ⟨b⟩).app d v⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, (BottomTransfer.self m').bottomApp (t a) (t b) h
        (fun ha hb _ => sComp (A.app (lastZeros t ha v)) (hσ.leg ha hb v ⟨⟩))
        (fun _ _ => (σ.map ⟨a⟩ ⟨b⟩).app d v)⟩ :=
  rfl

/-- The precomposition of the bottom commutes with the simplicial operators. -/
theorem functor_comap (f : K →o J)
    (hσ' : BottomTransfer.IsBottomed (fun _ : PUnit.{1} => m) ⟨⟩
      (fun _ => (SimplicialThickening.functor f).comp SSet σ) (t.comp f)) :
    functor (A.comap f) hσ' =
      (SimplicialThickening.functor f).comp SSet (functor A hσ) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun X Y => ?_)
  refine (Category.comp_id _).trans ?_
  ext d v
  change (BottomTransfer.self m').bottomApp (t (f X.as)) (t (f Y.as)) _ _ _ =
    (BottomTransfer.self m').bottomApp (t (f X.as)) (t (f Y.as)) _ _ _
  congr 1
  funext ha hb i
  exact congrArg (sComp · _) (congrArg (fun g => A.app g) (lastZeros_push t f ha v).symm)

end BottomAction

/-! ### Maps to the coherent nerve -/

/-- The mapping object from `X` to `Y`, in the universe of the coherent nerve. -/
abbrev liftedHom (X Y : C) : SSet.{max u v} :=
  SSet.uliftFunctor.{u, v}.obj (sHom X Y)

namespace BottomAction

variable {m' m : C} {L L' : SSet.{max u v}} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}

/-- The action that a map to a mapping object gives on the vertices of a simplex. -/
noncomputable def ofHom (e : L ⟶ liftedHom m' m) {d : SimplexCategoryᵒᵖ} (x : L.obj d) :
    Action (ULift.{v} (Fin (d.unop.len + 1))) m' m where
  app {d'} f := (e.app _ (L.map (show d'.unop ⟶ d.unop from SimplexCategory.Hom.mk
    ((⟨ULift.down, fun _ _ h => h⟩ : ULift.{v} (Fin (d.unop.len + 1)) →o _).comp f)).op x)).down
  app_map θ f := by
    refine Eq.trans ?_ (congrArg ULift.down (NatTrans.naturality_apply e θ _))
    rw [← Functor.map_comp_apply]
    rfl

variable (e : L ⟶ liftedHom m' m)
  (H : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => h) τ)

/-- The map with the precomposed bottom. -/
noncomputable def nerveMap : L ⟶ SimplicialNerve C where
  app d := ↾fun x => functor (ofHom e x) (H.isBottomed x)
  naturality d d' θ := by
    ext x
    have key : ∀ (σ' : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) C)
        (t' : ULift.{v} (Fin (d'.unop.len + 1)) →o Fin 2)
        (A' : Action (ULift.{v} (Fin (d'.unop.len + 1))) m' m)
        (p : BottomTransfer.IsBottomed (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => σ') t'),
        σ' = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet (h.app d x) →
        t' = (thr τ x).comp θ.unop.toOrderHom.uliftMap →
        A' = (ofHom e x).comap θ.unop.toOrderHom.uliftMap →
        functor A' p = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
          (functor (ofHom e x) (H.isBottomed x)) := by
      rintro σ' t' A' p rfl rfl rfl
      exact functor_comap (ofHom e x) (H.isBottomed x) _ p
    refine key _ _ _ _ (NatTrans.naturality_apply h θ x) (thr_map τ θ x) ?_
    ext d'' f
    exact congrArg (fun y => (e.app d'' y).down) (Functor.map_comp_apply L _ _ x).symm

/-- The map with the precomposed bottom commutes with maps into its source. -/
theorem comp_nerveMap (f : L' ⟶ L) : f ≫ nerveMap e H = nerveMap (f ≫ e) (H.comp f) := by
  ext d x
  refine congrArg (fun A => functor A (H.isBottomed (f.app d x))) ?_
  ext d' g
  exact congrArg (fun y => (e.app d' y).down) (NatTrans.naturality_apply f _ x).symm

/-- The map with the precomposed bottom is constant at the vertex of `m'` over `0`. -/
theorem nerveMap_app_of_zero {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 0) :
    (nerveMap e H).app d x =
      (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf m') := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (functor_sigma (ofHom e x) (H.isBottomed x) i j
    ((thr τ x).monotone (SimplicialThickening.Path.le
      ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  refine ((BottomTransfer.self m').sigma_bottomApp_zero (hx _) (hx _) _ _ _).trans ?_
  exact (vertexOf_sigma m' _ _
    (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm

/-- The map with the precomposed bottom agrees with the given one over `1`. -/
theorem nerveMap_app_of_one {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 1) : (nerveMap e H).app d x = h.app d x := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (functor_sigma (ofHom e x) (H.isBottomed x) i j
    ((thr τ x).monotone (SimplicialThickening.Path.le
      ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  exact (BottomTransfer.self m').sigma_bottomApp_one (hx _) (hx _) _ _ _

/-- A map is the map with the precomposed bottom if it is constant at the vertex of `m'` over
`0`, agrees with the given one over `1`, and takes each chain from `0` to `1` to the composite
of the simplex of maps at its greatest elements over `0` and the given value. -/
theorem nerveMap_eq (g : L ⟶ SimplicialNerve C)
    (hbot : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 0) →
      g.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf m'))
    (htop : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 1) →
      h.app d x = g.app d x)
    (hleg : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (a b : ULift.{v} (Fin (d.unop.len + 1)))
      (ha : thr τ x a = 0) (hb : thr τ x b = 1) (d' : SimplexCategoryᵒᵖ)
      (w : (Chains a b).obj d'),
      (⟨m', (h.app d x).obj ⟨b⟩, sComp ((ofHom e x).app (lastZeros (thr τ x) ha w))
          ((H.isBottomed x).leg ha hb w ⟨⟩)⟩ : Σ X Y : C, (sHom X Y).obj d') =
        ⟨(g.app d x).obj ⟨a⟩, (g.app d x).obj ⟨b⟩, ((g.app d x).map ⟨a⟩ ⟨b⟩).app d' w⟩) :
    nerveMap e H = g := by
  ext d x
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
  have hab : thr τ x a ≤ thr τ x b :=
    (thr τ x).monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0))
  refine (functor_sigma (ofHom e x) (H.isBottomed x) a b hab w).trans ?_
  rcases Fin.exists_fin_two.1 ⟨thr τ x b, rfl⟩ with hb | hb
  · have ha : thr τ x a = 0 := le_antisymm (hb ▸ hab) (Fin.zero_le _)
    exact ((BottomTransfer.self m').sigma_bottomApp_zero ha hb _ _ _).trans
      (BottomTransfer.sigma_of_bot hbot x a b d' w hb).symm
  · rcases Fin.exists_fin_two.1 ⟨thr τ x a, rfl⟩ with ha | ha
    · exact ((BottomTransfer.self m').sigma_bottomApp_zero_one ha hb _ _ _).trans
        (hleg d x a b ha hb d' w)
    · exact ((BottomTransfer.self m').sigma_bottomApp_one ha hb _ _ _).trans
        (BottomTransfer.sigma_of_top htop x a b d' w ha)

/-- The map with the precomposed bottom depends only on the maps. -/
theorem nerveMap_congr {e' : L ⟶ liftedHom m' m} {h' : L ⟶ SimplicialNerve C} {τ' : L ⟶ Δ[1]}
    (H' : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => h') τ')
    (he : e = e') (hh : h = h') (hτ : τ = τ') : nerveMap e H = nerveMap e' H' := by
  subst he hh hτ
  rfl

/-- Precomposing twice is precomposing with the composite. -/
theorem nerveMap_nerveMap {m'' : C} (e' : L ⟶ liftedHom m'' m') (ee : L ⟶ liftedHom m'' m)
    (hee : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d),
      (ee.app d x).down = sComp (e'.app d x).down (e.app d x).down)
    (H' : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m') ⟨⟩
      (fun _ => nerveMap e H) τ) :
    nerveMap e' H' = nerveMap ee H := by
  refine nerveMap_eq e' H' _ (fun d x hx => nerveMap_app_of_zero ee H x hx)
    (fun d x hx => (nerveMap_app_of_one e H x hx).trans (nerveMap_app_of_one ee H x hx).symm) ?_
  intro d x a b ha hb d' w
  have hab : thr τ x a ≤ thr τ x b :=
    (thr τ x).monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0))
  have hl : (⟨m', ((nerveMap e H).app d x).obj ⟨b⟩, (H'.isBottomed x).leg ha hb w ⟨⟩⟩ :
      Σ P Q : C, (sHom P Q).obj d') = ⟨m', (h.app d x).obj ⟨b⟩,
        sComp ((ofHom e x).app (lastZeros (thr τ x) ha w))
          ((H.isBottomed x).leg ha hb w ⟨⟩)⟩ :=
    (mk_sCast _ _ _).trans ((functor_sigma (ofHom e x) (H.isBottomed x) a b hab w).trans
      ((BottomTransfer.self m').sigma_bottomApp_zero_one ha hb _ _ _))
  have hsc : ∀ {Q Q' : C} {z : (sHom m' Q).obj d'} {z' : (sHom m' Q').obj d'}
      (q : (sHom m'' m').obj d'),
      (⟨m', Q, z⟩ : Σ P Q : C, (sHom P Q).obj d') = ⟨m', Q', z'⟩ →
        (⟨m'', Q, sComp q z⟩ : Σ P Q : C, (sHom P Q).obj d') = ⟨m'', Q', sComp q z'⟩ := by
    intro Q Q' z z' q h
    obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    rw [eq_of_heq h]
  refine (hsc _ hl).trans (Eq.trans ?_ ((functor_sigma (ofHom ee x) (H.isBottomed x) a b hab
    w).trans ((BottomTransfer.self m'').sigma_bottomApp_zero_one ha hb _ _ _)).symm)
  refine congrArg (fun z => (⟨m'', (h.app d x).obj ⟨b⟩, z⟩ : Σ P Q : C, (sHom P Q).obj d')) ?_
  refine (sComp_assoc _ _ _).symm.trans (congrArg (sComp · _) ?_)
  exact (hee d' _).symm

end BottomAction

end CoherentNerve
