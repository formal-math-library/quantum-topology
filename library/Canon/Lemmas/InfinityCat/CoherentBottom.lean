import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# Replacing the bottom of simplices of a coherent nerve

Let `m i` be a family of objects of a simplicial category `C` and `m'` an object, and suppose that
families of simplices of the mapping objects from the `m i` to an object are sent naturally to
simplices of the mapping object from `m'`.  A family of simplicial functors from a simplicial
thickening, the `i`-th one constant at `m i` on a lower part and all of them equal on the rest,
becomes one simplicial functor that is constant at `m'` on that part.  Hence so does a family of
maps to the coherent nerve.  This is the dual of `CoherentNerve.ApexTransfer`, for families.

## Main definitions and results

* `CoherentNerve.BottomTransfer m m'`: the transfer of families of maps out of the `m i`.
* `CoherentNerve.BottomTransfer.nerveMap`: the map to the coherent nerve with the new bottom.
* `CoherentNerve.BottomTransfer.nerveMap_eq`: the criterion for a map to be that map.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A natural way to turn a family of simplices of maps out of the objects `m i` into a simplex
of maps out of `m'`. -/
structure BottomTransfer {ι : Type w} (m : ι → C) (m' : C) where
  /-- The transfer of a family of simplices. -/
  map : ∀ {y : C} {d : SimplexCategoryᵒᵖ}, (∀ i, (sHom (m i) y).obj d) → (sHom m' y).obj d
  map_map : ∀ {y : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : ∀ i, (sHom (m i) y).obj d),
    map (fun i => (sHom (m i) y).map θ (s i)) = (sHom m' y).map θ (map s)
  map_sComp : ∀ {y z : C} {d : SimplexCategoryᵒᵖ} (s : ∀ i, (sHom (m i) y).obj d)
    (t : (sHom y z).obj d), map (fun i => sComp (s i) t) = sComp (map s) t

namespace BottomTransfer

variable {ι : Type w} {m : ι → C} {m' : C}

/-- The objects with a new bottom: `m'` for `0` and the given object for `1`. -/
def bottomObj (m' : C) (ε : Fin 2) (x : C) : C :=
  match ε with
  | 0 => m'
  | 1 => x

variable (T : BottomTransfer m m')

/-- The value with the new bottom of the simplices between objects marked `ε` and `ε'`. -/
noncomputable def bottomApp : ∀ (ε ε' : Fin 2), ε ≤ ε' → ∀ {x y : C} {d : SimplexCategoryᵒᵖ},
    (ε = 0 → ε' = 1 → ∀ i, (sHom (m i) y).obj d) → (ε = 1 → ε' = 1 → (sHom x y).obj d) →
      (sHom (bottomObj m' ε x) (bottomObj m' ε' y)).obj d
  | 0, 0, _, _, _, d, _, _ => sId m' d
  | 0, 1, _, _, _, _, s, _ => T.map (s rfl rfl)
  | 1, 0, h, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, t => t rfl rfl

theorem bottomApp_id : ∀ (ε : Fin 2) {x : C} {d : SimplexCategoryᵒᵖ}
    (s : ε = 0 → ε = 1 → ∀ i, (sHom (m i) x).obj d) (t : ε = 1 → ε = 1 → (sHom x x).obj d)
    (_ : ∀ h h', t h h' = sId x d),
    T.bottomApp ε ε le_rfl s t = sId (bottomObj m' ε x) d
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, ht => ht rfl rfl

theorem bottomApp_map : ∀ (ε ε' : Fin 2) (hle : ε ≤ ε') {x y : C} {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (s : ε = 0 → ε' = 1 → ∀ i, (sHom (m i) y).obj d)
    (t : ε = 1 → ε' = 1 → (sHom x y).obj d)
    (s' : ε = 0 → ε' = 1 → ∀ i, (sHom (m i) y).obj d')
    (t' : ε = 1 → ε' = 1 → (sHom x y).obj d')
    (_ : ∀ h h' i, s' h h' i = (sHom (m i) y).map θ (s h h' i))
    (_ : ∀ h h', t' h h' = (sHom x y).map θ (t h h')),
    T.bottomApp ε ε' hle s' t' =
      (sHom (bottomObj m' ε x) (bottomObj m' ε' y)).map θ (T.bottomApp ε ε' hle s t)
  | 0, 0, _, _, _, d, d', θ, _, _, _, _, _, _ => by
    change sId m' d' = _
    rw [← constSimplex_id, ← map_constSimplex (𝟙 m') θ, constSimplex_id]
    rfl
  | 0, 1, _, _, _, _, _, θ, s, _, s', _, hs, _ => by
    change T.map (s' rfl rfl) = _
    rw [show s' rfl rfl = fun i => (sHom (m i) _).map θ (s rfl rfl i) from
      funext fun i => hs rfl rfl i]
    exact T.map_map θ _
  | 1, 0, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, _, _, _, _, _, _, ht => ht rfl rfl

theorem bottomApp_comp : ∀ (ε₁ ε₂ ε₃ : Fin 2) (h₁₂ : ε₁ ≤ ε₂) (h₂₃ : ε₂ ≤ ε₃) {x y z : C}
    {d : SimplexCategoryᵒᵖ} (s₁ : ε₁ = 0 → ε₂ = 1 → ∀ i, (sHom (m i) y).obj d)
    (t₁ : ε₁ = 1 → ε₂ = 1 → (sHom x y).obj d)
    (s₂ : ε₂ = 0 → ε₃ = 1 → ∀ i, (sHom (m i) z).obj d)
    (t₂ : ε₂ = 1 → ε₃ = 1 → (sHom y z).obj d)
    (s : ε₁ = 0 → ε₃ = 1 → ∀ i, (sHom (m i) z).obj d)
    (t : ε₁ = 1 → ε₃ = 1 → (sHom x z).obj d)
    (_ : ∀ h₁ h₂ h₃ i, s h₁ h₃ i = s₂ h₂ h₃ i)
    (_ : ∀ h₁ h₂ h₃ i, s h₁ h₃ i = sComp (s₁ h₁ h₂ i) (t₂ h₂ h₃))
    (_ : ∀ h₁ h₂ h₃, t h₁ h₃ = sComp (t₁ h₁ h₂) (t₂ h₂ h₃)),
    T.bottomApp ε₁ ε₃ (h₁₂.trans h₂₃) s t =
      sComp (T.bottomApp ε₁ ε₂ h₁₂ s₁ t₁) (T.bottomApp ε₂ ε₃ h₂₃ s₂ t₂)
  | 0, 0, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => (sId_comp _).symm
  | 0, 0, 1, _, _, _, _, _, _, _, _, s₂, _, s, _, h₀, _, _ => by
    change T.map (s rfl rfl) = sComp (sId m' _) (T.map (s₂ rfl rfl))
    rw [sId_comp, show s rfl rfl = s₂ rfl rfl from funext fun i => h₀ rfl rfl rfl i]
  | 0, 1, 1, _, _, _, _, _, _, s₁, _, _, t₂, s, _, _, h₁, _ => by
    change T.map (s rfl rfl) = sComp (T.map (s₁ rfl rfl)) (t₂ rfl rfl)
    rw [← T.map_sComp]
    exact congrArg T.map (funext fun i => h₁ rfl rfl rfl i)
  | 1, 1, 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₂ => h₂ rfl rfl rfl
  | 0, 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)

theorem sigma_bottomApp_zero {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 0) (hle : ε ≤ ε') {x y : C}
    {d : SimplexCategoryᵒᵖ} (s : ε = 0 → ε' = 1 → ∀ i, (sHom (m i) y).obj d)
    (t : ε = 1 → ε' = 1 → (sHom x y).obj d) :
    (⟨_, _, T.bottomApp ε ε' hle s t⟩ : Σ A B : C, (sHom A B).obj d) = ⟨m', m', sId m' d⟩ := by
  subst hε hε'
  rfl

theorem sigma_bottomApp_zero_one {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 1) (hle : ε ≤ ε')
    {x y : C} {d : SimplexCategoryᵒᵖ} (s : ε = 0 → ε' = 1 → ∀ i, (sHom (m i) y).obj d)
    (t : ε = 1 → ε' = 1 → (sHom x y).obj d) :
    (⟨_, _, T.bottomApp ε ε' hle s t⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨m', y, T.map (s hε hε')⟩ := by
  subst hε hε'
  rfl

theorem sigma_bottomApp_one {ε ε' : Fin 2} (hε : ε = 1) (hε' : ε' = 1) (hle : ε ≤ ε') {x y : C}
    {d : SimplexCategoryᵒᵖ} (s : ε = 0 → ε' = 1 → ∀ i, (sHom (m i) y).obj d)
    (t : ε = 1 → ε' = 1 → (sHom x y).obj d) :
    (⟨_, _, T.bottomApp ε ε' hle s t⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, y, t hε hε'⟩ := by
  subst hε hε'
  rfl

variable {J : Type v} [LinearOrder J]

/-- A family of simplicial functors has the bottoms `m i` on the part marked `0`, where the
`i`-th one is constant at `m i`, and agrees on the part marked `1` with its member `i₀`. -/
structure IsBottomed (m : ι → C) (i₀ : ι)
    (σ : ι → EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (t : J →o Fin 2) : Prop where
  bot : ∀ (i : ι) (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), t a = 0 → t b = 0 →
    (⟨(σ i).obj ⟨a⟩, (σ i).obj ⟨b⟩, ((σ i).map ⟨a⟩ ⟨b⟩).app d v⟩ :
      Σ A B : C, (sHom A B).obj d) = ⟨m i, m i, sId (m i) d⟩
  top : ∀ (i : ι) (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), t a = 1 → t b = 1 →
    (⟨(σ i).obj ⟨a⟩, (σ i).obj ⟨b⟩, ((σ i).map ⟨a⟩ ⟨b⟩).app d v⟩ :
      Σ A B : C, (sHom A B).obj d) =
      ⟨(σ i₀).obj ⟨a⟩, (σ i₀).obj ⟨b⟩, ((σ i₀).map ⟨a⟩ ⟨b⟩).app d v⟩

variable {i₀ : ι} {σ : ι → EnrichedFunctor SSet.{v} (SimplicialThickening J) C} {t : J →o Fin 2}

theorem IsBottomed.obj_bot (hσ : IsBottomed m i₀ σ t) (i : ι) (a : J) (ha : t a = 0) :
    (σ i).obj ⟨a⟩ = m i :=
  congrArg Sigma.fst (hσ.bot i a a (op ⦋0⦌) (Chains.id a _) ha ha)

theorem IsBottomed.obj_top (hσ : IsBottomed m i₀ σ t) (i : ι) (a : J) (ha : t a = 1) :
    (σ i).obj ⟨a⟩ = (σ i₀).obj ⟨a⟩ :=
  congrArg Sigma.fst (hσ.top i a a (op ⦋0⦌) (Chains.id a _) ha ha)

/-- The values of the family between the two parts, as maps out of the bottoms. -/
noncomputable def IsBottomed.leg (hσ : IsBottomed m i₀ σ t) {a b : J} (ha : t a = 0)
    (hb : t b = 1) {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) (i : ι) :
    (sHom (m i) ((σ i₀).obj ⟨b⟩)).obj d :=
  sCast (hσ.obj_bot i a ha) (hσ.obj_top i b hb) (((σ i).map ⟨a⟩ ⟨b⟩).app d v)

/-- The coherent diagram with the new bottom. -/
noncomputable def diagram (hσ : IsBottomed m i₀ σ t) :
    Diagram fun a => bottomObj m' (t a) ((σ i₀).obj ⟨a⟩) where
  app a b d v := T.bottomApp (t a) (t b)
    (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
    (fun ha hb i => hσ.leg ha hb v i) (fun _ _ => ((σ i₀).map ⟨a⟩ ⟨b⟩).app d v)
  app_map a b d d' θ v := by
    refine T.bottomApp_map (t a) (t b) _ θ _ _ _ _ (fun ha hb i => ?_) fun _ _ =>
      NatTrans.naturality_apply ((σ i₀).map ⟨a⟩ ⟨b⟩) θ v
    rw [IsBottomed.leg, IsBottomed.leg, sCast_map]
    exact congrArg _ (NatTrans.naturality_apply ((σ i).map ⟨a⟩ ⟨b⟩) θ v)
  app_id a d := T.bottomApp_id _ _ _ fun _ _ => map_app_id _ _ _
  app_comp a c b d v w := by
    refine T.bottomApp_comp _ _ _
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      (t.monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)))
      _ _ _ _ _ _ (fun ha hc hb i => ?_) (fun ha hc hb i => ?_) fun _ _ _ => map_app_comp _ _ _
    · have h := sCast_eq_of_sigma_eq (hσ.obj_bot i a ha) (hσ.obj_bot i c hc)
        rfl rfl _ _ (hσ.bot i a c d v ha hc)
      unfold IsBottomed.leg
      rw [map_app_comp, ← sComp_sCast _ (hσ.obj_bot i c hc), h]
      exact sId_comp _
    · have h := sCast_eq_of_sigma_eq (hσ.obj_top i c hc) (hσ.obj_top i b hb)
        rfl rfl _ _ (hσ.top i c b d w hc hb)
      unfold IsBottomed.leg
      rw [map_app_comp, ← sComp_sCast _ (hσ.obj_top i c hc), h]
      rfl

/-- The simplicial functor with the new bottom. -/
noncomputable def functor (hσ : IsBottomed m i₀ σ t) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  (T.diagram hσ).toFunctor

/-- The value of the functor with the new bottom, with its source and target. -/
theorem functor_sigma (hσ : IsBottomed m i₀ σ t) (a b : J) (h : t a ≤ t b)
    {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) :
    (⟨(T.functor hσ).obj ⟨a⟩, (T.functor hσ).obj ⟨b⟩, ((T.functor hσ).map ⟨a⟩ ⟨b⟩).app d v⟩ :
        Σ A B : C, (sHom A B).obj d) =
      ⟨_, _, T.bottomApp (t a) (t b) h (fun ha hb i => hσ.leg ha hb v i)
        (fun _ _ => ((σ i₀).map ⟨a⟩ ⟨b⟩).app d v)⟩ :=
  rfl

/-- The replacement of the bottom commutes with the simplicial operators. -/
theorem functor_comap (hσ : IsBottomed m i₀ σ t) {K : Type v} [LinearOrder K] (f : K →o J)
    (hσ' : IsBottomed m i₀ (fun i => (SimplicialThickening.functor f).comp SSet (σ i))
      (t.comp f)) :
    T.functor hσ' = (SimplicialThickening.functor f).comp SSet (T.functor hσ) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun X Y => ?_)
  refine (Category.comp_id _).trans ?_
  rfl

/-! ### Maps to the coherent nerve -/

variable {L L' : SSet.{max u v}}

/-- A map to the coherent nerve that takes the simplices over `0` to the degeneracies of the
vertex of `n` takes the chains over `0` to the identity of `n`. -/
theorem sigma_of_bot {n : C} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}
    (H : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 0) →
      h.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf n))
    {d : SimplexCategoryᵒᵖ} (x : L.obj d) (a b : ULift.{v} (Fin (d.unop.len + 1)))
    (d' : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d') (hb : thr τ x b = 0) :
    (⟨(h.app d x).obj ⟨a⟩, (h.app d x).obj ⟨b⟩, ((h.app d x).map ⟨a⟩ ⟨b⟩).app d' v⟩ :
      Σ A B : C, (sHom A B).obj d') = ⟨n, n, sId n d'⟩ := by
  let θ : d.unop ⟶ d.unop := SimplexCategory.Hom.mk
    ⟨fun c => min b.down c, fun _ _ hc => min_le_min le_rfl hc⟩
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  have hθ : ∀ c, c ≤ b → θ.toOrderHom.uliftMap c = c := fun c hc =>
    ULift.ext _ _ (min_eq_right hc)
  have hzero : ∀ c, thr.{v, max u v} τ (L.map θ.op x) c = 0 := fun c => by
    rw [thr_map]
    refine le_antisymm (hb ▸ ?_) (Fin.zero_le _)
    exact (thr τ x).monotone (ULift.up_le.2 (min_le_left b.down c.down))
  have hx := H d _ hzero
  rw [NatTrans.naturality_apply] at hx
  refine (map_app_sigma_congr (h.app d x) v (Chains.push θ.toOrderHom.uliftMap v) (hθ a hab)
    (hθ b le_rfl) fun k => ?_).symm.trans ?_
  · rw [Chains.push_obj]
    exact Set.image_congr (fun c hc => hθ c ((v.obj k).le_right c hc)) |>.trans (Set.image_id' _)
  · refine Eq.trans (congrArg (fun F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C =>
        (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d' v⟩ : Σ A B : C, (sHom A B).obj d')) hx) ?_
    exact vertexOf_sigma n _ _
      (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap v)

/-- Two maps to the coherent nerve that agree on the simplices over `1` agree on the chains
over `1`. -/
theorem sigma_of_top {h h' : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}
    (H : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 1) →
      h.app d x = h'.app d x)
    {d : SimplexCategoryᵒᵖ} (x : L.obj d) (a b : ULift.{v} (Fin (d.unop.len + 1)))
    (d' : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d') (ha : thr τ x a = 1) :
    (⟨(h.app d x).obj ⟨a⟩, (h.app d x).obj ⟨b⟩, ((h.app d x).map ⟨a⟩ ⟨b⟩).app d' v⟩ :
      Σ A B : C, (sHom A B).obj d') =
      ⟨(h'.app d x).obj ⟨a⟩, (h'.app d x).obj ⟨b⟩, ((h'.app d x).map ⟨a⟩ ⟨b⟩).app d' v⟩ := by
  let θ : d.unop ⟶ d.unop := SimplexCategory.Hom.mk
    ⟨fun c => max a.down c, fun _ _ hc => max_le_max le_rfl hc⟩
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  have hθ : ∀ c, a ≤ c → θ.toOrderHom.uliftMap c = c := fun c hc =>
    ULift.ext _ _ (max_eq_right hc)
  have hone : ∀ c, thr.{v, max u v} τ (L.map θ.op x) c = 1 := fun c => by
    rw [thr_map]
    refine le_antisymm (Fin.le_last _) ?_
    exact ha.symm.le.trans ((thr τ x).monotone (ULift.up_le.2 (le_max_left a.down c.down)))
  have hx := H d _ hone
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hx
  have hI : ∀ k, ((Chains.push θ.toOrderHom.uliftMap v).obj k).I = (v.obj k).I := fun k => by
    rw [Chains.push_obj]
    exact Set.image_congr (fun c hc => hθ c ((v.obj k).left_le c hc)) |>.trans (Set.image_id' _)
  refine (map_app_sigma_congr (h.app d x) v _ (hθ a le_rfl) (hθ b hab) hI).symm.trans
    (Eq.trans ?_ (map_app_sigma_congr (h'.app d x) v _ (hθ a le_rfl) (hθ b hab) hI))
  exact congrArg (fun F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C =>
      (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d' v⟩ : Σ A B : C, (sHom A B).obj d')) hx

/-- The `i`-th map takes the simplices over `0` to the degeneracies of the vertex of `m i`, and
all of them take the simplices over `1` to the same simplices as the member `i₀`. -/
structure IsConstantAtZero (m : ι → C) (i₀ : ι) (h : ι → (L ⟶ SimplicialNerve C))
    (τ : L ⟶ Δ[1]) : Prop where
  bot : ∀ (i : ι) (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 0) →
    (h i).app d x =
      (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf (m i))
  top : ∀ (i : ι) (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 1) →
    (h i).app d x = (h i₀).app d x

variable {h : ι → (L ⟶ SimplicialNerve C)} {τ : L ⟶ Δ[1]}

theorem IsConstantAtZero.comp (H : IsConstantAtZero m i₀ h τ) (f : L' ⟶ L) :
    IsConstantAtZero m i₀ (fun i => f ≫ h i) (f ≫ τ) :=
  ⟨fun i d x hx => H.bot i d (f.app d x) hx, fun i d x hx => H.top i d (f.app d x) hx⟩

/-- The simplices of such maps have the bottoms `m i` on their part over `0`. -/
theorem IsConstantAtZero.isBottomed (H : IsConstantAtZero m i₀ h τ) {d : SimplexCategoryᵒᵖ}
    (x : L.obj d) : IsBottomed m i₀ (fun i => (h i).app d x) (thr τ x) :=
  ⟨fun i a b d' v _ hb => sigma_of_bot (H.bot i) x a b d' v hb,
    fun i a b d' v ha _ => sigma_of_top (H.top i) x a b d' v ha⟩

/-- The map with the new bottom. -/
noncomputable def nerveMap (H : IsConstantAtZero m i₀ h τ) : L ⟶ SimplicialNerve C where
  app d := ↾fun x => T.functor (H.isBottomed x)
  naturality d d' θ := by
    ext x
    have key : ∀ (σ' : ι → EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) C)
        (t' : ULift.{v} (Fin (d'.unop.len + 1)) →o Fin 2) (p : IsBottomed m i₀ σ' t'),
        σ' = (fun i =>
          (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet ((h i).app d x)) →
        t' = (thr τ x).comp θ.unop.toOrderHom.uliftMap →
        T.functor p = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
          (T.functor (H.isBottomed x)) := by
      rintro σ' t' p rfl rfl
      exact T.functor_comap (H.isBottomed x) _ p
    exact key _ _ _ (funext fun i => NatTrans.naturality_apply (h i) θ x) (thr_map τ θ x)

/-- The map with the new bottom commutes with maps into its source. -/
theorem comp_nerveMap (H : IsConstantAtZero m i₀ h τ) (f : L' ⟶ L) :
    f ≫ T.nerveMap H = T.nerveMap (H.comp f) :=
  rfl

/-- The map with the new bottom is constant at the vertex of `m'` on the simplices over `0`. -/
theorem nerveMap_app_of_zero (H : IsConstantAtZero m i₀ h τ) {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 0) :
    (T.nerveMap H).app d x =
      (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf m') := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (T.functor_sigma (H.isBottomed x) i j
    ((thr τ x).monotone (SimplicialThickening.Path.le
      ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  refine (T.sigma_bottomApp_zero (hx _) (hx _) _ _ _).trans ?_
  exact (vertexOf_sigma m' _ _
    (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm

/-- The map with the new bottom agrees with the given ones on the simplices over `1`. -/
theorem nerveMap_app_of_one (H : IsConstantAtZero m i₀ h τ) {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 1) : (T.nerveMap H).app d x = (h i₀).app d x := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (T.functor_sigma (H.isBottomed x) i j
    ((thr τ x).monotone (SimplicialThickening.Path.le
      ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  exact T.sigma_bottomApp_one (hx _) (hx _) _ _ _

/-- A map is the map with the new bottom if it is constant at the vertex of `m'` over `0`,
agrees with the given ones over `1`, and takes each chain from `0` to `1` to the transfer of
the values of the given ones. -/
theorem nerveMap_eq (H : IsConstantAtZero m i₀ h τ) (g : L ⟶ SimplicialNerve C)
    (hbot : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 0) →
      g.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf m'))
    (htop : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 1) →
      (h i₀).app d x = g.app d x)
    (hleg : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (a b : ULift.{v} (Fin (d.unop.len + 1)))
      (ha : thr τ x a = 0) (hb : thr τ x b = 1) (d' : SimplexCategoryᵒᵖ)
      (v : (Chains a b).obj d'),
      (⟨m', ((h i₀).app d x).obj ⟨b⟩, T.map fun i => (H.isBottomed x).leg ha hb v i⟩ :
        Σ A B : C, (sHom A B).obj d') =
        ⟨(g.app d x).obj ⟨a⟩, (g.app d x).obj ⟨b⟩, ((g.app d x).map ⟨a⟩ ⟨b⟩).app d' v⟩) :
    T.nerveMap H = g := by
  ext d x
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' v => ?_
  have hab : thr τ x a ≤ thr τ x b :=
    (thr τ x).monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0))
  refine (T.functor_sigma (H.isBottomed x) a b hab v).trans ?_
  rcases Fin.exists_fin_two.1 ⟨thr τ x b, rfl⟩ with hb | hb
  · have ha : thr τ x a = 0 := le_antisymm (hb ▸ hab) (Fin.zero_le _)
    exact (T.sigma_bottomApp_zero ha hb _ _ _).trans (sigma_of_bot hbot x a b d' v hb).symm
  · rcases Fin.exists_fin_two.1 ⟨thr τ x a, rfl⟩ with ha | ha
    · exact (T.sigma_bottomApp_zero_one ha hb _ _ _).trans (hleg d x a b ha hb d' v)
    · exact (T.sigma_bottomApp_one ha hb _ _ _).trans (sigma_of_top htop x a b d' v ha)

/-- The values out of the bottoms of a family whose `i`-th member is the map with a new bottom
are the transfers. -/
theorem leg_eq_map {κ : Type w} {n : κ → C} {j₀ : κ} {g : κ → (L ⟶ SimplicialNerve C)}
    (G : IsConstantAtZero n j₀ g τ) (j : κ) {k : ι → C} (S : BottomTransfer k (n j))
    (H : IsConstantAtZero k i₀ h τ) (hgj : g j = S.nerveMap H)
    {d : SimplexCategoryᵒᵖ} (x : L.obj d) {a b : ULift.{v} (Fin (d.unop.len + 1))}
    (ha : thr τ x a = 0) (hb : thr τ x b = 1) {d' : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d') :
    (⟨n j, _, (G.isBottomed x).leg ha hb v j⟩ : Σ A B : C, (sHom A B).obj d') =
      ⟨n j, _, S.map fun i => (H.isBottomed x).leg ha hb v i⟩ := by
  refine (mk_sCast _ _ _).trans ?_
  refine (congrArg (fun φ : L ⟶ SimplicialNerve C =>
    (⟨(φ.app d x).obj ⟨a⟩, (φ.app d x).obj ⟨b⟩, ((φ.app d x).map ⟨a⟩ ⟨b⟩).app d' v⟩ :
      Σ A B : C, (sHom A B).obj d')) hgj).trans ?_
  exact (S.functor_sigma (H.isBottomed x) a b (ha ▸ Fin.zero_le _) v).trans
    (S.sigma_bottomApp_zero_one ha hb _ _ _)

end BottomTransfer

end CoherentNerve
