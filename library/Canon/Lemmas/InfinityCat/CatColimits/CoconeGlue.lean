import Canon.Lemmas.InfinityCat.CatColimits.StrictCocone
import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# Gluing a strict cocone to maps out of its apex

Let `U` be a strict cocone with apex `a` under a diagram `p` in a coherent nerve, let `τ` be a
map of the shape to `Δ[1]`, and let `h` be a second diagram of the same shape that is constant at
`a` over `0`.  The two glue to a diagram that is `p` over `0` and `h` over `1`: a path that
crosses from `0` to `1` goes to the value of the cocone on its part over `0` followed by the value
of `h`.  This turns strict cocones into cocones, and maps out of the apex into cocones under `p`.

## Main definitions and results

* `CoherentNerve.StrictCocone.IsBasedAt h τ a`: the hypothesis on `h`.
* `CoherentNerve.StrictCocone.glue`: the glued diagram.
* `CoherentNerve.StrictCocone.glue_app_of_zero`, `CoherentNerve.StrictCocone.glue_app_of_one`:
  its two parts.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

namespace Chains

variable {J : Type v} [LinearOrder J]

/-- The part over `0` of a path, followed by the new greatest element. -/
def cutFunctor (t : J →o Fin 2) (i j : J) (hi : t i = 0) :
    (SimplicialThickening.mk i ⟶ SimplicialThickening.mk j) ⥤
      (SimplicialThickening.mk (↑i : WithTop J) ⟶ SimplicialThickening.mk ⊤) where
  obj P :=
    { I := WithTop.some '' {x | x ∈ P.I ∧ t x = 0} ∪ {⊤}
      left := Or.inl ⟨i, ⟨P.left, hi⟩, rfl⟩
      right := Or.inr rfl
      left_le := fun k hk => by
        rcases hk with ⟨x, hx, rfl⟩ | rfl
        · exact WithTop.coe_le_coe.2 (P.left_le x hx.1)
        · exact le_top
      le_right := fun k _ => le_top }
  map f := ⟨⟨⟨Set.union_subset_union
    (Set.image_mono fun _ hx => ⟨f.1.1.1 hx.1, hx.2⟩) subset_rfl⟩⟩⟩

/-- The part over `0` of a chain of paths, followed by the new greatest element. -/
def cut (t : J →o Fin 2) {i j : J} (hi : t i = 0) {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) : (Chains (↑i : WithTop J) ⊤).obj d :=
  s ⋙ cutFunctor t i j hi

/-- A composite through an element over `0` cuts to the composite of the first chain and the cut
of the second. -/
theorem cut_comp_zero (t : J →o Fin 2) {i c j : J} (hi : t i = 0) (hc : t c = 0)
    {d : SimplexCategoryᵒᵖ} (s : (Chains i c).obj d) (s' : (Chains c j).obj d) :
    cut t hi (comp s s') = comp (push WithTop.coeOrderHom.toOrderHom s) (cut t hc s') := by
  refine ext (a := (↑i : WithTop J)) (b := ⊤) fun k => Set.ext fun z => ?_
  change z ∈ WithTop.some '' {x | x ∈ (s.obj k).I ∪ (s'.obj k).I ∧ t x = 0} ∪ {⊤} ↔
    z ∈ WithTop.some '' (s.obj k).I ∪ (WithTop.some '' {x | x ∈ (s'.obj k).I ∧ t x = 0} ∪ {⊤})
  constructor
  · rintro (⟨x, ⟨hx | hx, hx0⟩, rfl⟩ | rfl)
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl ⟨x, ⟨hx, hx0⟩, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | rfl)
    · exact Or.inl ⟨x, ⟨Or.inl hx, le_antisymm
        (hc ▸ t.monotone ((s.obj k).le_right x hx)) (Fin.zero_le _)⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨Or.inr hx.1, hx.2⟩, rfl⟩
    · exact Or.inr rfl

/-- A composite through an element over `1` cuts to the cut of the first chain. -/
theorem cut_comp_one (t : J →o Fin 2) {i c j : J} (hi : t i = 0) (hc : t c = 1)
    {d : SimplexCategoryᵒᵖ} (s : (Chains i c).obj d) (s' : (Chains c j).obj d) :
    cut t hi (comp s s') = cut t hi s := by
  refine ext (a := (↑i : WithTop J)) (b := ⊤) fun k => Set.ext fun z => ?_
  change z ∈ WithTop.some '' {x | x ∈ (s.obj k).I ∪ (s'.obj k).I ∧ t x = 0} ∪ {⊤} ↔
    z ∈ WithTop.some '' {x | x ∈ (s.obj k).I ∧ t x = 0} ∪ {⊤}
  constructor
  · rintro (⟨x, ⟨hx | hx, hx0⟩, rfl⟩ | rfl)
    · exact Or.inl ⟨x, ⟨hx, hx0⟩, rfl⟩
    · exact absurd (hc.symm.le.trans ((t.monotone ((s'.obj k).left_le x hx)).trans hx0.le))
        (by decide)
    · exact Or.inr rfl
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact Or.inl ⟨x, ⟨Or.inl hx.1, hx.2⟩, rfl⟩
    · exact Or.inr rfl

/-- Cutting commutes with images. -/
theorem push_cut {J' : Type v} [LinearOrder J'] (φ : J' →o J) (t : J →o Fin 2) {i j : J'}
    (hi : t (φ i) = 0) {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    push φ.withTopMap (cut (t.comp φ) hi s) = cut t hi (push φ s) := by
  refine ext (a := (↑(φ i) : WithTop J)) (b := ⊤) fun k => Set.ext fun z => ?_
  change z ∈ φ.withTopMap '' (WithTop.some '' {x | x ∈ (s.obj k).I ∧ t (φ x) = 0} ∪ {⊤}) ↔
    z ∈ WithTop.some '' {x | x ∈ φ '' (s.obj k).I ∧ t x = 0} ∪ {⊤}
  constructor
  · rintro ⟨w, (⟨x, hx, rfl⟩ | rfl), rfl⟩
    · exact Or.inl ⟨φ x, ⟨⟨x, hx.1, rfl⟩, hx.2⟩, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨y, ⟨⟨x, hx, rfl⟩, hy⟩, rfl⟩ | rfl)
    · exact ⟨↑x, Or.inl ⟨x, ⟨hx, hy⟩, rfl⟩, rfl⟩
    · exact ⟨⊤, Or.inr rfl, rfl⟩

end Chains

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace StrictCocone

/-- The objects of a glued diagram: the first for `0` and the second for `1`. -/
def glueObj (ε : Fin 2) (x y : C) : C :=
  match ε with
  | 0 => x
  | 1 => y

/-- A simplex of maps with a new source equal to the old one. -/
def fromEq {x x' y : C} (h : x = x') {d : SimplexCategoryᵒᵖ} (w : (sHom x y).obj d) :
    (sHom x' y).obj d :=
  h ▸ w

theorem fromEq_sComp {x x' y z : C} (h : x = x') {d : SimplexCategoryᵒᵖ}
    (w : (sHom x y).obj d) (w' : (sHom y z).obj d) :
    fromEq h (sComp w w') = sComp (fromEq h w) w' := by
  subst h
  rfl

theorem fromEq_map {x x' y : C} (h : x = x') {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (w : (sHom x y).obj d) :
    fromEq h ((sHom x y).map θ w) = (sHom x' y).map θ (fromEq h w) := by
  subst h
  rfl

/-- The value of a glued diagram from an object marked `ε` to an object marked `ε'`: the first
value `P`, the value `u` of the cocone followed by the second value `Q`, or `Q`. -/
noncomputable def glueApp {a : C} : ∀ (ε ε' : Fin 2), ε ≤ ε' → ∀ {x x' y y' : C},
    (ε = 0 → y = a) → ∀ {d : SimplexCategoryᵒᵖ}, (sHom x x').obj d → (sHom y y').obj d →
      (ε = 0 → (sHom x a).obj d) → (sHom (glueObj ε x y) (glueObj ε' x' y')).obj d
  | 0, 0, _, _, _, _, _, _, _, P, _, _ => P
  | 0, 1, _, _, _, _, _, hy, _, _, Q, u => sComp (u rfl) (fromEq (hy rfl) Q)
  | 1, 0, h, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, _, _, _, Q, _ => Q

theorem glueApp_id {a : C} : ∀ (ε : Fin 2) {x y : C} (hy : ε = 0 → y = a)
    (d : SimplexCategoryᵒᵖ) (u : ε = 0 → (sHom x a).obj d),
    glueApp ε ε le_rfl hy (sId x d) (sId y d) u = sId (glueObj ε x y) d
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl

theorem glueApp_map {a : C} : ∀ (ε ε' : Fin 2) (hle : ε ≤ ε') {x x' y y' : C}
    (hy : ε = 0 → y = a) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (P : (sHom x x').obj d)
    (Q : (sHom y y').obj d) (u : ε = 0 → (sHom x a).obj d) (u' : ε = 0 → (sHom x a).obj d')
    (_ : ∀ h, u' h = (sHom x a).map θ (u h)),
    glueApp ε ε' hle hy ((sHom x x').map θ P) ((sHom y y').map θ Q) u' =
      (sHom (glueObj ε x y) (glueObj ε' x' y')).map θ (glueApp ε ε' hle hy P Q u)
  | 0, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | 0, 1, _, _, _, _, _, hy, _, _, θ, _, Q, u, u', hu => by
    change sComp (u' rfl) (fromEq (hy rfl) _) = _
    rw [hu rfl]
    exact (congrArg (sComp _) (fromEq_map (hy rfl) θ Q)).trans (sComp_map θ _ _).symm
  | 1, 0, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl

theorem glueApp_comp {a : C} : ∀ (ε₁ ε₂ ε₃ : Fin 2) (h₁₂ : ε₁ ≤ ε₂) (h₂₃ : ε₂ ≤ ε₃)
    {x₁ x₂ x₃ y₁ y₂ y₃ : C} (hy₁ : ε₁ = 0 → y₁ = a) (hy₂ : ε₂ = 0 → y₂ = a)
    {d : SimplexCategoryᵒᵖ} (P : (sHom x₁ x₂).obj d) (P' : (sHom x₂ x₃).obj d)
    (Q : (sHom y₁ y₂).obj d) (Q' : (sHom y₂ y₃).obj d) (u : ε₁ = 0 → (sHom x₁ a).obj d)
    (u' : ε₂ = 0 → (sHom x₂ a).obj d) (u'' : ε₁ = 0 → (sHom x₁ a).obj d)
    (_ : ∀ h₁ h₂, u'' h₁ = sComp P (u' h₂)) (_ : ε₂ = 1 → ∀ h₁, u'' h₁ = u h₁)
    (_ : ε₂ = 0 → (⟨y₁, y₂, Q⟩ : Σ A B : C, (sHom A B).obj d) = ⟨a, a, sId a d⟩),
    glueApp ε₁ ε₃ (h₁₂.trans h₂₃) hy₁ (sComp P P') (sComp Q Q') u'' =
      sComp (glueApp ε₁ ε₂ h₁₂ hy₁ P Q u) (glueApp ε₂ ε₃ h₂₃ hy₂ P' Q' u')
  | 0, 0, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | 0, 0, 1, _, _, _, _, _, y₁, y₂, _, hy₁, hy₂, _, P, _, Q, Q', _, u', u'', hu, _, hQ => by
    obtain rfl := hy₁ rfl
    obtain rfl := hy₂ rfl
    have h' := hQ rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    subst h'
    change sComp (u'' rfl) (sComp (sId _ _) Q') = sComp P (sComp (u' rfl) Q')
    rw [sId_comp, hu rfl rfl, sComp_assoc]
  | 0, 1, 1, _, _, _, _, _, _, _, _, hy₁, _, _, _, _, Q, Q', u, _, u'', _, hu, _ => by
    change sComp (u'' rfl) (fromEq (hy₁ rfl) (sComp Q Q')) =
      sComp (sComp (u rfl) (fromEq (hy₁ rfl) Q)) Q'
    rw [hu rfl rfl, fromEq_sComp, sComp_assoc]
  | 1, 1, 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | 0, 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)

variable {K K' : SSet.{v}} {p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {a : C}

/-- The diagram `h` takes the simplices over `0` to the degeneracies of the vertex of `a`. -/
def IsBasedAt (h : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C) (τ : K ⟶ Δ[1])
    (a : C) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d), (∀ i, thr.{v, v} τ x i = 0) →
    h.app d ⟨x⟩ = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf a)

variable {h : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {τ : K ⟶ Δ[1]}

theorem IsBasedAt.comp (H : IsBasedAt h τ a) (f : K' ⟶ K) :
    IsBasedAt (SSet.uliftFunctor.{u, v}.map f ≫ h) (f ≫ τ) a :=
  fun d x hx => H d (f.app d x) hx

/-- The values of a based diagram over `0` are identities of the apex. -/
theorem IsBasedAt.sigma (H : IsBasedAt h τ a) {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (i j : ULift.{v} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (hj : thr.{v, v} τ σ j = 0) :
    (⟨(h.app e ⟨σ⟩).obj ⟨i⟩, (h.app e ⟨σ⟩).obj ⟨j⟩, ((h.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩ :
        Σ A B : C, (sHom A B).obj d) = ⟨a, a, sId a d⟩ := by
  let θ : e.unop ⟶ e.unop := SimplexCategory.Hom.mk
    ⟨fun c => min c j.down, fun _ _ hc => min_le_min hc le_rfl⟩
  have hθ : ∀ c, c ≤ j → θ.toOrderHom.uliftMap c = c := fun c hc =>
    ULift.ext _ _ (min_eq_left hc)
  have hzero : ∀ c, thr.{v, v} τ (K.map θ.op σ) c = 0 := fun c => by
    rw [thr_map]
    exact le_antisymm (hj ▸ (thr τ σ).monotone (ULift.down_le.1 (min_le_right c.down j.down)))
      (Fin.zero_le _)
  have hx := H e _ hzero
  have hn : h.app e ⟨K.map θ.op σ⟩ = (SimplicialNerve C).map θ.op (h.app e ⟨σ⟩) :=
    NatTrans.naturality_apply h θ.op ⟨σ⟩
  rw [hn] at hx
  have hij : i ≤ j := SimplicialThickening.Path.le (s.obj 0)
  refine (map_app_sigma_congr (h.app e ⟨σ⟩) s (Chains.push θ.toOrderHom.uliftMap s) (hθ i hij)
    (hθ j le_rfl) fun k => ?_).symm.trans ?_
  · rw [Chains.push_obj]
    exact Set.image_congr (fun c hc => hθ c ((s.obj k).le_right c hc)) |>.trans (Set.image_id' _)
  · refine Eq.trans (congrArg (fun F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (e.unop.len + 1)))) C =>
        (⟨F.obj ⟨i⟩, F.obj ⟨j⟩, (F.map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ A B : C, (sHom A B).obj d)) hx) ?_
    exact vertexOf_sigma a _ _
      (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap s)

theorem IsBasedAt.obj_eq (H : IsBasedAt h τ a) {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (i : ULift.{v} (Fin (e.unop.len + 1))) (hi : thr.{v, v} τ σ i = 0) :
    (h.app e ⟨σ⟩).obj ⟨i⟩ = a :=
  congrArg Sigma.fst (H.sigma σ i i (Chains.id i (op ⦋0⦌)) hi)

/-- The coherent diagram of a glued simplex. -/
noncomputable def glueDiagram (U : StrictCocone p a) (H : IsBasedAt h τ a)
    {e : SimplexCategoryᵒᵖ} (σ : K.obj e) :
    Diagram fun i : ULift.{v} (Fin (e.unop.len + 1)) =>
      glueObj (thr.{v, v} τ σ i) ((p.app e ⟨σ⟩).obj ⟨i⟩) ((h.app e ⟨σ⟩).obj ⟨i⟩) where
  app i j d s := glueApp (thr τ σ i) (thr τ σ j)
    ((thr τ σ).monotone (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0)))
    (H.obj_eq σ i) (((p.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s) (((h.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s)
    fun hi => U.app σ i (Chains.cut (thr τ σ) hi s)
  app_map i j d d' θ s := by
    refine Eq.trans ?_ (glueApp_map _ _ _ (H.obj_eq σ i) θ _ _ _
      (fun hi => U.app σ i (Chains.cut (thr τ σ) hi ((Chains i j).map θ s)))
      fun hi => U.app_map σ i θ (Chains.cut (thr τ σ) hi s))
    exact congrArg₂ (fun P Q => glueApp _ _ _ _ P Q _)
      (NatTrans.naturality_apply ((p.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩) θ s)
      (NatTrans.naturality_apply ((h.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩) θ s)
  app_id i d := by
    refine Eq.trans ?_ (glueApp_id (thr τ σ i) (H.obj_eq σ i) d
      fun hi => U.app σ i (Chains.cut (thr τ σ) hi (Chains.id i d)))
    exact congrArg₂ (fun P Q => glueApp _ _ _ _ P Q _)
      (map_app_id (show EnrichedFunctor SSet.{v} _ C from p.app e ⟨σ⟩) i d)
      (map_app_id (show EnrichedFunctor SSet.{v} _ C from h.app e ⟨σ⟩) i d)
  app_comp i c j d s s' := by
    refine Eq.trans (congrArg₂ (fun P Q => glueApp _ _ _ _ P Q _)
      (map_app_comp (show EnrichedFunctor SSet.{v} _ C from p.app e ⟨σ⟩) s s')
      (map_app_comp (show EnrichedFunctor SSet.{v} _ C from h.app e ⟨σ⟩) s s')) ?_
    exact glueApp_comp _ _ _
      ((thr τ σ).monotone (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0)))
      ((thr τ σ).monotone (SimplicialThickening.Path.le ((s' : ComposableArrows _ _).obj 0)))
      (H.obj_eq σ i) (H.obj_eq σ c) _ _ _ _ _ _ _
      (fun hi hc => (congrArg (U.app σ i) (Chains.cut_comp_zero _ hi hc s s')).trans
        (U.app_comp σ i c s _))
      (fun hc hi => congrArg (U.app σ i) (Chains.cut_comp_one _ hi hc s s'))
      fun hc => H.sigma σ i c s hc

/-- The value of a glued diagram, with its source and target. -/
theorem glueDiagram_sigma_comap (U : StrictCocone p a) (H : IsBasedAt h τ a)
    {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (σ : K.obj e)
    (i j : ULift.{v} (Fin (e'.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) :
    (⟨_, _, (glueDiagram U H (K.map φ σ)).app i j d s⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨_, _, (glueDiagram U H σ).app (φ.unop.toOrderHom.uliftMap i)
        (φ.unop.toOrderHom.uliftMap j) d (Chains.push φ.unop.toOrderHom.uliftMap s)⟩ := by
  have key : ∀ (σp σh : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (e'.unop.len + 1)))) C)
      (t : ULift.{v} (Fin (e'.unop.len + 1)) →o Fin 2) (hy : t i = 0 → σh.obj ⟨i⟩ = a)
      (hle : t i ≤ t j) (u : t i = 0 → (sHom (σp.obj ⟨i⟩) a).obj d),
      σp = (SimplicialThickening.functor φ.unop.toOrderHom.uliftMap).comp SSet (p.app e ⟨σ⟩) →
      σh = (SimplicialThickening.functor φ.unop.toOrderHom.uliftMap).comp SSet (h.app e ⟨σ⟩) →
      t = (thr.{v, v} τ σ).comp φ.unop.toOrderHom.uliftMap →
      (∀ (hi : t i = 0) (hi' : thr.{v, v} τ σ (φ.unop.toOrderHom.uliftMap i) = 0),
        (⟨_, u hi⟩ : Σ b : C, (sHom b a).obj d) =
          ⟨_, U.app σ (φ.unop.toOrderHom.uliftMap i) (Chains.cut (thr τ σ) hi'
            (Chains.push φ.unop.toOrderHom.uliftMap s))⟩) →
      (⟨_, _, glueApp (t i) (t j) hle hy ((σp.map ⟨i⟩ ⟨j⟩).app d s)
          ((σh.map ⟨i⟩ ⟨j⟩).app d s) u⟩ : Σ A B : C, (sHom A B).obj d) =
        ⟨_, _, (glueDiagram U H σ).app (φ.unop.toOrderHom.uliftMap i)
          (φ.unop.toOrderHom.uliftMap j) d (Chains.push φ.unop.toOrderHom.uliftMap s)⟩ := by
    rintro σp σh t hy hle u rfl rfl rfl hu
    obtain rfl : u = fun hi => U.app σ (φ.unop.toOrderHom.uliftMap i)
        (Chains.cut (thr τ σ) hi (Chains.push φ.unop.toOrderHom.uliftMap s)) :=
      funext fun hi => eq_of_heq (Sigma.mk.inj_iff.1 (hu hi hi)).2
    rfl
  refine key _ _ _ _ _ _ (NatTrans.naturality_apply p φ ⟨σ⟩) (NatTrans.naturality_apply h φ ⟨σ⟩)
    (thr_map τ φ σ) fun hi hi' => ?_
  refine (U.app_push φ σ i _).trans ?_
  have e₀ : Chains.cut (thr.{v, v} τ (K.map φ σ)) hi s =
      Chains.cut ((thr.{v, v} τ σ).comp φ.unop.toOrderHom.uliftMap) hi' s := by
    congr 1
    exact thr_map τ φ σ
  rw [e₀, Chains.push_cut]

/-- The diagram glued from a strict cocone and a diagram that is constant at its apex over
`0`. -/
noncomputable def glue (U : StrictCocone p a) (H : IsBasedAt h τ a) :
    SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C where
  app e := ↾fun σ => (glueDiagram U H σ.down).toFunctor
  naturality e e' φ := by
    ext σ
    exact enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d s =>
      glueDiagram_sigma_comap U H φ σ.down i j s

/-- Gluing commutes with restriction of the shape. -/
theorem comp_glue (U : StrictCocone p a) (H : IsBasedAt h τ a) (f : K' ⟶ K) :
    SSet.uliftFunctor.{u, v}.map f ≫ U.glue H = (U.comap f).glue (H.comp f) :=
  rfl

theorem glueApp_sigma_zero {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 0) (hle : ε ≤ ε')
    {x x' y y' : C} (hy : ε = 0 → y = a) {d : SimplexCategoryᵒᵖ} (P : (sHom x x').obj d)
    (Q : (sHom y y').obj d) (u : ε = 0 → (sHom x a).obj d) :
    (⟨_, _, glueApp ε ε' hle hy P Q u⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, x', P⟩ := by
  subst hε hε'
  rfl

theorem glueApp_sigma_one {ε ε' : Fin 2} (hε : ε = 1) (hε' : ε' = 1) (hle : ε ≤ ε')
    {x x' y y' : C} (hy : ε = 0 → y = a) {d : SimplexCategoryᵒᵖ} (P : (sHom x x').obj d)
    (Q : (sHom y y').obj d) (u : ε = 0 → (sHom x a).obj d) :
    (⟨_, _, glueApp ε ε' hle hy P Q u⟩ : Σ A B : C, (sHom A B).obj d) = ⟨y, y', Q⟩ := by
  subst hε hε'
  rfl

/-- A glued value from `0` to `1` is the value of the cocone followed by that of the second
diagram. -/
theorem glueApp_sigma_comp {b : C} {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 1) (hle : ε ≤ ε')
    {x x' y y' : C} (hy : ε = 0 → y = a) {d : SimplexCategoryᵒᵖ} (P : (sHom x x').obj d)
    (Q : (sHom y y').obj d) (u : ε = 0 → (sHom x a).obj d) (R : (sHom a b).obj d)
    (hQ : (⟨y, y', Q⟩ : Σ A B : C, (sHom A B).obj d) = ⟨a, b, R⟩) :
    (⟨_, _, glueApp ε ε' hle hy P Q u⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨x, b, sComp (u hε) R⟩ := by
  subst hε hε'
  obtain rfl := hy rfl
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hQ).2)
  obtain rfl := eq_of_heq h
  rfl

/-- A glued value from `0` to `1`, when the second diagram is constant at the apex, is the value
of the cocone. -/
theorem glueApp_sigma_cut {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 1) (hle : ε ≤ ε')
    {x x' y y' : C} (hy : ε = 0 → y = a) {d : SimplexCategoryᵒᵖ} (P : (sHom x x').obj d)
    (Q : (sHom y y').obj d) (u : ε = 0 → (sHom x a).obj d)
    (hQ : (⟨y, y', Q⟩ : Σ A B : C, (sHom A B).obj d) = ⟨a, a, sId a d⟩) :
    (⟨_, _, glueApp ε ε' hle hy P Q u⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, a, u hε⟩ :=
  (glueApp_sigma_comp hε hε' hle hy P Q u (sId a d) hQ).trans
    (congrArg (fun z => (⟨x, a, z⟩ : Σ A B : C, (sHom A B).obj d)) (sComp_id (u hε)))

/-- The glued diagram agrees with the first one over `0`. -/
theorem glue_app_of_zero (U : StrictCocone p a) (H : IsBasedAt h τ a) {e : SimplexCategoryᵒᵖ}
    (σ : K.obj e) (hσ : ∀ i, thr.{v, v} τ σ i = 0) : (U.glue H).app e ⟨σ⟩ = p.app e ⟨σ⟩ :=
  enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ _ _ =>
    glueApp_sigma_zero (hσ i) (hσ j) _ _ _ _ _

/-- The glued diagram agrees with the second one over `1`. -/
theorem glue_app_of_one (U : StrictCocone p a) (H : IsBasedAt h τ a) {e : SimplexCategoryᵒᵖ}
    (σ : K.obj e) (hσ : ∀ i, thr.{v, v} τ σ i = 1) : (U.glue H).app e ⟨σ⟩ = h.app e ⟨σ⟩ :=
  enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ _ _ =>
    glueApp_sigma_one (hσ i) (hσ j) _ _ _ _ _

end StrictCocone

end CoherentNerve
