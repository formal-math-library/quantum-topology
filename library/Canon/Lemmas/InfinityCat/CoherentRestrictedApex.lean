import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.CoherentFactor

/-!
# Restricting the apex of maps to a coherent nerve

Let `j : e ⟶ m` be a morphism of a simplicial category along which simplices of morphisms lift in
at most one way, and `h : L ⟶ N C` a map to the coherent nerve with a map `τ : L ⟶ Δ[1]`, constant
at `m` over `1`.  If the values of `h` from the part over `0` to the part over `1` factor through
`j`, then `h` is the end of a homotopy that starts at a map with the apex `e`, is constant over `0`
and is `j` over `1`.

## Main definitions and results

* `CoherentNerve.IsApexedThrough`: the hypothesis on a simplex.
* `CoherentNerve.restrictApex`: the homotopy.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {e m : C}

/-- The objects with the restricted apex: it is `e` at the start of the interval. -/
def restrictedObj (e : C) : Fin 2 → Fin 2 → C → C
  | 1, 0, _ => e
  | 0, _, x => x
  | 1, 1, x => x

/-- A map to the apex as a map to an object equal to it. -/
def homTo (j : e ⟶ m) : ∀ {x : C}, x = m → (e ⟶ x)
  | _, rfl => j

/-- The maps from the objects with the restricted apex. -/
def restrictedHom (j : e ⟶ m) :
    ∀ (p q : Fin 2) {x : C}, (p = 1 → x = m) → (restrictedObj e p q x ⟶ x)
  | 1, 0, _, h => homTo j (h rfl)
  | 0, _, x, _ => 𝟙 x
  | 1, 1, x, _ => 𝟙 x

/-- Simplices of morphisms lift in at most one way along a morphism. -/
def IsStrictMono (j : e ⟶ m) : Prop :=
  ∀ (x : C) (d : SimplexCategoryᵒᵖ),
    Function.Injective fun w : (sHom x e).obj d => sComp w (constSimplex j d)

/-- Simplices of morphisms lift in one way along an identity. -/
theorem isStrictMono_id (x : C) : IsStrictMono (𝟙 x) := fun _ d a b hab => by
  have : sComp a (constSimplex (𝟙 x) d) = sComp b (constSimplex (𝟙 x) d) := hab
  rwa [constSimplex_id, sComp_id, sComp_id] at this

/-- Simplices of morphisms lift in at most one way from the restricted objects. -/
theorem IsStrictMono.restrictedHom {j : e ⟶ m} (hj : IsStrictMono j) :
    ∀ (p q : Fin 2) {x : C} (h : p = 1 → x = m), IsStrictMono (restrictedHom j p q h)
  | 1, 0, _, h => by
    obtain rfl := h rfl
    exact hj
  | 0, _, x, _ => isStrictMono_id x
  | 1, 1, x, _ => isStrictMono_id x

variable {J : Type v} [LinearOrder J]

/-- A simplicial functor is constant at `m` on the part marked `1`, and its values from the part
marked `0` to this part factor through `j`. -/
structure IsApexedThrough (j : e ⟶ m) (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (p : J →o Fin 2) : Prop where
  top : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), p a = 1 → p b = 1 →
    (⟨σ.obj ⟨a⟩, σ.obj ⟨b⟩, (σ.map ⟨a⟩ ⟨b⟩).app d v⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨m, m, sId m d⟩
  cross : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), p a = 0 → p b = 1 →
    ∃ y : (sHom (σ.obj ⟨a⟩) e).obj d,
      (⟨σ.obj ⟨a⟩, m, sComp y (constSimplex j d)⟩ : Σ A B : C, (sHom A B).obj d) =
        ⟨σ.obj ⟨a⟩, σ.obj ⟨b⟩, (σ.map ⟨a⟩ ⟨b⟩).app d v⟩

namespace IsApexedThrough

variable {j : e ⟶ m} {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} {p : J →o Fin 2}

/-- The functor is `m` on the part marked `1`. -/
theorem obj_eq (H : IsApexedThrough j σ p) (a : J) (ha : p a = 1) : σ.obj ⟨a⟩ = m :=
  congrArg Sigma.fst (H.top a a (op ⦋0⦌) (Chains.id a _) ha ha)

/-- A value factors through the maps from the objects with the restricted apex. -/
theorem exists_factor {A B : C} {d : SimplexCategoryᵒᵖ} {w : (sHom A B).obj d} :
    ∀ {s t s' t' : Fin 2}, s ≤ t → s' ≤ t' → ∀ (hA : s = 1 → A = m) (hB : t = 1 → B = m),
      (s = 1 → t = 1 → (⟨A, B, w⟩ : Σ A B : C, (sHom A B).obj d) = ⟨m, m, sId m d⟩) →
      (s = 0 → t = 1 → ∃ y : (sHom A e).obj d,
        (⟨A, m, sComp y (constSimplex j d)⟩ : Σ A B : C, (sHom A B).obj d) = ⟨A, B, w⟩) →
      ∃ y : (sHom (restrictedObj e s s' A) (restrictedObj e t t' B)).obj d,
        sComp y (constSimplex (restrictedHom j t t' hB) d) =
          sComp (constSimplex (restrictedHom j s s' hA) d) w
  | s, 0, s', t', _, _, hA, _, _, _ =>
    ⟨sComp (constSimplex (restrictedHom j s s' hA) d) w,
      (congrArg (sComp (sComp (constSimplex (restrictedHom j s s' hA) d) w))
        (constSimplex_id B d)).trans (sComp_id _)⟩
  | s, 1, s', 1, _, _, hA, _, _, _ =>
    ⟨sComp (constSimplex (restrictedHom j s s' hA) d) w,
      (congrArg (sComp (sComp (constSimplex (restrictedHom j s s' hA) d) w))
        (constSimplex_id B d)).trans (sComp_id _)⟩
  | 0, 1, s', 0, _, _, hA, hB, _, h => by
    obtain ⟨y, hy⟩ := h rfl rfl
    obtain rfl := hB rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hy
    refine ⟨y, ?_⟩
    change sComp y (constSimplex j d) = sComp (constSimplex (𝟙 A) d) w
    rw [constSimplex_id, sId_comp, hy]
  | 1, 1, 0, 0, _, _, hA, hB, h, _ => by
    have hw := h rfl rfl
    obtain rfl := hB rfl
    obtain rfl := hA rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hw
    subst hw
    exact ⟨sId e d, (sId_comp _).trans (sComp_id _).symm⟩

/-- The maps from the objects with the restricted apex to the values. -/
def factorData (H : IsApexedThrough j σ p) (hj : IsStrictMono j) (q : J →o Fin 2) :
    FactorData σ where
  obj a := restrictedObj e (p a) (q a) (σ.obj ⟨a⟩)
  hom a := restrictedHom j (p a) (q a) (H.obj_eq a)
  injective _ b d := hj.restrictedHom (p b) (q b) (H.obj_eq b) _ d
  exists_factor a b d v :=
    exists_factor (p.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      (q.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      (H.obj_eq a) (H.obj_eq b) (H.top a b d v) (H.cross a b d v)

/-- The simplicial functor with the restricted apex. -/
def functor (H : IsApexedThrough j σ p) (hj : IsStrictMono j) (q : J →o Fin 2) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  (H.factorData hj q).functor

/-- The restriction of the apex commutes with the simplicial operators. -/
theorem functor_comap (H : IsApexedThrough j σ p) (hj : IsStrictMono j) (q : J →o Fin 2)
    {K : Type v} [LinearOrder K] (f : K →o J)
    (H' : IsApexedThrough j ((SimplicialThickening.functor f).comp SSet σ) (p.comp f)) :
    H'.functor hj (q.comp f) = (SimplicialThickening.functor f).comp SSet (H.functor hj q) :=
  (H.factorData hj q).functor_comap f

/-- The functor is the given one where the apex is not restricted. -/
theorem functor_eq (H : IsApexedThrough j σ p) (hj : IsStrictMono j) (q : J →o Fin 2)
    (h : ∀ a, p a = 1 → q a = 1) : H.functor hj q = σ := by
  have hx : ∀ (s t : Fin 2) (x : C) (hs : s = 1 → x = m), (s = 1 → t = 1) →
      ∃ hx : x = restrictedObj e s t x, eqToHom hx ≫ restrictedHom j s t hs = 𝟙 x := by
    intro s t x hs hst
    match s, t with
    | 0, t => exact ⟨rfl, Category.id_comp _⟩
    | 1, 1 => exact ⟨rfl, Category.id_comp _⟩
    | 1, 0 => exact absurd (hst rfl) (by decide)
  choose hobj hhom using fun a => hx (p a) (q a) (σ.obj ⟨a⟩) (H.obj_eq a) (h a)
  refine ((H.factorData hj q).eq_functor σ hobj fun a b d v => ?_).symm
  refine (congrArg (fun f => sComp _ (constSimplex f d)) (hhom b)).trans
    (Eq.trans ?_ (congrArg (fun f => sComp (constSimplex f d) _) (hhom a)).symm)
  rw [constSimplex_id, constSimplex_id, sComp_id, sId_comp]

/-- The functor is that of `j` where all vertices are at the apex. -/
theorem functor_eq_of_one (H : IsApexedThrough j σ p) (hj : IsStrictMono j) (q : J →o Fin 2)
    (hp : ∀ a, p a = 1) :
    H.functor hj q = ofOrderFunctor (q.monotone.functor ⋙ ComposableArrows.mk₁ j) := by
  have hx : ∀ (s t : Fin 2) (x : C) (hs : s = 1 → x = m) (h1 : s = 1),
      ∃ hx : (ComposableArrows.mk₁ j).obj t = restrictedObj e s t x,
        eqToHom hx ≫ restrictedHom j s t hs =
          (ComposableArrows.mk₁ j).map (homOfLE (Fin.le_last t)) ≫ eqToHom (hs h1).symm := by
    intro s t x hs h1
    subst h1
    obtain rfl := hs rfl
    match t with
    | 0 => exact ⟨rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩
    | 1 => exact ⟨rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  have hw : ∀ {X Y A B : C} (f : X ⟶ Y) (kX : X ⟶ m) (kY : Y ⟶ m) (hA : A = m) (hB : B = m)
      {d : SimplexCategoryᵒᵖ} (w : (sHom A B).obj d),
      (⟨A, B, w⟩ : Σ A B : C, (sHom A B).obj d) = ⟨m, m, sId m d⟩ → f ≫ kY = kX →
      sComp (constSimplex f d) (constSimplex (kY ≫ eqToHom hB.symm) d) =
        sComp (constSimplex (kX ≫ eqToHom hA.symm) d) w := by
    rintro X Y A B f kX kY rfl hB d w hw rfl
    obtain rfl := hB
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hw
    subst hw
    rw [sComp_id, sComp_constSimplex]
    simp only [eqToHom_refl, Category.comp_id]
  choose hobj hhom using fun a => hx (p a) (q a) (σ.obj ⟨a⟩) (H.obj_eq a) (hp a)
  refine ((H.factorData hj q).eq_functor
    (ofOrderFunctor (q.monotone.functor ⋙ ComposableArrows.mk₁ j)) hobj fun a b d v => ?_).symm
  refine (congrArg (fun f => sComp _ (constSimplex f d)) (hhom b)).trans
    (Eq.trans ?_ (congrArg (fun f => sComp (constSimplex f d) _) (hhom a)).symm)
  exact hw _ _ _ (H.obj_eq a (hp a)) (H.obj_eq b (hp b)) _ (H.top a b d v (hp a) (hp b))
    ((ComposableArrows.mk₁ j).map_comp (homOfLE (q.monotone (SimplicialThickening.Path.le
      ((v : ComposableArrows _ _).obj 0)))) (homOfLE (Fin.le_last (q b)))).symm

end IsApexedThrough

section Maps

open CartesianMonoidalCategory SSet

variable {L L' : SSet.{max u v}} {j : e ⟶ m} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}

variable (j h τ) in
/-- The simplices of `h` are constant at `m` over `1`, and their values from the part over `0` to
the part over `1` factor through `j`. -/
def IsApexedMap : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), IsApexedThrough j (h.app d x) (thr τ x)

/-- The condition passes to composites. -/
theorem IsApexedMap.comp (H : IsApexedMap j h τ) (f : L' ⟶ L) : IsApexedMap j (f ≫ h) (f ≫ τ) :=
  fun d x => H d (f.app d x)

/-- The homotopy from the map with the restricted apex. -/
def restrictApex (H : IsApexedMap j h τ) (hj : IsStrictMono j) : L ⊗ Δ[1] ⟶ SimplicialNerve C where
  app d := ↾fun x => (H d x.1).functor hj (thr (snd L Δ[1]) x)
  naturality d d' θ := by
    ext x
    have key : ∀ (σ' : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) C)
        (p' q' : ULift.{v} (Fin (d'.unop.len + 1)) →o Fin 2) (H' : IsApexedThrough j σ' p'),
        σ' = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet (h.app d x.1) →
        p' = (thr τ x.1).comp θ.unop.toOrderHom.uliftMap →
        q' = (thr (snd L Δ[1]) x).comp θ.unop.toOrderHom.uliftMap →
        H'.functor hj q' = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
          ((H d x.1).functor hj (thr (snd L Δ[1]) x)) := by
      rintro σ' p' q' H' rfl rfl rfl
      exact (H d x.1).functor_comap hj _ _ H'
    exact key _ _ _ _ (NatTrans.naturality_apply h θ x.1) (thr_map τ θ x.1)
      (thr_map (snd L Δ[1]) θ x)

/-- The homotopy commutes with maps into its source. -/
theorem whiskerRight_restrictApex (H : IsApexedMap j h τ) (hj : IsStrictMono j) (f : L' ⟶ L) :
    (f ▷ Δ[1]) ≫ restrictApex H hj = restrictApex (H.comp f) hj :=
  rfl

/-- The homotopies of equal maps are equal. -/
theorem restrictApex_congr {h' : L ⟶ SimplicialNerve C} {τ' : L ⟶ Δ[1]} (e : h = h') (e' : τ = τ')
    (H : IsApexedMap j h τ) (H' : IsApexedMap j h' τ') (hj : IsStrictMono j) :
    restrictApex H hj = restrictApex H' hj := by
  subst e e'
  rfl

/-- The homotopy ends at the given map. -/
theorem ι₁_comp_restrictApex (H : IsApexedMap j h τ) (hj : IsStrictMono j) :
    ι₁ ≫ restrictApex H hj = h := by
  ext d x
  exact (H d x).functor_eq hj _ fun _ _ => rfl

/-- The homotopy is constant over `0`. -/
theorem restrictApex_app_of_zero (H : IsApexedMap j h τ) (hj : IsStrictMono j)
    {d : SimplexCategoryᵒᵖ} (x : (L ⊗ Δ[1] : SSet).obj d)
    (hx : ∀ a, thr.{v, max u v} τ x.1 a = 0) : (restrictApex H hj).app d x = h.app d x.1 :=
  (H d x.1).functor_eq hj _ fun a ha => absurd ((hx a).symm.trans ha) (by decide)

/-- The homotopy is the edge of `j` over `1`. -/
theorem restrictApex_app_of_one (H : IsApexedMap j h τ) (hj : IsStrictMono j)
    {d : SimplexCategoryᵒᵖ} (x : (L ⊗ Δ[1] : SSet).obj d)
    (hx : ∀ a, thr.{v, max u v} τ x.1 a = 1) :
    (restrictApex H hj).app d x = (SSet.yonedaEquiv.symm
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ j))).app d x.2 :=
  ((H d x.1).functor_eq_of_one hj _ hx).trans (ofOrderFunctor_comp
    (SSet.stdSimplex.objEquiv x.2).toOrderHom.uliftMap (down.{v} 1 ⋙ ComposableArrows.mk₁ j))

end Maps

end CoherentNerve

end
