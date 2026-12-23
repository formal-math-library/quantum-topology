import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.CoherentHorn

/-!
# Replacing the apex of a simplex of a coherent nerve

Let `m` and `m'` be objects of a simplicial category `C` and suppose that the simplices of the
mapping objects into `m` from the objects with a property `P` are sent naturally to those into
`m'`.  A simplicial functor from a simplicial thickening that is constant at `m` on an upper
part and takes values with `P` on the rest becomes one that is constant at `m'` on that part.
Composition with a morphism `m ⟶ m'` is such a transfer, and so is its inverse on the objects
`x` for which composition with the morphism is bijective from maps `x ⟶ m` to maps `x ⟶ m'`.

## Main definitions

* `CoherentNerve.ApexTransfer m m'`: the transfer of maps into `m` to maps into `m'`.
* `CoherentNerve.ApexTransfer.postcomp g`, `CoherentNerve.ApexTransfer.liftPostcomp g P h`: the
  two examples.
* `CoherentNerve.ApexTransfer.functor`: the simplicial functor with the new apex.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A natural way to turn the simplices of maps into `m` from the objects with a property into
simplices of maps into `m'`. -/
structure ApexTransfer (m m' : C) where
  /-- The property of the objects from which maps are transferred. -/
  P : C → Prop
  /-- The transfer of a simplex. -/
  map : ∀ {x : C}, P x → ∀ {d : SimplexCategoryᵒᵖ}, (sHom x m).obj d → (sHom x m').obj d
  map_map : ∀ {x : C} (hx : P x) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (w : (sHom x m).obj d), map hx ((sHom x m).map θ w) = (sHom x m').map θ (map hx w)
  map_sComp : ∀ {x y : C} (hx : P x) (hy : P y) {d : SimplexCategoryᵒᵖ}
    (v : (sHom x y).obj d) (w : (sHom y m).obj d),
    map hx (sComp v w) = sComp v (map hy w)

namespace ApexTransfer

variable {m m' : C}

/-- Composition with a morphism, as a transfer on all objects. -/
noncomputable def postcomp (g : m ⟶ m') : ApexTransfer m m' where
  P _ := True
  map {x} _ {d} w := sComp w (constSimplex g d)
  map_map {x} _ {d d'} θ w := by rw [sComp_map, map_constSimplex]
  map_sComp {x y} _ _ {d} v w := sComp_assoc v w _

/-- The inverse of composition with a morphism, as a transfer on the objects from which it is
bijective. -/
noncomputable def liftPostcomp (g : m ⟶ m') (P : C → Prop)
    (h : ∀ (x : C), P x → ∀ d : SimplexCategoryᵒᵖ,
      Function.Bijective fun w : (sHom x m).obj d => sComp w (constSimplex g d)) :
    ApexTransfer m' m where
  P := P
  map {x} hx {d} w := Function.surjInv (h x hx d).2 w
  map_map {x} hx {d d'} θ w := (h x hx d').1 <| by
    change sComp _ (constSimplex g d') = sComp _ (constSimplex g d')
    refine (Function.surjInv_eq (h x hx d').2 _).trans ?_
    rw [← map_constSimplex g θ, ← sComp_map]
    exact congrArg _ (Function.surjInv_eq (h x hx d).2 _).symm
  map_sComp {x y} hx hy {d} v w := (h x hx d).1 <| by
    change sComp _ (constSimplex g d) = sComp _ (constSimplex g d)
    refine (Function.surjInv_eq (h x hx d).2 _).trans ?_
    rw [sComp_assoc]
    exact congrArg (sComp v) (Function.surjInv_eq (h y hy d).2 _).symm

/-- The objects with a new apex: the given object for `0` and `m'` for `1`. -/
def apexObj (m' : C) (ε : Fin 2) (x : C) : C :=
  match ε with
  | 0 => x
  | 1 => m'

variable (T : ApexTransfer m m')

/-- The transfer of a simplex of maps to an object that is equal to `m`. -/
def mapTo {x : C} (hx : T.P x) {d : SimplexCategoryᵒᵖ} :
    ∀ {y : C}, y = m → (sHom x y).obj d → (sHom x m').obj d
  | _, rfl, w => T.map hx w

/-- The value with the new apex of a simplex of maps from an object marked `ε` to an object
marked `ε'`. -/
noncomputable def apexApp : ∀ (ε ε' : Fin 2), ε ≤ ε' → ∀ {x y : C}, (ε = 0 → T.P x) →
    (ε' = 1 → y = m) → ∀ {d : SimplexCategoryᵒᵖ}, (sHom x y).obj d →
      (sHom (apexObj m' ε x) (apexObj m' ε' y)).obj d
  | 0, 0, _, _, _, _, _, _, w => w
  | 0, 1, _, _, _, hx, hy, _, w => T.mapTo (hx rfl) (hy rfl) w
  | 1, 0, h, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, d, _ => sId m' d

theorem apexApp_id : ∀ (ε : Fin 2) {x : C} (hx : ε = 0 → T.P x) (hx' : ε = 1 → x = m)
    (d : SimplexCategoryᵒᵖ),
    T.apexApp ε ε le_rfl hx hx' (sId x d) = sId (apexObj m' ε x) d
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl

theorem apexApp_map : ∀ (ε ε' : Fin 2) (hle : ε ≤ ε') {x y : C} (hx : ε = 0 → T.P x)
    (hy : ε' = 1 → y = m) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : (sHom x y).obj d),
    T.apexApp ε ε' hle hx hy ((sHom x y).map θ w) =
      (sHom (apexObj m' ε x) (apexObj m' ε' y)).map θ (T.apexApp ε ε' hle hx hy w)
  | 0, 0, _, _, _, _, _, _, _, _, _ => rfl
  | 0, 1, _, _, _, hx, hy, _, _, θ, w => by
    obtain rfl := hy rfl
    exact T.map_map (hx rfl) θ w
  | 1, 0, h, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, d, d', θ, _ => by
    change sId m' d' = _
    rw [← constSimplex_id, ← map_constSimplex (𝟙 m') θ, constSimplex_id]
    rfl

theorem apexApp_comp : ∀ (ε₁ ε₂ ε₃ : Fin 2) (h₁₂ : ε₁ ≤ ε₂) (h₂₃ : ε₂ ≤ ε₃) {x y z : C}
    (hx : ε₁ = 0 → T.P x) (hy₀ : ε₂ = 0 → T.P y) (hy₁ : ε₂ = 1 → y = m)
    (hz : ε₃ = 1 → z = m) {d : SimplexCategoryᵒᵖ} (w₁ : (sHom x y).obj d)
    (w₂ : (sHom y z).obj d)
    (_ : ε₂ = 1 → (⟨y, z, w₂⟩ : Σ A B : C, (sHom A B).obj d) = ⟨m, m, sId m d⟩),
    T.apexApp ε₁ ε₃ (h₁₂.trans h₂₃) hx hz (sComp w₁ w₂) =
      sComp (T.apexApp ε₁ ε₂ h₁₂ hx hy₁ w₁) (T.apexApp ε₂ ε₃ h₂₃ hy₀ hz w₂)
  | 0, 0, 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | 0, 0, 1, _, _, _, _, _, hx, hy₀, _, hz, _, w₁, w₂, _ => by
    obtain rfl := hz rfl
    exact T.map_sComp (hx rfl) (hy₀ rfl) w₁ w₂
  | 0, 1, 1, _, _, _, _, _, hx, _, hy₁, hz, _, w₁, w₂, h => by
    obtain rfl := hy₁ rfl
    obtain rfl := hz rfl
    have h' := h rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    subst h'
    change T.map (hx rfl) (sComp w₁ (sId _ _)) = sComp (T.map (hx rfl) w₁) (sId _ _)
    rw [sComp_id, sComp_id]
  | 1, 1, 1, _, _, _, _, _, _, _, _, _, _, _, _, _ => (sId_comp _).symm
  | 0, 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)

variable {J : Type v} [LinearOrder J]

/-- A simplicial functor has the apex `m` on the part marked `1`: it is constant at `m` there
and takes values with the property of the transfer on the part marked `0`. -/
structure IsApexed (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (t : J →o Fin 2) : Prop where
  bot : ∀ a, t a = 0 → T.P (σ.obj ⟨a⟩)
  top : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), t a = 1 → t b = 1 →
    (⟨σ.obj ⟨a⟩, σ.obj ⟨b⟩, (σ.map ⟨a⟩ ⟨b⟩).app d v⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨m, m, sId m d⟩

variable {T} {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} {t : J →o Fin 2}

theorem IsApexed.obj_eq (hσ : T.IsApexed σ t) (a : J) (ha : t a = 1) : σ.obj ⟨a⟩ = m :=
  congrArg Sigma.fst (hσ.top a a (op ⦋0⦌) (Chains.id a _) ha ha)

/-- The coherent diagram with the new apex. -/
noncomputable def diagram (hσ : T.IsApexed σ t) :
    Diagram fun a => apexObj m' (t a) (σ.obj ⟨a⟩) where
  app a b d v := T.apexApp (t a) (t b)
    (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
    (hσ.bot a) (hσ.obj_eq b) ((σ.map ⟨a⟩ ⟨b⟩).app d v)
  app_map a b d d' θ v := by
    refine Eq.trans ?_ (T.apexApp_map (t a) (t b) _ (hσ.bot a) (hσ.obj_eq b) θ _)
    exact congrArg (T.apexApp _ _ _ _ _) (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v)
  app_id a d := by
    rw [map_app_id]
    exact T.apexApp_id _ _ _ d
  app_comp a c b d v w := by
    rw [map_app_comp]
    exact T.apexApp_comp _ _ _
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      (t.monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)))
      (hσ.bot a) (hσ.bot c) (hσ.obj_eq c) (hσ.obj_eq b) _ _ fun hc =>
      hσ.top c b d w hc (le_antisymm (Fin.le_last _)
        (hc ▸ t.monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0))))

/-- The simplicial functor with the new apex. -/
noncomputable def functor (hσ : T.IsApexed σ t) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  (T.diagram hσ).toFunctor

/-- The value of the functor with the new apex, with its source and target. -/
theorem functor_sigma (hσ : T.IsApexed σ t) (a b : J) (h : t a ≤ t b) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) :
    (⟨(T.functor hσ).obj ⟨a⟩, (T.functor hσ).obj ⟨b⟩, ((T.functor hσ).map ⟨a⟩ ⟨b⟩).app d v⟩ :
        Σ A B : C, (sHom A B).obj d) =
      ⟨_, _, T.apexApp (t a) (t b) h (hσ.bot a) (hσ.obj_eq b) ((σ.map ⟨a⟩ ⟨b⟩).app d v)⟩ :=
  rfl

/-- The replacement of the apex commutes with the simplicial operators. -/
theorem functor_comap (hσ : T.IsApexed σ t) {K : Type v} [LinearOrder K] (f : K →o J)
    (hσ' : T.IsApexed ((SimplicialThickening.functor f).comp SSet σ) (t.comp f)) :
    T.functor hσ' = (SimplicialThickening.functor f).comp SSet (T.functor hσ) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun X Y => ?_)
  refine (Category.comp_id _).trans ?_
  rfl

theorem sigma_apexApp_zero {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 0) (hle : ε ≤ ε') {x y : C}
    (hx : ε = 0 → T.P x) (hy : ε' = 1 → y = m) {d : SimplexCategoryᵒᵖ}
    (w : (sHom x y).obj d) :
    (⟨_, _, T.apexApp ε ε' hle hx hy w⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, y, w⟩ := by
  subst hε hε'
  rfl

/-- A value with the new apex followed by a transfer back that undoes the transfer, from an
object marked `0`, is the given value. -/
theorem sigma_apexApp_apexApp {T' : ApexTransfer m' m}
    (hTT : ∀ {x : C} (hx : T.P x) (hx' : T'.P x) {d : SimplexCategoryᵒᵖ}
      (w : (sHom x m).obj d), T'.map hx' (T.map hx w) = w) :
    ∀ {ε ε' : Fin 2}, ε = 0 → ∀ (hle : ε ≤ ε') {x y : C} (hx : ε = 0 → T.P x)
      (hy : ε' = 1 → y = m) (hx' : ε = 0 → T'.P (apexObj m' ε x))
      (hy' : ε' = 1 → apexObj m' ε' y = m') {d : SimplexCategoryᵒᵖ} (w : (sHom x y).obj d),
      (⟨_, _, T'.apexApp ε ε' hle hx' hy' (T.apexApp ε ε' hle hx hy w)⟩ :
        Σ A B : C, (sHom A B).obj d) = ⟨x, y, w⟩
  | 0, 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | 0, 1, _, _, x, _, hx, hy, hx', _, _, w => by
    obtain rfl := hy rfl
    exact congrArg (fun z => (⟨x, _, z⟩ : Σ A B : C, (sHom A B).obj _))
      (hTT (hx rfl) (hx' rfl) w)

theorem sigma_apexApp_one {ε ε' : Fin 2} (hε : ε = 1) (hle : ε ≤ ε') {x y : C}
    (hx : ε = 0 → T.P x) (hy : ε' = 1 → y = m) {d : SimplexCategoryᵒᵖ}
    (w : (sHom x y).obj d) :
    (⟨_, _, T.apexApp ε ε' hle hx hy w⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨m', m', sId m' d⟩ := by
  subst hε
  obtain rfl : ε' = 1 := by omega
  rfl

/-- A transfer followed by a transfer back that undoes it gives back the simplicial functor. -/
theorem functor_functor {T' : ApexTransfer m' m}
    (hTT : ∀ {x : C} (hx : T.P x) (hx' : T'.P x) {d : SimplexCategoryᵒᵖ}
      (w : (sHom x m).obj d), T'.map hx' (T.map hx w) = w)
    (hσ : T.IsApexed σ t) (hσ' : T'.IsApexed (T.functor hσ) t) : T'.functor hσ' = σ := by
  refine enrichedFunctor_ext_of_sigma fun a b d v => ?_
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have hab : t a ≤ t b :=
    t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0))
  rw [functor_sigma hσ' a b hab v]
  rcases Fin.exists_fin_two.1 ⟨t a, rfl⟩ with ha | ha
  · exact sigma_apexApp_apexApp hTT ha _ _ _ _ _ _
  · have hb : t b = 1 := le_antisymm (Fin.le_last _) (ha ▸ hab)
    exact (sigma_apexApp_one ha _ _ _ _).trans (hσ.top a b d v ha hb).symm

end ApexTransfer

end CoherentNerve
