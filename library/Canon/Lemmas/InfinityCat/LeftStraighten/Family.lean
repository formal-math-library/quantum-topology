import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Families over a simplicial set

A family over a simplicial set `B` assigns a type to each simplex of `B` and an operation to each
simplicial operator, functorially.  It is the same as a simplicial set over `B`, its total object,
with the advantage that restriction along a map `B' ⟶ B` is a composition, hence strictly
functorial.  Families are used to rigidify left fibrations in the proof of straightening.

## Main definitions

* `InfinityCat.LeftStraighten.Family B`, with `Family.act` and `Family.transport`.
* `Family.total`, `Family.proj`: the total object over `B`.
* `Family.IsLeft`: the projection is a left fibration.
* `Family.pull`, `Family.pullLift`: restriction along a map, and maps into it.
* `Family.ofMap`: the family of fibres of a map, with `Family.ofMapIso`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace InfinityCat.LeftStraighten

/-- A family over the simplicial set `B`: a type for each simplex of `B`, on which the simplicial
operators act functorially. -/
structure Family (B : SSet.{u}) : Type (u + 1) where
  /-- The members of the family over a simplex. -/
  Fibre {d : SimplexCategoryᵒᵖ} : B.obj d → Type u
  /-- An operator that takes the simplex `b` to `b'` takes members over `b` to members over `b'`. -/
  act {d d' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' : B.obj d'} (θ : d ⟶ d') :
    B.map θ b = b' → Fibre b → Fibre b'
  act_id {d : SimplexCategoryᵒᵖ} {b : B.obj d} (h : B.map (𝟙 d) b = b) (v : Fibre b) :
    act (𝟙 d) h v = v
  act_act {d d' d'' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' : B.obj d'} {b'' : B.obj d''}
    (θ : d ⟶ d') (h : B.map θ b = b') (θ' : d' ⟶ d'') (h' : B.map θ' b' = b'') (v : Fibre b) :
    act θ' h' (act θ h v) = act (θ ≫ θ') (by rw [Functor.map_comp_apply, h, h']) v

namespace Family

variable {B B' B'' : SSet.{u}} (e : Family B)

/-- Equal operators act equally. -/
theorem act_congr {d d' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' : B.obj d'} {θ θ' : d ⟶ d'}
    (hθ : θ = θ') (h : B.map θ b = b') (v : e.Fibre b) :
    e.act θ h v = e.act θ' (hθ ▸ h) v := by
  subst hθ; rfl

/-- Members over a simplex as members over an equal simplex. -/
def transport {d : SimplexCategoryᵒᵖ} {b b' : B.obj d} (h : b = b') (v : e.Fibre b) :
    e.Fibre b' :=
  e.act (𝟙 d) (by rw [Functor.map_id_apply, h]) v

@[simp]
theorem transport_self {d : SimplexCategoryᵒᵖ} {b : B.obj d} (h : b = b) (v : e.Fibre b) :
    e.transport h v = v :=
  e.act_id _ v

@[simp]
theorem transport_transport {d : SimplexCategoryᵒᵖ} {b b' b'' : B.obj d} (h : b = b')
    (h' : b' = b'') (v : e.Fibre b) :
    e.transport h' (e.transport h v) = e.transport (h.trans h') v := by
  subst h; simp

theorem transport_injective {d : SimplexCategoryᵒᵖ} {b b' : B.obj d} (h : b = b') :
    Function.Injective (e.transport h) := by
  subst h; intro v w; simp

theorem transport_bijective {d : SimplexCategoryᵒᵖ} {b b' : B.obj d} (h : b = b') :
    Function.Bijective (e.transport h) := by
  subst h
  exact ⟨e.transport_injective rfl, fun v => ⟨v, e.transport_self _ v⟩⟩

@[simp]
theorem act_transport {d d' : SimplexCategoryᵒᵖ} {b₀ b : B.obj d} {b' : B.obj d'} (θ : d ⟶ d')
    (h : B.map θ b = b') (h₀ : b₀ = b) (v : e.Fibre b₀) :
    e.act θ h (e.transport h₀ v) = e.act θ (by rw [h₀, h]) v := by
  subst h₀; simp

@[simp]
theorem transport_act {d d' : SimplexCategoryᵒᵖ} {b : B.obj d} {b' b'' : B.obj d'} (θ : d ⟶ d')
    (h : B.map θ b = b') (h₀ : b' = b'') (v : e.Fibre b) :
    e.transport h₀ (e.act θ h v) = e.act θ (h.trans h₀) v := by
  subst h₀; simp

/-- The total simplicial set of a family. -/
def total : SSet.{u} where
  obj d := Σ b : B.obj d, e.Fibre b
  map θ := ↾fun p => ⟨B.map θ p.1, e.act θ rfl p.2⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨b, v⟩ := p
    change (⟨B.map (𝟙 d) b, e.act (𝟙 d) rfl v⟩ : Σ b : B.obj d, e.Fibre b) = ⟨b, v⟩
    have key : ∀ (b' : B.obj d) (h : B.map (𝟙 d) b = b'),
        (⟨B.map (𝟙 d) b, e.act (𝟙 d) rfl v⟩ : Σ b : B.obj d, e.Fibre b) =
          ⟨b', e.act (𝟙 d) h v⟩ := by
      rintro _ rfl; rfl
    rw [key b (Functor.map_id_apply B d b), act_id]
  map_comp {d d' d''} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨b, v⟩ := p
    change (⟨B.map (θ ≫ θ') b, e.act (θ ≫ θ') rfl v⟩ : Σ b : B.obj d'', e.Fibre b) =
      ⟨B.map θ' (B.map θ b), e.act θ' rfl (e.act θ rfl v)⟩
    have key : ∀ (b' : B.obj d'') (h : B.map (θ ≫ θ') b = b'),
        (⟨B.map (θ ≫ θ') b, e.act (θ ≫ θ') rfl v⟩ : Σ b : B.obj d'', e.Fibre b) =
          ⟨b', e.act (θ ≫ θ') h v⟩ := by
      rintro _ rfl; rfl
    rw [key _ (Functor.map_comp_apply B θ θ' b), act_act]

/-- The projection of the total simplicial set of a family. -/
def proj : e.total ⟶ B where
  app _ := ↾fun p => p.1
  naturality _ _ _ := rfl

/-- The member of a simplex of the total object over a simplex equal to its projection. -/
def ofTotal {d : SimplexCategoryᵒᵖ} (t : e.total.obj d) {b : B.obj d} (h : t.1 = b) : e.Fibre b :=
  e.transport h t.2

/-- Simplices of the total object are equal when their members are equal after transport. -/
theorem total_ext {d : SimplexCategoryᵒᵖ} {t t' : e.total.obj d} (h : t.1 = t'.1)
    (h' : e.transport h t.2 = t'.2) : t = t' := by
  obtain ⟨b, v⟩ := t
  obtain ⟨b', v'⟩ := t'
  dsimp only at h h'
  subst h
  rw [transport_self] at h'
  rw [h']

theorem mk_transport {d : SimplexCategoryᵒᵖ} {b b' : B.obj d} (h : b = b') (v : e.Fibre b) :
    (⟨b', e.transport h v⟩ : e.total.obj d) = ⟨b, v⟩ :=
  e.total_ext h.symm (by rw [transport_transport, transport_self])

/-- A family is left when its projection is a left fibration. -/
def IsLeft : Prop := SSet.leftFibrations e.proj

/-- The restriction of a family along a map. -/
@[reducible]
def pull (f : B' ⟶ B) : Family B' where
  Fibre b := e.Fibre (f.app _ b)
  act θ h v := e.act θ (by rw [← NatTrans.naturality_apply, h]) v
  act_id _ v := e.act_id _ v
  act_act θ _ θ' _ v := e.act_act θ _ θ' _ v

theorem pull_id : e.pull (𝟙 B) = e := rfl

theorem pull_pull (f : B' ⟶ B) (g : B'' ⟶ B') : (e.pull f).pull g = e.pull (g ≫ f) := rfl

theorem pull_transport (f : B' ⟶ B) {d : SimplexCategoryᵒᵖ} {b b' : B'.obj d}
    (h : b = b') (v : (e.pull f).Fibre b) :
    (e.pull f).transport h v = e.transport (congrArg (f.app d) h) v :=
  rfl

/-- The map of total objects over a map of bases. -/
def pullMap (f : B' ⟶ B) : (e.pull f).total ⟶ e.total where
  app d := ↾fun p => ⟨f.app d p.1, p.2⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    change (⟨f.app d' (B'.map θ p.1), (e.pull f).act θ rfl p.2⟩ : e.total.obj d') =
      ⟨B.map θ (f.app d p.1), e.act (b := f.app d p.1) θ rfl p.2⟩
    refine e.total_ext (NatTrans.naturality_apply f θ p.1) ?_
    change e.transport _ ((e.pull f).act θ rfl p.2) = e.act (b := f.app d p.1) θ rfl p.2
    exact e.transport_act _ _ _ _

@[reassoc (attr := simp)]
theorem pullMap_proj (f : B' ⟶ B) : e.pullMap f ≫ e.proj = (e.pull f).proj ≫ f := rfl

/-- The map to a restricted family given by a map to the total object and a map to the base. -/
def pullLift (f : B' ⟶ B) {K : SSet.{u}} (a : K ⟶ B') (l : K ⟶ e.total)
    (h : l ≫ e.proj = a ≫ f) : K ⟶ (e.pull f).total where
  app d := ↾fun k =>
    ⟨a.app d k, e.ofTotal (l.app d k) (congrArg (fun φ : K ⟶ B => φ.app d k) h)⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun k => ?_
    have e₁ : (l.app d' (K.map θ k)).1 = f.app d' (a.app d' (K.map θ k)) :=
      congrArg (fun φ : K ⟶ B => φ.app d' (K.map θ k)) h
    have e₂ : (l.app d k).1 = f.app d (a.app d k) := congrArg (fun φ : K ⟶ B => φ.app d k) h
    change (⟨a.app d' (K.map θ k), e.ofTotal (l.app d' (K.map θ k)) e₁⟩ :
        (e.pull f).total.obj d') =
      ⟨B'.map θ (a.app d k), (e.pull f).act θ rfl (e.ofTotal (l.app d k) e₂)⟩
    refine (e.pull f).total_ext (NatTrans.naturality_apply a θ k) ?_
    change (e.pull f).transport _ (e.ofTotal (l.app d' (K.map θ k)) e₁) =
      (e.pull f).act θ rfl (e.ofTotal (l.app d k) e₂)
    have hk : l.app d' (K.map θ k) = e.total.map θ (l.app d k) :=
      NatTrans.naturality_apply l θ k
    rw [pull_transport, ofTotal, ofTotal, transport_transport]
    change _ = e.act θ _ (e.transport e₂ _)
    rw [act_transport]
    have key : ∀ (t : e.total.obj d') (_ : t = e.total.map θ (l.app d k)) (c : B.obj d')
        (h₁ : t.1 = c) (h₂ : B.map θ (l.app d k).1 = c),
        e.transport h₁ t.2 = e.act θ h₂ (l.app d k).2 := by
      rintro _ rfl c h₁ h₂
      change e.transport h₁ (e.act θ rfl (l.app d k).2) = _
      exact e.transport_act θ rfl h₁ _
    exact key _ hk _ _ _

@[reassoc (attr := simp)]
theorem pullLift_proj (f : B' ⟶ B) {K : SSet.{u}} (a : K ⟶ B') (l : K ⟶ e.total)
    (h : l ≫ e.proj = a ≫ f) : e.pullLift f a l h ≫ (e.pull f).proj = a := rfl

@[reassoc (attr := simp)]
theorem pullLift_pullMap (f : B' ⟶ B) {K : SSet.{u}} (a : K ⟶ B') (l : K ⟶ e.total)
    (h : l ≫ e.proj = a ≫ f) : e.pullLift f a l h ≫ e.pullMap f = l := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun k => ?_)
  have e₁ : (l.app d k).1 = f.app d (a.app d k) := congrArg (fun φ : K ⟶ B => φ.app d k) h
  exact e.mk_transport e₁ (l.app d k).2

/-- A map to a restricted family is determined by its composites to the base and to the total
object. -/
theorem pull_hom_ext (f : B' ⟶ B) {K : SSet.{u}} {φ ψ : K ⟶ (e.pull f).total}
    (h₁ : φ ≫ (e.pull f).proj = ψ ≫ (e.pull f).proj)
    (h₂ : φ ≫ e.pullMap f = ψ ≫ e.pullMap f) : φ = ψ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun k => ?_)
  have h₁' : (φ.app d k).1 = (ψ.app d k).1 :=
    congrArg (fun χ : K ⟶ B' => χ.app d k) h₁
  have h₂' : (⟨f.app d (φ.app d k).1, (φ.app d k).2⟩ : e.total.obj d) =
      ⟨f.app d (ψ.app d k).1, (ψ.app d k).2⟩ :=
    congrArg (fun χ : K ⟶ e.total => χ.app d k) h₂
  generalize φ.app d k = x at h₁' h₂' ⊢
  generalize ψ.app d k = y at h₁' h₂' ⊢
  obtain ⟨b, v⟩ := x
  obtain ⟨b', w⟩ := y
  change b = b' at h₁'
  subst h₁'
  exact congrArg (Sigma.mk b) (eq_of_heq (Sigma.mk.inj_iff.1 h₂').2)

/-- The restriction of a left family is left. -/
theorem IsLeft.pull {e : Family B} (he : e.IsLeft) (f : B' ⟶ B) : (e.pull f).IsLeft := by
  intro A K i hi
  refine ⟨fun {u a} sq => ?_⟩
  have := he _ hi
  have sq' : CommSq (u ≫ e.pullMap f) i e.proj (a ≫ f) :=
    ⟨by rw [Category.assoc, pullMap_proj, reassoc_of% sq.w]⟩
  refine ⟨⟨⟨e.pullLift f a sq'.lift sq'.fac_right, ?_, pullLift_proj _ _ _ _ _⟩⟩⟩
  apply e.pull_hom_ext f
  · rw [Category.assoc, pullLift_proj, sq.w]
  · rw [Category.assoc, pullLift_pullMap, sq'.fac_left]

/-- The family of fibres of a map. -/
def ofMap {X : SSet.{u}} (p : X ⟶ B) : Family B where
  Fibre {d} b := {x : X.obj d // p.app d x = b}
  act θ h x := ⟨X.map θ x.1, by rw [NatTrans.naturality_apply, x.2, h]⟩
  act_id _ x := Subtype.ext (Functor.map_id_apply X _ x.1)
  act_act θ _ θ' _ x := Subtype.ext (Functor.map_comp_apply X θ θ' x.1).symm

/-- The total object of the fibres of a map is its source. -/
def ofMapIso {X : SSet.{u}} (p : X ⟶ B) : (ofMap p).total ≅ X where
  hom := { app := fun d => ↾fun t => t.2.1, naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun d => ↾fun x => ⟨p.app d x, ⟨x, rfl⟩⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        change (⟨p.app d' (X.map θ x), ⟨X.map θ x, rfl⟩⟩ : (ofMap p).total.obj d') =
          ⟨B.map θ (p.app d x), (ofMap p).act θ rfl (⟨x, rfl⟩ : (ofMap p).Fibre (p.app d x))⟩
        refine (ofMap p).total_ext (NatTrans.naturality_apply p θ x) (Subtype.ext ?_)
        change ((ofMap p).act (𝟙 d') _ (⟨X.map θ x, rfl⟩ : (ofMap p).Fibre _)).1 = X.map θ x
        exact Functor.map_id_apply X d' _ }
  hom_inv_id := by
    ext d t
    refine (ofMap p).total_ext t.2.2 (Subtype.ext ?_)
    exact Functor.map_id_apply X d _
  inv_hom_id := rfl

theorem ofMapIso_hom_comp {X : SSet.{u}} (p : X ⟶ B) : (ofMapIso p).hom ≫ p = (ofMap p).proj := by
  ext d t
  exact t.2.2

/-- The fibres of a left fibration form a left family. -/
theorem isLeft_ofMap {X : SSet.{u}} {p : X ⟶ B} (hp : SSet.leftFibrations p) :
    (ofMap p).IsLeft := by
  rw [IsLeft, ← ofMapIso_hom_comp]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.leftHornInclusions.{u}.rlp _ _).2 hp

end Family

end InfinityCat.LeftStraighten
