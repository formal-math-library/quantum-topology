import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic

/-!
# Finite stages of a functor on formal coproducts

Let `G` be a functor on formal coproducts with values in types.  A finite stage over a formal
coproduct `X` is a finite list of indices of `X` and a value of `G` on the coproduct along the
list; a map of stages is a map of lists compatible with the indices and the values.  When every
value of `G` at `X` comes from a stage and inclusions of lists without repetition are injective on
values, the stages are homotopically the values: the classifying space of the stages is weakly
equivalent to `G X`.

## Main definitions and results

* `InfinityCat.FiniteStages.Stage`, with its category structure.
* `InfinityCat.FiniteStages.IsFinitary`: the two conditions on the functor.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.FiniteStages

variable {C : Type v} [Category.{w} C]

/-- The indices of a list of length `m`. -/
abbrev Label (m : ℕ) : Type u := ULift.{u} (Fin m)

/-- The formal coproduct of the members of `X` along a family of indices. -/
abbrev restrict (X : FormalCoproduct.{u} C) {ι : Type u} (s : ι → X.I) : FormalCoproduct.{u} C :=
  ⟨ι, fun i => X.obj (s i)⟩

/-- The map to `X` of the coproduct along a family of indices. -/
def restrictι (X : FormalCoproduct.{u} C) {ι : Type u} (s : ι → X.I) : restrict X s ⟶ X :=
  ⟨s, fun _ => 𝟙 _⟩

/-- The map of coproducts along families of indices given by a map over `X`. -/
def restrictMap {X : FormalCoproduct.{u} C} {ι κ : Type u} {s : ι → X.I} {s' : κ → X.I}
    (φ : ι → κ) (h : s' ∘ φ = s) : restrict X s ⟶ restrict X s' :=
  ⟨φ, fun i => eqToHom (congrArg X.obj (congrFun h i).symm)⟩

/-- The map of coproducts along families of indices induced by a map of formal coproducts. -/
def restrictHom {X Y : FormalCoproduct.{u} C} (f : X ⟶ Y) {ι : Type u} (s : ι → X.I) :
    restrict X s ⟶ restrict Y (f.f ∘ s) :=
  ⟨id, fun i => f.φ (s i)⟩

theorem restrictMap_id {X : FormalCoproduct.{u} C} {ι : Type u} (s : ι → X.I) :
    restrictMap id rfl = 𝟙 (restrict X s) :=
  rfl

theorem restrictMap_comp {X : FormalCoproduct.{u} C} {ι κ μ : Type u} {s : ι → X.I}
    {s' : κ → X.I} {s'' : μ → X.I} (φ : ι → κ) (ψ : κ → μ) (h : s' ∘ φ = s) (h' : s'' ∘ ψ = s') :
    restrictMap φ h ≫ restrictMap ψ h' = restrictMap (ψ ∘ φ) (by rw [← h, ← h']; rfl) :=
  FormalCoproduct.hom_ext rfl fun i => by
    subst h h'
    simp [restrictMap]

theorem restrictMap_ι {X : FormalCoproduct.{u} C} {ι κ : Type u} {s : ι → X.I} {s' : κ → X.I}
    (φ : ι → κ) (h : s' ∘ φ = s) :
    restrictMap φ h ≫ restrictι X s' = restrictι X s :=
  FormalCoproduct.hom_ext h fun i => by
    subst h
    simp [restrictMap, restrictι]

theorem restrictHom_ι {X Y : FormalCoproduct.{u} C} (f : X ⟶ Y) {ι : Type u} (s : ι → X.I) :
    restrictHom f s ≫ restrictι Y (f.f ∘ s) = restrictι X s ≫ f :=
  FormalCoproduct.hom_ext rfl fun i => by simp [restrictHom, restrictι]

theorem restrictMap_restrictHom {X Y : FormalCoproduct.{u} C} (f : X ⟶ Y) {ι κ : Type u}
    {s : ι → X.I} {s' : κ → X.I} (φ : ι → κ) (h : s' ∘ φ = s) :
    restrictMap φ h ≫ restrictHom f s' =
      restrictHom f s ≫ restrictMap φ (by rw [← h]; rfl) :=
  FormalCoproduct.hom_ext rfl fun i => by
    subst h
    simp [restrictMap, restrictHom]

variable (G : FormalCoproduct.{u} C ⥤ Type u) (X : FormalCoproduct.{u} C)

/-- A finite stage over `X`: a list of indices and a value of `G` on the coproduct along it. -/
structure Stage : Type u where
  /-- The length of the list. -/
  arity : ℕ
  /-- The list of indices. -/
  label : Label arity → X.I
  /-- The value. -/
  value : G.obj (restrict X label)

variable {G X}

/-- A map of finite stages. -/
@[ext]
structure StageHom (e e' : Stage G X) : Type u where
  /-- The map of lists. -/
  φ : Label.{u} e.arity → Label e'.arity
  comm : e'.label ∘ φ = e.label
  map_value : G.map (restrictMap φ comm) e.value = e'.value

/-- Finite stages form a category. -/
instance : Category.{u} (Stage G X) where
  Hom := StageHom
  id e := ⟨id, rfl, by rw [restrictMap_id]; exact Functor.map_id_apply G _ _⟩
  comp f g := ⟨g.φ ∘ f.φ, by rw [← Function.comp_assoc, g.comm, f.comm], by
    rw [← restrictMap_comp f.φ g.φ f.comm g.comm, Functor.map_comp_apply, f.map_value,
      g.map_value]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem Stage.hom_ext {e e' : Stage G X} {f g : e ⟶ e'} (h : f.φ = g.φ) : f = g :=
  StageHom.ext h

/-- The value at `X` of a stage. -/
def Stage.total (e : Stage G X) : G.obj X :=
  G.map (restrictι X e.label) e.value

theorem Stage.total_eq_of_hom {e e' : Stage G X} (f : e ⟶ e') : e.total = e'.total := by
  rw [Stage.total, ← restrictMap_ι f.φ f.comm, Functor.map_comp_apply, f.map_value]
  rfl

variable (G)

/-- Every value comes from a stage, and the inclusion of a list without repetitions is injective
on values. -/
structure IsFinitary : Prop where
  exists_stage : ∀ {X : FormalCoproduct.{u} C} (x : G.obj X), ∃ e : Stage G X, e.total = x
  injective : ∀ {X : FormalCoproduct.{u} C} {m : ℕ} (s : Label.{u} m → X.I), Function.Injective s →
    Function.Injective (G.map (restrictι X s))

variable {G}

/-- A stage maps uniquely to a stage without repetitions with more indices and the same value. -/
theorem IsFinitary.nonempty_unique_hom (hG : IsFinitary G) {e e' : Stage G X}
    (hinj : Function.Injective e'.label) (hsub : Set.range e.label ⊆ Set.range e'.label)
    (htot : e.total = e'.total) : Nonempty (Unique (e ⟶ e')) := by
  choose φ hφ using fun i => hsub ⟨i, rfl⟩
  have hcomm : e'.label ∘ φ = e.label := funext hφ
  refine ⟨⟨⟨⟨φ, hcomm, hG.injective e'.label hinj ?_⟩⟩, fun f => Stage.hom_ext (funext fun i =>
    hinj ((congrFun f.comm i).trans (hφ i).symm))⟩⟩
  rw [← Functor.map_comp_apply, restrictMap_ι]
  exact htot

/-- The list of the elements of a finite set of indices. -/
def finsetLabel (F : Finset X.I) : Label F.card → X.I :=
  fun i => F.equivFin.symm i.down

omit [Category.{w} C] in
theorem injective_finsetLabel (F : Finset X.I) : Function.Injective (finsetLabel F) :=
  Subtype.val_injective.comp (F.equivFin.symm.injective.comp ULift.down_injective)

omit [Category.{w} C] in
theorem range_finsetLabel (F : Finset X.I) : Set.range (finsetLabel F) = ↑F :=
  Set.ext fun t => ⟨fun ⟨i, hi⟩ => hi ▸ (F.equivFin.symm i.down).2,
    fun ht => ⟨⟨F.equivFin ⟨t, ht⟩⟩, by simp [finsetLabel]⟩⟩

open Classical in
/-- The nerve of the finite stages is weakly equivalent to the values, for a finitary functor. -/
theorem IsFinitary.exists_homotopyInverse (hG : IsFinitary G) :
    ∃ K : G.obj X → Stage G X, (∀ x, (K x).total = x) ∧
      ∃ (R : Stage G X ⥤ Stage G X), Nonempty (𝟭 (Stage G X) ⟶ R) ∧
        ∀ L : Stage G X ⥤ Stage G X, (∀ e, L.obj e = K e.total) → Nonempty (L ⟶ R) := by
  choose e₀ he₀ using fun x : G.obj X => hG.exists_stage x
  -- a list without repetition containing a given one and the chosen one
  let S : Stage G X → Finset X.I := fun e =>
    Finset.image e.label Finset.univ ∪ Finset.image (e₀ e.total).label Finset.univ
  have hS : ∀ (e : Stage G X) {d : Stage G X}, Finset.image d.label Finset.univ ⊆ S e →
      ∀ i, ∃ j : Label (S e).card, finsetLabel (S e) j = d.label i :=
    fun e d h i => ⟨⟨(S e).equivFin ⟨d.label i, h (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩,
      by simp [finsetLabel]⟩
  choose φ hφ using fun e => hS e (d := e) Finset.subset_union_left
  have hcomm : ∀ e, finsetLabel (S e) ∘ φ e = e.label := fun e => funext (hφ e)
  let Robj : Stage G X → Stage G X := fun e =>
    ⟨(S e).card, finsetLabel (S e), G.map (restrictMap (φ e) (hcomm e)) e.value⟩
  have htot : ∀ e, (Robj e).total = e.total := fun e => by
    change G.map (restrictι X _) (G.map (restrictMap (φ e) (hcomm e)) e.value) = _
    rw [← Functor.map_comp_apply, restrictMap_ι]
    rfl
  have huniq : ∀ {d e : Stage G X}, d.total = e.total →
      Finset.image d.label Finset.univ ⊆ S e → Nonempty (Unique (d ⟶ Robj e)) := by
    intro d e ht hsub
    have hinj : Function.Injective (Robj e).label := injective_finsetLabel (S e)
    refine hG.nonempty_unique_hom hinj ?_ (ht.trans (htot e).symm)
    rintro _ ⟨i, rfl⟩
    exact (range_finsetLabel (S e)).symm.subset
      (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hmono : ∀ {e e' : Stage G X}, (e ⟶ e') → S e ⊆ S e' := fun {e e'} f => by
    refine Finset.union_subset_union ?_ (subset_of_eq (by rw [Stage.total_eq_of_hom f]))
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_image.2 ⟨f.φ i, Finset.mem_univ _, congrFun f.comm i⟩
  have hR : ∀ {e e' : Stage G X}, (e ⟶ e') → Nonempty (Unique (Robj e ⟶ Robj e')) :=
    fun {e e'} f => huniq ((htot e).trans (Stage.total_eq_of_hom f)) (by
      intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      exact hmono f ((S e).equivFin.symm i.down).2)
  let R : Stage G X ⥤ Stage G X :=
    { obj := Robj
      map := fun f => (hR f).some.default
      map_id := fun e => ((hR (𝟙 e)).some.uniq _).symm
      map_comp := fun f g => ((hR (f ≫ g)).some.uniq _).symm }
  refine ⟨e₀, he₀, R, ?_, fun L hL => ?_⟩
  · have h := fun e : Stage G X => huniq (d := e) (e := e) rfl Finset.subset_union_left
    exact ⟨{ app := fun e => (h e).some.default
             naturality := fun e e' f => by
               have := huniq (d := e) (e := e') (Stage.total_eq_of_hom f)
                 ((Finset.subset_union_left).trans (hmono f))
               exact this.some.instSubsingleton.elim _ _ }⟩
  · have h : ∀ (e e' : Stage G X), e.total = e'.total → Nonempty (Unique (L.obj e ⟶ Robj e')) :=
      fun e e' he => huniq (by rw [hL, he₀, he]) (by
        rw [hL, he]; exact Finset.subset_union_right)
    exact ⟨{ app := fun e => (h e e rfl).some.default
             naturality := fun e e' f =>
               (h e e' (Stage.total_eq_of_hom f)).some.instSubsingleton.elim _ _ }⟩

end InfinityCat.FiniteStages
