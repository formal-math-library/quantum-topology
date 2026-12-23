import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Finite families of types: sets with disjoint union

The category of types with its disjoint unions is a symmetric monoidal category that is not a
poset: every type is a commutative algebra in one way, a module over `C` is a map from `C`, and
the relative tensor product of `A` and `B` over `C` is the pushout of `A` and `B` along `C`.
Its category of operators has the finite families of types as objects; a morphism from
`(X_i)_{i < m}` to `(Y_j)_{j < k}` is a map of pointed finite sets `α` from `⟨m⟩` to `⟨k⟩`
together with maps `X_i → Y_j` for all `i` with `α i = j`.  The nerve of this category, with its
map to the nerve of pointed finite sets, is used as a target that is not thin.

## Main definitions and results

* `InfinityCat.TypeFam`: the category of finite families of types; a morphism is stored as a
  map of index sets together with a partial map between the disjoint unions of the families.
* `InfinityCat.TypeFam.index`, `InfinityCat.TypeFam.proj`: the functor to pointed finite sets
  and the map of nerves.
* `InfinityCat.TypeFam.push`, `InfinityCat.TypeFam.toPush`: the pushforward of a family along
  a pointed map, whose members are the disjoint unions over the fibres, and the morphism to it.
* `InfinityCat.TypeFam.isCoCartesianEdge_of_bijective`: an edge is coCartesian as soon as its
  partial map is a bijection onto the disjoint union of the target.
* `InfinityCat.TypeFam.isCoCartesianFibration_proj`: the map of nerves is a coCartesian
  fibration.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A finite family of types: a natural number `m` together with types `X 0, …, X (m - 1)`. -/
structure TypeFam : Type 1 where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The members of the family. -/
  mem : Fin card → Type

namespace TypeFam

/-- The disjoint union of the members of a family of types. -/
abbrev total (X : TypeFam) : Type :=
  Σ i : Fin X.card, X.mem i

/-- A morphism of families of types from `(X_i)_{i < m}` to `(Y_j)_{j < k}`: a map
`α : Fin m → Option (Fin k)`, a base point preserving map of pointed finite sets in which
`none` is the base point, together with a partial map `φ` from the disjoint union of the `X_i`
to the disjoint union of the `Y_j` that lies over `α`: it is undefined on the members `X i`
with `α i = none` and sends the members `X i` with `α i = some j` into `Y j`. -/
def Hom (X Y : TypeFam) : Type :=
  {p : (Fin X.card → Option (Fin Y.card)) × (X.total → Option Y.total) //
    ∀ x, (p.2 x).map Sigma.fst = p.1 x.1}

/-- The composite of two partial maps lying over maps of index sets lies over the composite of
these. -/
theorem Hom.comp_aux {X Y Z : TypeFam} (f : Hom X Y) (g : Hom Y Z) (x : X.total) :
    ((f.1.2 x).bind g.1.2).map Sigma.fst = (f.1.1 x.1).bind g.1.1 := by
  have hf := f.2 x
  cases h : f.1.2 x with
  | none =>
    rw [h] at hf
    rw [← hf]
    rfl
  | some y =>
    rw [h] at hf
    rw [← hf]
    exact g.2 y

/-- The category of finite families of types.  The identity is the pair of the identity maps;
the composite of `(α, φ)` and `(β, ψ)` is the pair of the composites, as base point preserving
maps and as partial maps. -/
instance category : Category.{0} TypeFam where
  Hom := Hom
  id _ := ⟨(some, some), fun _ => rfl⟩
  comp f g := ⟨(fun i => (f.1.1 i).bind g.1.1, fun x => (f.1.2 x).bind g.1.2),
    Hom.comp_aux f g⟩
  id_comp _ := rfl
  comp_id _ := Subtype.ext (Prod.ext (funext fun _ => Option.bind_fun_some _)
    (funext fun _ => Option.bind_fun_some _))
  assoc _ _ _ := Subtype.ext (Prod.ext (funext fun _ => Option.bind_assoc _ _ _)
    (funext fun _ => Option.bind_assoc _ _ _))

/-- Two morphisms of families of types with the same map of index sets and the same partial
map are equal. -/
theorem hom_ext {X Y : TypeFam} {f g : X ⟶ Y} (h₁ : f.1.1 = g.1.1) (h₂ : f.1.2 = g.1.2) :
    f = g :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The map of index sets of a composite. -/
theorem comp_fst {X Y Z : TypeFam} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.card) :
    (f ≫ g).1.1 i = (f.1.1 i).bind g.1.1 :=
  rfl

/-- The partial map of a composite. -/
theorem comp_snd {X Y Z : TypeFam} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.total) :
    (f ≫ g).1.2 x = (f.1.2 x).bind g.1.2 :=
  rfl

/-- The functor from finite families of types to pointed finite sets that sends a family
`(X_i)_{i < m}` to the pointed set `⟨m⟩` and a morphism `(α, φ)` to `α`. -/
def index : TypeFam ⥤ FinPtd.{1} where
  obj X := FinPtd.of X.card
  map f := f.1.1

/-- The map from the nerve of the category of finite families of types to the nerve of pointed
finite sets. -/
def proj : nerve TypeFam ⟶ NFin.{1} :=
  nerveMap index

/-- The pushforward of a family `X` of types along a pointed map `α` from `⟨m⟩` to `⟨k⟩`: its
member of index `j` is the disjoint union of the `X i` with `α i = j`. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type) : TypeFam :=
  ⟨k, fun j => Σ i : {i // α i = some j}, X i.1⟩

/-- The partial map from the disjoint union of a family to the disjoint union of its
pushforward along `α`: a point of `X i` goes to itself in the member of index `α i`. -/
def toPushFun {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type)
    (x : Σ i : Fin m, X i) : Option (push α X).total :=
  match h : α x.1 with
  | none => none
  | some j => some ⟨j, ⟨⟨x.1, h⟩, x.2⟩⟩

/-- The partial map to the pushforward lies over the pointed map. -/
theorem toPushFun_map_fst {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type)
    (x : Σ i : Fin m, X i) : (toPushFun α X x).map Sigma.fst = α x.1 := by
  unfold toPushFun
  split
  · next h => exact h.symm
  · next j h => exact h.symm

/-- The morphism from a family of types to its pushforward along a pointed map `α`, with
underlying pointed map `α`. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type) :
    (⟨m, X⟩ : TypeFam) ⟶ push α X :=
  ⟨(α, toPushFun α X), toPushFun_map_fst α X⟩

/-- The partial map to the pushforward sends a point of `X i` to itself in the member of
index `α i`. -/
theorem toPushFun_mk {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type) {j : Fin k}
    (i : {i // α i = some j}) (a : X i.1) :
    toPushFun α X ⟨i.1, a⟩ = some ⟨j, ⟨i, a⟩⟩ := by
  unfold toPushFun
  split
  · next h' => exact absurd (h'.symm.trans i.2) (by simp)
  · next j' h' =>
    obtain rfl : j' = j := Option.some.inj (h'.symm.trans i.2)
    rfl

/-- A point sent by the partial map to the pushforward to a point `y` is the point `y`. -/
theorem eq_of_toPushFun_eq_some {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type)
    {x : Σ i : Fin m, X i} {y : (push α X).total} (h : toPushFun α X x = some y) :
    x = ⟨y.2.1.1, y.2.2⟩ := by
  unfold toPushFun at h
  split at h
  · exact absurd h (by simp)
  · next j h' =>
    obtain rfl := Option.some.inj h
    rfl

/-- The partial map to the pushforward is a bijection onto the disjoint union of the
pushforward. -/
theorem existsUnique_toPushFun {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type)
    (y : (push α X).total) : ∃! x, toPushFun α X x = some y :=
  ⟨⟨y.2.1.1, y.2.2⟩, toPushFun_mk α X y.2.1 y.2.2,
    fun _ hx => eq_of_toPushFun_eq_some α X hx⟩

/-- A morphism `f : X ⟶ Y` of families of types whose partial map is a bijection onto the
disjoint union of `Y` is coCartesian over pointed finite sets in the sense of ordinary
category theory. -/
theorem existsUnique_of_bijective {X Y : TypeFam} (f : X ⟶ Y)
    (hf : ∀ y : Y.total, ∃! x, f.1.2 x = some y) ⦃Z : TypeFam⦄ (g : X ⟶ Z)
    (u : index.obj Y ⟶ index.obj Z) (hu : index.map f ≫ u = index.map g) :
    ∃! h : Y ⟶ Z, index.map h = u ∧ f ≫ h = g := by
  choose r hr hr' using hf
  have hlift : ∀ y : Y.total, (g.1.2 (r y)).map Sigma.fst = u y.1 := by
    intro y
    rw [g.2 (r y)]
    have h1 : (f.1.1 (r y).1).bind u = g.1.1 (r y).1 := congrFun hu (r y).1
    have h2 : f.1.1 (r y).1 = some y.1 := by
      rw [← f.2 (r y), hr y]
      rfl
    rw [← h1, h2]
    rfl
  refine ⟨⟨(u, fun y => g.1.2 (r y)), hlift⟩, ⟨rfl, hom_ext hu (funext fun x => ?_)⟩, ?_⟩
  · change (f.1.2 x).bind (fun y => g.1.2 (r y)) = g.1.2 x
    cases h : f.1.2 x with
    | none =>
      have h1 : f.1.1 x.1 = none := by
        rw [← f.2 x, h]
        rfl
      have h2 : g.1.1 x.1 = none := by
        have h5 : (f.1.1 x.1).bind u = g.1.1 x.1 := congrFun hu x.1
        rw [← h5, h1]
        rfl
      have h3 := g.2 x
      rw [h2] at h3
      cases h4 : g.1.2 x with
      | none => rfl
      | some z =>
        rw [h4] at h3
        exact absurd h3 (by simp)
    | some y =>
      change g.1.2 (r y) = g.1.2 x
      rw [hr' y x h]
  · rintro h ⟨rfl, hfh⟩
    refine hom_ext rfl (funext fun y => ?_)
    have h1 : (f ≫ h).1.2 (r y) = g.1.2 (r y) := by rw [hfh]
    rw [comp_snd, hr y] at h1
    exact h1

/-- The edge of a morphism of families of types whose partial map is a bijection onto the
disjoint union of the target is coCartesian over the nerve of pointed finite sets. -/
theorem isCoCartesianEdge_of_bijective {X Y : TypeFam} (f : X ⟶ Y)
    (hf : ∀ y : Y.total, ∃! x, f.1.2 x = some y) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 (existsUnique_of_bijective f hf)

/-- The edge of the morphism from a family of types to its pushforward is coCartesian. -/
theorem isCoCartesianEdge_toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (toPush α X)) :=
  isCoCartesianEdge_of_bijective _ (existsUnique_toPushFun α X)

/-- The map from the nerve of finite families of types to the nerve of pointed finite sets is
a coCartesian fibration: an edge `α` out of the image of a family lifts to the morphism to the
pushforward along `α`. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (toPush α X.mem), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_toPush _ _⟩
  exact nerveMap_app_mk₁ index (toPush α X.mem)

end TypeFam

end InfinityCat
