import Canon.Lemmas.InfinityCat.KanExtension.Cone
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Chains in a join with a simplex

Subcomplexes of the nerve of `K ⋆ [n]`: the chains whose vertices in `[n]` lie in a given set,
and the chains whose objects of `K` lie in a given class `P`.  The latter are the chains that
come from the full subcategory on `P`.

## Main definitions and results

* `InfinityCat.JoinChains.onRight`, `InfinityCat.JoinChains.onPart`: the two subcomplexes.
* `InfinityCat.JoinChains.range_nerveMap_part`: the chains in `P` come from the subcategory.
* `InfinityCat.JoinChains.range_cone_le_onRight`: cones over chains keep the vertices in `[n]`.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat.JoinChains

section Functors

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']

/-- A functor whose objects are images lifts strictly along a fully faithful functor. -/
theorem exists_comp_eq (Φ : A ⥤ B) [Φ.Full] [Φ.Faithful] (G : A' ⥤ B)
    (hG : ∀ c, ∃ a, Φ.obj a = G.obj c) : ∃ H : A' ⥤ A, H ⋙ Φ = G := by
  choose g hg using hG
  refine ⟨{ obj := g
            map := fun {c d} f ↦ Φ.preimage (eqToHom (hg c) ≫ G.map f ≫ eqToHom (hg d).symm)
            map_id := fun c ↦ Φ.map_injective (by simp)
            map_comp := fun f f' ↦ Φ.map_injective (by simp) }, ?_⟩
  exact CategoryTheory.Functor.ext hg fun c d f ↦ by simp

/-- A faithful functor that is injective on objects can be cancelled. -/
theorem comp_cancel {Φ : A ⥤ B} [Φ.Faithful] (hΦ : Function.Injective Φ.obj) {H H' : A' ⥤ A}
    (h : H ⋙ Φ = H' ⋙ Φ) : H = H' := by
  refine CategoryTheory.Functor.ext (fun c ↦ hΦ (Functor.congr_obj h c)) fun c d f ↦
    Φ.map_injective ?_
  simpa [eqToHom_map] using Functor.congr_hom h f

variable (E : A ⥤ B) (G : A' ⥤ B')

instance mapPairFaithful [E.Faithful] [G.Faithful] : (Join.mapPair E G).Faithful where
  map_injective {x y} := by
    rintro f g h
    cases x <;> cases y
    · exact ULift.ext _ _ (E.map_injective (congrArg ULift.down h))
    · exact Subsingleton.elim _ _
    · exact (Join.false_of_right_to_left f).elim
    · exact ULift.ext _ _ (G.map_injective (congrArg ULift.down h))

instance mapPairFull [E.Full] [G.Full] : (Join.mapPair E G).Full where
  map_surjective {x y} := by
    intro f
    cases x <;> cases y
    · exact ⟨ULift.up (E.preimage f.down), ULift.ext _ _ (E.map_preimage f.down)⟩
    · exact ⟨Join.edge _ _, rfl⟩
    · exact (Join.false_of_right_to_left f).elim
    · exact ⟨ULift.up (G.preimage f.down), ULift.ext _ _ (G.map_preimage f.down)⟩

/-- A join of functors injective on objects is injective on objects. -/
theorem mapPair_obj_injective (hE : Function.Injective E.obj) (hG : Function.Injective G.obj) :
    Function.Injective (Join.mapPair E G).obj := by
  rintro (a | a) (b | b) h
  · exact congrArg _ (hE (Join.left.inj h))
  · cases h
  · cases h
  · exact congrArg _ (hG (Join.right.inj h))

/-- Joins of functors compose. -/
theorem mapPair_comp {A'' : Type*} [Category A''] {B'' : Type*} [Category B''] (E' : B ⥤ A'')
    (G' : B' ⥤ B'') :
    Join.mapPair E G ⋙ Join.mapPair E' G' = Join.mapPair (E ⋙ E') (G ⋙ G') := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
  · cases x <;> rfl
  · cases f <;> rfl

variable (A A') in
/-- The join of identities is the identity. -/
theorem mapPair_id : Join.mapPair (𝟭 A) (𝟭 A') = 𝟭 (Join A A') := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
  · cases x <;> rfl
  · cases f <;> rfl

/-- A join of functors on the left part. -/
theorem inclLeft_comp_mapPair :
    Join.inclLeft A A' ⋙ Join.mapPair E G = E ⋙ Join.inclLeft B B' :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end Functors

variable {K : Type u} [Category.{v} K] {n : ℕ}

instance constFull : ((Functor.const (Fin 1)).obj (0 : Fin (n + 1))).Full where
  map_surjective {a b} _ := ⟨homOfLE (Subsingleton.elim a b).le, Subsingleton.elim _ _⟩

instance constFaithful : ((Functor.const (Fin 1)).obj (0 : Fin (n + 1))).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance inclZeroFull : (NerveCone.inclZero K n).Full :=
  inferInstanceAs (Join.mapPair (𝟭 K) ((Functor.const (Fin 1)).obj (0 : Fin (n + 1)))).Full

instance inclZeroFaithful : (NerveCone.inclZero K n).Faithful :=
  inferInstanceAs (Join.mapPair (𝟭 K) ((Functor.const (Fin 1)).obj (0 : Fin (n + 1)))).Faithful

variable (K n) in
/-- The map that sends all of `[n]` to the cone point. -/
def collapse : Join K (Fin (n + 1)) ⥤ Join K (Fin 1) :=
  Join.mapPair (𝟭 K) ((Functor.const _).obj 0)

/-- Collapsing undoes the cone at the vertex `0`. -/
theorem inclZero_comp_collapse : NerveCone.inclZero K n ⋙ collapse K n = 𝟭 _ := by
  rw [NerveCone.inclZero, collapse, mapPair_comp]
  exact (congrArg (Join.mapPair (𝟭 K)) (CategoryTheory.Functor.ext
    (fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) fun _ _ _ ↦ Subsingleton.elim _ _)).trans
      (mapPair_id K (Fin 1))

/-- A functor between the left parts commutes with the cone at the vertex `0`. -/
theorem inclZero_comp_mapPair {K' : Type*} [Category K'] (E : K ⥤ K') :
    NerveCone.inclZero K n ⋙ Join.mapPair E (𝟭 (Fin (n + 1))) =
      Join.mapPair E (𝟭 (Fin 1)) ⋙ NerveCone.inclZero K' n := by
  rw [NerveCone.inclZero, NerveCone.inclZero, mapPair_comp, mapPair_comp]
  rfl

/-- A functor between the left parts commutes with the collapse. -/
theorem mapPair_comp_collapse {K' : Type*} [Category K'] (E : K ⥤ K') :
    Join.mapPair E (𝟭 (Fin (n + 1))) ⋙ collapse K' n =
      collapse K n ⋙ Join.mapPair E (𝟭 (Fin 1)) := by
  rw [collapse, collapse, mapPair_comp, mapPair_comp]
  rfl

variable (K) in
/-- The chains whose vertices in `[n]` lie in a given set. -/
def onRight (s : Set (Fin (n + 1))) : (nerve (Join K (Fin (n + 1)))).Subcomplex where
  obj _ := {x | ∀ i l, (x : ComposableArrows (Join K (Fin (n + 1))) _).obj i = .right l → l ∈ s}
  map _ _ hx _ := hx _

/-- The sets may be enlarged. -/
theorem onRight_mono {s t : Set (Fin (n + 1))} (h : s ⊆ t) : onRight K s ≤ onRight K t :=
  fun _ _ hx i l hl ↦ h (hx i l hl)

/-- The rim consists of the chains on proper sets of vertices. -/
theorem mem_rim_iff {d : SimplexCategoryᵒᵖ} (x : (nerve (Join K (Fin (n + 1)))).obj d) :
    x ∈ (NerveCone.rim K n).obj d ↔ ∃ l, x ∈ (onRight K {l}ᶜ).obj d :=
  exists_congr fun l ↦ ⟨fun h i _ hl e ↦ h i (hl.trans (congrArg Join.right e)),
    fun h i hi ↦ h i l hi rfl⟩

/-- A chain on the vertex `0` comes from the cone at that vertex. -/
theorem comp_collapse_inclZero {m : ℕ} (x : ComposableArrows (Join K (Fin (n + 1))) m)
    (hx : ∀ i l, x.obj i = .right l → l = 0) :
    (x ⋙ collapse K n) ⋙ NerveCone.inclZero K n = x := by
  obtain ⟨y, rfl⟩ := exists_comp_eq (NerveCone.inclZero K n) x fun i ↦ by
    rcases e : x.obj i with a | l
    · exact ⟨.left a, rfl⟩
    · exact ⟨.right 0, congrArg Join.right (hx i l e).symm⟩
  rw [Functor.assoc y, inclZero_comp_collapse, Functor.comp_id]

section Part

variable (P : K → Prop)

/-- The objects in the class `P` and those of `[n]`. -/
def InPart : Join K (Fin (n + 1)) → Prop
  | .left a => P a
  | .right _ => True

variable (n) in
/-- The chains whose objects of `K` lie in `P`. -/
def onPart : (nerve (Join K (Fin (n + 1)))).Subcomplex where
  obj _ := {x | ∀ i, InPart P ((x : ComposableArrows (Join K (Fin (n + 1))) _).obj i)}
  map _ _ hx _ := hx _

variable (n) in
/-- The full subcategory on `P`, joined with `[n]`. -/
abbrev part : Join (ObjectProperty.FullSubcategory P) (Fin (n + 1)) ⥤ Join K (Fin (n + 1)) :=
  Join.mapPair (ObjectProperty.ι P) (𝟭 _)

/-- The functor from the subcategory is injective on objects. -/
theorem part_obj_injective : Function.Injective (part n P).obj :=
  mapPair_obj_injective _ _ (fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h) fun _ _ h ↦ h

/-- The functor from the subcategory is injective on chains. -/
theorem nerveMap_part_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap (part n P)).app d) :=
  fun _ _ h ↦ comp_cancel (part_obj_injective P) h

variable {P}

/-- Chains in `P` lift to the subcategory. -/
theorem exists_comp_part_eq {m : ℕ} (x : ComposableArrows (Join K (Fin (n + 1))) m)
    (hx : ∀ i, InPart P (x.obj i)) :
    ∃ y : ComposableArrows (Join (ObjectProperty.FullSubcategory P) (Fin (n + 1))) m,
      y ⋙ part n P = x := by
  refine exists_comp_eq _ x fun i ↦ ?_
  have := hx i
  rcases e : x.obj i with a | l
  · rw [e] at this
    exact ⟨.left ⟨a, this⟩, rfl⟩
  · exact ⟨.right l, rfl⟩

/-- The chains in `P` are those that come from the subcategory. -/
theorem range_nerveMap_part :
    Subcomplex.range (nerveMap (part n P)) = onPart n P := by
  refine le_antisymm ?_ fun d x hx ↦ ?_
  · rintro d _ ⟨y, rfl⟩ i
    change InPart P ((part n P).obj ((y : ComposableArrows _ _).obj i))
    rcases (y : ComposableArrows _ _).obj i with a | l
    exacts [a.property, trivial]
  · exact exists_comp_part_eq (x : ComposableArrows _ _) hx

end Part

section Cone

variable {K : Type (max u v)} [Category.{v} K] {P : K → Prop}

/-- The cone over a chain that starts outside `P` has no further vertices in `[n]`. -/
theorem range_cone_le_onRight {s : Set (Fin (n + 1))} {r : ℕ}
    (x : ComposableArrows (Join K (Fin (n + 1))) r) (hx0 : ¬ InPart P (x.obj 0))
    (hx : ∀ i l, x.obj i = .right l → l ∈ s) :
    Subcomplex.range (nerveMap (KanExtension.cone (InPart P) x)) ≤ onRight K s := by
  rintro d _ ⟨y, rfl⟩ i l hl
  refine (?_ : ∀ z, (KanExtension.cone (InPart P) x).obj z = .right l → l ∈ s) _ hl
  rintro (a | j) hl
  · change a.left.obj = Join.right l at hl
    have h := a.hom
    change a.left.obj ⟶ x.obj 0 at h
    rcases e : x.obj 0 with b | b
    · rw [hl, e] at h
      exact (Join.false_of_right_to_left h).elim
    · exact absurd (by rw [e]; trivial) hx0
  · exact hx j l hl

end Cone

end InfinityCat.JoinChains
