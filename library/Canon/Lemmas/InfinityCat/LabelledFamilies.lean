import Canon.Lemmas.InfinityCat.SumFamilies

/-!
# Families of natural numbers with labelled equalities

Let `A` be a commutative monoid.  The natural numbers, ordered and added, become a category
with more morphisms when the identity of every positive number is allowed to carry a label in
`A`: there is one morphism from `a` to `b` if `a < b` or `a = b = 0`, one for each element of
`A` if `a = b > 0`, and none otherwise.  Labels are added under composition and under the
tensor product, and are forgotten as soon as an inequality is strict.  The number `0` is
initial and is the unit, so that every object has exactly one pointing, although a positive
number has as many endomorphisms as `A` has elements.

`InfinityCat.LabFam A` is the category of operators of this symmetric monoidal category: its
objects are the finite families of natural numbers.

## Main definitions and results

* `InfinityCat.LabFam A`, with `InfinityCat.LabFam.index` to pointed finite sets and
  `InfinityCat.LabFam.proj` the map of nerves.
* `InfinityCat.LabFam.mapLab`: a monoid map of labels gives a functor over pointed finite sets.
* `InfinityCat.LabFam.toPush`, `InfinityCat.LabFam.liftHom`: the morphism to a pushforward and
  the factorization through it.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- A finite family of natural numbers, whose equalities are to be labelled by `A`. -/
structure LabFam (A : Type) : Type where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The members of the family. -/
  mem : Fin card → ℕ

namespace LabFam

/-! ### Pushforwards -/

section Push

variable {L : Type*} [AddCommMonoid L] {m k : ℕ} (α : Fin m → Option (Fin k))

/-- The pushforward of a sum of two families is the sum of the pushforwards. -/
theorem push_add (x y : Fin m → L) :
    SumFam.push α (x + y) = SumFam.push α x + SumFam.push α y := by
  funext b
  simp only [SumFam.push, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- The pushforward of the zero family is zero. -/
theorem push_zero : SumFam.push α (0 : Fin m → L) = 0 := by
  funext b
  exact Finset.sum_eq_zero fun a _ => by split_ifs <;> rfl

/-- A member of a pushforward depends only on the members that are sent to it. -/
theorem push_congr {x y : Fin m → L} {b : Fin k} (h : ∀ a, α a = some b → x a = y a) :
    SumFam.push α x b = SumFam.push α y b :=
  Finset.sum_congr rfl fun a _ => by
    split_ifs with hb
    · exact h a hb
    · rfl

/-- Pushforward commutes with maps of monoids. -/
theorem push_map {L' : Type*} [AddCommMonoid L'] (φ : L →+ L') (x : Fin m → L) (b : Fin k) :
    SumFam.push α (fun a => φ (x a)) b = φ (SumFam.push α x b) := by
  rw [SumFam.push, SumFam.push, map_sum]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

end Push

/-- If two families of natural numbers with one below the other have the same sum over the
members sent to `b`, they agree at these members. -/
theorem eq_of_push_eq {m k : ℕ} (α : Fin m → Option (Fin k)) {x y : Fin m → ℕ}
    (h : ∀ a, x a ≤ y a) {b : Fin k} (hb : SumFam.push α x b = SumFam.push α y b) {a : Fin m}
    (ha : α a = some b) : x a = y a := by
  have h' := (Finset.sum_eq_sum_iff_of_le fun i _ => by
    split_ifs
    · exact h i
    · exact le_rfl).1 hb a (Finset.mem_univ a)
  simpa [ha] using h'

/-! ### The category -/

/-- An equality at the member `b` that can carry a label: the members of the source sent to
`b` add up to the member of the target, and this is not `0`. -/
def CanLabel {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → ℕ) (y : Fin k → ℕ)
    (b : Fin k) : Prop :=
  SumFam.push α x b = y b ∧ y b ≠ 0

/-- Whether an equality can carry a label is decidable. -/
instance decidableCanLabel {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → ℕ)
    (y : Fin k → ℕ) (b : Fin k) : Decidable (CanLabel α x y b) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {A : Type} [AddCommMonoid A]

/-- A morphism of families: a pointed map, inequalities, and labels where these are
equalities of positive numbers. -/
@[ext]
structure Hom (X Y : LabFam A) : Type where
  /-- The pointed map. -/
  map : Fin X.card → Option (Fin Y.card)
  /-- Every member of the target is at least the sum of the members sent to it. -/
  push_le : ∀ b, SumFam.push map X.mem b ≤ Y.mem b
  /-- The labels. -/
  lab : Fin Y.card → A
  /-- There is a label only at an equality of positive numbers. -/
  supp : ∀ b, ¬ CanLabel map X.mem Y.mem b → lab b = 0

/-- If an equality of a composite can carry a label, so can the second one over it, and each
first one over it unless both its numbers are `0`. -/
theorem CanLabel.of_comp {m k l : ℕ} {α : Fin m → Option (Fin k)} {β : Fin k → Option (Fin l)}
    {x : Fin m → ℕ} {y : Fin k → ℕ} {z : Fin l → ℕ} (hxy : ∀ b, SumFam.push α x b ≤ y b)
    (hyz : ∀ c, SumFam.push β y c ≤ z c) {c : Fin l}
    (h : CanLabel (fun a => (α a).bind β) x z c) :
    CanLabel β y z c ∧ ∀ b, β b = some c → CanLabel α x y b ∨ y b = 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [SumFam.push_bind] at h1
  have hmono : SumFam.push β (SumFam.push α x) c ≤ SumFam.push β y c :=
    SumFam.push_mono β hxy c
  have hy : SumFam.push β y c = z c := le_antisymm (hyz c) (h1.symm.le.trans hmono)
  refine ⟨⟨hy, h2⟩, fun b hb => ?_⟩
  by_cases hb0 : y b = 0
  · exact Or.inr hb0
  · exact Or.inl ⟨eq_of_push_eq β hxy (h1.trans hy.symm) hb, hb0⟩

/-- The labels of a morphism over a member that is `0` vanish. -/
theorem Hom.lab_eq_zero {X Y : LabFam A} (f : Hom X Y) {b : Fin Y.card} (h : Y.mem b = 0) :
    f.lab b = 0 :=
  f.supp b fun hb => hb.2 h

/-- The composite of two morphisms: labels are added, and forgotten where the composite
inequality is strict. -/
def Hom.comp {X Y Z : LabFam A} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  map a := (f.map a).bind g.map
  push_le c := (le_of_eq (congrFun (SumFam.push_bind f.map g.map X.mem) c)).trans
    ((SumFam.push_mono g.map f.push_le c).trans (g.push_le c))
  lab c := if CanLabel (fun a => (f.map a).bind g.map) X.mem Z.mem c then
    g.lab c + SumFam.push g.map f.lab c else 0
  supp _ h := if_neg h

/-- The identity, without labels. -/
def Hom.id (X : LabFam A) : Hom X X where
  map := some
  push_le b := le_of_eq (congrFun (SumFam.push_some X.mem) b)
  lab := 0
  supp _ _ := rfl

/-- The category of finite families of natural numbers with labelled equalities. -/
instance category : Category.{0} (LabFam A) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := by
    refine Hom.ext (funext fun a => rfl) (funext fun b => ?_)
    change (if CanLabel (fun a => (some a).bind f.map) X.mem Y.mem b then
      f.lab b + SumFam.push f.map 0 b else 0) = f.lab b
    split_ifs with h
    · rw [push_zero, Pi.zero_apply, add_zero]
    · exact (f.supp b h).symm
  comp_id {X Y} f := by
    refine Hom.ext (funext fun a => Option.bind_fun_some (f.map a)) (funext fun b => ?_)
    change (if CanLabel (fun a => (f.map a).bind some) X.mem Y.mem b then
      0 + SumFam.push some f.lab b else 0) = f.lab b
    rw [show (fun a => (f.map a).bind some) = f.map from
      funext fun a => Option.bind_fun_some (f.map a), SumFam.push_some, zero_add]
    split_ifs with h
    · rfl
    · exact (f.supp b h).symm
  assoc {X Y Z W} f g h := by
    have hmap : (fun a => (((f.map a).bind g.map).bind h.map)) =
        fun a => (f.map a).bind fun b => (g.map b).bind h.map :=
      funext fun a => Option.bind_assoc _ _ _
    refine Hom.ext hmap (funext fun d => ?_)
    change (if CanLabel (fun a => ((f.map a).bind g.map).bind h.map) X.mem W.mem d then
        h.lab d + SumFam.push h.map (fun c => if CanLabel (fun a => (f.map a).bind g.map)
          X.mem Z.mem c then g.lab c + SumFam.push g.map f.lab c else 0) d else 0) =
      if CanLabel (fun a => (f.map a).bind fun b => (g.map b).bind h.map) X.mem W.mem d then
        (if CanLabel (fun b => (g.map b).bind h.map) Y.mem W.mem d then
          h.lab d + SumFam.push h.map g.lab d else 0) +
            SumFam.push (fun b => (g.map b).bind h.map) f.lab d else 0
    rw [hmap]
    split_ifs with h1 h2
    · have key : ∀ c, h.map c = some d →
          (if CanLabel (fun a => (f.map a).bind g.map) X.mem Z.mem c then
            g.lab c + SumFam.push g.map f.lab c else 0) =
          g.lab c + SumFam.push g.map f.lab c := fun c hc => by
        rcases (CanLabel.of_comp (f.comp g).push_le h.push_le (hmap ▸ h1)).2 c hc with hC | hz
        · exact if_pos hC
        · rw [if_neg fun hC => hC.2 hz, g.lab_eq_zero hz, zero_add]
          refine ((push_congr g.map fun b hb => ?_).trans (congrFun (push_zero _) c)).symm
          refine f.lab_eq_zero (Nat.le_zero.1 (le_trans ?_ ((g.push_le c).trans hz.le)))
          rw [SumFam.push]
          exact le_trans (le_of_eq (if_pos hb).symm)
            (Finset.single_le_sum (f := fun i => if g.map i = some c then Y.mem i else 0)
              (fun i _ => Nat.zero_le _) (Finset.mem_univ b))
      rw [push_congr h.map key, show (fun c => g.lab c + SumFam.push g.map f.lab c) =
        g.lab + SumFam.push g.map f.lab from rfl, push_add, Pi.add_apply, ← SumFam.push_bind,
        add_assoc]
    · exact absurd (CanLabel.of_comp f.push_le (g.comp h).push_le h1).1 h2
    · rfl

/-- Two morphisms are equal when their pointed maps and their labels are. -/
theorem hom_ext {X Y : LabFam A} {f g : X ⟶ Y} (h : f.map = g.map) (h' : f.lab = g.lab) :
    f = g :=
  Hom.ext h h'

variable (A) in
/-- The functor to pointed finite sets that keeps the number of members and the pointed map. -/
def index : LabFam A ⥤ FinPtd.{0} where
  obj X := FinPtd.of X.card
  map f := f.map

variable (A) in
/-- The map of nerves to the nerve of pointed finite sets. -/
def proj : nerve (LabFam A) ⟶ NFin.{0} :=
  nerveMap (index A)

/-- A map of monoids of labels gives a functor of families. -/
def mapLab {B : Type} [AddCommMonoid B] (φ : A →+ B) : LabFam A ⥤ LabFam B where
  obj X := ⟨X.card, X.mem⟩
  map f := ⟨f.map, f.push_le, fun b => φ (f.lab b), fun b hb => by
    rw [f.supp b hb, map_zero]⟩
  map_id X := hom_ext rfl (funext fun _ => map_zero φ)
  map_comp {X Y Z} f g := by
    refine hom_ext rfl (funext fun c => ?_)
    change φ (if CanLabel (fun a => (f.map a).bind g.map) X.mem Z.mem c then
        g.lab c + SumFam.push g.map f.lab c else 0) =
      if CanLabel (fun a => (f.map a).bind g.map) X.mem Z.mem c then
        φ (g.lab c) + SumFam.push g.map (fun b => φ (f.lab b)) c else 0
    rw [push_map]
    split_ifs <;> simp

/-! ### Pushforwards as coCartesian morphisms -/

/-- The morphism from a family to its pushforward along a pointed map, without labels. -/
def toPush (X : LabFam A) {k : ℕ} (α : Fin X.card → Option (Fin k)) :
    X ⟶ ⟨k, SumFam.push α X.mem⟩ :=
  ⟨α, fun _ => le_rfl, 0, fun _ _ => rfl⟩

/-- The factorization of a morphism `g` through a morphism `f` without labels onto a
pushforward, over a given factorization `u` of its pointed map. -/
def liftHom {X Y Z : LabFam A} (f : X ⟶ Y) (hf : ∀ b, SumFam.push f.map X.mem b = Y.mem b)
    (g : X ⟶ Z) (u : Fin Y.card → Option (Fin Z.card))
    (hu : (fun a => (f.map a).bind u) = g.map) : Y ⟶ Z :=
  have hY : ∀ c, SumFam.push u Y.mem c = SumFam.push g.map X.mem c := fun c => by
    rw [← hu, SumFam.push_bind, show SumFam.push f.map X.mem = Y.mem from funext hf]
  ⟨u, fun c => (hY c).le.trans (g.push_le c), g.lab, fun c hc =>
    g.supp c fun h => hc ⟨(hY c).trans h.1, h.2⟩⟩

/-- The factorization composes to the morphism. -/
theorem comp_liftHom {X Y Z : LabFam A} (f : X ⟶ Y)
    (hf : ∀ b, SumFam.push f.map X.mem b = Y.mem b) (hlab : f.lab = 0) (g : X ⟶ Z)
    (u : Fin Y.card → Option (Fin Z.card)) (hu : (fun a => (f.map a).bind u) = g.map) :
    f ≫ liftHom f hf g u hu = g := by
  refine hom_ext hu (funext fun c => ?_)
  change (if CanLabel (fun a => (f.map a).bind u) X.mem Z.mem c then
    g.lab c + SumFam.push u f.lab c else 0) = g.lab c
  rw [hu, hlab, push_zero, Pi.zero_apply, add_zero]
  split_ifs with h
  · rfl
  · exact (g.supp c h).symm

/-- A morphism out of a pushforward is determined by its pointed map and by its composite
with the morphism onto the pushforward. -/
theorem eq_of_comp_eq {X Y Z : LabFam A} (f : X ⟶ Y)
    (hf : ∀ b, SumFam.push f.map X.mem b = Y.mem b) (hlab : f.lab = 0) {h h' : Y ⟶ Z}
    (hmap : h.map = h'.map) (hcomp : f ≫ h = f ≫ h') : h = h' := by
  refine hom_ext hmap (funext fun c => ?_)
  have key : ∀ e : Y ⟶ Z, e.lab c = (f ≫ e).lab c := fun e => by
    change e.lab c = if CanLabel (fun a => (f.map a).bind e.map) X.mem Z.mem c then
      e.lab c + SumFam.push e.map f.lab c else 0
    rw [hlab, push_zero, Pi.zero_apply, add_zero]
    split_ifs with hc
    · rfl
    · refine e.supp c fun h1 => hc ⟨?_, h1.2⟩
      rw [SumFam.push_bind, show SumFam.push f.map X.mem = Y.mem from funext hf]
      exact h1.1
  rw [key h, key h', hcomp]

/-- A morphism onto the pushforward of its source, without labels, is coCartesian. -/
theorem isCoCartesianEdge_mk₁ {X Y : LabFam A} (f : X ⟶ Y)
    (hf : ∀ b, SumFam.push f.map X.mem b = Y.mem b) (hlab : f.lab = 0) :
    IsCoCartesianEdge (proj A) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (index A) f).2 fun Z g u hu => ?_
  refine ⟨liftHom f hf g u hu, ⟨rfl, comp_liftHom f hf hlab g u hu⟩, fun h hh => ?_⟩
  exact eq_of_comp_eq f hf hlab hh.1 (hh.2.trans (comp_liftHom f hf hlab g u hu).symm)

/-- If no element of `A` but `0` has a negative, a coCartesian morphism is onto the pushforward
of its source and has no labels. -/
theorem of_isCoCartesianEdge (hA : ∀ a b : A, a + b = 0 → a = 0) {X Y : LabFam A} (f : X ⟶ Y)
    (h : IsCoCartesianEdge (proj A) (ComposableArrows.mk₁ f)) :
    (∀ b, SumFam.push f.map X.mem b = Y.mem b) ∧ f.lab = 0 := by
  obtain ⟨e, ⟨he, hfe⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (index A) f).1 h
    (toPush X f.map) (𝟙 _) (Category.comp_id _)
  have he' : e.map = some := he
  have hmem : ∀ b, SumFam.push f.map X.mem b = Y.mem b := fun b => by
    refine le_antisymm (f.push_le b) ?_
    have h2 := e.push_le b
    rw [he', SumFam.push_some] at h2
    exact h2
  refine ⟨hmem, funext fun b => ?_⟩
  by_cases hb : CanLabel f.map X.mem Y.mem b
  · have h3 : (if CanLabel (fun a => (f.map a).bind e.map) X.mem (SumFam.push f.map X.mem) b
        then e.lab b + SumFam.push e.map f.lab b else 0) = 0 :=
      congrFun (congrArg Hom.lab hfe) b
    rw [he', show (fun a => (f.map a).bind some) = f.map from
      funext fun a => Option.bind_fun_some (f.map a), if_pos ⟨rfl, hmem b ▸ hb.2⟩,
      SumFam.push_some, add_comm] at h3
    exact hA _ _ h3
  · exact f.supp b hb

/-- The nerve of the families is a coCartesian fibration over pointed finite sets. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj A) := by
  refine ⟨innerFibration_nerveMap (index A), fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = (index A).obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (toPush X α), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_mk₁ _ (fun _ => rfl) rfl⟩
  exact nerveMap_app_mk₁ (index A) (toPush X α)

end LabFam

end InfinityCat
