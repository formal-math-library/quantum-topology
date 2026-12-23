/-
Categories of classes of families with open and closed boundaries that can be glued.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedCategory
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyClasses

/-!
# Systems of families that can be glued along open and closed boundaries

Families over simplices that can be glued and united in an essentially unique way give a symmetric
monoidal category enriched in oriented simplicial sets. All laws are statements about families.

## Main definitions

* `FurtherNotions.OpenClosedModuli.GluingSystem`: such systems of families.
* `FurtherNotions.OpenClosedModuli.GluingSystem.category`: the category of their classes.
-/

open CategoryTheory Simplicial ChainFactorization StatementNotions.OpenModuli

universe u v

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- Families over the objects of `C`, simplices for example, from one boundary type to another, that
can be glued and united. -/
structure GluingSystem (C : Type*) [Category* C] (L : Type u) where
  /-- The families over an object. -/
  Family : OpenClosedBoundary L → OpenClosedBoundary L → C → Type v
  /-- Isomorphism of families. -/
  iso : ∀ α β c, Setoid (Family α β c)
  small : ∀ α β c, Small.{u} (Quotient (iso α β c))
  /-- The pullback of a family. -/
  pull : ∀ {α β} {c c' : C}, (c ⟶ c') → Family α β c' → Family α β c
  /-- The family with the opposite orientation. -/
  reverse : ∀ {α β c}, Family α β c → Family α β c
  /-- The degree of the orientations. -/
  degree : ∀ {α β c}, Family α β c → ℤ
  pull_iso : ∀ {α β} {c c' : C} (θ : c ⟶ c') {x y : Family α β c'},
    iso _ _ _ x y → iso _ _ _ (pull θ x) (pull θ y)
  pull_id : ∀ {α β} {c : C} (x : Family α β c), iso _ _ _ (pull (𝟙 c) x) x
  pull_comp : ∀ {α β} {c c' c'' : C} (θ : c ⟶ c') (η : c' ⟶ c'')
    (x : Family α β c''), iso _ _ _ (pull (θ ≫ η) x) (pull θ (pull η x))
  reverse_iso : ∀ {α β c} {x y : Family α β c}, iso _ _ _ x y → iso _ _ _ (reverse x) (reverse y)
  reverse_reverse : ∀ {α β c} (x : Family α β c), iso _ _ _ (reverse (reverse x)) x
  pull_reverse : ∀ {α β} {c c' : C} (θ : c ⟶ c') (x : Family α β c'),
    iso _ _ _ (pull θ (reverse x)) (reverse (pull θ x))
  degree_iso : ∀ {α β c} {x y : Family α β c}, iso _ _ _ x y → degree x = degree y
  degree_reverse : ∀ {α β c} (x : Family α β c), degree (reverse x) = degree x
  degree_pull : ∀ {α β} {c c' : C} (θ : c ⟶ c') (x : Family α β c'),
    degree (pull θ x) = degree x
  /-- The family `z` is glued from `x` and `y`. -/
  IsComposite : ∀ {α β γ c}, Family α β c → Family β γ c → Family α γ c → Prop
  exists_isComposite : ∀ {α β γ c} (x : Family α β c) (y : Family β γ c), ∃ z, IsComposite x y z
  isComposite_iso : ∀ {α β γ c} {x x' : Family α β c} {y y' : Family β γ c} {z z' : Family α γ c},
    IsComposite x y z → IsComposite x' y' z' → iso _ _ _ x x' → iso _ _ _ y y' → iso _ _ _ z z'
  isComposite_pull : ∀ {α β γ} {c c' : C} (θ : c ⟶ c') {x : Family α β c'} {y : Family β γ c'}
    {z}, IsComposite x y z → IsComposite (pull θ x) (pull θ y) (pull θ z)
  isComposite_reverse_left : ∀ {α β γ c} {x : Family α β c} {y : Family β γ c} {z},
    IsComposite x y z → IsComposite (reverse x) y (reverse z)
  isComposite_reverse_right : ∀ {α β γ c} {x : Family α β c} {y : Family β γ c} {z},
    IsComposite x y z → IsComposite x (reverse y) (reverse z)
  degree_isComposite : ∀ {α β γ c} {x : Family α β c} {y : Family β γ c} {z},
    IsComposite x y z → degree z = degree y + degree x
  /-- The family `z` is the union of `x` and `y`. -/
  IsUnion : ∀ {α α' β β' c}, Family α α' c → Family β β' c →
    Family (α.union β) (α'.union β') c → Prop
  exists_isUnion : ∀ {α α' β β' c} (x : Family α α' c) (y : Family β β' c), ∃ z, IsUnion x y z
  isUnion_iso : ∀ {α α' β β' c} {x x' : Family α α' c} {y y' : Family β β' c} {z z'},
    IsUnion x y z → IsUnion x' y' z' → iso _ _ _ x x' → iso _ _ _ y y' → iso _ _ _ z z'
  isUnion_pull : ∀ {α α' β β'} {c c' : C} (θ : c ⟶ c') {x : Family α α' c'}
    {y : Family β β' c'} {z}, IsUnion x y z → IsUnion (pull θ x) (pull θ y) (pull θ z)
  isUnion_reverse_left : ∀ {α α' β β' c} {x : Family α α' c} {y : Family β β' c} {z},
    IsUnion x y z → IsUnion (reverse x) y (reverse z)
  isUnion_reverse_right : ∀ {α α' β β' c} {x : Family α α' c} {y : Family β β' c} {z},
    IsUnion x y z → IsUnion x (reverse y) (reverse z)
  degree_isUnion : ∀ {α α' β β' c} {x : Family α α' c} {y : Family β β' c} {z},
    IsUnion x y z → degree z = degree x + degree y
  /-- The family `x` consists of the strips of the identification `e`. -/
  IsStrip : ∀ {α β : OpenClosedBoundary L} {c}, BoundaryIso α β → Family α β c → Prop
  exists_isStrip : ∀ {α β : OpenClosedBoundary L} (c) (e : BoundaryIso α β),
    ∃ x : Family α β c, IsStrip e x
  isStrip_iso : ∀ {α β : OpenClosedBoundary L} {c} {e : BoundaryIso α β} {x y : Family α β c},
    IsStrip e x → IsStrip e y → iso _ _ _ x y
  isStrip_pull : ∀ {α β : OpenClosedBoundary L} {c c' : C} (θ : c ⟶ c')
    {e : BoundaryIso α β} {x : Family α β c'}, IsStrip e x → IsStrip e (pull θ x)
  degree_isStrip : ∀ {α β : OpenClosedBoundary L} {c} {e : BoundaryIso α β} {x : Family α β c},
    IsStrip e x → degree x = 0
  isComposite_assoc : ∀ {α β γ δ c} {x : Family α β c} {y : Family β γ c} {z : Family γ δ c}
    {v w t}, IsComposite x y v → IsComposite y z w → IsComposite v z t → IsComposite x w t
  isComposite_strip : ∀ {α β c} (x : Family α β c) {s : Family β β c},
    IsStrip (BoundaryIso.refl β) s → IsComposite x s x
  strip_isComposite : ∀ {α β c} (x : Family α β c) {s : Family α α c},
    IsStrip (BoundaryIso.refl α) s → IsComposite s x x
  isStrip_trans : ∀ {α β γ : OpenClosedBoundary L} {c} {e : BoundaryIso α β}
    {f : BoundaryIso β γ} {x : Family α β c} {y : Family β γ c} {z}, IsStrip e x →
      IsStrip f y → IsComposite x y z → IsStrip (e.trans f) z
  isStrip_union : ∀ {α α' β β' : OpenClosedBoundary L} {c} {e : BoundaryIso α α'}
    {f : BoundaryIso β β'} {x : Family α α' c} {y : Family β β' c} {z}, IsStrip e x →
      IsStrip f y → IsUnion x y z → IsStrip (α := α.union β) (β := α'.union β') (e.union f) z
  /-- Unions of composites are composites of unions, up to the sign of the exchange. -/
  interchange : ∀ {α α' α'' β β' β'' c} {x : Family α α' c} {x' : Family α' α'' c}
    {y : Family β β' c} {y' : Family β' β'' c} {u u' v w s t}, IsUnion x y u → IsUnion x' y' u' →
      IsComposite u u' s → IsComposite x x' v → IsComposite y y' w → IsUnion v w t →
        iso _ _ _ s (if Even (degree y' * degree x) then t else reverse t)
  isUnion_assoc : ∀ {α α' β β' γ γ' : OpenClosedBoundary L} {c} {x : Family α α' c}
    {y : Family β β' c} {z : Family γ γ' c} {u v u' v' a b t t'}, IsUnion x y u → IsUnion u z v →
      IsStrip (α := (α'.union β').union γ') (β := α'.union (β'.union γ'))
        (BoundaryIso.assoc α' β' γ') a → IsComposite v a t → IsUnion y z u' →
      IsUnion x u' v' → IsStrip (α := (α.union β).union γ) (β := α.union (β.union γ))
        (BoundaryIso.assoc α β γ) b → IsComposite b v' t' → iso _ _ _ t t'
  isUnion_swap : ∀ {α α' β β' : OpenClosedBoundary L} {c} {x : Family α α' c} {y : Family β β' c}
    {u u' a b t t'}, IsUnion x y u → IsStrip (α := α'.union β') (β := β'.union α')
      (BoundaryIso.swap α' β') a → IsComposite u a t → IsUnion y x u' →
        IsStrip (α := α.union β) (β := β.union α) (BoundaryIso.swap α β) b →
          IsComposite b u' t' →
            iso _ _ _ t (if Even (degree x * degree y) then t' else reverse t')
  isUnion_empty : ∀ {α β : OpenClosedBoundary L} {c} {x : Family α β c} {o u a b t t'},
    IsStrip (BoundaryIso.refl (OpenBoundary.empty L).1) o → IsUnion o x u →
      IsStrip (emptyUnion β) a → IsComposite u a t → IsStrip (emptyUnion α) b → IsComposite b x t' →
        iso _ _ _ t t'

namespace GluingSystem

variable {L : Type u} (S : GluingSystem.{u, v} SimplexCategory L)
  {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

instance {c : SimplexCategory} : Small.{u} (Quotient (S.iso α β c)) := S.small α β c

/-- The classes of families. -/
def hom (α β : OpenClosedBoundary L) : OrientedSimplicialSet.{u} :=
  .ofFamilies (fun n => S.iso α β ⦋n⦌) S.pull S.reverse S.degree S.pull_iso S.pull_id S.pull_comp
    S.reverse_iso S.reverse_reverse S.pull_reverse S.degree_iso S.degree_reverse S.degree_pull

/-- The class of a family. -/
def cls (x : S.Family α β ⦋n⦌) : (S.hom α β).simplices _⦋n⦌ :=
  equivShrink (Quotient (S.iso α β ⦋n⦌)) ⟦x⟧

theorem cls_eq_cls {x y : S.Family α β ⦋n⦌} : S.cls x = S.cls y ↔ S.iso α β ⦋n⦌ x y :=
  (equivShrink _).injective.eq_iff.trans Quotient.eq

theorem cls_surjective : Function.Surjective (S.cls (α := α) (β := β) (n := n)) :=
  (equivShrink _).surjective.comp Quotient.mk_surjective

theorem map_cls {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : S.Family α β ⦋n⦌) :
    (S.hom α β).simplices.map θ.op (S.cls x) = S.cls (S.pull θ x) :=
  congrArg (fun q => equivShrink _ (Quotient.map (S.pull θ) (fun _ _ => S.pull_iso θ) q))
    ((equivShrink _).symm_apply_apply _)

theorem reverse_cls (x : S.Family α β ⦋n⦌) : (S.hom α β).reverse (S.cls x) = S.cls (S.reverse x) :=
  congrArg (fun q => equivShrink _ (Quotient.map S.reverse (fun _ _ => S.reverse_iso) q))
    ((equivShrink _).symm_apply_apply _)

theorem degree_cls (x : S.Family α β ⦋n⦌) : (S.hom α β).degree (S.cls x) = S.degree x :=
  congrArg (Quotient.lift S.degree fun _ _ => S.degree_iso) ((equivShrink _).symm_apply_apply _)

/-- The composite of two classes is the class of the glued families. -/
def comp (α β γ : OpenClosedBoundary L) : OrientedPairing (S.hom β γ) (S.hom α β) (S.hom α γ) :=
  .ofRelation (fun _ b a c => ∃ x y z, S.cls x = a ∧ S.cls y = b ∧ S.cls z = c ∧
      S.IsComposite x y z)
    (fun _ b a => by
      obtain ⟨x, rfl⟩ := S.cls_surjective a
      obtain ⟨y, rfl⟩ := S.cls_surjective b
      obtain ⟨z, h⟩ := S.exists_isComposite x y
      refine ⟨S.cls z, ⟨x, y, z, rfl, rfl, rfl, h⟩, ?_⟩
      rintro _ ⟨x', y', z', hx, hy, rfl, h'⟩
      exact S.cls_eq_cls.2 (S.isComposite_iso h' h (S.cls_eq_cls.1 hx) (S.cls_eq_cls.1 hy)))
    (fun θ _ _ _ ⟨x, y, z, hx, hy, hz, h⟩ => ⟨S.pull θ x, S.pull θ y, S.pull θ z,
      by rw [← hx, map_cls], by rw [← hy, map_cls], by rw [← hz, map_cls], S.isComposite_pull θ h⟩)
    (fun ⟨x, y, z, hx, hy, hz, h⟩ => ⟨x, S.reverse y, S.reverse z, hx,
      by rw [← hy, reverse_cls], by rw [← hz, reverse_cls], S.isComposite_reverse_right h⟩)
    (fun ⟨x, y, z, hx, hy, hz, h⟩ => ⟨S.reverse x, y, S.reverse z, by rw [← hx, reverse_cls],
      hy, by rw [← hz, reverse_cls], S.isComposite_reverse_left h⟩)
    (fun ⟨x, y, z, hx, hy, hz, h⟩ => by
      rw [← hx, ← hy, ← hz, degree_cls, degree_cls, degree_cls, S.degree_isComposite h])

theorem comp_cls {x : S.Family α β ⦋n⦌} {y : S.Family β γ ⦋n⦌} {z : S.Family α γ ⦋n⦌}
    (h : S.IsComposite x y z) : (S.comp α β γ).toFun n (S.cls y) (S.cls x) = S.cls z :=
  OrientedPairing.ofRelation_toFun _ _ _ _ _ ⟨x, y, z, rfl, rfl, rfl, h⟩

/-- The union of two classes is the class of the united families. -/
def union (α α' β β' : OpenClosedBoundary L) :
    OrientedPairing (S.hom α α') (S.hom β β') (S.hom (α.union β) (α'.union β')) :=
  .ofRelation (fun _ a b c => ∃ x y z, S.cls x = a ∧ S.cls y = b ∧ S.cls z = c ∧ S.IsUnion x y z)
    (fun _ a b => by
      obtain ⟨x, rfl⟩ := S.cls_surjective a
      obtain ⟨y, rfl⟩ := S.cls_surjective b
      obtain ⟨z, h⟩ := S.exists_isUnion x y
      refine ⟨S.cls z, ⟨x, y, z, rfl, rfl, rfl, h⟩, ?_⟩
      rintro _ ⟨x', y', z', hx, hy, rfl, h'⟩
      exact S.cls_eq_cls.2 (S.isUnion_iso h' h (S.cls_eq_cls.1 hx) (S.cls_eq_cls.1 hy)))
    (fun θ _ _ _ ⟨x, y, z, hx, hy, hz, h⟩ => ⟨S.pull θ x, S.pull θ y, S.pull θ z,
      by rw [← hx, map_cls], by rw [← hy, map_cls], by rw [← hz, map_cls], S.isUnion_pull θ h⟩)
    (fun ⟨x, y, z, hx, hy, hz, h⟩ => ⟨S.reverse x, y, S.reverse z, by rw [← hx, reverse_cls],
      hy, by rw [← hz, reverse_cls], S.isUnion_reverse_left h⟩)
    (fun ⟨x, y, z, hx, hy, hz, h⟩ => ⟨x, S.reverse y, S.reverse z, hx,
      by rw [← hy, reverse_cls], by rw [← hz, reverse_cls], S.isUnion_reverse_right h⟩)
    (fun ⟨x, y, z, hx, hy, hz, h⟩ => by
      rw [← hx, ← hy, ← hz, degree_cls, degree_cls, degree_cls, S.degree_isUnion h])

theorem union_cls {x : S.Family α α' ⦋n⦌} {y : S.Family β β' ⦋n⦌} {z} (h : S.IsUnion x y z) :
    (S.union α α' β β').toFun n (S.cls x) (S.cls y) = S.cls z :=
  OrientedPairing.ofRelation_toFun _ _ _ _ _ ⟨x, y, z, rfl, rfl, rfl, h⟩

/-- The class of the strips of an identification. -/
def strip {α β : OpenClosedBoundary L} (n : ℕ) (e : BoundaryIso α β) : (S.hom α β).simplices _⦋n⦌ :=
  S.cls (S.exists_isStrip ⦋n⦌ e).choose

theorem strip_eq {e : BoundaryIso α β} {x : S.Family α β ⦋n⦌} (h : S.IsStrip e x) :
    S.strip n e = S.cls x := S.cls_eq_cls.2 (S.isStrip_iso (S.exists_isStrip ⦋n⦌ e).choose_spec h)

theorem turn_cls (k : ℤ) (x : S.Family α β ⦋n⦌) :
    (S.hom α β).turn k (S.cls x) = S.cls (if Even k then x else S.reverse x) := by
  unfold OrientedSimplicialSet.turn
  split_ifs
  · rfl
  · exact S.reverse_cls x

/-- The category of the classes of families. -/
def category : OrientedCategory L where
  hom := S.hom
  strip := S.strip
  comp := S.comp
  union := S.union
  map_strip θ e := by
    obtain ⟨x, hx⟩ := S.exists_isStrip _ e
    rw [S.strip_eq hx, S.map_cls, S.strip_eq (S.isStrip_pull θ hx)]
  degree_strip n e := by
    obtain ⟨x, hx⟩ := S.exists_isStrip ⦋n⦌ e
    rw [S.strip_eq hx, S.degree_cls, S.degree_isStrip hx]
  comp_assoc n c b a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨y, rfl⟩ := S.cls_surjective b
    obtain ⟨z, rfl⟩ := S.cls_surjective c
    obtain ⟨v, hv⟩ := S.exists_isComposite x y
    obtain ⟨w, hw⟩ := S.exists_isComposite y z
    obtain ⟨t, ht⟩ := S.exists_isComposite v z
    rw [S.comp_cls hw, S.comp_cls hv, S.comp_cls ht, S.comp_cls (S.isComposite_assoc hv hw ht)]
  strip_comp n a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨s, hs⟩ := S.exists_isStrip ⦋n⦌ (BoundaryIso.refl _)
    rw [S.strip_eq hs, S.comp_cls (S.isComposite_strip x hs)]
  comp_strip n a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨s, hs⟩ := S.exists_isStrip ⦋n⦌ (BoundaryIso.refl _)
    rw [S.strip_eq hs, S.comp_cls (S.strip_isComposite x hs)]
  strip_trans n e f := by
    obtain ⟨x, hx⟩ := S.exists_isStrip ⦋n⦌ e
    obtain ⟨y, hy⟩ := S.exists_isStrip ⦋n⦌ f
    obtain ⟨z, hz⟩ := S.exists_isComposite x y
    rw [S.strip_eq hx, S.strip_eq hy, S.comp_cls hz, S.strip_eq (S.isStrip_trans hx hy hz)]
  union_strip n e f := by
    obtain ⟨x, hx⟩ := S.exists_isStrip ⦋n⦌ e
    obtain ⟨y, hy⟩ := S.exists_isStrip ⦋n⦌ f
    obtain ⟨z, hz⟩ := S.exists_isUnion x y
    rw [S.strip_eq hx, S.strip_eq hy, S.union_cls hz, S.strip_eq (S.isStrip_union hx hy hz)]
  interchange n a' b' a b := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨x', rfl⟩ := S.cls_surjective a'
    obtain ⟨y, rfl⟩ := S.cls_surjective b
    obtain ⟨y', rfl⟩ := S.cls_surjective b'
    obtain ⟨u, hu⟩ := S.exists_isUnion x y
    obtain ⟨u', hu'⟩ := S.exists_isUnion x' y'
    obtain ⟨s, hs⟩ := S.exists_isComposite u u'
    obtain ⟨v, hv⟩ := S.exists_isComposite x x'
    obtain ⟨w, hw⟩ := S.exists_isComposite y y'
    obtain ⟨t, ht⟩ := S.exists_isUnion v w
    rw [S.union_cls hu, S.union_cls hu', S.comp_cls hs, S.comp_cls hv, S.comp_cls hw,
      S.union_cls ht, S.degree_cls, S.degree_cls, S.turn_cls]
    exact S.cls_eq_cls.2 (S.interchange hu hu' hs hv hw ht)
  union_assoc {α α' β β' γ γ'} n a b c := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨y, rfl⟩ := S.cls_surjective b
    obtain ⟨z, rfl⟩ := S.cls_surjective c
    obtain ⟨u, hu⟩ := S.exists_isUnion x y
    obtain ⟨v, hv⟩ := S.exists_isUnion u z
    obtain ⟨u', hu'⟩ := S.exists_isUnion y z
    obtain ⟨v', hv'⟩ := S.exists_isUnion x u'
    obtain ⟨s, hs⟩ := S.exists_isStrip (α := (α'.union β').union γ') (β := α'.union (β'.union γ'))
      ⦋n⦌ (BoundaryIso.assoc α' β' γ')
    obtain ⟨r, hr⟩ := S.exists_isStrip (α := (α.union β).union γ) (β := α.union (β.union γ))
      ⦋n⦌ (BoundaryIso.assoc α β γ)
    obtain ⟨t, ht⟩ := S.exists_isComposite v s
    obtain ⟨t', ht'⟩ := S.exists_isComposite r v'
    rw [S.union_cls hu, S.union_cls hv, S.union_cls hu', S.union_cls hv', S.strip_eq hs,
      S.strip_eq hr, S.comp_cls ht, S.comp_cls ht']
    exact S.cls_eq_cls.2 (S.isUnion_assoc hu hv hs ht hu' hv' hr ht')
  union_swap {α α' β β'} n a b := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨y, rfl⟩ := S.cls_surjective b
    obtain ⟨u, hu⟩ := S.exists_isUnion x y
    obtain ⟨u', hu'⟩ := S.exists_isUnion y x
    obtain ⟨s, hs⟩ := S.exists_isStrip (α := α'.union β') (β := β'.union α') ⦋n⦌
      (BoundaryIso.swap α' β')
    obtain ⟨r, hr⟩ := S.exists_isStrip (α := α.union β) (β := β.union α) ⦋n⦌
      (BoundaryIso.swap α β)
    obtain ⟨t, ht⟩ := S.exists_isComposite u s
    obtain ⟨t', ht'⟩ := S.exists_isComposite r u'
    rw [S.union_cls hu, S.union_cls hu', S.strip_eq hs, S.strip_eq hr, S.comp_cls ht,
      S.comp_cls ht', S.degree_cls, S.degree_cls, S.turn_cls]
    exact S.cls_eq_cls.2 (S.isUnion_swap hu hs ht hu' hr ht')
  union_empty {α β} n a := by
    obtain ⟨x, rfl⟩ := S.cls_surjective a
    obtain ⟨o, ho⟩ := S.exists_isStrip ⦋n⦌ (BoundaryIso.refl (OpenBoundary.empty L).1)
    obtain ⟨u, hu⟩ := S.exists_isUnion o x
    obtain ⟨s, hs⟩ := S.exists_isStrip ⦋n⦌ (emptyUnion β)
    obtain ⟨r, hr⟩ := S.exists_isStrip ⦋n⦌ (emptyUnion α)
    obtain ⟨t, ht⟩ := S.exists_isComposite u s
    obtain ⟨t', ht'⟩ := S.exists_isComposite r x
    rw [S.strip_eq ho, S.union_cls hu, S.strip_eq hs, S.strip_eq hr, S.comp_cls ht, S.comp_cls ht']
    exact S.cls_eq_cls.2 (S.isUnion_empty ho hu hs ht hr ht')

end GluingSystem

end FurtherNotions.OpenClosedModuli
