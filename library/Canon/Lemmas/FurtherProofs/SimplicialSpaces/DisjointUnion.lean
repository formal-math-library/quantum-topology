/-
Disjoint unions of finite sets, and maps from the points of disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.FiniteSets

/-!
# Disjoint unions of finite sets

The disjoint union of `{0, …, m}` and `{0, …, n}` is `{0, …, m + n + 1}`, with the elements of the
first set first.

## Main results

* `FurtherProofs.FiniteSets.join`, `FurtherProofs.FiniteSets.desc`: the disjoint union and the
  maps out of it;
* `FurtherProofs.FiniteSets.joinFunctor`: the disjoint unions of the simplicial index with a set;
* `FurtherProofs.FiniteSets.exists_ihom_points`, `FurtherProofs.FiniteSets.ihom_points_hom_ext`:
  a map from the points of a disjoint union is a map from the points of each set.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace FurtherProofs.FiniteSets

variable {S S' T U V : FiniteSets}

/-- The disjoint union, with the elements of the first set first. -/
abbrev join (S T : FiniteSets) : FiniteSets := ⟨S.last + (T.last + 1)⟩

/-- The inclusion of the first set. -/
def first (S T : FiniteSets) : S ⟶ S.join T := fun i => ⟨i, i.isLt.trans_le (by simp)⟩

/-- The inclusion of the second set. -/
def second (S T : FiniteSets) : T ⟶ S.join T := fun i => ⟨S.last + 1 + i, by
  have := i.isLt
  change _ < S.last + (T.last + 1) + 1
  omega⟩

/-- A map on each of the sets gives one on the disjoint union. -/
def desc (f : S ⟶ U) (g : T ⟶ U) : S.join T ⟶ U := fun i =>
  if h : (i : ℕ) < S.last + 1 then f ⟨i, h⟩ else g ⟨i - (S.last + 1), by
    have : (i : ℕ) < S.last + (T.last + 1) + 1 := i.isLt
    omega⟩

/-- The map on the first set. -/
theorem desc_first (f : S ⟶ U) (g : T ⟶ U) (i : Fin (S.last + 1)) : desc f g (first S T i) = f i :=
  dif_pos i.isLt

/-- The map on the second set. -/
theorem desc_second (f : S ⟶ U) (g : T ⟶ U) (i : Fin (T.last + 1)) :
    desc f g (second S T i) = g i := by
  refine (dif_neg (by simp only [second]; omega)).trans (congrArg g (Fin.ext ?_))
  simp [second]

/-- An element of a disjoint union lies in one of the sets. -/
theorem forall_join {p : Fin ((S.join T).last + 1) → Prop} (h₁ : ∀ i, p (first S T i))
    (h₂ : ∀ i, p (second S T i)) (i : Fin ((S.join T).last + 1)) : p i := by
  by_cases h : (i : ℕ) < S.last + 1
  · exact h₁ ⟨i, h⟩
  · have hi : (i : ℕ) < S.last + (T.last + 1) + 1 := i.isLt
    convert h₂ ⟨i - (S.last + 1), by omega⟩ using 1
    exact Fin.ext (show (i : ℕ) = S.last + 1 + (i - (S.last + 1)) by omega)

/-- Maps out of a disjoint union agree if they do on the sets. -/
theorem join_hom_ext {f g : S.join T ⟶ U} (h₁ : ∀ i, f (first S T i) = g (first S T i))
    (h₂ : ∀ i, f (second S T i) = g (second S T i)) : f = g :=
  funext (forall_join h₁ h₂)

/-- Maps out of a disjoint union followed by another map. -/
theorem desc_comp (f : S ⟶ U) (g : T ⟶ U) (h : U ⟶ V) : desc f g ≫ h = desc (f ≫ h) (g ≫ h) :=
  join_hom_ext (fun i => (congrArg h (desc_first f g i)).trans (desc_first (f ≫ h) (g ≫ h) i).symm)
    fun i => (congrArg h (desc_second f g i)).trans (desc_second (f ≫ h) (g ≫ h) i).symm

variable (T) in
/-- A map extended by the identity of the second set. -/
def extend (f : S ⟶ S') : S.join T ⟶ S'.join T := desc (f ≫ first S' T) (second S' T)

/-- An extended map on the first set. -/
theorem extend_first (f : S ⟶ S') (i : Fin (S.last + 1)) :
    extend T f (first S T i) = first S' T (f i) := desc_first _ _ i

/-- An extended map on the second set. -/
theorem extend_second (f : S ⟶ S') (i : Fin (T.last + 1)) :
    extend T f (second S T i) = second S' T i := desc_second _ _ i

/-- An extended map on the second set. -/
theorem second_comp_extend (f : S ⟶ S') : second S T ≫ extend T f = second S' T :=
  funext (extend_second f)

/-- An extended map followed by a map out of the disjoint union. -/
theorem extend_comp_desc (f : S ⟶ S') (g : S' ⟶ U) (h : T ⟶ U) :
    extend T f ≫ desc g h = desc (f ≫ g) h := by
  have hg : first S' T ≫ desc g h = g := funext (desc_first g h)
  rw [extend, desc_comp, Category.assoc, hg]
  exact congrArg (desc _) (funext (desc_second g h))

/-- The disjoint unions of the simplicial index with a fixed set. -/
def joinFunctor (S : FiniteSets) : SimplexCategory ⥤ FiniteSets where
  obj m := (ofSimplex.obj m).join S
  map θ := extend S (ofSimplex.map θ)
  map_id _ := join_hom_ext (extend_first _) (extend_second _)
  map_comp θ φ := (extend_comp_desc (ofSimplex.map θ) (ofSimplex.map φ ≫ first _ S) _).symm

/-- A map of sets on the discrete simplicial sets. -/
def pointsMap (f : S ⟶ T) : points.{u} S ⟶ points T where
  app _ := ↾fun s => ⟨f s.down⟩
  naturality _ _ _ := rfl

variable {X Y : SSet.{u}}

/-- Maps from the points of a disjoint union agree if they do on the sets. -/
theorem ihom_points_hom_ext {f g : Y ⟶ (ihom (points.{u} (S.join T))).obj X}
    (h₁ : f ≫ (MonoidalClosed.pre (pointsMap (first S T))).app X =
      g ≫ (MonoidalClosed.pre (pointsMap (first S T))).app X)
    (h₂ : f ≫ (MonoidalClosed.pre (pointsMap (second S T))).app X =
      g ≫ (MonoidalClosed.pre (pointsMap (second S T))).app X) : f = g := by
  refine MonoidalClosed.uncurry_injective ?_
  have e₁ := congrArg MonoidalClosed.uncurry h₁
  have e₂ := congrArg MonoidalClosed.uncurry h₂
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app] at e₁ e₂
  ext m ⟨⟨i⟩, y⟩
  induction i using forall_join with
  | h₁ i =>
    let z : (points.{u} S ⊗ Y).obj m := (⟨i⟩, y)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ m) z
  | h₂ i =>
    let z : (points.{u} T ⊗ Y).obj m := (⟨i⟩, y)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e₂ m) z

/-- Maps from the points of two sets give maps from the points of the disjoint union. -/
theorem exists_ihom_points (a : Y ⟶ (ihom (points.{u} S)).obj X)
    (b : Y ⟶ (ihom (points.{u} T)).obj X) : ∃ c : Y ⟶ (ihom (points.{u} (S.join T))).obj X,
      c ≫ (MonoidalClosed.pre (pointsMap (first S T))).app X = a ∧
      c ≫ (MonoidalClosed.pre (pointsMap (second S T))).app X = b := by
  let c : points.{u} (S.join T) ⊗ Y ⟶ X :=
    { app := fun m => ↾fun z => if h : (z.1.down : ℕ) < S.last + 1
        then (MonoidalClosed.uncurry a).app m (⟨⟨z.1.down, h⟩⟩, z.2)
        else (MonoidalClosed.uncurry b).app m (⟨⟨z.1.down - (S.last + 1), by
          have : (z.1.down : ℕ) < S.last + (T.last + 1) + 1 := z.1.down.isLt
          omega⟩⟩, z.2)
      naturality := fun m m' θ => by
        ext ⟨⟨i⟩, y⟩
        by_cases h : (i : ℕ) < S.last + 1
        · refine (dif_pos h).trans (.trans ?_ (congrArg (X.map θ) (dif_pos h)).symm)
          let z : (points.{u} S ⊗ Y).obj m := (⟨⟨i, h⟩⟩, y)
          exact NatTrans.naturality_apply (MonoidalClosed.uncurry a) θ z
        · refine (dif_neg h).trans (.trans ?_ (congrArg (X.map θ) (dif_neg h)).symm)
          let z : (points.{u} T ⊗ Y).obj m := (⟨⟨i - (S.last + 1), by
            have : (i : ℕ) < S.last + (T.last + 1) + 1 := i.isLt
            omega⟩⟩, y)
          exact NatTrans.naturality_apply (MonoidalClosed.uncurry b) θ z }
  refine ⟨MonoidalClosed.curry c, ?_, ?_⟩
  · rw [MonoidalClosed.curry_pre_app, MonoidalClosed.curry_eq_iff]
    ext m ⟨⟨i⟩, y⟩
    exact dif_pos i.isLt
  · rw [MonoidalClosed.curry_pre_app, MonoidalClosed.curry_eq_iff]
    ext m ⟨⟨i⟩, y⟩
    refine (dif_neg (by change ¬ (S.last + 1 + i : ℕ) < _; omega)).trans ?_
    refine congrArg (fun k => (MonoidalClosed.uncurry b).app m (⟨k⟩, y)) (Fin.ext ?_)
    exact Nat.add_sub_cancel_left _ _

end FurtherProofs.FiniteSets
