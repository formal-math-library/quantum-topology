import Canon.InfinityCat.Models.MonoidLittleCubes
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.SegalCommutativeMonoid

/-!
# Commutative algebras in sets with the cartesian product

In sets with the cartesian product a commutative algebra is a commutative monoid: a commutative
monoid gives one, and the points of the object underlying a commutative algebra form a commutative
monoid, in exactly one way such that the map that folds `{*, 1, 2}` onto `{*, 1}` is the
multiplication.

## Main definitions and results

* `InfinityCat.TypeProd.pointEquiv`: the points of a family of types, as morphisms.
* `InfinityCat.TypeProd.isOperadMap_commMonoidFunctor`
* `InfinityCat.TypeProd.existsUnique_commMonoid`
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.TypeProd

/-- A commutative monoid is a commutative algebra. -/
theorem isOperadMap_commMonoidFunctor (M : Type) [CommMonoid M] :
    IsOperadMap (𝟙 NFin.{1}) proj (nerveMap (commMonoidFunctor M)) := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge proj) (nerveMap_app_mk₁ (commMonoidFunctor M) α)).mpr
    ((isCoCartesianEdge_mk₁_iff _).2 fun (j : Fin b.card) => ?_)
  have hα : FinPtd.IsInert α := he.1
  obtain ⟨i, hi, hu⟩ := hα j
  have key : ∀ x : ∀ i', α i' = some j → M, fibreProd M α j x = x i hi := fun x =>
    (Finset.prod_eq_single i (fun i' _ hne => dif_neg fun h => hne (hu i' h))
      fun h => absurd (Finset.mem_univ i) h).trans (dif_pos hi)
  refine ⟨fun x y hxy => funext fun i' => funext fun hi' => ?_, fun a => ⟨fun _ _ => a, key _⟩⟩
  obtain rfl := hu i' hi'
  exact (key x).symm.trans (hxy.trans (key y))

/-- The family of types with no member. -/
abbrev noMember : TypeProd :=
  ⟨0, fun i => i.elim0⟩

/-- The points of a family of types, one of every member, are the morphisms from the family with no
member. -/
def pointEquiv (W : TypeProd) : (∀ j, W.mem j) ≃ (noMember ⟶ W) where
  toFun w := ⟨fun i => i.elim0, fun j _ => w j⟩
  invFun p j := p.map j fun i => i.elim0
  left_inv _ := rfl
  right_inv p := hom_ext (funext fun i => i.elim0) fun j _ =>
    congrArg (p.map j) (funext fun i => i.elim0)

/-- The image of a point under a morphism of families of types. -/
theorem pointEquiv_comp {W W' : TypeProd} (w : ∀ j, W.mem j) (f : W ⟶ W') :
    pointEquiv W w ≫ f = pointEquiv W' fun j => f.map j fun i _ => w i :=
  hom_ext (funext fun i => i.elim0) fun _ _ => rfl

/-- A pointed map between pointed finite sets that are equal to others, on points. -/
theorem eqToHom_comp_comp_eqToHom_apply {a b c d : FinPtd.{1}} (h : a = b) (f : b ⟶ c) (h' : c = d)
    (i : Fin a.card) : (eqToHom h ≫ f ≫ eqToHom h') i =
      (f (Fin.cast (congrArg FinPtd.card h) i)).map (Fin.cast (congrArg FinPtd.card h')) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Option.map_id'.symm

section Section

variable {S : FinPtd.{1} ⥤ TypeProd} (hS : S ⋙ index = 𝟭 _)

include hS in
/-- A section sends a pointed finite set to a family with as many members as it has points. -/
theorem card_obj (m : FinPtd.{1}) : (S.obj m).card = m.card :=
  congrArg FinPtd.card (congrArg (fun F : FinPtd.{1} ⥤ FinPtd.{1} => F.obj m) hS)

/-- The map of index sets of the image of a pointed map under a section. -/
theorem index_map_eq_some_iff {m n : FinPtd.{1}} (f : m ⟶ n) (j : Fin (S.obj m).card)
    (k : Fin (S.obj n).card) :
    (S.map f).index j = some k ↔
      f (Fin.cast (card_obj hS m) j) = some (Fin.cast (card_obj hS n) k) := by
  have h : (S.map f).index j =
      (f (Fin.cast (card_obj hS m) j)).map (Fin.cast (card_obj hS n).symm) :=
    (congrFun (Functor.congr_hom hS f) j).trans (eqToHom_comp_comp_eqToHom_apply
      (a := index.obj (S.obj m)) (d := index.obj (S.obj n)) (Functor.congr_obj hS m) f
        (Functor.congr_obj hS n).symm j)
  rw [h, Option.map_eq_some_iff]
  exact ⟨fun ⟨i, hi, hk⟩ => hi.trans (congrArg some (Fin.ext (congrArg Fin.val hk :))),
    fun hk => ⟨_, hk, rfl⟩⟩

include hS in
/-- **The Segal condition for the points of a commutative algebra**: a point of the value at
`{*, 1, …, n}` is given by its images under the maps `ρ^i`. -/
theorem bijective_comp_map_rho
    (hin : ∀ (n : ℕ) (i : Fin n) k, Function.Bijective ((S.map (FinPtd.rho n i)).map k)) (n : ℕ) :
    Function.Bijective fun (p : noMember ⟶ S.obj (FinPtd.of n)) (i : Fin n) =>
      p ≫ S.map (FinPtd.rho n i) := by
  have hidx : ∀ (i : Fin n) j k, (S.map (FinPtd.rho n i)).index j = some k ↔
      Fin.cast (card_obj hS _) j = i := fun i j k => by
    rw [index_map_eq_some_iff hS]
    change (if Fin.cast (card_obj hS _) j = i then some (0 : Fin 1) else none) = some _ ↔ _
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
    · exact ⟨fun h' => h'.elim, fun h' => absurd h' h⟩
  let k₀ : Fin (S.obj (FinPtd.of 1)).card := Fin.cast (card_obj hS (FinPtd.of 1)).symm (0 : Fin 1)
  have hk₀ : ∀ k : Fin (S.obj (FinPtd.of 1)).card, k = k₀ := fun k =>
    Fin.ext (Nat.lt_one_iff.1 (k.isLt.trans_eq (card_obj hS (FinPtd.of 1))))
  constructor
  · intro p p' h
    obtain ⟨w, rfl⟩ := (pointEquiv _).surjective p
    obtain ⟨w', rfl⟩ := (pointEquiv _).surjective p'
    refine congrArg _ (funext fun j => ?_)
    have h' := congrFun h (Fin.cast (card_obj hS _) j)
    change pointEquiv _ w ≫ _ = pointEquiv _ w' ≫ _ at h'
    rw [pointEquiv_comp, pointEquiv_comp] at h'
    exact congrFun (congrFun ((hin n _ k₀).1 (congrFun ((pointEquiv _).injective h') k₀)) j)
      ((hidx _ j k₀).2 rfl)
  · intro y
    choose x hx using fun i => (hin n i k₀).2 ((pointEquiv _).symm (y i) k₀)
    refine ⟨pointEquiv _ fun j => x (Fin.cast (card_obj hS _) j) j ((hidx _ j k₀).2 rfl),
      funext fun i => ?_⟩
    change pointEquiv _ _ ≫ _ = _
    rw [pointEquiv_comp, ← Equiv.eq_symm_apply]
    funext k
    obtain rfl := hk₀ k
    refine Eq.trans (congrArg _ (funext fun j => funext fun hj => ?_)) (hx i)
    obtain rfl := (hidx i j k₀).1 hj
    rfl

end Section

/-- **Commutative algebras in sets with the cartesian product are commutative monoids**: the points
of the object underlying a commutative algebra have exactly one structure of a commutative monoid
for which the map that folds `{*, 1, 2}` onto `{*, 1}` is the multiplication. -/
theorem existsUnique_commMonoid {S : FinPtd.{1} ⥤ TypeProd}
    (hS : IsOperadMap (𝟙 NFin.{1}) proj (nerveMap S)) :
    ∃! _m : CommMonoid (noMember ⟶ S.obj (FinPtd.of 1)), ∀ p : noMember ⟶ S.obj (FinPtd.of 2),
      p ≫ S.map (FinPtd.fold 2) = (p ≫ S.map (FinPtd.rho 2 0)) * (p ≫ S.map (FinPtd.rho 2 1)) := by
  refine existsUnique_commMonoid_of_segal (S ⋙ coyoneda.obj (op noMember)) fun n =>
    bijective_comp_map_rho (NerveCone.nerveMap_injective (Φ := S ⋙ index) (Φ' := 𝟭 _) hS.1)
      (fun n i k => ?_) n
  have hi : FinPtd.IsInert (FinPtd.rho.{1} n i) := fun j =>
    ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), fun k hk => by
      by_contra hne
      exact absurd ((if_neg hne).symm.trans hk) (Option.some_ne_none _).symm⟩
  exact (isCoCartesianEdge_mk₁_iff _).1 ((congrArg (IsCoCartesianEdge proj)
    (nerveMap_app_mk₁ S (FinPtd.rho.{1} n i))).mp
      (hS.2 (ComposableArrows.mk₁ (FinPtd.rho.{1} n i)) ⟨hi, isCoCartesianEdge_id _⟩).2) k

end InfinityCat.TypeProd
