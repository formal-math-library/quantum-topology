import Canon.Lemmas.InfinityCat.OrderedMonoidNerve
import Canon.Lemmas.InfinityCat.ProductWithOrder
import Canon.Lemmas.FurtherNotions.ModuleFunctors.IdealPart

/-!
# The product of an ordered monoid as a functor of two variables

An ordered commutative monoid `G` is a module over itself.  For two objects of it with the same
acting entries the marked entries can be multiplied.  A point that acts on one of the two factors
acts on the product, so this is a functor of two variables over the sets with two marked points.  It
keeps the edges that are coCartesian in both variables.  Over the empty set it is the product of
`G`, and preserves colimits in each variable if that product preserves least upper bounds, as that
of the subsets of a ring does.

## Main definitions and results

* `FurtherNotions.mulMarked`: the product of two objects.
* `FurtherNotions.product`: the functor of two variables, with `FurtherNotions.isCoCartesianEdge_product`.
* `FurtherNotions.exists_fibreMapOver_product`: the same over the empty set.
* `FurtherNotions.not_isCoCartesianEdge_laxFunctor`: a lax functor moves an edge along which one element
  acts.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.OrderedMonoidModule

namespace FurtherNotions

variable {G : Type} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- Multiply the last entry of a family with that of another family. -/
def mulLast {n : ℕ} (a b : Fin (n + 1) → G) : Fin (n + 1) → G :=
  atLast (· * b (Fin.last n)) a

omit [PartialOrder G] [MulLeftMono G] in
/-- The last entry is the product. -/
@[simp]
theorem mulLast_last {n : ℕ} (a b : Fin (n + 1) → G) :
    mulLast a b (Fin.last n) = a (Fin.last n) * b (Fin.last n) :=
  atLast_last _ _

omit [PartialOrder G] [MulLeftMono G] in
/-- The other entries are those of the first family. -/
@[simp]
theorem mulLast_castSucc {n : ℕ} (a b : Fin (n + 1) → G) (i : Fin n) :
    mulLast a b i.castSucc = a i.castSucc :=
  atLast_castSucc _ _ _

/-- It is monotone in both families. -/
theorem mulLast_le_mulLast {n : ℕ} {a a' b b' : Fin (n + 1) → G} (h : a ≤ a') (h' : b ≤ b') :
    mulLast a b ≤ mulLast a' b' := fun i => by
  induction i using Fin.lastCases with
  | last => simpa using mul_le_mul' (h _) (h' _)
  | cast i => simpa using h i.castSucc

variable {φ ψ χ : Fin 2 → Option Unit}

/-- A point acts on the product if it acts on one of the factors. -/
theorem map_mulLast (hφ : ∀ i, φ i = if i = 0 then some () else none)
    (hψ : ∀ i, ψ i = if i = 1 then some () else none) (hχ : ∀ i, χ i = some ())
    {b b' : MarkedFin.{0} (Fin 2)} (g : b ⟶ b') (v w : Fin (b.card + 1) → G)
    (h : ∀ i : Fin b.card, v i.castSucc = w i.castSucc) :
    (actionFunctor G).map ((MarkedFin.relabel χ).map g) (mulLast v w) =
      mulLast (n := b'.card) ((actionFunctor G).map ((MarkedFin.relabel φ).map g) v)
        ((actionFunctor G).map ((MarkedFin.relabel ψ).map g) w) := by
  have key : ∀ {m n : ℕ} (g : Fin m → MarkedPos (Fin 2) n) (v w : Fin (m + 1) → G)
      (_ : ∀ i : Fin m, v i.castSucc = w i.castSucc) (c d : Fin (n + 1) → G)
      (_ : ∀ j, c j = (∏ i, if ((g i).relabel φ).keep = some j then v i.castSucc else 1) *
        if Fin.last n = j then v (Fin.last m) else 1)
      (_ : ∀ j, d j = (∏ i, if ((g i).relabel ψ).keep = some j then w i.castSucc else 1) *
        if Fin.last n = j then w (Fin.last m) else 1) (j : Fin (n + 1)),
      (∏ i, if ((g i).relabel χ).keep = some j then mulLast v w i.castSucc else 1) *
        (if Fin.last n = j then mulLast v w (Fin.last m) else 1) = mulLast c d j := by
    intro m n g v w h c d hc hd j
    induction j using Fin.lastCases with
    | last =>
      rw [mulLast_last v w, mulLast_last c d, hc, hd, if_pos rfl, if_pos rfl, if_pos rfl,
        mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [mulLast_castSucc]
      rcases g i with _ | c | k
      · simp [MarkedPos.relabel, MarkedPos.keep]
      · fin_cases c <;> simp [MarkedPos.relabel, MarkedPos.keep, hφ, hψ, hχ, h]
      · simp [MarkedPos.relabel, MarkedPos.keep, (Fin.castSucc_lt_last k).ne]
    | cast j =>
      rw [mulLast_castSucc, hc, if_neg (Fin.castSucc_lt_last j).ne',
        if_neg (Fin.castSucc_lt_last j).ne']
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [mulLast_castSucc]
      rcases g i with _ | c | k
      · simp [MarkedPos.relabel, MarkedPos.keep]
      · fin_cases c <;>
          simp [MarkedPos.relabel, MarkedPos.keep, hφ, hχ, (Fin.castSucc_lt_last j).ne']
      · simp [MarkedPos.relabel, MarkedPos.keep]
  exact funext fun j => (map_apply ((MarkedFin.relabel χ).map g) (mulLast v w) j).trans
    (key g v w h _ _ (map_apply ((MarkedFin.relabel φ).map g) v)
      (map_apply ((MarkedFin.relabel ψ).map g) w) j)

section Map

variable {X : SSet.{0}} {a b : X ⟶ nerve (OrderedElements (actionFunctor G))}
  {c : X ⟶ NMarked.{0} (Fin 2)}

/-- A chain of one morphism over a given one. -/
theorem exists_eq_mk₁ {e : (nerve (OrderedElements (actionFunctor G))) _⦋1⦌}
    {k k' : MarkedFin.{0} Unit} {h : k ⟶ k'} (he : (toBase G).app _ e = ComposableArrows.mk₁ h) :
    ∃ (v : (actionFunctor G).obj k) (v' : (actionFunctor G).obj k')
      (hv : (actionFunctor G).map h v ≤ v'),
      e = ComposableArrows.mk₁
        (⟨h, hv⟩ : (⟨k, v⟩ : OrderedElements (actionFunctor G)) ⟶ ⟨k', v'⟩) := by
  obtain ⟨⟨_, v⟩, ⟨_, v'⟩, ⟨f, hf⟩, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ _ _).symm.trans he)
  obtain rfl : _ = k := h₁
  obtain rfl : _ = k' := h₂
  obtain rfl : f = h := h₃.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨v, v', hf, rfl⟩

/-- The acting entries of the first of two objects, with the product of their marked entries. -/
def mulMarked (x y : OrderedElements (actionFunctor G)) : OrderedElements (actionFunctor G) :=
  ⟨x.base, atLast (· * y.val (Fin.last y.base.card)) x.val⟩

/-- The edges of three maps that lie over one another. -/
theorem exists_edges (ha : a ≫ toBase G = c ≫ NMarked.relabel φ)
    (hb : b ≫ toBase G = c ≫ NMarked.relabel ψ) (hab : a ≫ toAlgebra G = b ≫ toAlgebra G)
    (e : X _⦋1⦌) : ∃ (k k' : MarkedFin.{0} (Fin 2)) (g : k ⟶ k') (v w : Fin (k.card + 1) → G)
      (v' w' : Fin (k'.card + 1) → G)
      (hv : (actionFunctor G).map ((MarkedFin.relabel φ).map g) v ≤ v')
      (hw : (actionFunctor G).map ((MarkedFin.relabel ψ).map g) w ≤ w'),
      (∀ i : Fin k.card, v i.castSucc = w i.castSucc) ∧ c.app _ e = ComposableArrows.mk₁ g ∧
      a.app _ e = ComposableArrows.mk₁ (⟨(MarkedFin.relabel φ).map g, hv⟩ :
        (⟨MarkedFin.of k.card, v⟩ : OrderedElements (actionFunctor G)) ⟶
          ⟨MarkedFin.of k'.card, v'⟩) ∧
      b.app _ e = ComposableArrows.mk₁ (⟨(MarkedFin.relabel ψ).map g, hw⟩ :
        (⟨MarkedFin.of k.card, w⟩ : OrderedElements (actionFunctor G)) ⟶
          ⟨MarkedFin.of k'.card, w'⟩) := by
  obtain ⟨k, k', g, hg⟩ := ComposableArrows.mk₁_surjective (c.app _ e)
  have hbase : ∀ {f : X ⟶ nerve (OrderedElements (actionFunctor G))} {θ : Fin 2 → Option Unit},
      f ≫ toBase G = c ≫ NMarked.relabel θ →
      (toBase G).app _ (f.app _ e) = ComposableArrows.mk₁ ((MarkedFin.relabel θ).map g) :=
    fun {f θ} h => (congrArg (fun F : X ⟶ NMarked.{0} Unit => F.app (op ⦋1⦌) e) h).trans
      ((congrArg ((NMarked.relabel θ).app _) hg).trans (nerveMap_app_mk₁ _ _))
  obtain ⟨v, v', hv, hae⟩ := exists_eq_mk₁ (hbase ha)
  obtain ⟨w, w', hw, hbe⟩ := exists_eq_mk₁ (hbase hb)
  refine ⟨k, k', g, v, w, v', w', hv, hw, fun i => ?_, hg, hae, hbe⟩
  have h := congrArg (fun F : X ⟶ nerve (OrderedElements (monoidFunctor G)) =>
    (F.app (op ⦋1⦌) e).obj 0) hab
  change (OrderedElementsModule.toOrdered (forgetMap G)).obj ((a.app _ e).obj 0) =
    (OrderedElementsModule.toOrdered (forgetMap G)).obj ((b.app _ e).obj 0) at h
  rw [hae, hbe] at h
  exact (map_forgetMarked G k.card v i).symm.trans
    ((congrFun (OrderedElements.val_injective _ h) i).trans (map_forgetMarked G k.card w i))

/-- Changing the marked entry does not change the acting ones. -/
theorem forget_atLast {k : MarkedFin.{0} Unit} (f : G → G) (v : (actionFunctor G).obj k) :
    (OrderedElementsModule.toOrdered (forgetMap G)).obj ⟨k, atLast f v⟩ =
      (OrderedElementsModule.toOrdered (forgetMap G)).obj ⟨k, v⟩ :=
  congrArg (OrderedElements.mk _) (funext fun i => (map_forgetMarked G k.card (atLast f v) i).trans
    ((atLast_castSucc f v i).trans (map_forgetMarked G k.card v i).symm))

/-- **The product of two objects**, as a functor to the module. -/
theorem exists_product (hφ : ∀ i, φ i = if i = 0 then some () else none)
    (hψ : ∀ i, ψ i = if i = 1 then some () else none) (hχ : ∀ i, χ i = some ())
    (ha : a ≫ toBase G = c ≫ NMarked.relabel φ) (hb : b ≫ toBase G = c ≫ NMarked.relabel ψ)
    (hab : a ≫ toAlgebra G = b ≫ toAlgebra G) :
    ∃ m : X ⟶ nerve (OrderedElements (actionFunctor G)),
      m ≫ toBase G = c ≫ NMarked.relabel χ ∧ m ≫ toAlgebra G = a ≫ toAlgebra G ∧
      (∀ x : X _⦋0⦌, m.app (op ⦋0⦌) x = nerveEquiv.symm
        (mulMarked (nerveEquiv (a.app (op ⦋0⦌) x)) (nerveEquiv (b.app (op ⦋0⦌) x)))) ∧
      ∀ e, IsCoCartesianEdge (toBase G) (a.app _ e) → IsCoCartesianEdge (toBase G) (b.app _ e) →
        IsCoCartesianEdge (toBase G) (m.app _ e) := by
  have hvert : ∀ {f : X ⟶ nerve (OrderedElements (actionFunctor G))} {e : X _⦋1⦌}
      {x y : OrderedElements (actionFunctor G)} {g : x ⟶ y},
      f.app _ e = ComposableArrows.mk₁ g → nerveEquiv (f.app _ (X.δ 1 e)) = x ∧
        nerveEquiv (f.app _ (X.δ 0 e)) = y := by
    intro f e x y g h
    exact ⟨congrArg (fun t : ComposableArrows (OrderedElements (actionFunctor G)) 0 => t.obj 0)
        ((δ_naturality_apply f 1 e).trans (congrArg ((nerve _).δ 1) h)),
      congrArg (fun t : ComposableArrows (OrderedElements (actionFunctor G)) 0 => t.obj 0)
        ((δ_naturality_apply f 0 e).trans (congrArg ((nerve _).δ 0) h))⟩
  let P : X _⦋0⦌ → OrderedElements (actionFunctor G) := fun x =>
    mulMarked (nerveEquiv (a.app _ x)) (nerveEquiv (b.app _ x))
  have key : ∀ e : X _⦋1⦌, ∃ f : P (X.δ 1 e) ⟶ P (X.δ 0 e),
      ComposableArrows.mk₁ ((OrderedElements.π (actionFunctor G)).map f) =
        (c ≫ NMarked.relabel χ).app _ e ∧
      (IsCoCartesianEdge (toBase G) (a.app _ e) → IsCoCartesianEdge (toBase G) (b.app _ e) →
        IsCoCartesianEdge (toBase G) (ComposableArrows.mk₁ f)) := by
    intro e
    obtain ⟨k, k', g, v, w, v', w', hv, hw, hvw, hc, hae, hbe⟩ := exists_edges ha hb hab e
    have h₁ : P (X.δ 1 e) = ⟨MarkedFin.of k.card, mulLast v w⟩ :=
      congrArg₂ mulMarked (hvert hae).1 (hvert hbe).1
    have h₀ : P (X.δ 0 e) = ⟨MarkedFin.of k'.card, mulLast v' w'⟩ :=
      congrArg₂ mulMarked (hvert hae).2 (hvert hbe).2
    rw [h₁, h₀]
    have hm := map_mulLast hφ hψ hχ g v w hvw
    refine ⟨⟨(MarkedFin.relabel χ).map g, hm.trans_le (mulLast_le_mulLast hv hw)⟩,
      ((congrArg ((NMarked.relabel χ).app _) hc).trans (nerveMap_app_mk₁ _ _)).symm,
      fun h h' => (OrderedElements.isCoCartesianEdge_iff _ _).2 (hm.trans (congrArg₂ mulLast
        ((OrderedElements.isCoCartesianEdge_iff _ _).1 (hae ▸ h))
        ((OrderedElements.isCoCartesianEdge_iff _ _).1 (hbe ▸ h'))))⟩
  obtain ⟨m, hm, hv⟩ := CommutingObjectsSanity.exists_lift_faithful
    (OrderedElements.π (actionFunctor G)) (c ≫ NMarked.relabel χ) P
    fun {_ _} ⟨e, h₁, h₀⟩ => by subst h₁ h₀; exact ⟨_, (key e).choose_spec.1⟩
  have hcol : ∀ {f : X ⟶ nerve (OrderedElements (actionFunctor G))} {θ : Fin 2 → Option Unit},
      f ≫ toBase G = c ≫ NMarked.relabel θ →
      (f ≫ toAlgebra G) ≫ nerveMap (OrderedElements.π (monoidFunctor G)) = c ≫ NMarked.collapse :=
    fun {f θ} h => (Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
      (isCommutativeModule G).comp_eq).trans ((Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ NMarked.collapse) h).trans ((Category.assoc _ _ _).trans
          (congrArg (c ≫ ·) (NMarked.relabel_comp_collapse θ))))))
  refine ⟨m, hm, OrderedElements.nerve_hom_ext _ ((hcol hm).trans (hcol ha).symm) fun x => ?_, hv,
    fun e h h' => ?_⟩
  · exact (congrArg ((toAlgebra G).app _) (hv x)).trans (ComposableArrows.ext₀
      (forget_atLast _ (nerveEquiv (a.app _ x)).val))
  · obtain ⟨f, hf, hfc⟩ := key e
    have e' : m.app _ e = ComposableArrows.mk₁ f := by
      obtain ⟨x, y, g, hg⟩ := ComposableArrows.mk₁_surjective (m.app _ e)
      have h₁ : x = P (X.δ 1 e) :=
        (hvert hg).1.symm.trans (congrArg nerveEquiv (hv (X.δ 1 e)))
      have h₀ : y = P (X.δ 0 e) :=
        (hvert hg).2.symm.trans (congrArg nerveEquiv (hv (X.δ 0 e)))
      subst h₁ h₀
      rw [hg]
      have h : ComposableArrows.mk₁ ((OrderedElements.π (actionFunctor G)).map g) =
          ComposableArrows.mk₁ ((OrderedElements.π (actionFunctor G)).map f) :=
        (nerveMap_app_mk₁ _ _).symm.trans ((congrArg ((toBase G).app _) hg.symm).trans
          ((congrArg (fun F : X ⟶ NMarked.{0} Unit => F.app (op ⦋1⦌) e) hm).trans hf.symm))
      obtain ⟨_, _, h⟩ := (mk₁_eq_mk₁_iff _ _).1 h
      exact congrArg ComposableArrows.mk₁ ((OrderedElements.π (actionFunctor G)).map_injective
        (h.trans ((Category.id_comp _).trans (Category.comp_id _))))
    rw [e']
    exact hfc h h'

variable (a b c) in
/-- **The product of two variables**, as a functor to the module. -/
noncomputable def product (hφ : ∀ i, φ i = if i = 0 then some () else none)
    (hψ : ∀ i, ψ i = if i = 1 then some () else none) (hχ : ∀ i, χ i = some ())
    (ha : a ≫ toBase G = c ≫ NMarked.relabel φ) (hb : b ≫ toBase G = c ≫ NMarked.relabel ψ)
    (hab : a ≫ toAlgebra G = b ≫ toAlgebra G) : X ⟶ nerve (OrderedElements (actionFunctor G)) :=
  (exists_product hφ hψ hχ ha hb hab).choose

section Product

variable {hφ : ∀ i, φ i = if i = 0 then some () else none}
  {hψ : ∀ i, ψ i = if i = 1 then some () else none} {hχ : ∀ i, χ i = some ()}
  {ha : a ≫ toBase G = c ≫ NMarked.relabel φ} {hb : b ≫ toBase G = c ≫ NMarked.relabel ψ}
  {hab : a ≫ toAlgebra G = b ≫ toAlgebra G}

/-- All points that act on a variable act on the product. -/
theorem product_toBase :
    product a b c hφ hψ hχ ha hb hab ≫ toBase G = c ≫ NMarked.relabel χ :=
  (exists_product hφ hψ hχ ha hb hab).choose_spec.1

/-- The acting entries are those of the variables. -/
theorem product_toAlgebra :
    product a b c hφ hψ hχ ha hb hab ≫ toAlgebra G = a ≫ toAlgebra G :=
  (exists_product hφ hψ hχ ha hb hab).choose_spec.2.1

/-- The marked entries are multiplied. -/
theorem product_app (x : X _⦋0⦌) : (product a b c hφ hψ hχ ha hb hab).app (op ⦋0⦌) x =
    nerveEquiv.symm (mulMarked (nerveEquiv (a.app (op ⦋0⦌) x)) (nerveEquiv (b.app (op ⦋0⦌) x))) :=
  (exists_product hφ hψ hχ ha hb hab).choose_spec.2.2.1 x

/-- The product of coCartesian edges is coCartesian. -/
theorem isCoCartesianEdge_product {e : X _⦋1⦌} (h : IsCoCartesianEdge (toBase G) (a.app _ e))
    (h' : IsCoCartesianEdge (toBase G) (b.app _ e)) :
    IsCoCartesianEdge (toBase G) ((product a b c hφ hψ hχ ha hb hab).app _ e) :=
  (exists_product hφ hψ hχ ha hb hab).choose_spec.2.2.2 e h h'

end Product

end Map

/-- A lax functor moves a coCartesian edge along which one element acts. -/
theorem not_isCoCartesianEdge_laxFunctor {f : G →o G} (hf : ∀ a x, a * f x ≤ f (a * x))
    {v : Fin 2 → G} (h : v 0 * f (v 1) ≠ f (v 0 * v 1))
    {e : (nerve (OrderedElements (actionFunctor G))) _⦋1⦌} (he : IsCoCartesianEdge (toBase G) e)
    (he₁ : (nerve (OrderedElements (actionFunctor G))).δ 1 e =
      nerveEquiv.symm ⟨MarkedFin.of 1, v⟩)
    (hb : (toBase G).app _ e = ComposableArrows.mk₁ (fun _ => MarkedPos.marked () :
      MarkedFin.of.{0} (ι := Unit) 1 ⟶ MarkedFin.of 0)) :
    ¬ IsCoCartesianEdge (toBase G) ((laxFunctor hf).app _ e) := by
  obtain ⟨v₁, v', hv, rfl⟩ := exists_eq_mk₁ hb
  obtain rfl : v₁ = v := OrderedElements.val_injective _
    (congrArg (fun t : ComposableArrows (OrderedElements (actionFunctor G)) 0 => t.obj 0) he₁)
  rw [nerveMap_app_mk₁]
  intro he'
  have hv' := (OrderedElements.isCoCartesianEdge_iff _ _).1 he
  have key := (OrderedElements.isCoCartesianEdge_iff _ _).1 he'
  let g : MarkedFin.of.{0} (ι := Unit) 1 ⟶ MarkedFin.of 0 := fun _ => .marked ()
  have hg (v : Fin 2 → G) : (actionFunctor G).map g v (0 : Fin 1) = v 0 * v 1 :=
    (map_apply g v (0 : Fin 1)).trans (congrArg₂ (· * ·) (by simp [g, MarkedPos.keep]) (if_pos rfl))
  refine h (Eq.trans ?_ ((hg (atLast f v₁)).symm.trans ((congrFun key (0 : Fin 1)).trans
    ((atLast_last (n := 0) f v').trans (congrArg f ((congrFun hv' (0 : Fin 1)).symm.trans
      (hg v₁)))))))
  exact congrArg₂ (· * ·) (atLast_castSucc f v₁ 0).symm (atLast_last f v₁).symm

section Fibre

/-- Maps to the families of the algebra without entries are equal. -/
theorem hom_ext_of_base_zero {K : SSet.{0}} {f f' : K ⟶ nerve (OrderedElements (monoidFunctor G))}
    (h : f ≫ proj G = SSet.const (NFin.pt 0)) (h' : f' ≫ proj G = SSet.const (NFin.pt 0)) :
    f = f' := by
  refine OrderedElements.nerve_hom_ext _ (h.trans h'.symm) fun z => ?_
  have hz : ∀ {F : K ⟶ nerve (OrderedElements (monoidFunctor G))},
      F ≫ proj G = SSet.const (NFin.pt 0) →
        ∃ v : Fin 0 → G, F.app _ z = nerveEquiv.symm ⟨FinPtd.of 0, v⟩ := fun {F} hF => by
    obtain ⟨⟨b, v⟩, hv⟩ := ComposableArrows.mk₀_surjective (F.app _ z)
    have hb : b = FinPtd.of 0 := by
      have := congrArg (fun φ : K ⟶ NFin.{0} => (φ.app (op ⦋0⦌) z).obj 0) hF
      change ((F.app _ z).obj 0).base = _ at this
      rw [hv] at this
      exact this
    subst hb
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hz h
  obtain ⟨v', hv'⟩ := hz h'
  rw [hv, hv', Subsingleton.elim v v']

variable (G) in
/-- The objects over the empty set. -/
noncomputable abbrev emptyFibre : SSet.{0} :=
  fibre (toBase G) (NMarked.pt 0)

/-- **The product of the objects over the empty set**, which preserves colimits in each variable if
the product of the monoid preserves least upper bounds. -/
theorem exists_emptyFibre_product
    (hmul : ∀ (g : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((g * ·) '' S) (g * b)) :
    ∃ H : emptyFibre G ⊗ emptyFibre G ⟶ emptyFibre G,
      PreservesColimitsInEachVariable.{w} H ∧ ∀ x y : emptyFibre G _⦋0⦌,
        (H.app _ (x, y)).1 = nerveEquiv.symm (mulMarked (nerveEquiv x.1) (nerveEquiv y.1)) := by
  have hι : (fibre (toBase G) (NMarked.pt 0)).ι ≫ toBase G = SSet.const (NMarked.pt 0) :=
    fibre_ι_comp _ _
  have hc : ∀ (θ : Fin 2 → Option Unit) (f : emptyFibre G ⊗ emptyFibre G ⟶ emptyFibre G),
      (f ≫ (fibre (toBase G) (NMarked.pt 0)).ι) ≫ toBase G =
        SSet.const (NMarked.pt (ι := Fin 2) 0) ≫ NMarked.relabel θ := fun θ f => by
    rw [Category.assoc, hι, comp_const, const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hproj : ∀ f : emptyFibre G ⊗ emptyFibre G ⟶ emptyFibre G,
      ((f ≫ (fibre (toBase G) (NMarked.pt 0)).ι) ≫ toAlgebra G) ≫ proj G =
        SSet.const (NFin.pt 0) := fun f =>
    (Category.assoc _ _ _).trans ((congrArg ((f ≫ (fibre (toBase G) (NMarked.pt 0)).ι) ≫ ·)
      (isCommutativeModule G).comp_eq).trans ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ NMarked.collapse) hι).trans
          ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))).trans
            (comp_const _ _))))
  let m := product _ _ _ (φ := fun i => if i = 0 then some () else none)
    (ψ := fun i => if i = 1 then some () else none) (χ := fun _ => some ()) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (hc _ (fst _ _)) (hc _ (snd _ _))
    (hom_ext_of_base_zero (hproj _) (hproj _))
  have hm : m ≫ toBase G = SSet.const (NMarked.pt 0) :=
    product_toBase.trans ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have hv : ∀ z : (emptyFibre G ⊗ emptyFibre G : SSet.{0}) _⦋0⦌, m.app (op ⦋0⦌) z = _ :=
    fun z => product_app z
  let H : emptyFibre G ⊗ emptyFibre G ⟶ emptyFibre G := Subcomplex.lift m (range_le_fibre _ _ _ hm)
  have hHv : ∀ x y : emptyFibre G _⦋0⦌, (H.app _ (x, y)).1 =
      nerveEquiv.symm (mulMarked (nerveEquiv x.1) (nerveEquiv y.1)) :=
    fun x y => hv (x, y)
  refine ⟨H, ?_, hHv⟩
  let o : nerve G ≅ emptyFibre G :=
    pointIso G (actionFunctor G) (MarkedFin.of 0) (OrderIso.funUnique (Fin 1) G).symm
  have ho : ∀ g : G, (o.hom.app (op ⦋0⦌) (nerveEquiv.symm g : (nerve G) _⦋0⦌)).1 =
      nerveEquiv.symm (⟨MarkedFin.of 0, fun _ => g⟩ : OrderedElements (actionFunctor G)) :=
    fun g => (congrArg Subtype.val (pointIso_app G _ _ _ g)).trans (OrderedAction.fibrePt_val _)
  refine preservesColimitsInEachVariable_of_app_eq_mul G o o H (fun g x => Subtype.ext ?_)
    (fun x _ _ h => mul_le_mul_left h x) hmul
  refine (hHv _ _).trans (Eq.trans (congrArg nerveEquiv.symm ?_) (ho (g * x)).symm)
  refine (congrArg₂ mulMarked (congrArg nerveEquiv (ho g)) (congrArg nerveEquiv (ho x))).trans
    (congrArg (OrderedElements.mk _) (funext fun i => ?_))
  obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
  exact mulLast_last _ _

/-- Over the empty set the product of two variables is a product that preserves colimits in each of
them. -/
theorem exists_fibreMapOver_product
    (hmul : ∀ (g : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((g * ·) '' S) (g * b)) {X : SSet.{0}}
    {a b : X ⟶ nerve (OrderedElements (actionFunctor G))} {c : X ⟶ NMarked.{0} (Fin 2)}
    {hφ : ∀ i, φ i = if i = 0 then some () else none}
    {hψ : ∀ i, ψ i = if i = 1 then some () else none} {hχ : ∀ i, χ i = some ()}
    {ha : a ≫ toBase G = c ≫ NMarked.relabel φ} {hb : b ≫ toBase G = c ≫ NMarked.relabel ψ}
    {hab : a ≫ toAlgebra G = b ≫ toAlgebra G} :
    ∃ H : emptyFibre G ⊗ emptyFibre G ⟶ emptyFibre G, PreservesColimitsInEachVariable.{w} H ∧
      fibreMapOver (NMarked.relabel χ) (product a b c hφ hψ hχ ha hb hab) product_toBase
          (NMarked.pt.{0} (ι := Fin 2) 0) =
        lift (fibreMapOver (NMarked.relabel φ) a ha (NMarked.pt 0))
          (fibreMapOver (NMarked.relabel ψ) b hb (NMarked.pt 0)) ≫ H := by
  obtain ⟨H, hH, hHv⟩ := exists_emptyFibre_product.{w} hmul
  refine ⟨H, hH, (cancel_mono (fibre (toBase G) (NMarked.pt 0)).ι).1
    (OrderedElements.nerve_hom_ext _ ?_ fun z => ?_)⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
      ((comp_const _ _).trans ((comp_const _ _).symm.trans
        ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).symm.trans (Category.assoc _ _ _).symm))))
  · exact (product_app z.1).trans (hHv ((fibreMapOver (NMarked.relabel φ) a ha _).app _ z)
      ((fibreMapOver (NMarked.relabel ψ) b hb _).app _ z)).symm

end Fibre

open scoped Pointwise in
/-- Multiplication with a subset preserves unions. -/
theorem isLUB_image_mul {R : Type} [Mul R] (A : Set R) (S : Set (Set R)) (b : Set R)
    (h : IsLUB S b) : IsLUB ((A * ·) '' S) (A * b) := by
  have e : A * sSup S = sSup ((A * ·) '' S) := by
    rw [sSup_image, Set.sSup_eq_sUnion, Set.mul_sUnion]
    rfl
  rw [h.unique (isLUB_sSup S), e]
  exact isLUB_sSup _

end FurtherNotions
