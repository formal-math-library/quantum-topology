import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# Tensor products in a monoidal poset

In an ordered commutative monoid, seen as a monoidal poset, the product of a family is its only
tensor product.

## Main results

* `InfinityCat.OrderedMonoidModule.isTensorOf_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- An element of the monoid, as an object of the monoidal poset. -/
def point (t : G) : (nerve (OrderedElements (monoidFunctor G))) _⦋0⦌ :=
  nerveEquiv.symm (.mk (FinPtd.of 1) fun _ => t)

/-- The elements are the objects. -/
theorem point_injective : Function.Injective (point : G → _) := fun t t' h => by
  have h := nerveEquiv.symm.injective h
  injection h with _ h
  exact congrFun h 0

/-- CoCartesian edges from a family to an element take the family to the element. -/
theorem exists_edge_iff {n : ℕ} {x : Fin n → G} {t : G} {α : FinPtd.of.{u} n ⟶ FinPtd.of 1} :
    (∃ e : Edge (nerveEquiv.symm (.mk (FinPtd.of n) x)) (point t),
      IsCoCartesianEdge (proj G) e.edge ∧ (proj G).app _ e.edge = (nerve.edgeMk α).edge) ↔
      (monoidFunctor G).map α x (0 : Fin 1) = t := by
  constructor
  · rintro ⟨e, hc, he⟩
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨_, _, hf⟩ :=
      (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (OrderedElements.π _) f).symm.trans he)
    obtain rfl : f.1 = α := hf.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact congrFun ((OrderedElements.isCoCartesianEdge_iff _ f).1 hc) (0 : Fin 1)
  · intro h
    have h' : (monoidFunctor G).map α x = fun _ => t :=
      funext fun i => (congrArg _ (Subsingleton.elim (α := Fin 1) i 0)).trans h
    exact ⟨nerve.edgeMk ⟨α, h'.le⟩, (OrderedElements.isCoCartesianEdge_iff _ _).2 h',
      nerveMap_app_mk₁ _ _⟩

/-- **The tensor product of a family** is its product. -/
theorem isTensorOf_iff {n : ℕ} (x : Fin n → G)
    (v : (nerve (OrderedElements (monoidFunctor G))) _⦋0⦌) :
    IsTensorOf (proj G) (fun i => point (x i)) v ↔ v = point (∏ i, x i) := by
  have hfold (y : Fin n → G) : (monoidFunctor G).map (FinPtd.fold n) y (0 : Fin 1) = ∏ i, y i := by
    change ∏ i with FinPtd.fold n i = some (0 : Fin 1), y i = _
    exact congrArg (fun s => ∏ i ∈ s, y i) (Finset.filter_true_of_mem fun _ _ => rfl)
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨⟨m, y⟩, rfl⟩ := nerveEquiv.symm.surjective w
    obtain ⟨⟨m', z⟩, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨rfl, rfl⟩ : m = FinPtd.of n ∧ m' = FinPtd.of 1 := by
      obtain ⟨e, -, he⟩ := he
      obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
      have h := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (OrderedElements.π _) f).symm.trans he)
      exact ⟨h.1, h.2.1⟩
    obtain rfl : y = x := funext fun i => (map_rho G n i y).symm.trans (exists_edge_iff.1 (hw i))
    have hz : nerveEquiv.symm (OrderedElements.mk (FinPtd.of 1) z) = point (z (0 : Fin 1)) :=
      congrArg (fun v => nerveEquiv.symm (OrderedElements.mk (FinPtd.of 1) v))
        (funext fun i => congrArg z (Subsingleton.elim (α := Fin 1) i 0))
    refine hz.trans (congrArg point ?_)
    rw [hz] at he
    exact (exists_edge_iff.1 he).symm.trans (hfold _)
  · rintro rfl
    exact ⟨nerveEquiv.symm (.mk (FinPtd.of n) x), fun i => exists_edge_iff.2 (map_rho G n i x),
      exists_edge_iff.2 (hfold x)⟩

end InfinityCat.OrderedMonoidModule
