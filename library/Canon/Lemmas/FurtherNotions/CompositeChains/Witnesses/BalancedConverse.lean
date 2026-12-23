import Canon.Models.FoundationalLemmas.RelativeTensor.BalancedColimit

/-!
# The colimit of the simplicial type of chains, converse

If the composites of whole chains `v 0 ⟶ v 1 ⟶ ⋯ ⟶ v 1 ⟶ v 2` are a colimit cocone, every
morphism `v 0 ⟶ v 2` is a composite through `v 1`, and two factorisations differ by moving
endomorphisms of `v 1` from one factor to the other.

## Main results

* `FurtherNotions.CompositeChains.nonempty_isColimit_chainCocone_iff`: the criterion for a colimit.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat FoundationalLemmas.Chain

noncomputable section

namespace FurtherNotions.CompositeChains

variable {K : Type} [Category.{0} K] {v : Fin 3 → K}

/-- The first morphism of a pair. -/
theorem first_pair (a : v 0 ⟶ v 1) (b : v 1 ⟶ v 2) : first v (pair v a b) = a :=
  (Category.id_comp _).trans ((Category.comp_id _).trans (link_ofLinks _ _))

/-- The second morphism of a pair. -/
theorem second_pair (a : v 0 ⟶ v 1) (b : v 1 ⟶ v 2) : second v (pair v a b) = b :=
  (Category.id_comp _).trans ((Category.comp_id _).trans (link_ofLinks _ _))

/-- Every chain of length three is given by its three morphisms. -/
theorem exists_triple_eq (x : (barProd v).obj (barIndex 1)) :
    ∃ (a : v 0 ⟶ v 1) (g : v 1 ⟶ v 1) (b : v 1 ⟶ v 2), triple v a g b = x := by
  refine ⟨link v x (0 : Fin 3), link v x (1 : Fin 3), link v x (2 : Fin 3), ?_⟩
  refine barProd_ext fun c => (link_ofLinks _ c).trans ?_
  fin_cases c <;> rfl

variable (v) in
/-- Two pairs of morphisms through `v 1` are related if an endomorphism of `v 1` is moved from the
second factor of the first to the first factor of the second. -/
def MoveRel (s s' : (v 0 ⟶ v 1) × (v 1 ⟶ v 2)) : Prop :=
  ∃ g : v 1 ⟶ v 1, s.1 ≫ g = s'.1 ∧ g ≫ s'.2 = s.2

/-- The class of a chain of length two. -/
def pairClass (x : (barProd v).obj (barIndex 0)) : Quot (MoveRel v) :=
  Quot.mk _ (first v x, second v x)

/-- The class of the chain of length two obtained at a point of `[a]` does not depend on the
point. -/
theorem pairClass_map_eq {X : (DeltaN.{1} 1)ᵒᵖ} (p p' : X ⟶ barIndex 0) (x : (barProd v).obj X) :
    pairClass ((barProd v).map p x) = pairClass ((barProd v).map p' x) := by
  wlog h : ((p.unop 0).toOrderHom (0 : Fin 1)) ≤ (p'.unop 0).toOrderHom (0 : Fin 1)
  · exact (this p' p x (not_le.1 h).le).symm
  let e : X ⟶ barIndex 1 := (show DeltaN.of.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ X.unop from fun k =>
    SimplexCategory.mkOfLe ((p.unop k).toOrderHom (0 : Fin 1)) ((p'.unop k).toOrderHom (0 : Fin 1))
      (by obtain rfl : k = 0 := Subsingleton.elim k 0; exact h)).op
  have h₀ : e ≫ vertexMap 0 = p := Quiver.Hom.unop_inj (funext fun k =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rfl)))
  have h₁ : e ≫ vertexMap 1 = p' := Quiver.Hom.unop_inj (funext fun k =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rfl)))
  obtain ⟨a, g, b, hx⟩ := exists_triple_eq ((barProd v).map e x)
  have k₀ : (barProd v).map p x = pair v a (g ≫ b) := by
    rw [← map_vertexMap_zero, hx, ← h₀]
    exact ConcreteCategory.congr_hom ((barProd v).map_comp e (vertexMap 0)) x
  have k₁ : (barProd v).map p' x = pair v (a ≫ g) b := by
    rw [← map_vertexMap_one, hx, ← h₁]
    exact ConcreteCategory.congr_hom ((barProd v).map_comp e (vertexMap 1)) x
  rw [k₀, k₁]
  refine Quot.sound ⟨g, ?_, ?_⟩
  · rw [first_pair, first_pair]
  · rw [second_pair, second_pair]

/-- The morphism to `[0]` given by the first point of `[a]`. -/
def toZero (X : (DeltaN.{1} 1)ᵒᵖ) : X ⟶ barIndex 0 :=
  (show DeltaN.of.{1} (fun _ : Fin 1 => ⦋0⦌) ⟶ X.unop from
    fun k => SimplexCategory.const ⦋0⦌ (X.unop.shape k) 0).op

variable (v) in
/-- The cocone of the classes of chains. -/
def classCocone : Cocone (barProd v) where
  pt := Quot (MoveRel v)
  ι :=
    { app := fun X => ↾fun x => pairClass ((barProd v).map (toZero X) x)
      naturality := fun _ Y f => ConcreteCategory.hom_ext _ _ fun x =>
        (congrArg pairClass (ConcreteCategory.congr_hom
          ((barProd v).map_comp f (toZero Y)) x)).symm.trans (pairClass_map_eq _ _ x) }

/-- **The colimit of the chains.**  The composites of whole chains are a colimit cocone exactly
when every morphism `v 0 ⟶ v 2` is a composite through `v 1` and two factorisations differ by
moving endomorphisms of `v 1` from one factor to the other. -/
theorem nonempty_isColimit_chainCocone_iff :
    Nonempty (IsColimit (chainCocone v)) ↔
      (∀ q : v 0 ⟶ v 2, ∃ (a : v 0 ⟶ v 1) (b : v 1 ⟶ v 2), a ≫ b = q) ∧
        ∀ (a a' : v 0 ⟶ v 1) (b b' : v 1 ⟶ v 2), a ≫ b = a' ≫ b' →
          Relation.EqvGen (MoveRel v) (a, b) (a', b') := by
  refine ⟨fun ⟨hc⟩ => ⟨fun q => ?_, fun a a' b b' h => ?_⟩, fun h =>
    nonempty_isColimit_chainCocone h.1 h.2⟩
  · obtain ⟨X, x, hx⟩ := Types.jointly_surjective_of_isColimit hc q
    refine ⟨first v ((barProd v).map (toZero X) x), second v ((barProd v).map (toZero X) x), ?_⟩
    rw [← total_pair, pair_first_second, total_map]
    exact hx
  · have key : ∀ (c : v 0 ⟶ v 1) (d : v 1 ⟶ v 2),
        hc.desc (classCocone v) (c ≫ d) = Quot.mk (MoveRel v) (c, d) := fun c d => by
      have h₁ := ConcreteCategory.congr_hom (hc.fac (classCocone v) (barIndex 0)) (pair v c d)
      have h₂ := (pairClass_map_eq (toZero (barIndex 0)) (𝟙 _) (pair v c d)).trans
        (congrArg pairClass (ConcreteCategory.congr_hom ((barProd v).map_id _) (pair v c d)))
      rw [← total_pair]
      exact h₁.trans (h₂.trans (congrArg (Quot.mk _) (Prod.ext (first_pair c d) (second_pair c d))))
    exact Quot.eq.1 ((key a b).symm.trans ((congrArg _ h).trans (key a' b')))

end FurtherNotions.CompositeChains
