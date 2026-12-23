import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal

/-!
# Diagrams of simplicial sets extended by points

Let no arrow lead to an object with a property from one without it.  A diagram of simplicial sets
that is given at the objects with the property is extended by a point at all others.  Maps to the
extension are the maps at the objects with the property.

## Main definitions and results

* `HigherCat.pointOff hφ F`: the extension.
* `HigherCat.pointOff.isHomotopyPullback`: homotopy pullbacks in the extension.
-/

universe w v u

open CategoryTheory Simplicial Opposite Limits CobordismSingularities.Pullback

namespace HigherCat

/-- Maps of points are weak equivalences. -/
theorem IsWeakEquivalence.of_isTerminal {X Y : SSet.{w}} (hX : IsTerminal X) (hY : IsTerminal Y)
    (f : X ⟶ Y) : IsWeakEquivalence f :=
  have : IsIso f := ⟨hX.from _, hX.hom_ext _ _, hY.hom_ext _ _⟩
  isWeakEquivalence_of_isIso f

variable {J : Type u} [Category.{v} J] {φ : J → Prop} (hφ : ∀ ⦃i j : J⦄, (i ⟶ j) → φ j → φ i)

/-- The diagram that is `F` at the objects with the property `φ` and a point at all others. -/
def pointOff (F : J ⥤ SSet.{w}) : J ⥤ SSet.{w} where
  obj j :=
    { obj Δ := φ j → (F.obj j).obj Δ
      map f := ↾fun s h => (F.obj j).map f (s h) }
  map f :=
    { app Δ := ↾fun s h => (F.map f).app Δ (s (hφ f h))
      naturality Δ Δ' g := by
        ext s h
        exact NatTrans.naturality_apply (F.map f) g _ }
  map_id j := by
    ext Δ s h
    exact congrArg (fun t => t.app Δ (s h)) (F.map_id j)
  map_comp f g := by
    ext Δ s h
    exact congrArg (fun t => t.app Δ (s (hφ f (hφ g h)))) (F.map_comp f g)

namespace pointOff

variable {F K : J ⥤ SSet.{w}} {i j : J}

variable (F) in
/-- The value at an object with the property. -/
def eval (hj : φ j) : (pointOff hφ F).obj j ⟶ F.obj j where
  app _ := ↾fun s => s hj
  naturality _ _ _ := rfl

theorem map_eval (f : i ⟶ j) (hj : φ j) :
    (pointOff hφ F).map f ≫ eval hφ F hj = eval hφ F (hφ f hj) ≫ F.map f :=
  rfl

instance (hj : φ j) : IsIso (eval hφ F hj) :=
  ⟨{ app _ := ↾fun s _ => s
     naturality _ _ _ := rfl }, rfl, rfl⟩

theorem hom_ext {X : SSet.{w}} {α β : X ⟶ (pointOff hφ F).obj j}
    (h : ∀ hj : φ j, α ≫ eval hφ F hj = β ≫ eval hφ F hj) : α = β := by
  ext Δ s
  exact funext fun hj => congrArg (fun t => t.app Δ s) (h hj)

/-- Maps to the diagram are maps at the objects with the property. -/
def lift (η : ∀ j, φ j → (K.obj j ⟶ F.obj j)) (hη : ∀ ⦃i j⦄ (f : i ⟶ j) (hj : φ j),
    K.map f ≫ η j hj = η i (hφ f hj) ≫ F.map f) : K ⟶ pointOff hφ F where
  app j :=
    { app Δ := ↾fun s h => (η j h).app Δ s
      naturality Δ Δ' g := by
        ext s
        exact funext fun h => NatTrans.naturality_apply (η j h) g s }
  naturality i j f := hom_ext hφ fun h => hη f h

theorem lift_eval (η : ∀ j, φ j → (K.obj j ⟶ F.obj j)) (hη : ∀ ⦃i j⦄ (f : i ⟶ j) (hj : φ j),
    K.map f ≫ η j hj = η i (hφ f hj) ≫ F.map f) (hj : φ j) :
    (lift hφ η hη).app j ≫ eval hφ F hj = η j hj :=
  rfl

/-- The diagram is a point at an object without the property. -/
def isTerminal (hj : ¬φ j) : IsTerminal ((pointOff hφ F).obj j) :=
  IsTerminal.ofUniqueHom (fun _ =>
    { app _ := ↾fun _ h => (hj h).elim
      naturality _ _ _ := by
        ext
        exact funext fun h => (hj h).elim }) fun _ _ => hom_ext hφ fun h => (hj h).elim

theorem kanComplex (h : φ j → SSet.KanComplex (F.obj j)) :
    SSet.KanComplex ((pointOff hφ F).obj j) := by
  by_cases hj : φ j
  · have := h hj
    exact kanComplex_of_isIso (eval hφ F hj)
  · exact kanComplex_of_isTerminal (isTerminal hφ hj)

theorem isWeakEquivalence_map (f : i ⟶ j) (h : φ i → φ j ∧ IsWeakEquivalence (F.map f)) :
    IsWeakEquivalence ((pointOff hφ F).map f) := by
  by_cases hi : φ i
  · obtain ⟨hj, hf⟩ := h hi
    exact (isWeakEquivalence_of_isIso (eval hφ F hj)).of_comp_right
      ((isWeakEquivalence_of_isIso (eval hφ F hi)).comp hf)
  · exact .of_isTerminal (isTerminal hφ hi)
      (isTerminal hφ fun hj => hi (hφ f hj)) _

variable {x y z w : J}

/-- A square of the diagram is a homotopy pullback if it is one at objects with the property, or
if it has a pair of opposite sides which are weak equivalences. -/
theorem isHomotopyPullback {p : x ⟶ y} {q : x ⟶ z} {r : y ⟶ w} {s : z ⟶ w} (e : p ≫ r = q ≫ s)
    (h : φ w → IsHomotopyPullback (F.map p) (F.map q) (F.map r) (F.map s))
    (h' : ¬φ w → (¬φ z ∧ (φ x → φ y ∧ IsWeakEquivalence (F.map p))) ∨
      (¬φ y ∧ (φ x → φ z ∧ IsWeakEquivalence (F.map q)))) :
    IsHomotopyPullback ((pointOff hφ F).map p) ((pointOff hφ F).map q) ((pointOff hφ F).map r)
      ((pointOff hφ F).map s) := by
  have e' : (pointOff hφ F).map p ≫ (pointOff hφ F).map r =
      (pointOff hφ F).map q ≫ (pointOff hφ F).map s := by
    rw [← Functor.map_comp, ← Functor.map_comp, e]
  by_cases hw : φ w
  · exact (isHomotopyPullback_iff_of_isWeakEquivalence
      (isWeakEquivalence_of_isIso (eval hφ F (hφ p (hφ r hw))))
      (isWeakEquivalence_of_isIso (eval hφ F (hφ r hw)))
      (isWeakEquivalence_of_isIso (eval hφ F (hφ s hw)))
      (isWeakEquivalence_of_isIso (eval hφ F hw)) rfl rfl rfl rfl e' (h hw).w).2 (h hw)
  · obtain ⟨hz, hx⟩ | ⟨hy, hx⟩ := h' hw
    · exact (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
        (isWeakEquivalence_map hφ s fun h => (hz h).elim)).2 ⟨e', isWeakEquivalence_map hφ p hx⟩
    · exact (isHomotopyPullback_flip_iff _ _ _ _).2
        ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
          (isWeakEquivalence_map hφ r fun h => (hy h).elim)).2
            ⟨e'.symm, isWeakEquivalence_map hφ q hx⟩)

theorem isWeakEquivalence_lift {ι : Type} {y : ι → J} (f : ∀ i, x ⟶ y i)
    (h : φ x → (∀ i, φ (y i)) ∧ IsWeakEquivalence (Pi.lift fun i => F.map (f i))) :
    IsWeakEquivalence (Pi.lift fun i => (pointOff hφ F).map (f i)) := by
  by_cases hx : φ x
  · obtain ⟨hy, hf⟩ := h hx
    refine (isWeakEquivalence_of_isIso (Limits.Pi.map fun i => eval hφ F (hy i))).of_comp_right ?_
    have e : (Pi.lift fun i => (pointOff hφ F).map (f i)) ≫
        Limits.Pi.map (fun i => eval hφ F (hy i)) =
        eval hφ F hx ≫ Pi.lift fun i => F.map (f i) := by
      ext i
      simp [map_eval]
    rw [e]
    exact (isWeakEquivalence_of_isIso (eval hφ F hx)).comp hf
  · exact isWeakEquivalence_pi_lift_of_isTerminal (isTerminal hφ hx)
      (fun i => isTerminal hφ fun h => hx (hφ (f i) h)) _

end pointOff

end HigherCat
