/-
The restriction of a homotopy coherent diagram along a functor.
-/
import Canon.HomotopyCoherent.Hocolim
import Canon.Lemmas.HomotopyCoherent.Hocolim

/-!
# Restriction of homotopy coherent diagrams along a functor

A functor `φ : C' ⥤ C` sends a sequence of composable morphisms of `C'` to a sequence of the
same length in `C`. A homotopy coherent diagram `G` on `C` therefore restricts to a homotopy
coherent diagram on `C'`: its space at `c` is the space of `G` at `φ c`, and the map of a
sequence is the map of `G` on the image sequence, at the same parameters. The images of the
pieces of the homotopy colimit of the restricted diagram define a pointed map into the homotopy
colimit of `G`.

## Main definitions

* `HomotopyCoherentDiagram.pullback φ G`: the restriction of `G` along `φ`.
* `HomotopyCoherentDiagram.Hocolim.pullbackMap φ G`: the map from the homotopy colimit of the
  restriction to the homotopy colimit of `G`.

## Main results

* `HomotopyCoherentDiagram.Hocolim.continuous_pullbackMap`: the map is continuous.
-/

universe v v' u u' w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The image of a sequence of composable morphisms under a functor has the same length. -/
theorem length_mapPath (φ : C' ⥤ C) : ∀ {x y : C'} (p : Quiver.Path x y),
    (φ.toPrefunctor.mapPath p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons p _ => congrArg (· + 1) (length_mapPath φ p)

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}

/-- The restriction of a homotopy coherent diagram `G` on `C` along a functor `φ : C' ⥤ C`:
the homotopy coherent diagram on `C'` whose space at `c` is the space of `G` at `φ c` and
whose map on a sequence of composable morphisms is the map of `G` on the image of the
sequence under `φ`, at the same parameters. -/
def pullback (φ : C' ⥤ C) (G : HomotopyCoherentDiagram X base) :
    HomotopyCoherentDiagram (fun c : C' => X (φ.obj c)) (fun c => base (φ.obj c)) where
  map p := (G.map (φ.toPrefunctor.mapPath p)).comp
    ⟨fun q => (fun j => q.1 (Fin.cast (congrArg (· - 1) (length_mapPath φ p)) j), q.2),
      (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk continuous_snd⟩
  map_base p t := G.map_base _ _
  map_nil x _ a := G.map_nil (φ.obj x) _ a
  map_zero p q t a h := by
    have e := length_mapPath φ p
    have h₁ := G.map_zero (φ.toPrefunctor.mapPath p) (φ.toPrefunctor.mapPath q) t a
      (by rw [e]; exact h)
    rw [← Prefunctor.mapPath_comp] at h₁
    exact h₁.trans (congrArg
      (fun b : Fin ((φ.toPrefunctor.mapPath q).length - 1) → unitInterval =>
        G.map (φ.toPrefunctor.mapPath q) (b, G.map (φ.toPrefunctor.mapPath p) (fun j => t j, a)))
      (funext fun j => congrArg t (congrArg (· + j.val) e)))
  map_one p f g q t a h := by
    have e := length_mapPath φ p
    have h₁ := G.map_one (φ.toPrefunctor.mapPath p) (φ.map f) (φ.map g)
      (φ.toPrefunctor.mapPath q) t a (by rw [e]; exact h)
    have e₁ : φ.toPrefunctor.mapPath ((p.cons f).comp (g.toPath.comp q)) =
        ((φ.toPrefunctor.mapPath p).cons (φ.map f)).comp
          ((φ.map g).toPath.comp (φ.toPrefunctor.mapPath q)) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons, Prefunctor.mapPath_toPath]
      rfl
    have e₂ : φ.toPrefunctor.mapPath ((p.cons (f ≫ g)).comp q) =
        ((φ.toPrefunctor.mapPath p).cons (φ.map f ≫ φ.map g)).comp
          (φ.toPrefunctor.mapPath q) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
      exact congrArg (fun m => ((φ.toPrefunctor.mapPath p).cons m).comp
        (φ.toPrefunctor.mapPath q)) (φ.map_comp f g)
    rw [← e₁, ← e₂, e] at h₁
    exact h₁
  map_id_first {x y} q t a := by
    have h₁ := G.map_id_first (φ.toPrefunctor.mapPath q) t a
    have e₁ : φ.toPrefunctor.mapPath ((𝟙 x : x ⟶ x).toPath.comp q) =
        (𝟙 (φ.obj x) : φ.obj x ⟶ φ.obj x).toPath.comp (φ.toPrefunctor.mapPath q) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath]
      exact congrArg (fun m : φ.obj x ⟶ φ.obj x => m.toPath.comp (φ.toPrefunctor.mapPath q))
        (φ.map_id x)
    exact (congrArg (fun P : Quiver.Path (φ.obj x) (φ.obj y) => G.map P (fun j => t j, a)) e₁).trans
      h₁
  map_id_middle {x y z} p q t a hp hq := by
    have e := length_mapPath φ p
    have h₁ := G.map_id_middle (φ.toPrefunctor.mapPath p) (φ.toPrefunctor.mapPath q) t a
      (by rw [e]; exact hp) (by rw [length_mapPath]; exact hq)
    have e₁ : φ.toPrefunctor.mapPath (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) =
        (φ.toPrefunctor.mapPath p).comp
          ((𝟙 (φ.obj y) : φ.obj y ⟶ φ.obj y).toPath.comp (φ.toPrefunctor.mapPath q)) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath]
      exact congrArg (fun m : φ.obj y ⟶ φ.obj y =>
        (φ.toPrefunctor.mapPath p).comp (m.toPath.comp (φ.toPrefunctor.mapPath q))) (φ.map_id y)
    rw [← Prefunctor.mapPath_comp, e] at h₁
    exact (congrArg (fun P : Quiver.Path (φ.obj x) (φ.obj z) => G.map P (fun j => t j, a)) e₁).trans
      h₁
  map_id_last {x y} p t a := by
    have h₁ := G.map_id_last (φ.toPrefunctor.mapPath p) t a
    have e₁ : φ.toPrefunctor.mapPath (p.cons (𝟙 y)) =
        (φ.toPrefunctor.mapPath p).cons (𝟙 (φ.obj y)) :=
      congrArg (fun m => (φ.toPrefunctor.mapPath p).cons m) (φ.map_id y)
    exact (congrArg (fun P : Quiver.Path (φ.obj x) (φ.obj y) => G.map P (fun j => t j, a)) e₁).trans
      h₁

namespace Hocolim

variable (φ : C' ⥤ C) (G : HomotopyCoherentDiagram X base)

/-- The function on the pieces of the homotopy colimit of the restricted diagram that sends a
point over a sequence to the point with the same parameters over the image sequence. -/
def pullbackCell ⦃x y : C'⦄ (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
    (a : X (φ.obj x)) : (Hocolim G).right :=
  mk G (φ.toPrefunctor.mapPath p) (fun j => t (Fin.cast (length_mapPath φ p) j)) a

/-- The function on the pieces, for parameters given by a sequence of numbers. -/
theorem pullbackCell_apply {x y : C'} (p : Quiver.Path x y) (t : ℕ → unitInterval)
    (a : X (φ.obj x)) :
    pullbackCell φ G p (fun j => t j) a = mk G (φ.toPrefunctor.mapPath p) (fun j => t j) a :=
  rfl

/-- The function on the pieces respects the identifications of the homotopy colimit of the
restricted diagram. -/
theorem cellsLift_pullbackCell_eq :
    ∀ c c', HocolimRel (G.pullback φ) c c' →
      cellsLift (Hocolim G).pt (pullbackCell φ G) c =
        cellsLift (Hocolim G).pt (pullbackCell φ G) c' := by
  refine cellsLift_eq_of_hocolimRel (G.pullback φ) _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y q t a
    rw [pullbackCell_apply, pullbackCell_apply]
    have e₁ : φ.toPrefunctor.mapPath ((𝟙 x : x ⟶ x).toPath.comp q) =
        (𝟙 (φ.obj x) : φ.obj x ⟶ φ.obj x).toPath.comp (φ.toPrefunctor.mapPath q) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath]
      exact congrArg (fun m : φ.obj x ⟶ φ.obj x => m.toPath.comp (φ.toPrefunctor.mapPath q))
        (φ.map_id x)
    exact (congrArg (fun P : Quiver.Path (φ.obj x) (φ.obj y) => mk G P (fun j => t j) a) e₁).trans
      (mk_id_first G _ t a)
  · intro w x y z p f q t a
    rw [pullbackCell_apply, pullbackCell_apply]
    have e₁ : φ.toPrefunctor.mapPath ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) =
        ((φ.toPrefunctor.mapPath p).cons (φ.map f)).comp
          ((𝟙 (φ.obj y) : φ.obj y ⟶ φ.obj y).toPath.comp (φ.toPrefunctor.mapPath q)) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons, Prefunctor.mapPath_toPath]
      exact congrArg (fun m : φ.obj y ⟶ φ.obj y =>
        ((φ.toPrefunctor.mapPath p).cons (φ.map f)).comp
          (m.toPath.comp (φ.toPrefunctor.mapPath q))) (φ.map_id y)
    have e₂ : φ.toPrefunctor.mapPath ((p.cons f).comp q) =
        ((φ.toPrefunctor.mapPath p).cons (φ.map f)).comp (φ.toPrefunctor.mapPath q) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
      rfl
    have h₁ := mk_id_later G (φ.toPrefunctor.mapPath p) (φ.map f) (φ.toPrefunctor.mapPath q) t a
    rw [length_mapPath] at h₁
    exact ((congrArg (fun P : Quiver.Path (φ.obj w) (φ.obj z) => mk G P (fun j => t j) a) e₁).trans
      h₁).trans
      (congrArg (fun P : Quiver.Path (φ.obj w) (φ.obj z) =>
        mk G P (fun j => merge p.length t j) a) e₂.symm)
  · intro w x y z p f q t a ht
    change mk G (φ.toPrefunctor.mapPath ((p.cons f).comp q)) (fun j => t j) a =
      mk G (φ.toPrefunctor.mapPath q) (fun j => t (p.length + 1 + j))
        (G.map (φ.toPrefunctor.mapPath (p.cons f)) (fun j => t j, a))
    have e₁ : φ.toPrefunctor.mapPath ((p.cons f).comp q) =
        ((φ.toPrefunctor.mapPath p).cons (φ.map f)).comp (φ.toPrefunctor.mapPath q) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
      rfl
    have h₁ := mk_zero G (φ.toPrefunctor.mapPath p) (φ.map f) (φ.toPrefunctor.mapPath q) t a
      (by rw [length_mapPath]; exact ht)
    rw [length_mapPath] at h₁
    exact (congrArg (fun P : Quiver.Path (φ.obj w) (φ.obj z) => mk G P (fun j => t j) a) e₁).trans
      h₁
  · intro w x y z z' p f g q t a ht
    rw [pullbackCell_apply, pullbackCell_apply]
    have e₁ : φ.toPrefunctor.mapPath ((p.cons f).comp (g.toPath.comp q)) =
        ((φ.toPrefunctor.mapPath p).cons (φ.map f)).comp
          ((φ.map g).toPath.comp (φ.toPrefunctor.mapPath q)) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons, Prefunctor.mapPath_toPath]
      rfl
    have e₂ : φ.toPrefunctor.mapPath ((p.cons (f ≫ g)).comp q) =
        ((φ.toPrefunctor.mapPath p).cons (φ.map f ≫ φ.map g)).comp
          (φ.toPrefunctor.mapPath q) := by
      simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
      exact congrArg (fun m => ((φ.toPrefunctor.mapPath p).cons m).comp
        (φ.toPrefunctor.mapPath q)) (φ.map_comp f g)
    have h₁ := mk_one G (φ.toPrefunctor.mapPath p) (φ.map f) (φ.map g)
      (φ.toPrefunctor.mapPath q) t a (by rw [length_mapPath]; exact ht)
    rw [length_mapPath] at h₁
    exact ((congrArg (fun P : Quiver.Path (φ.obj w) (φ.obj z') => mk G P (fun j => t j) a) e₁).trans
      h₁).trans
      (congrArg (fun P : Quiver.Path (φ.obj w) (φ.obj z') =>
        mk G P (fun j => skip p.length t j) a) e₂.symm)
  · intro x y z p f t a ht
    rw [pullbackCell_apply, pullbackCell_apply]
    exact mk_one_last G (φ.toPrefunctor.mapPath p) (φ.map f) t a
      (by rw [length_mapPath]; exact ht)
  · intro x y p t
    exact mk_base G _ _

/-- The map from the homotopy colimit of the restriction of `G` along `φ` to the homotopy
colimit of `G`: the point `(fₙ, …, f₁; t₁, …, tₙ; a)` goes to the point
`(φ fₙ, …, φ f₁; t₁, …, tₙ; a)`, and the base point to the base point. -/
def pullbackMap : (Hocolim (G.pullback φ)).right → (Hocolim G).right :=
  lift (G.pullback φ) (Hocolim G).pt (pullbackCell φ G) (cellsLift_pullbackCell_eq φ G)

/-- The map from the homotopy colimit of a restricted diagram on the points of the pieces. -/
theorem pullbackMap_mk {x y : C'} (p : Quiver.Path x y) (t : ℕ → unitInterval)
    (a : X (φ.obj x)) :
    pullbackMap φ G (mk (G.pullback φ) p (fun j => t j) a) =
      mk G (φ.toPrefunctor.mapPath p) (fun j => t j) a :=
  rfl

/-- The map from the homotopy colimit of a restricted diagram is continuous. -/
theorem continuous_pullbackMap : Continuous (pullbackMap φ G) := by
  refine continuous_lift (G.pullback φ) _ _ _ fun x y p => ?_
  have h : Continuous fun q : (Fin p.length → unitInterval) × X (φ.obj x) =>
      ((fun j => q.1 (Fin.cast (length_mapPath φ p) j), q.2) :
        (Fin (φ.toPrefunctor.mapPath p).length → unitInterval) × X (φ.obj x)) :=
    (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk continuous_snd
  exact (continuous_mk G (φ.toPrefunctor.mapPath p)).comp h

end Hocolim

end HomotopyCoherentDiagram
