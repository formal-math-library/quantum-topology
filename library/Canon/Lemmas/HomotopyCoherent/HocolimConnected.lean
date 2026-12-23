/-
Connected components of the homotopy colimit of a homotopy coherent diagram.
-/
import Canon.Lemmas.HomotopyCoherent.Hocolim
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval

/-!
# Connected components of homotopy colimits

Every piece `[0, 1]^n × {a}` of the homotopy colimit of a homotopy coherent diagram is
connected, and it joins the point `a` of the space at the start of a sequence to the image of
`a` under the map of the sequence. So the homotopy colimit is connected as soon as the points
of the spaces of the diagram lie in the component of the base point. In the other direction,
if the base points of the spaces are isolated and only the base points are sent to the base
points, the base point of the homotopy colimit is isolated.

## Main results

* `HomotopyCoherentDiagram.Hocolim.mk_nil_map_mem_connectedComponent`: a point of a space of
  the diagram and its images under the maps of the diagram lie in one component.
* `HomotopyCoherentDiagram.Hocolim.connectedSpace_of_forall_mk_nil`: a criterion for the
  homotopy colimit to be connected.
* `HomotopyCoherentDiagram.Hocolim.not_connectedSpace_of_forall_map_eq_base`: a criterion for
  it not to be connected.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

/-- The points of one piece over one point of the space at the start of the sequence lie in
one connected component of the homotopy colimit. -/
theorem mk_mem_connectedComponent {x y : C} (p : Quiver.Path x y)
    (t t' : Fin p.length → unitInterval) (a : X x) :
    mk F p t a ∈ connectedComponent (mk F p t' a) := by
  have hc : IsPreconnected (Set.range fun s : Fin p.length → unitInterval => mk F p s a) :=
    isPreconnected_range ((continuous_mk F p).comp (continuous_id.prodMk continuous_const))
  exact hc.subset_connectedComponent ⟨t', rfl⟩ ⟨t, rfl⟩

/-- Where all the parameters are `1`, the point of a piece is the point of the space at the
start of the sequence. -/
theorem mk_one_eq_mk_nil : ∀ {x y : C} (p : Quiver.Path x y) (a : X x),
    mk F p (fun _ => 1) a = mk F (Quiver.Path.nil : Quiver.Path x x) (fun j => j.elim0) a
  | _, _, .nil, a => congrArg (fun t => mk F Quiver.Path.nil t a) (funext fun j => j.elim0)
  | _, _, .cons p f, a => (mk_one_last F p f (fun _ => 1) a rfl).trans (mk_one_eq_mk_nil p a)

/-- A point of a space of the diagram and its image under the map of a sequence of composable
morphisms, at any parameters, lie in one connected component of the homotopy colimit. -/
theorem mk_nil_map_mem_connectedComponent {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : X x) :
    mk F (Quiver.Path.nil : Quiver.Path y y) (fun j => j.elim0) (F.map p (t, a)) ∈
      connectedComponent (mk F (Quiver.Path.nil : Quiver.Path x x) (fun j => j.elim0) a) := by
  cases p with
  | nil =>
    rw [F.map_nil]
    exact mem_connectedComponent
  | cons p f =>
    let s : ℕ → unitInterval := fun j => if h : j < p.length then t ⟨j, h⟩ else 0
    have hs : (fun j : Fin ((p.cons f).length - 1) => s j) = t :=
      funext fun j => dif_pos j.2
    have h0 := mk_zero F p f Quiver.Path.nil s a (dif_neg (lt_irrefl _))
    rw [hs] at h0
    have h1 : mk F (Quiver.Path.nil : Quiver.Path y y) (fun j => j.elim0)
        (F.map (p.cons f) (t, a)) = mk F (p.cons f) (fun j => s j) a :=
      (congrArg (fun r => mk F Quiver.Path.nil r (F.map (p.cons f) (t, a)))
        (funext fun j => j.elim0)).trans h0.symm
    rw [h1, ← mk_one_eq_mk_nil F (p.cons f) a]
    exact mk_mem_connectedComponent F _ _ _ a

/-- The homotopy colimit is connected if every point of every space of the diagram lies in
the connected component of the base point. -/
theorem connectedSpace_of_forall_mk_nil
    (h : ∀ (x : C) (a : X x), mk F (Quiver.Path.nil : Quiver.Path x x) (fun j => j.elim0) a ∈
      connectedComponent (Hocolim F).pt) :
    ConnectedSpace (Hocolim F).right := by
  refine connectedSpace_iff_connectedComponent.2 ⟨(Hocolim F).pt, Set.eq_univ_of_forall fun z => ?_⟩
  induction z using induction_on F with
  | base => exact mem_connectedComponent
  | mk p t a =>
    rw [connectedComponent_eq (h _ a), ← mk_one_eq_mk_nil F p a]
    exact mk_mem_connectedComponent F p t _ a

/-- The homotopy colimit is not connected if the base point of every space of the diagram is
isolated, the maps of the diagram send only the base points to the base points, and some
space has a point other than its base point: the base point of the homotopy colimit is then
isolated. -/
theorem not_connectedSpace_of_forall_map_eq_base (hpt : ∀ x, IsClopen ({pt x} : Set (X x)))
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x),
      F.map p (t, a) = pt y → a = pt x)
    {x : C} (a : X x) (ha : a ≠ pt x) : ¬ ConnectedSpace (Hocolim F).right := by
  intro hconn
  let φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Bool :=
    fun x _ _ _ b => Set.boolIndicator {pt x} b
  have hφ : ∀ c c', HocolimRel F c c' → cellsLift true φ c = cellsLift true φ c' := by
    refine cellsLift_eq_of_hocolimRel F true φ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_
    · intro w x y z p f q t b _
      by_cases hb : b = pt w
      · subst hb
        exact (if_pos rfl).trans (if_pos (F.map_base _ _)).symm
      · exact (if_neg hb).trans (if_neg fun h => hb (hmap _ _ _ h)).symm
    · intro x y p t
      simp [φ, Set.boolIndicator]
  have hcont : Continuous (lift F true φ hφ) :=
    continuous_lift F true φ hφ fun x _ _ =>
      ((continuous_boolIndicator_iff_isClopen _).2 (hpt x)).comp continuous_snd
  have h := PreconnectedSpace.constant (Y := Bool) inferInstance hcont
    (x := (Hocolim F).pt) (y := mk F (Quiver.Path.nil : Quiver.Path x x) (fun j => j.elim0) a)
  rw [lift_base, lift_mk] at h
  simp [φ, Set.boolIndicator, ha] at h

end Hocolim

end HomotopyCoherentDiagram
