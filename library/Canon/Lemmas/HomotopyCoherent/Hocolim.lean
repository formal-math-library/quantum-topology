/-
First properties of the homotopy colimit of a homotopy coherent diagram.
-/
import Canon.HomotopyCoherent.Hocolim
import Canon.Lemmas.HomotopyCoherent.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Lemmas on homotopy colimits of homotopy coherent diagrams

The identifications of the homotopy colimit as equalities between its points, the continuity
of the maps from the pieces `[0, 1]^n × F x₀`, and the maps out of the homotopy colimit that
are induced by functions on the pieces.

## Main results

* `HomotopyCoherentDiagram.Hocolim.mk_base`, `mk_id_first`, `mk_id_later`, `mk_zero`, `mk_one`,
  `mk_one_last`: the six identifications.
* `HomotopyCoherentDiagram.Hocolim.continuous_mk`: the map of a piece into the homotopy
  colimit is continuous.
* `HomotopyCoherentDiagram.Hocolim.lift`: the map out of the homotopy colimit given by a
  point and a family of functions on the pieces that respect the identifications;
  `continuous_lift`: it is continuous if the functions are.
* `HomotopyCoherentDiagram.Hocolim.induction_on`: every point is the base point or a point
  of a piece.
-/

universe v u w w'

open CategoryTheory

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

/-- The points over a base point are the base point of the homotopy colimit. -/
theorem mk_base {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) :
    mk F p t (pt x) = (Hocolim F).pt :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, p, t, rfl, rfl⟩)))))

/-- An identity in first place may be removed, together with the first parameter. -/
theorem mk_id_first {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    mk F ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j) a = mk F q (fun j => skip 0 t j) a :=
  Quot.sound (Or.inl ⟨x, y, q, t, a, rfl, rfl⟩)

/-- An identity after a morphism may be removed; the two parameters next to it are
multiplied. -/
theorem mk_id_later {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : X w) :
    mk F ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j) a =
      mk F ((p.cons f).comp q) (fun j => merge p.length t j) a :=
  Quot.sound (Or.inr (Or.inl ⟨w, x, y, z, p, f, q, t, a, rfl, rfl⟩))

/-- Where the parameter of a morphism is `0`, the sequence up to that morphism is applied to
the point. -/
theorem mk_zero {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : X w) (ht : t p.length = 0) :
    mk F ((p.cons f).comp q) (fun j => t j) a =
      mk F q (fun j => t (p.length + 1 + j)) (F.map (p.cons f) (fun j => t j, a)) :=
  Quot.sound (Or.inr (Or.inr (Or.inl ⟨w, x, y, z, p, f, q, t, a, ht, rfl, rfl⟩)))

/-- Where the parameter of a morphism is `1` and another morphism follows, the two may be
composed. -/
theorem mk_one {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (a : X w) (ht : t p.length = 1) :
    mk F ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) a =
      mk F ((p.cons (f ≫ g)).comp q) (fun j => skip p.length t j) a :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, x, y, z, z', p, f, g, q, t, a, ht, rfl, rfl⟩))))

/-- Where the parameter of the last morphism is `1`, that morphism may be removed. -/
theorem mk_one_last {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) (t : ℕ → unitInterval)
    (a : X x) (ht : t p.length = 1) :
    mk F (p.cons f) (fun j => t j) a = mk F p (fun j => t j) a :=
  Quot.sound (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, p, f, t, a, ht, rfl, rfl⟩)))))

/-- Every point of the homotopy colimit is the base point or a point of a piece. -/
theorem induction_on {motive : (Hocolim F).right → Prop} (z : (Hocolim F).right)
    (base : motive (Hocolim F).pt)
    (mk : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x),
      motive (mk F p t a)) : motive z := by
  refine Quot.ind (β := motive) (fun c => ?_) z
  rcases c with u | ⟨⟨x, y, p⟩, t, a⟩
  · exact base
  · exact mk p t a

/-- The map of a piece `[0, 1]^n × F x₀` into the homotopy colimit is continuous. -/
theorem continuous_mk {x y : C} (p : Quiver.Path x y) :
    Continuous fun q : (Fin p.length → unitInterval) × X x => mk F p q.1 q.2 := by
  have h1 : Continuous fun q : (Fin p.length → unitInterval) × X x =>
      (Sum.inr ⟨⟨x, y, p⟩, q⟩ : HocolimCells X) :=
    continuous_inr.comp (continuous_sigmaMk (σ := fun s : (Σ (x : C) (y : C), Quiver.Path x y) =>
      (Fin s.2.2.length → unitInterval) × X s.1) (i := ⟨x, y, p⟩))
  exact continuous_quot_mk.comp h1

/-- The inclusion of the space of an object into the homotopy colimit is continuous. -/
theorem continuous_mk_nil (x : C) :
    Continuous fun a : X x => mk F (Quiver.Path.nil : Quiver.Path x x) (fun j => j.elim0) a :=
  (continuous_mk F (Quiver.Path.nil : Quiver.Path x x)).comp
    (continuous_const.prodMk continuous_id)

variable {Z : Type w'}

/-- The function on the disjoint union given by a point and a family of functions on the
pieces. -/
def cellsLift (z₀ : Z)
    (φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z) :
    HocolimCells X → Z :=
  Sum.elim (fun _ => z₀) fun c => φ c.1.2.2 c.2.1 c.2.2

omit [∀ c, TopologicalSpace (X c)] in
/-- The value of the function on the disjoint union at a point of a piece. -/
theorem cellsLift_cell (z₀ : Z)
    (φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z)
    {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x) :
    cellsLift z₀ φ (hocolimCell p t a) = φ p t a :=
  rfl

/-- A point and a family of functions on the pieces give a function on the disjoint union
that respects the identifications, if the family respects each of the six kinds of
identification. -/
theorem cellsLift_eq_of_hocolimRel (z₀ : Z)
    (φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z)
    (id_first : ∀ {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x),
      φ ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j) a = φ q (fun j => skip 0 t j) a)
    (id_later : ∀ {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
      (t : ℕ → unitInterval) (a : X w),
      φ ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j) a =
        φ ((p.cons f).comp q) (fun j => merge p.length t j) a)
    (zero : ∀ {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
      (t : ℕ → unitInterval) (a : X w), t p.length = 0 →
      φ ((p.cons f).comp q) (fun j => t j) a =
        φ q (fun j => t (p.length + 1 + j)) (F.map (p.cons f) (fun j => t j, a)))
    (one : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (t : ℕ → unitInterval) (a : X w), t p.length = 1 →
      φ ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) a =
        φ ((p.cons (f ≫ g)).comp q) (fun j => skip p.length t j) a)
    (one_last : ∀ {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) (t : ℕ → unitInterval)
      (a : X x), t p.length = 1 → φ (p.cons f) (fun j => t j) a = φ p (fun j => t j) a)
    (base : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval),
      φ p t (pt x) = z₀) :
    ∀ c c', HocolimRel F c c' → cellsLift z₀ φ c = cellsLift z₀ φ c' := by
  rintro c c' (⟨x, y, q, t, a, rfl, rfl⟩ | ⟨w, x, y, z, p, f, q, t, a, rfl, rfl⟩ |
    ⟨w, x, y, z, p, f, q, t, a, ht, rfl, rfl⟩ | ⟨w, x, y, z, z', p, f, g, q, t, a, ht, rfl, rfl⟩ |
    ⟨x, y, z, p, f, t, a, ht, rfl, rfl⟩ | ⟨x, y, p, t, rfl, rfl⟩)
  · exact id_first q t a
  · exact id_later p f q t a
  · exact zero p f q t a ht
  · exact one p f g q t a ht
  · exact one_last p f t a ht
  · exact base p t

/-- The map out of the homotopy colimit that sends the base point to `z₀` and the point
`(fₙ, …, f₁; t₁, …, tₙ; a)` to `φ p t a`, for a family `φ` of functions on the pieces that
respects the six identifications. -/
def lift (z₀ : Z)
    (φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z)
    (hφ : ∀ c c', HocolimRel F c c' → cellsLift z₀ φ c = cellsLift z₀ φ c') :
    (Hocolim F).right → Z :=
  Quot.lift (cellsLift z₀ φ) hφ

/-- The induced map sends the base point to the given point. -/
theorem lift_base (z₀ : Z)
    (φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z)
    (hφ : ∀ c c', HocolimRel F c c' → cellsLift z₀ φ c = cellsLift z₀ φ c') :
    lift F z₀ φ hφ (Hocolim F).pt = z₀ :=
  rfl

/-- The induced map on a point of a piece is the function on that piece. -/
theorem lift_mk (z₀ : Z)
    (φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z)
    (hφ : ∀ c c', HocolimRel F c c' → cellsLift z₀ φ c = cellsLift z₀ φ c')
    {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x) :
    lift F z₀ φ hφ (mk F p t a) = φ p t a :=
  rfl

/-- The induced map out of the homotopy colimit is continuous if the functions on the pieces
are continuous. -/
theorem continuous_lift [TopologicalSpace Z] (z₀ : Z)
    (φ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), (Fin p.length → unitInterval) → X x → Z)
    (hφ : ∀ c c', HocolimRel F c c' → cellsLift z₀ φ c = cellsLift z₀ φ c')
    (hc : ∀ ⦃x y : C⦄ (p : Quiver.Path x y),
      Continuous fun q : (Fin p.length → unitInterval) × X x => φ p q.1 q.2) :
    Continuous (lift F z₀ φ hφ) := by
  refine continuous_quot_lift _ (continuous_const.sumElim (continuous_sigma fun s => ?_))
  obtain ⟨x, y, p⟩ := s
  exact hc p

/-- A map out of the homotopy colimit is determined by its values at the base point and on
the pieces. -/
theorem ext_map {g h : (Hocolim F).right → Z} (hbase : g (Hocolim F).pt = h (Hocolim F).pt)
    (hmk : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x),
      g (mk F p t a) = h (mk F p t a)) : g = h :=
  funext fun z => induction_on F (motive := fun z => g z = h z) z hbase hmk

/-- A map out of the homotopy colimit is continuous if its composites with the maps of the
pieces are. -/
theorem continuous_of_comp_mk [TopologicalSpace Z] {g : (Hocolim F).right → Z}
    (hc : ∀ {x y : C} (p : Quiver.Path x y),
      Continuous fun q : (Fin p.length → unitInterval) × X x => g (mk F p q.1 q.2)) :
    Continuous g := by
  refine (isQuotientMap_quot_mk (r := HocolimRel F)).continuous_iff.2 ?_
  refine continuous_sum_dom.2 ⟨continuous_of_discreteTopology, continuous_sigma fun s => ?_⟩
  obtain ⟨x, y, p⟩ := s
  exact hc p

end Hocolim

end HomotopyCoherentDiagram
