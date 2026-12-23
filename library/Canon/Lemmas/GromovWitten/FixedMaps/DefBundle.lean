/-
The bundles of the deformations and the automorphisms of the domains of fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundle

/-!
# The domains of fixed stable maps

The fixed stable maps with a numbered graph are given by the curves at its vertices.  The torus
moves a deformation of the domain of such a map if this smooths a node at which a cover ends.  It
moves an infinitesimal automorphism of the domain if this moves an end of a cover that is neither a
node nor a marked point.

## Main definitions

* `GromovWitten.FixedMaps.endWeight`: the weights of the tangent lines at the ends of covers.
* `GromovWitten.FixedMaps.defBundle`: the bundle of the deformations that the torus moves.
* `GromovWitten.FixedMaps.autBundle`: that of the infinitesimal automorphisms that it moves.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The ends of covers at a vertex. -/
def coverEnds (v : Fin a ⊕ Fin b) : Finset (Fin e × Bool) :=
  {s | slotVertex Γ m (.inl s) = v}

/-- The ends of covers that are attached to a curve. -/
abbrev CurveEnd : Type :=
  {s : Fin e × Bool // ¬ IsPoint Γ m (slotVertex Γ m (.inl s))}

/-- The points at which two covers meet. -/
abbrev DoublePoint : Type :=
  {v : Fin a ⊕ Fin b // IsPoint Γ m v ∧ (coverEnds Γ m v).card = 2}

/-- The ends of covers that are neither nodes nor marked points. -/
abbrev FreeEnd : Type :=
  {s : Fin e × Bool // IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
    (slots Γ m (slotVertex Γ m (.inl s))).length = 1}

/-- The weight of the torus on the tangent line at the end of a cover, if `t` is that on the tangent
line of the sphere at `0`. -/
def endWeight (t : ℂ) (s : Fin e × Bool) : ℂ :=
  (if s.2 then -t else t) / (Γ.degree s.1 : ℕ)

variable {Γ m}

/-- The marked point of the curve of a vertex to which the end of a cover is attached. -/
def endMark (s : CurveEnd Γ m) : Fin (numPoints Γ m (slotVertex Γ m (.inl s.1))) :=
  ⟨(exists_getElem?_slots (Γ := Γ) (m := m) (.inl s.1)).choose, by
    rw [numPoints, if_neg s.2]
    exact (exists_getElem?_slots _).choose_spec.1⟩

/-- It has the number of the end among the ends and marked points there. -/
theorem getElem?_endMark (s : CurveEnd Γ m) :
    (slots Γ m (slotVertex Γ m (.inl s.1)))[(endMark s : ℕ)]? = some (.inl s.1) :=
  (exists_getElem?_slots (Γ := Γ) (m := m) (.inl s.1)).choose_spec.2

variable (Γ m)

/-- The **bundle of the deformations of the domains that the torus moves**.  A node of a cover with
the curve of a vertex is smoothed in the tensor product of the tangent line of the curve with that
of the cover, which is constant, and a node of two covers in a constant line. -/
def defBundle (t : ℂ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .sum (.pi fun s : CurveEnd Γ m => .single _ (tangentBundle (endMark s)) (endWeight Γ t s.1))
    (.pi fun v : DoublePoint Γ m => .line v.1 (∑ s ∈ coverEnds Γ m v, endWeight Γ t s))

/-- The **bundle of the infinitesimal automorphisms of the domains that the torus moves**: the
tangent lines at the ends of covers that are neither nodes nor marked points. -/
def autBundle (t : ℂ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .pi fun s : FreeEnd Γ m => .line (slotVertex Γ m (.inl s.1)) (endWeight Γ t s.1)

end GromovWitten.FixedMaps
