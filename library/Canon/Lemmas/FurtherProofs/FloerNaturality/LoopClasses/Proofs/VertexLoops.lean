/-
The action of parities on a transitive system of complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.NaturalLoops

/-!
# Parities act on transitive systems

The complexes of all circles that are related to two given families are a transitive system.  A
parity of the windings of closed curves acts on all of them, the actions correspond to each other,
and they commute with the morphisms of exchanges.

## Main definitions

* `FurtherProofs.FloerNaturality.CircleVertex.loop`: the action.

## Main results

* `FurtherProofs.FloerNaturality.loop_comp_vertexIso`: the actions correspond to each other.
* `FurtherProofs.FloerNaturality.loop_comp_exchangeHom`: exchanges.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {S S' : TupleSystem E} (μ : (H1 E.Surface →ₗ[ℤ] ℤ) →+ ZMod 2)

section Edges

variable {a b c : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hc : IsDiagramFamily E c} {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
  {hbc : CurveFamily.Crosses b c} {Z : MarkedSurface E.Surface} {hk : E.k = 1}

/-- Changes of the upper circles commute with the action of a parity. -/
theorem loopHom_comp_upperHom (h : IsSided m f S ![a, b, c] {0} {1, 2}) {hS hS'}
    (r : CirclePath S ha hb hab Z) (q : CirclePath S ha hc hac Z) :
    loopHom (D := withCircles ha hb hab) μ m f hk hS r ≫ upperHom h r q =
      upperHom h r q ≫ loopHom (D := withCircles ha hc hac) μ m f hk hS' q :=
  (h.choose_spec.isTopCorner (l := 2) (by simp) (show (1 : Fin 3) ≠ 2 by decide) (i := 0) (by simp)
    (by simp)).loopHom_comp (M := h.choose.multi) (hij := by decide) (hil := by decide) rfl rfl
      (isRuleHom_upperMaps h.choose (i := 0) (j := 1) (l := 2) (hjl := by decide) h) μ r q

/-- Changes of the lower circles commute with the action of a parity. -/
theorem loopHom_comp_lowerHom (h : IsSided m f S ![a, b, c] {0, 1} {2}) {hS hS'}
    (r : CirclePath S hb hc hbc Z) (q : CirclePath S ha hc hac Z) :
    loopHom (D := withCircles hb hc hbc) μ m f hk hS r ≫ lowerHom h r q =
      lowerHom h r q ≫ loopHom (D := withCircles ha hc hac) μ m f hk hS' q :=
  (h.choose_spec.isLowCorner (i := 0) (j := 1) (l := 2) (by simp) (by simp) (by simp)
    (by decide)).loopHom_comp (M := h.choose.multi) (hjl := by decide) (hil := by decide)
      (isRuleHom_lowerMaps h.choose (i := 0) (j := 1) (l := 2) (hij := by decide) h) μ r q

/-- Exchanges commute with the action of a parity. -/
theorem loopHom_comp_turnHom (h : IsExchanged m f S S' ![a, b, c] ![0, 1, 2]) {hS hS'}
    (r : CirclePath S ha hb hab Z) (q : CirclePath S' ha hc hac Z) :
    loopHom (D := withCircles ha hb hab) μ m f hk hS r ≫ turnHom h r q =
      turnHom h r q ≫ loopHom (D := withCircles ha hc hac) μ m f hk hS' q := by
  obtain ⟨hm, G, h₁, h₂, H⟩ := id h
  exact (H.corner 0 rfl 1 rfl 2 rfl (by decide)).loopHom_comp (M := hm.multi) (hij := by decide)
    (hil := by decide) (h₁ 0 1 rfl rfl) (h₂ 0 2 rfl rfl)
    (isRuleHom_turnMaps hm (i := 0) (j := 1) (l := 2) (hjl := by decide) h) μ r q

end Edges

variable {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ b₀' : CircleFamily E}

/-- The action of a parity on the complex of a vertex. -/
def CircleVertex.loop (hQ : IsSidedClass m S Q) (v : CircleVertex m f S Q a₀ b₀) :
    v.complex ⟶ v.complex :=
  loopHom (D := withCircles v.isLower v.isUpper v.crosses) μ m f
    (hQ.isSided v.isSetting).choose_spec.one
    ((hQ.isSided v.isSetting).choose_spec.isDiscSetting (i := 0) (j := 1) rfl rfl (by decide))
    v.path

section Laws

variable {μ} {hQ : IsSidedClass m S Q} (v : CircleVertex m f S Q a₀ b₀)

/-- The square of the action is zero. -/
theorem CircleVertex.loop_comp_self : v.loop μ hQ ≫ v.loop μ hQ = 0 :=
  loopHom_comp_self (D := withCircles v.isLower v.isUpper v.crosses) m f _ _ v.path

/-- The action is additive in the parity. -/
theorem CircleVertex.loop_add (ν : (H1 E.Surface →ₗ[ℤ] ℤ) →+ ZMod 2) :
    v.loop (μ + ν) hQ = v.loop μ hQ + v.loop ν hQ :=
  loopHom_add (D := withCircles v.isLower v.isUpper v.crosses) m f _ _ v.path

/-- A parity that is zero on the common windings of both families acts by zero. -/
theorem CircleVertex.loop_eq_zero (h : ∀ L ∈ windingSpan (range (range ∘ v.lower)) ⊓
    windingSpan (range (range ∘ v.upper)), μ L = 0) : v.loop μ hQ = 0 :=
  loopHom_eq_zero (D := withCircles v.isLower v.isUpper v.crosses) m f _ _ v.path h

end Laws

/-- **The actions of a parity** on the complexes of a transitive system correspond to each other. -/
theorem loop_comp_vertexIso (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (v v' : CircleVertex m f S Q a₀ b₀) :
    v.loop μ hQ ≫ (vertexIso hQ hR v v').hom = (vertexIso hQ hR v v').hom ≫ v'.loop μ hQ := by
  refine IsEdgeRelation.vertexIso hQ hR (P := fun v v' g => v.loop μ hQ ≫ g = g ≫ v'.loop μ hQ)
    ?_ v v'
  exact
    { upper := fun v _ _ _ _ _ q h _ => loopHom_comp_upperHom μ h v.path q
      lower := fun v _ _ _ _ _ q h _ => loopHom_comp_lowerHom μ h v.path q
      transport := fun v _ q _ hS hord _ => loopHom_comp_transport
        (D := withCircles v.isLower v.isUpper v.crosses) μ hS hord v.path q
      comp := fun h h' => comp_comp_comm h h'
      inv := fun {v v' g} h => by
        rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc] }

section Exchange

variable {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
  (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)

/-- **The morphisms of exchanges** commute with the actions of a parity. -/
theorem loop_comp_exchangeHom (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀') :
    v.loop μ hX.isSided_fst ≫ exchangeHom hX v w =
      exchangeHom hX v w ≫ w.loop μ hX.isSided_snd := by
  refine comp_comp_comm (loop_comp_vertexIso μ hX.isSided_fst hX.references_fst v _)
    (comp_comp_comm ?_ (loop_comp_vertexIso μ hX.isSided_snd hX.references_snd _ w))
  exact loopHom_comp_turnHom μ _ _ _

end Exchange

end FurtherProofs.FloerNaturality
