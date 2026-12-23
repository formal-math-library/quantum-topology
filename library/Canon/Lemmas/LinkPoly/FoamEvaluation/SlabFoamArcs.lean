/-
The arcs along which the circles of a slab foam run.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamCompare

/-!
# Arcs of coloured slab foams

The circles of two pigments in a coloured slab foam are described by a relation on the points of
the slab, its arcs.  The arcs of a stack are those of the two foams, squeezed.  So the comparison of
the weights of two slab foams, however many steps they are stacked from, is a question about two
relations: at the planes at most one arc ends at a point, the arcs reach the planes, and moves
that fix the planes carry each relation into paths of the other.

* `GlFoam.SlabFoam.HasArcs`: the circle sides run along the arcs.
* `GlFoam.SlabFoam.HasArcs.stack`: the arcs of a stack.
* `GlFoam.SlabFoam.IsArcExchange`: two relations carried into one another.
* `GlFoam.SlabFoam.colourMatrix_eq_of_arcs`: the comparison.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {N : ℕ}

/-- The circle sides of `i` and `j` of a coloured slab foam run along the arcs `R`. -/
def HasArcs {Γ Γ' : PlaneWeb} {W : SlabFoam Γ Γ'} (y : Colouring N W.toFoam) (i j : Fin N)
    (R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop) : Prop :=
  (∀ u, y.IsCircleSide i j u → ∃ a b, R a b ∧ edge W.vertex u = s(a, b)) ∧
  ∀ a b, R a b → ∃ u, y.IsCircleSide i j u ∧ edge W.vertex u = s(a, b)

/-- The arcs of a stack: those of the two parts, squeezed. -/
def StackArc (R R' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop) (a b : (ℝ × ℝ) × ℝ) : Prop :=
  Relation.Map R lowerHalf lowerHalf a b ∨ Relation.Map R' upperHalf upperHalf a b

variable {Γ Γ₁ Γ' : PlaneWeb} {i j : Fin N} {R R' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}

/-- Arcs join their ends in the graph of circles. -/
theorem HasArcs.reachable {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam} (hy : HasArcs y i j R)
    {a b : (ℝ × ℝ) × ℝ} (h : Relation.EqvGen R a b) : (y.circleGraph i j).Reachable a b := by
  induction h with
  | rel a b h =>
    obtain ⟨u, hu, he⟩ := hy.2 a b h
    have hadj := (y.circleGraph_adj hu).reachable
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hadj, hadj.symm]
  | refl a => exact SimpleGraph.Reachable.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The arcs of a stack. -/
theorem HasArcs.stack (W : SlabFoam Γ Γ₁) (W' : SlabFoam Γ₁ Γ')
    (c : Colouring N (W.stack W').toFoam) (h₁ : HasArcs (W.lowerColouring W' c) i j R)
    (h₂ : HasArcs (W.upperColouring W' c) i j R') : HasArcs c i j (StackArc R R') := by
  refine ⟨fun s hs => ?_, fun a b hab => ?_⟩
  · rcases W.stackSide_cases W' s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨a, b, hab, he⟩ := h₁.1 u ((circleSide_lowerSide W W' c i j u).1.1 hs)
      refine ⟨_, _, Or.inl ⟨a, b, hab, rfl, rfl⟩, (edge_lowerSide W W' u).trans ?_⟩
      rw [he, Sym2.map_mk]
    · obtain ⟨a, b, hab, he⟩ := h₂.1 u ((circleSide_upperSide W W' c i j u).1.1 hs)
      refine ⟨_, _, Or.inr ⟨a, b, hab, rfl, rfl⟩, (edge_upperSide W W' u).trans ?_⟩
      rw [he, Sym2.map_mk]
  · rcases hab with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
    · obtain ⟨u, hu, he⟩ := h₁.2 a b hab
      refine ⟨_, (circleSide_lowerSide W W' c i j u).1.2 hu,
        (edge_lowerSide W W' u).trans ?_⟩
      rw [he, Sym2.map_mk]
    · obtain ⟨u, hu, he⟩ := h₂.2 a b hab
      refine ⟨_, (circleSide_upperSide W W' c i j u).1.2 hu,
        (edge_upperSide W W' u).trans ?_⟩
      rw [he, Sym2.map_mk]

/-- Two relations of arcs: at a point of the planes at most one arc of either ends, their paths
reach the planes, and the moves carry each into paths of the other. -/
structure IsArcExchange (R R' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop)
    (f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) : Prop where
  /-- One arc of the first ends at a point of the planes. -/
  unique : ∀ a b a' b' v, R a b → R a' b' → (v.2 ≤ 0 ∨ 1 ≤ v.2) → (v = a ∨ v = b) →
    (v = a' ∨ v = b') → a = a' ∧ b = b'
  /-- One arc of the second ends at a point of the planes. -/
  unique' : ∀ a b a' b' v, R' a b → R' a' b' → (v.2 ≤ 0 ∨ 1 ≤ v.2) → (v = a ∨ v = b) →
    (v = a' ∨ v = b') → a = a' ∧ b = b'
  /-- The paths of the first reach the planes. -/
  exit : ∀ a b, R a b → ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ Relation.EqvGen R a w
  /-- The paths of the second reach the planes. -/
  exit' : ∀ a b, R' a b → ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ Relation.EqvGen R' a w
  /-- The first move carries the first into the second. -/
  carry : ∀ a b, R a b → Relation.EqvGen R' (f a) (f b)
  /-- The second move carries the second into the first. -/
  carry' : ∀ a b, R' a b → Relation.EqvGen R (g a) (g b)

/-- **Comparison by arcs.**  Slab foams whose colourings correspond with the same ends, numerators
and Euler characteristics, and with exchangeable arcs, have the same colour matrix. -/
theorem colourMatrix_eq_of_arcs {S S' : SlabFoam Γ Γ'}
    (σ : Colouring N S.toFoam ≃ Colouring N S'.toFoam)
    (hb : ∀ c, S'.bottomPigments (σ c) = S.bottomPigments c)
    (ht : ∀ c, S'.topPigments (σ c) = S.topPigments c)
    (hnum : ∀ c, S'.numerator (σ c) = S.numerator c)
    (hmono : ∀ c i, eulerChar S'.vertex ((σ c).monochrome i) =
      eulerChar S.vertex (c.monochrome i))
    (hbi : ∀ c i j, eulerChar S'.vertex ((σ c).bichrome i j) =
      eulerChar S.vertex (c.bichrome i j))
    (f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
    (hf : ∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → f v = v) (hg : ∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → g v = v)
    (harcs : ∀ c i j, ∃ R R',
      HasArcs c i j R ∧ HasArcs (σ c) i j R' ∧ IsArcExchange R R' f g) :
    colourMatrix N S = colourMatrix N S' := by
  have reach : ∀ {T : SlabFoam Γ Γ'} {c : Colouring N T.toFoam} {i j : Fin N}
      {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}, HasArcs c i j R →
      (∀ a b, R a b → ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ Relation.EqvGen R a w) →
      ∀ u, c.IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ,
        (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ (c.circleGraph i j).Reachable (tail T.vertex u) w := by
    intro T c i j R hR hexit u hu
    obtain ⟨a, b, hab, he⟩ := hR.1 u hu
    obtain ⟨w, hw, hr⟩ := hexit a b hab
    refine ⟨w, hw, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    exacts [hR.reachable hr,
      ((hR.reachable (.rel a b hab)).symm).trans (hR.reachable hr)]
  have carry : ∀ {T T' : SlabFoam Γ Γ'} {c : Colouring N T.toFoam} {c' : Colouring N T'.toFoam}
      {i j : Fin N} {R R' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}
      {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}, HasArcs c i j R → HasArcs c' i j R' →
      (∀ a b, R a b → Relation.EqvGen R' (f a) (f b)) → ∀ u, c.IsCircleSide i j u →
        (c'.circleGraph i j).Reachable (f (tail T.vertex u)) (f (head T.vertex u)) := by
    intro T T' c c' i j R R' f hR hR' hcarry u hu
    obtain ⟨a, b, hab, he⟩ := hR.1 u hu
    have k := hR'.reachable (hcarry a b hab)
    rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    exacts [k, k.symm]
  have uniq : ∀ {T : SlabFoam Γ Γ'} {c : Colouring N T.toFoam} {i j : Fin N}
      {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}, HasArcs c i j R →
      (∀ a b a' b' v, R a b → R a' b' → (v.2 ≤ 0 ∨ 1 ≤ v.2) → (v = a ∨ v = b) →
        (v = a' ∨ v = b') → a = a' ∧ b = b') →
      ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → ∀ u u', c.IsCircleSide i j u →
        c.IsCircleSide i j u' → v ∈ edge T.vertex u → v ∈ edge T.vertex u' →
          edge T.vertex u = edge T.vertex u' := by
    intro T c i j R hR huniq v hv u u' hu hu' hm hm'
    obtain ⟨a, b, hab, he⟩ := hR.1 u hu
    obtain ⟨a', b', hab', he'⟩ := hR.1 u' hu'
    rw [he] at hm ⊢
    rw [he'] at hm' ⊢
    obtain ⟨rfl, rfl⟩ :=
      huniq a b a' b' v hab hab' hv (Sym2.mem_iff.1 hm) (Sym2.mem_iff.1 hm')
    rfl
  refine colourMatrix_eq_of_maps σ hb ht hnum hmono hbi (fun _ _ _ => f) (fun _ _ _ => g)
    (fun _ _ _ => hf) (fun _ _ _ => hg) (fun c i j => ?_)
    (fun c i j => ?_) (fun c i j => ?_) (fun c i j => ?_) (fun c i j => ?_) (fun c i j => ?_) <;>
    obtain ⟨R, R', hR, hR', hx⟩ := harcs c i j
  exacts [uniq hR hx.unique, uniq hR' hx.unique', reach hR hx.exit, reach hR' hx.exit',
    carry hR hR' hx.carry, carry hR' hR hx.carry']

end SlabFoam

end GlFoam
