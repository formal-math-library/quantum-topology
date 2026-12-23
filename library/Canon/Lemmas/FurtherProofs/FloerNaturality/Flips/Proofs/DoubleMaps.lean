/-
The maps from the boundary of the complement of a lens to the surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensCores
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side

/-!
# The maps of the double

The boundary of the complement of a lens is the double of a part of the surface: above every high
point there are a point of the lower face and one of the upper face. One map to the surface goes
along the orbits, another one collapses one of the faces. Which face it is depends on the side of
the surface from which the lens is seen.

## Main definitions

* `FurtherProofs.FloerNaturality.SideReading.Lens.IsCollapse`: the maps for the side;
* `FurtherProofs.FloerNaturality.SideReading.Lens.IsUpperCollapse`: the maps for the other side;
* `FurtherProofs.FloerNaturality.SideReading.Lens.IsUpperCopy`, `IsLowerCopy`: circles on the
  faces.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis FundamentalGroup FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The two points where a fold has a given value. -/
theorem IsFold.eq_neg_or {a : ℝ → ℝ} (ha : IsFold a) {u h : ℝ} (hh : -1 / 2 ≤ h)
    (h0 : a u + h = 0) : u = -h ∨ u = 2 + h := by
  have h1 : a (-h) = -h := ha.apply_of_le _ (by linarith)
  have h2 : -h ∈ Iic (1 : ℝ) := by
    show -h ≤ 1
    linarith
  rcases le_total u 1 with hu | hu
  · exact Or.inl (ha.strictMonoOn.injOn hu h2 (by rw [h1]; linarith))
  · refine Or.inr ?_
    have h3 : (2 - u) ∈ Iic (1 : ℝ) := by
      show 2 - u ≤ 1
      linarith
    have h4 := ha.strictMonoOn.injOn h3 h2 (by rw [ha.apply_two_sub, h1]; linarith)
    linarith

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

namespace SideReading.Lens

/-- The boundary of the complement of a lens has two points over a high point of the surface. -/
theorem eq_zero_or_eq (L : R.Lens V) {y : R.surface L.side} {x : R.surface V} {t : ℝ}
    (hx : -1 / 2 ≤ L.height x) (h : R.incl L.side y = L.flow t (R.incl V x)) :
    t = 0 ∨ t = 2 + 2 * L.height x := by
  obtain ⟨x', t', -, h0, h1⟩ := L.range_incl_side.le (mem_range_self y)
  obtain ⟨rfl, rfl⟩ := L.eq_of_flow_eq (h1.trans h)
  rcases L.isFold.eq_neg_or hx h0 with h2 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The map `q` of the boundary of the complement of a lens goes along the orbits, and `p` is `q` on
the lower face of the lens, constant on the upper one, and keeps the hole. -/
structure IsCollapse (L : R.Lens V) (p q : C(R.surface L.side, R.surface V)) : Prop where
  exists_flow_eq : ∀ y, ∃ t ∈ Icc (-4 : ℝ) 4, R.incl L.side y = L.flow t (R.incl V (q y))
  lower : ∀ y, -1 / 2 ≤ L.height (q y) → R.incl L.side y = R.incl V (q y) → p y = q y
  upper : ∀ y, -1 / 2 ≤ L.height (q y) → R.incl L.side y ≠ R.incl V (q y) → p y = L.centre
  hole : ∀ y, L.height (q y) ≤ -1 / 2 → L.height (p y) ≤ -1 / 2

/-- The circle `γ'` is the copy of `γ` on the upper face of the lens. -/
def IsUpperCopy (L : R.Lens V) (γ : SimpleClosedCurve (𝓡 2) (R.surface V))
    (γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)) : Prop :=
  (∀ t, 0 < L.height (γ t)) ∧
    ∀ t, R.incl L.side (γ' t) = L.flow (2 + 2 * L.height (γ t)) (R.incl V (γ t))

/-- The circle `γ'` is the copy of `γ` on the lower face of the lens, and `γ` is above the height
`c`. -/
def IsLowerCopy (L : R.Lens V) (c : ℝ) (σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V)
    (γ : SimpleClosedCurve (𝓡 2) (R.surface (otherSide V)))
    (γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)) : Prop :=
  (∀ t, c < L.height (σ (γ t))) ∧ ∀ t, R.incl L.side (γ' t) = R.incl V (σ (γ t))

/-- The maps `p` and `q` of the double to the surface, read on the other side. Above the height `c`
the map `q` goes along the orbits, and `p` is `q` on the upper face and constant on the lower one.
The part below `c` is kept. -/
structure IsUpperCollapse (L : R.Lens V) (c : ℝ)
    (σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V)
    (p q : C(R.surface L.side, R.surface (otherSide V))) : Prop where
  map_point : p (R.surface L.side).point = (R.surface (otherSide V)).point ∧
    q (R.surface L.side).point = (R.surface (otherSide V)).point
  apply_eq : ∀ y x t, c < L.height x → R.incl L.side y = L.flow t (R.incl V x) → σ (q y) = x
  upper : ∀ y x, c < L.height x → R.incl L.side y = L.flow (2 + 2 * L.height x) (R.incl V x) →
    σ (p y) = x
  lower : ∀ y x, c < L.height x → R.incl L.side y = R.incl V x → σ (p y) = L.centre
  le : ∀ y x t, L.height x ≤ c → R.incl L.side y = L.flow t (R.incl V x) →
    L.height (σ (p y)) ≤ c ∧ L.height (σ (q y)) ≤ c

variable {L : R.Lens V} {p q : C(R.surface L.side, R.surface V)}

/-- The maps preserve the basepoint. -/
theorem IsCollapse.map_point (h : L.IsCollapse p q) :
    p (R.surface L.side).point = (R.surface V).point ∧
      q (R.surface L.side).point = (R.surface V).point := by
  obtain ⟨t, -, ht⟩ := h.exists_flow_eq (R.surface L.side).point
  rw [R.incl_point, ← R.incl_point V] at ht
  have h0 : R.incl V (R.surface V).point = L.flow 0 (R.incl V (R.surface V).point) :=
    (L.isCollared.isFlowOf.map_zero _).symm
  have hq := (L.eq_of_flow_eq (h0.symm.trans ht)).2.symm
  refine ⟨(h.lower _ ?_ ?_).trans hq, hq⟩
  · rw [hq, L.isLensHeight.apply_point]
    norm_num
  · rw [hq, R.incl_point, R.incl_point]

/-- The loops of the double, seen in the surface and in the handlebody above it. -/
def IsCollapse.loops (h : L.IsCollapse p q) [(T.upper (R.pair V)).Normal] :
    FundamentalGroup (R.surface L.side) (R.surface L.side).point →*
      FundamentalGroup (R.surface V) (R.surface V).point ×
        (FundamentalGroup (R.surface V) (R.surface V).point ⧸ T.upper (R.pair V)) :=
  (mapOfEq p h.map_point.1).prod
    ((QuotientGroup.mk' (T.upper (R.pair V))).comp (mapOfEq q h.map_point.2))

/-- The loops of the double, seen in the surface from the other side and in the handlebody above
it. -/
def IsUpperCollapse.loops {c : ℝ} {σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V}
    {p q : C(R.surface L.side, R.surface (otherSide V))} (h : L.IsUpperCollapse c σ p q)
    [(T.upper (R.pair (otherSide V))).Normal] :
    FundamentalGroup (R.surface L.side) (R.surface L.side).point →*
      FundamentalGroup (R.surface (otherSide V)) (R.surface (otherSide V)).point ×
        (FundamentalGroup (R.surface (otherSide V)) (R.surface (otherSide V)).point ⧸
          T.upper (R.pair (otherSide V))) :=
  (mapOfEq p h.map_point.1).prod
    ((QuotientGroup.mk' (T.upper (R.pair (otherSide V)))).comp (mapOfEq q h.map_point.2))

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
