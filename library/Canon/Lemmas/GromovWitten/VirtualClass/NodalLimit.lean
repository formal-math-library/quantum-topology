/-
Polar maps near a given one.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarMap
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin

/-!
# Limits of polar maps

A nodal curve is nearly within nodal data when an almost conformal embedding of the data without
discs round the special points leaves out a neck for each node and a disc for each marked point; the
notion is that for stable curves.  A polar map with roots is near another one when its curve is so
and the embedding is exact on the discs of the roots.

## Main definitions

* `StableMappingClass.Moduli.NodalCurve.IsNearlyWithinBy`: nodal curves nearly within nodal data.
* `GromovWitten.PolarMap.IsNearBy`: polar maps near a polar map.
* `GromovWitten.PolarMap.IsLimit`: limits of polar maps.

## Main results

* `StableMappingClass.Moduli.isNearlyWithinBy_toNodalCurve`: the notion for stable curves.
-/

open Function Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*} {g n : ℕ}

namespace NodalCurve

/-- The nodal curve `C` without its marked points. -/
abbrev unmarked (C : NodalCurve n) : NodalCurve 0 where
  carrier := C.carrier
  nodes := C.nodes
  node := C.node
  mark := Fin.elim0
  injective_branch := C.injective_branch
  injective_mark := injective_of_subsingleton _
  mark_ne_branch i := i.elim0

/-- The set `N` is a closed disc of `C` bounded by `A`, with the one special point `p`, at its
centre. -/
def IsMarkedDisc (C : NodalCurve n) (A : Set C.carrier) (p : C.carrier)
    (N : Set C.carrier) : Prop :=
  ∃ a : C(closedBall (0 : ℂ) 1, C.carrier), Injective a ∧ range a = N ∧
    a '' {w | ‖(w : ℂ)‖ = 1} = A ∧ a ⟨0, mem_closedBall_self zero_le_one⟩ = p ∧
    N ∩ C.specialSet = {p}

/-- The set `N` is a neck of `C` between `A` and `B`: an annulus free of special points with these
boundary circles, or two discs bounded by them and centred at the two branches of one node. -/
def IsNeck (C : NodalCurve n) (A B : Set C.carrier) (N : Set C.carrier) : Prop :=
  (∃ a : C(Circle × unitInterval, C.carrier), Injective a ∧ range a = N ∧
      a '' {w | w.2 = 0} = A ∧ a '' {w | w.2 = 1} = B ∧ Disjoint N C.specialSet) ∨
    ∃ (p q : C.carrier) (P Q : Set C.carrier), s(p, q) ∈ C.nodePairs ∧ Disjoint P Q ∧
      P ∪ Q = N ∧ C.IsMarkedDisc A p P ∧ C.IsMarkedDisc B q Q

/-- The nodal curve `C` is **nearly within** the nodal marked data with coordinates `z` (two at each
of the pairs `ι`, one at each of the `n` marks) **by** `h`, up to `ε` outside the discs of radius
`r`: on a neighbourhood of the core `h` is injective and `C¹`, it has dilatation at most `ε` on the
core, misses the special points of `C` there, and leaves out a neck for each pair and a marked disc
for each mark. -/
def IsNearlyWithinBy (C : NodalCurve n) (z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ)
    (r ε : ℝ) (h : X → C.carrier) : Prop :=
  ∃ (U : Set X) (neck : ι → Set C.carrier) (cap : Fin n → Set C.carrier),
    IsOpen U ∧ core z r ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ InjOn h U ∧
    HasDilatationLE h (core z r) ε ∧ Disjoint (h '' core z r) C.specialSet ∧
    (∀ k, C.IsNeck (h '' rim (z (.inl (k, false))) r) (h '' rim (z (.inl (k, true))) r) (neck k) ∧
      neck k ∩ h '' core z r = h '' rim (z (.inl (k, false))) r ∪ h '' rim (z (.inl (k, true))) r) ∧
    (∀ i, C.IsMarkedDisc (h '' rim (z (.inr i)) r) (C.mark i) (cap i) ∧
      cap i ∩ h '' core z r = h '' rim (z (.inr i)) r) ∧
    Pairwise (Disjoint on Sum.elim neck cap) ∧
    h '' core z r ∪ (⋃ k, neck k) ∪ (⋃ i, cap i) = univ

end NodalCurve

/-- A stable curve is nearly within nodal data as a nodal curve when it is so as a stable curve. -/
theorem isNearlyWithinBy_toNodalCurve {C : StableNodalCurve g n}
    {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ} {h : X → C.carrier} :
    (toNodalCurve C).IsNearlyWithinBy z r ε h ↔ IsNearlyWithinBy z r ε C h := by
  have h1 : (toNodalCurve C).specialSet = C.branchSet ∪ range C.mark := by
    rw [NodalCurve.specialSet, toNodalCurve_branchSet]
  have h2 : ∀ A p N, (toNodalCurve C).IsMarkedDisc A p N ↔ IsMarkedDisc C A p N := fun A p N => by
    rw [NodalCurve.IsMarkedDisc, h1]
    rfl
  have h3 : ∀ A B N, (toNodalCurve C).IsNeck A B N ↔ IsNeck C A B N := fun A B N => by
    simp only [NodalCurve.IsNeck, h1, h2]
    rfl
  simp only [NodalCurve.IsNearlyWithinBy, h1, h2, h3]
  rfl

end StableMappingClass.Moduli

namespace GromovWitten.PolarMap

open StableMappingClass.Moduli

variable {n : ℕ} {μ : Fin n → ℕ}

/-- The polar map `P` with the roots `D` is **near** the polar map `P₀` with the roots `D₀` **by**
the map `h` of their curves.  Off the discs of radius `r` of the coordinates `z` at the branches of
`P₀` this is an embedding of dilatation at most `ε`, which leaves out a neck for each node of `P₀`,
and it carries each root over `R⁻¹ < |z|` to the same root. -/
def IsNearBy (P₀ P : PolarMap μ) (R : ℝ) (D₀ : Fin n → ℂ → P₀.curve.carrier)
    (D : Fin n → ℂ → P.curve.carrier)
    (z : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ) (r ε : ℝ)
    (h : P₀.curve.carrier → P.curve.carrier) : Prop :=
  P.curve.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h ∧
    ∀ i, ∀ u ∈ rootDisc (μ i) R, h (D₀ i u) = D i u

/-- The polar maps `P a` with the roots `D a` **tend** to the polar map `P₀` with the roots `D₀`:
for coordinates at the branches of `P₀`, every small radius and every positive bound they are in the
end near it. -/
def IsLimit {α : Type*} (l : Filter α) (R : ℝ) (P₀ : PolarMap μ) (D₀ : Fin n → ℂ → P₀.curve.carrier)
    (P : α → PolarMap μ) (D : ∀ a, Fin n → ℂ → (P a).curve.carrier) : Prop :=
  ∃ z, IsCoordinateSystem P₀.curve.branch z ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ a in l,
    ∃ h, P₀.IsNearBy (P a) R D₀ (D a) z r ε h

end GromovWitten.PolarMap
