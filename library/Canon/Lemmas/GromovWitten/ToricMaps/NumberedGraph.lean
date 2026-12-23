/-
The numbered graphs of the fixed maps to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.RenumberModuli
import Canon.Lemmas.GromovWitten.ToricMaps.Renumber
import Mathlib.GroupTheory.Coset.Card

/-!
# Numbered graphs of maps

The stable maps to a toric threefold that the torus fixes are sorted by graphs, whose vertices and
edges have numbers.  A graph with `a` vertices, `e` edges and `k` automorphisms has
`a! e! 2 ^ e / k` numberings, which include the choice of the first end of every edge.

## Main definitions

* `GromovWitten.ToricMaps.NumberedGraph`: the numbered graphs of genus `g` and class `β` with `n`
  marked points.
* `GromovWitten.ToricMaps.NumberedGraph.automorphisms`: the automorphisms of a numbered graph, which
  act on the curves at its vertices.
* `GromovWitten.ToricMaps.NumberedGraph.renumber`: the graph with new numbers.

## Main results

* `GromovWitten.ToricMaps.NumberedGraph.card_range_renumber`: the number of numberings.
-/

open Function Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)
open CurveGraph (Renumbering)
open ToricTriangulation.MapGraph (IsRenumbering)

namespace CurveGraph.IsRenumbering

variable {V V' E E' : Type} {n : ℕ} {ρ : Renumbering V E V' E'} {Γ : CurveGraph V E n}
  {Γ' : CurveGraph V' E' n}

/-- New numbers keep a graph connected. -/
theorem isConnected (hρ : CurveGraph.IsRenumbering ρ Γ Γ') (h : Γ.IsConnected) :
    Γ'.IsConnected := by
  suffices ∀ v w, Relation.EqvGen (fun a b => ∃ k, Γ.ends k false = a ∧ Γ.ends k true = b) v w →
      Relation.EqvGen (fun a b => ∃ k, Γ'.ends k false = a ∧ Γ'.ends k true = b) (ρ.vertex v)
        (ρ.vertex w) from
    ρ.vertex.surjective.forall₂.2 fun v w => this v w (h v w)
  intro v w hvw
  induction hvw with
  | rel v w hvw =>
    obtain ⟨k, rfl, rfl⟩ := hvw
    have h0 := hρ.slotVertex (.inl (k, false))
    have h1 := hρ.slotVertex (.inl (k, true))
    simp only [Renumbering.slot_inl, Renumbering.newEnd_mk, slotVertex_inl, Bool.false_xor,
      Bool.true_xor] at h0 h1
    rw [← h0, ← h1]
    cases ρ.turned k
    exacts [.rel _ _ ⟨_, rfl, rfl⟩, .symm _ _ (.rel _ _ ⟨_, rfl, rfl⟩)]
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

end CurveGraph.IsRenumbering

/-- A connected graph without edges has one vertex. -/
theorem CurveGraph.IsConnected.eq_of_isEmpty {V E : Type} [IsEmpty E] {n : ℕ}
    {Γ : CurveGraph V E n} (h : Γ.IsConnected) (v w : V) : v = w := by
  induction h v w with
  | rel _ _ h => exact isEmptyElim h.choose
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace ToricMaps

/-- A **numbered graph** of the stable maps of genus `g` and class `β` with `n` marked points to a
toric threefold that the torus fixes.  For the constant maps it has one vertex and no edge. -/
structure NumberedGraph (X : ToricTriangulation) (g n : ℕ) (β : ℤ × ℤ →₀ ℤ) where
  /-- The number of vertices. -/
  {a : ℕ}
  /-- The number of edges. -/
  {e : ℕ}
  /-- The graph. -/
  graph : X.MapGraph (Fin a) (Fin e) n
  order_eq : graph.order = CurveGraph.endsFirst e n
  pos : 0 < a
  isConnected : graph.IsConnected
  genus_eq : ∑ v, graph.genus v + e + 1 = g + a
  curveClass_eq : graph.curveClass = β
  stable : e = 0 → 2 < 2 * g + n

namespace NumberedGraph

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ} (Γ : NumberedGraph X g n β)

/-- The curves at the vertices, up to isomorphism. -/
abbrev Space : Type 1 :=
  ∀ v, Moduli (Γ.graph.genus v) (Γ.graph.numPoints v)

/-- An edge ends at every vertex that is a point. -/
theorem exists_slotVertex_eq (v : Fin Γ.a) (hv : Γ.graph.IsPoint v) :
    ∃ s, Γ.graph.slotVertex (.inl s) = v := by
  rcases Nat.eq_zero_or_pos Γ.e with he | he
  · have : IsEmpty (Fin Γ.e) := he ▸ inferInstance
    have hv' := Γ.isConnected.eq_of_isEmpty (w := v)
    have h1 : Γ.a = 1 := by simpa using Fintype.card_eq_one_iff.2 ⟨v, hv'⟩
    have h2 := Fintype.sum_eq_single (f := Γ.graph.genus) v fun w hw => absurd (hv' w) hw
    have h3 := (((List.nodup_finRange n).map Sum.inr_injective).subperm fun x _ =>
      CurveGraph.mem_slots.2 (hv' (Γ.graph.slotVertex x))).length_le
    rw [List.length_map, List.length_finRange] at h3
    have := Γ.genus_eq
    have := Γ.stable he
    rw [CurveGraph.IsPoint] at hv
    omega
  · exact Γ.isConnected.exists_ends_eq ⟨0, he⟩ v

/-- A vertex that is a point has genus zero. -/
theorem genus_eq_zero {v : Fin Γ.a} (hv : Γ.graph.IsPoint v) : Γ.graph.genus v = 0 := by
  obtain ⟨s, rfl⟩ := Γ.exists_slotVertex_eq v hv
  exact CurveGraph.genus_eq_zero_of_isPoint hv

/-- The **automorphisms of a numbered graph**: the renumberings that do not change it. -/
def automorphisms : Subgroup (Renumbering (Fin Γ.a) (Fin Γ.e) (Fin Γ.a) (Fin Γ.e)) where
  carrier := {ρ | IsRenumbering ρ Γ.graph Γ.graph}
  mul_mem' hρ hσ := hσ.trans hρ
  one_mem' := .refl Γ.graph
  inv_mem' hρ := hρ.symm

/-- The automorphisms permute the curves at the vertices. -/
instance : MulAction Γ.automorphisms Γ.Space where
  smul ρ := ρ.2.homeomorph
  mul_smul ρ σ := σ.2.homeomorph_trans ρ.2.toIsRenumbering fun _ => Γ.genus_eq_zero
  one_smul := CurveGraph.IsRenumbering.homeomorph_refl fun _ => Γ.genus_eq_zero

instance : ContinuousConstSMul Γ.automorphisms Γ.Space :=
  ⟨fun ρ => ρ.2.homeomorph.continuous⟩

variable {Γ}

theorem smul_eq (ρ : Γ.automorphisms) (x : Γ.Space) : ρ • x = ρ.2.homeomorph x :=
  rfl

variable (Γ) in
/-- The graph with new numbers. -/
def renumber (ρ : Renumbering (Fin Γ.a) (Fin Γ.e) (Fin Γ.a) (Fin Γ.e)) : NumberedGraph X g n β :=
  have h := ToricTriangulation.MapGraph.exists_isRenumbering ρ Γ.graph
    (Γ.order_eq ▸ Γ.graph.nodup_order) (Γ.order_eq ▸ Γ.graph.mem_order)
  { graph := h.choose
    order_eq := h.choose_spec.2
    pos := Γ.pos
    isConnected := h.choose_spec.1.toIsRenumbering.isConnected Γ.isConnected
    genus_eq := by
      rw [← Γ.genus_eq, ← ρ.vertex.sum_comp]
      exact congrArg (· + _ + _) (Finset.sum_congr rfl fun v _ => h.choose_spec.1.genus v)
    curveClass_eq := h.choose_spec.1.curveClass_eq.trans Γ.curveClass_eq
    stable := Γ.stable }

variable (Γ) in
theorem isRenumbering_renumber (ρ : Renumbering (Fin Γ.a) (Fin Γ.e) (Fin Γ.a) (Fin Γ.e)) :
    IsRenumbering ρ Γ.graph (Γ.renumber ρ).graph :=
  (ToricTriangulation.MapGraph.exists_isRenumbering ρ Γ.graph
    (Γ.order_eq ▸ Γ.graph.nodup_order) (Γ.order_eq ▸ Γ.graph.mem_order)).choose_spec.1

/-- A numbered graph is determined by its graph of maps. -/
theorem eq_of_graph_heq {Γ Γ' : NumberedGraph X g n β} (ha : Γ.a = Γ'.a) (he : Γ.e = Γ'.e)
    (h : HEq Γ.graph Γ'.graph) : Γ = Γ' := by
  cases Γ
  cases Γ'
  cases ha
  cases he
  cases h
  rfl

/-- A renumbering to another graph. -/
theorem exists_renumber_eq {Γ' : NumberedGraph X g n β}
    {ρ : Renumbering (Fin Γ.a) (Fin Γ.e) (Fin Γ'.a) (Fin Γ'.e)}
    (hρ : IsRenumbering ρ Γ.graph Γ'.graph) : ∃ σ, Γ.renumber σ = Γ' := by
  obtain ⟨G, ho, hp, hc, hg, hβ, hs⟩ := Γ'
  rename_i a e
  obtain rfl : Γ.a = a := by simpa using Fintype.card_congr ρ.vertex
  obtain rfl : Γ.e = e := by simpa using Fintype.card_congr ρ.edge
  exact ⟨ρ, eq_of_graph_heq rfl rfl (heq_of_eq ((Γ.isRenumbering_renumber ρ).target_eq hρ
    ((Γ.renumber ρ).order_eq.trans ho.symm)))⟩

theorem renumber_eq_iff {ρ σ : Renumbering (Fin Γ.a) (Fin Γ.e) (Fin Γ.a) (Fin Γ.e)} :
    Γ.renumber ρ = Γ.renumber σ ↔ ρ⁻¹ * σ ∈ Γ.automorphisms := by
  constructor
  · intro h
    have hσ : IsRenumbering σ Γ.graph (Γ.renumber σ).graph := Γ.isRenumbering_renumber σ
    rw [show (Γ.renumber σ).graph = (Γ.renumber ρ).graph from
      eq_of_heq (congr_arg_heq graph h.symm)] at hσ
    exact hσ.trans (Γ.isRenumbering_renumber ρ).symm
  · intro h
    have hσ := (show IsRenumbering (ρ⁻¹ * σ) Γ.graph Γ.graph from h).trans
      (Γ.isRenumbering_renumber ρ)
    rw [← Renumbering.mul_eq, mul_inv_cancel_left] at hσ
    exact eq_of_graph_heq rfl rfl (heq_of_eq (hσ.target_eq (Γ.isRenumbering_renumber σ)
      ((Γ.renumber ρ).order_eq.trans (Γ.renumber σ).order_eq.symm)))

open scoped Nat in
/-- **The number of numberings** of a graph, times the number of its automorphisms. -/
theorem card_range_renumber :
    Nat.card (range Γ.renumber) * Nat.card Γ.automorphisms = Γ.a ! * Γ.e ! * 2 ^ Γ.e := by
  have h : Setoid.ker Γ.renumber = QuotientGroup.leftRel Γ.automorphisms := Setoid.ext fun ρ σ =>
    renumber_eq_iff.trans QuotientGroup.leftRel_apply.symm
  rw [← Nat.card_congr (Setoid.quotientKerEquivRange Γ.renumber), h, ← Renumbering.card]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

end NumberedGraph

end ToricMaps

end GromovWitten
