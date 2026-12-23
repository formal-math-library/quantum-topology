/-
The numbers of edges and vertices of the graphs of BF theory.
-/
import Canon.FieldTheory.BVBFV.FeynmanState

/-!
# Counting in graphs of BF theory

A vertex of BF theory has one field `B` and two fields `A`, an edge joins an `A` to a `B`, and the
letters of a boundary field insert `B` on the `A`-part of the boundary and `A` on its `B`-part.  So
the variables determine the numbers of vertices and edges.

## Main results

* `FurtherProofs.edgeCount_add_leafCount`: the count of the fields of each kind.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {ι : Type}

section General

variable {V : Interaction n M ι} {G : GaugeData n M N}

/-- The letters of the composite fields on one part of the boundary in a list of variables. -/
def letterCount (G : GaugeData n M N) (inA : Bool) (l : List (G.variables ι).Point) : ℕ :=
  (l.map fun x => (CompositeIndex.block? x.1).elim 0 fun c =>
    if c.1 = inA then c.2.length else 0).sum

/-- The residual coordinates of one kind of field in a list of variables. -/
def leafCount (G : GaugeData n M N) (kind : Bool) (l : List (G.variables ι).Point) : ℕ :=
  (l.map fun x => x.1.elim (fun y => if y.1 = kind then 1 else 0) fun _ => 0).sum

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without residual fields there are no residual coordinates. -/
theorem leafCount_eq_zero [IsEmpty G.Res] (kind : Bool) (l : List (G.variables ι).Point) :
    leafCount G kind l = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨⟨⟨-, -, r⟩ | x, v⟩, -, rfl⟩ := List.mem_map.1 hy
  · exact isEmptyElim r
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A sum over the boundary vertices as a sum over the variables. -/
theorem sum_blockAt_eq {A : Type*} [AddCommMonoid A] (f : Bool × List ι → A)
    (l : List (G.variables ι).Point) :
    ∑ b, f (blockAt G l b) = (l.map fun x => (CompositeIndex.block? x.1).elim 0 f).sum := by
  let g : Fin l.length → A := fun a => f ((CompositeIndex.block? (l.get a).1).getD (true, []))
  have h1 : ∑ b, f (blockAt G l b) = ((boundaryPositions G l).map g).sum := by
    conv_rhs => rw [← List.ofFn_get (boundaryPositions G l), List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h1]
  conv_rhs => rw [← List.ofFn_get l, List.ofFn_eq_map, List.map_map]
  rw [boundaryPositions]
  induction List.finRange l.length with
  | nil => rfl
  | cons a as ih =>
    cases h : CompositeIndex.block? (l.get a).1 <;> simp only [List.get_eq_getElem] at h
    · simpa [List.filter_cons, g, h] using ih
    · simpa [List.filter_cons, g, h] using congrArg (f _ + ·) ih

variable {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Edges have one end of each kind. -/
theorem card_ends (hP : IsGraph V G τ l P) (kind : Bool) :
    (Finset.univ.filter fun h => (P h).isLeft ∧ h.field.isLeft = kind).card =
      edgeCount V G τ l P := by
  classical
  have key : (Finset.univ.filter fun h => (P h).isLeft ∧ h.field.isLeft = true).card =
      (Finset.univ.filter fun h => (P h).isLeft ∧ h.field.isLeft = false).card := by
    have hswap : ∀ h h', P h = Sum.inl h' →
        P h' = Sum.inl h ∧ h'.field.isLeft = !h.field.isLeft := by
      intro h h' hh
      obtain ⟨h₁, h₂, -⟩ := hP.1 h h' hh
      refine ⟨h₁, ?_⟩
      rcases h₂ with ⟨i, e, e'⟩ | ⟨i, e, e'⟩ <;> simp [e, e']
    refine Finset.card_nbij' (fun h => (P h).elim id fun _ => h) (fun h => (P h).elim id fun _ => h)
      ?_ ?_ ?_ ?_ <;> intro h hh <;>
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh ⊢ <;>
      obtain ⟨h', e⟩ := Sum.isLeft_iff.1 hh.1 <;> obtain ⟨e₁, e₂⟩ := hswap h h' e <;>
      simp [e, e₁, e₂, hh.2]
  have hsum : (Finset.univ.filter fun h => (P h).isLeft).card =
      (Finset.univ.filter fun h => (P h).isLeft ∧ h.field.isLeft = true).card +
        (Finset.univ.filter fun h => (P h).isLeft ∧ h.field.isLeft = false).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (fun h : HalfEdge V G τ l => h.field.isLeft = true), Finset.filter_filter,
      Finset.filter_filter]
    simp
  rw [edgeCount]
  cases kind <;> omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The leaves of one kind carry the residual coordinates of this kind. -/
theorem card_leaves (hP : IsGraph V G τ l P) (kind : Bool) :
    (Finset.univ.filter fun h => ¬ (P h).isLeft ∧ h.field.isLeft = kind).card =
      leafCount G kind l := by
  classical
  have hl : leafCount G kind l = (Finset.univ.filter fun a : Fin l.length =>
      ∃ i r, (l.get a).1 = Sum.inl (kind, i, r)).card := by
    rw [leafCount, Finset.card_filter]
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.comp_apply]
    rcases (l.get a).1 with ⟨kind', i, r⟩ | c
    · exact if_congr ⟨fun h => ⟨i, r, by cases h; rfl⟩, fun ⟨_, _, e⟩ =>
        congrArg Prod.fst (Sum.inl.inj e)⟩ rfl rfl
    · exact (if_neg fun ⟨_, _, e⟩ => Sum.inr_ne_inl e).symm
  have hleaf : ∀ h a, P h = Sum.inr a →
      ∃ i r, (l.get a).1 = Sum.inl (h.field.isLeft, i, r) := fun h a e => by
    obtain ⟨i, r, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hP.2.1 h a e <;> exact ⟨i, r, by rw [h₂, h₁]; rfl⟩
  rw [hl]
  refine Finset.card_bij (fun h hh => (P h).getRight (by simpa using (Finset.mem_filter.1 hh).2.1))
    (fun h hh => ?_) (fun h hh h' hh' e => ?_) fun a ha => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    obtain ⟨i, r, e⟩ := hleaf h _ (Sum.inr_getRight (P h) (by simpa using hh.1)).symm
    exact ⟨i, r, by rw [e, hh.2]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh hh'
    have e₁ := (Sum.inr_getRight (P h) (by simpa using hh.1)).symm
    have e₂ := (Sum.inr_getRight (P h') (by simpa using hh'.1)).symm
    obtain ⟨i, r, e₃⟩ := hleaf h _ e₁
    exact (hP.2.2 _ (by rw [e₃]; rfl)).unique e₁ (e ▸ e₂)
  · obtain ⟨i, r, e⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨h, hh, -⟩ := hP.2.2 a (by rw [e]; rfl)
    obtain ⟨i', r', e'⟩ := hleaf h a hh
    have hk : h.field.isLeft = kind := by
      have := Sum.inl.inj (e'.symm.trans e)
      exact congrArg Prod.fst this
    exact ⟨h, by simp [hh, hk], by simp [hh]⟩

end General

section BF

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι] {b : Module.Basis ι ℝ 𝔤}
  {G : GaugeData n M N} {k : ℕ} {τ : Fin k → (Interaction.bf n M b).Monomial}
  {l : List (G.variables ι).Point}
  {P : HalfEdge (Interaction.bf n M b) G τ l →
    HalfEdge (Interaction.bf n M b) G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The number of fields of one kind. -/
theorem card_fields (kind : Bool) :
    (Finset.univ.filter fun h : HalfEdge (Interaction.bf n M b) G τ l =>
        h.field.isLeft = kind).card =
      (if kind then 2 * k else k) + letterCount G (!kind) l := by
  classical
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  congr 1
  · have h3 : ∀ v : Fin k, ∑ p : Fin ((Interaction.bf n M b).arity (τ v)),
        (if (HalfEdge.field (Sum.inl ⟨v, p⟩ : HalfEdge (Interaction.bf n M b) G τ l)).isLeft = kind
          then 1 else 0) = if kind then 2 else 1 := fun v => by
      refine (Fin.sum_univ_three _).trans ?_
      cases kind <;> rfl
    rw [Finset.sum_congr rfl fun v _ => h3 v]
    cases kind <;> simp [mul_comm]
  · rw [letterCount, ← sum_blockAt_eq fun c => if c.1 = !kind then c.2.length else 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [HalfEdge.field]
    cases h : (blockAt G l c).1 <;> cases kind <;> simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The count of the fields of each kind** in a graph of BF theory with `k` vertices. -/
theorem edgeCount_add_leafCount (hP : IsGraph (Interaction.bf n M b) G τ l P) (kind : Bool) :
    edgeCount (Interaction.bf n M b) G τ l P + leafCount G kind l =
      (if kind then 2 * k else k) + letterCount G (!kind) l := by
  classical
  rw [← card_fields (τ := τ), ← card_ends hP kind, ← card_leaves hP kind,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun h :
      HalfEdge (Interaction.bf n M b) G τ l => h.field.isLeft = kind)
      (fun h => (P h).isLeft = true), Finset.filter_filter, Finset.filter_filter]
  simp only [and_comm]

end BF

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
