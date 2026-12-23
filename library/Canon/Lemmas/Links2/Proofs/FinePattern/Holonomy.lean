/-
Labellings of the edges of a two-dimensional complex by groups.
-/
import Canon.Published2.EdgePathGroupoid

/-!
# Cocycles of a two-dimensional complex with values in groups

A labelling of the edges of a two-dimensional complex by a group, inverse on reversed edges and
trivial round the two-cells, is multiplied up along walks.  All closed walks are null-homotopic
exactly when every such labelling, by every group, is a coboundary: the labelling by the edge-path
group shows one direction.

## Main definitions and results

* `Published2.Links.TwoComplex.holonomy`: the product of the labels along a walk.
* `Published2.Links.TwoComplex.IsCocycle.isCoboundary`: if closed walks are null, cocycles are
  coboundaries.
* `Published2.Links.TwoComplex.walkHomotopic_nil`: the converse.
-/

universe u v

open SimpleGraph

namespace Published2.Links.TwoComplex

variable {V : Type u} {K : Surface.TwoComplex V} {H : Type v} [Group H] {ω : V → V → H}

/-- The product of the labels of the edges along a walk. -/
def holonomy (ω : V → V → H) : ∀ {a b : V}, K.Walk a b → H
  | _, _, .nil => 1
  | a, _, .cons (v := b) _ p => ω a b * holonomy ω p

/-- The labels along two walks in succession. -/
theorem holonomy_append {a b c : V} (p : K.Walk a b) (q : K.Walk b c) :
    holonomy ω (p.append q) = holonomy ω p * holonomy ω q := by
  induction p with
  | nil => exact (one_mul _).symm
  | cons h p ih => exact (congrArg _ (ih q)).trans (mul_assoc _ _ _).symm

/-- A labelling of the edges by a group that is inverse on reversed edges and trivial round the
two-cells. -/
structure IsCocycle (K : Surface.TwoComplex V) (ω : V → V → H) : Prop where
  /-- Reversed edges have inverse labels. -/
  mul_symm : ∀ a b, K.Adj a b → ω a b * ω b a = 1
  /-- The labels round a two-cell cancel. -/
  cell : ∀ a, ∀ c ∈ K.cells a, holonomy ω c = 1

/-- The product of the labels of a cocycle depends only on the homotopy class of the walk. -/
theorem IsCocycle.holonomy_eq (hω : IsCocycle K ω) {a b : V} {p q : K.Walk a b}
    (h : WalkHomotopic K.cells p q) : holonomy ω p = holonomy ω q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q =>
    rw [holonomy_append, holonomy_append]
    refine congrArg _ ?_
    change ω _ _ * (ω _ _ * holonomy ω q) = _
    rw [← mul_assoc, hω.mul_symm _ _ h, one_mul]
  | cell p hc q =>
    rw [holonomy_append, holonomy_append, holonomy_append, hω.cell _ _ hc, one_mul]

/-- The labels are the differences of a function of the vertices. -/
def IsCoboundary (K : Surface.TwoComplex V) (ω : V → V → H) : Prop :=
  ∃ f : V → H, ∀ a b, K.Adj a b → ω a b = (f a)⁻¹ * f b

/-- The product of the labels of a coboundary is the difference of the values at the two ends. -/
theorem holonomy_of_coboundary {f : V → H} (hf : ∀ a b, K.Adj a b → ω a b = (f a)⁻¹ * f b) {a b : V}
    (p : K.Walk a b) : holonomy ω p = (f a)⁻¹ * f b := by
  induction p with
  | nil => exact (inv_mul_cancel _).symm
  | cons h p ih =>
    refine (congrArg₂ _ (hf _ _ h) ih).trans ?_
    rw [mul_assoc, mul_inv_cancel_left]

/-- When all closed walks are null, every cocycle is a coboundary. -/
theorem IsCocycle.isCoboundary (hω : IsCocycle K ω)
    (hK : ∀ (a : V) (p : K.Walk a a), WalkHomotopic K.cells p .nil) : IsCoboundary K ω := by
  have key : ∀ {r r' a b : V} (p : K.Walk r a) (q : K.Walk r' b), r = r' → K.Adj a b →
      ω a b = (holonomy ω p)⁻¹ * holonomy ω q := by
    rintro r _ a b p q rfl hab
    have h := hω.holonomy_eq (hK r (p.append (.cons hab q.reverse)))
    have h' := hω.holonomy_eq (WalkHomotopic.append_reverse_nil (F := K.cells) q)
    rw [holonomy_append] at h h'
    change _ * (ω a b * _) = 1 at h
    change _ = 1 at h'
    rw [eq_inv_of_mul_eq_one_right h'] at h
    exact eq_mul_of_mul_inv_eq (eq_inv_of_mul_eq_one_right h)
  have hr : ∀ a, K.Reachable (K.connectedComponentMk a).out a := fun a =>
    ConnectedComponent.exact (Quot.out_eq _)
  exact ⟨fun a => holonomy ω (hr a).some, fun a b hab => key _ _
    (congrArg _ (ConnectedComponent.sound hab.reachable)) hab⟩

open Classical in
/-- The labelling of the edges by the edge-path group at `r`: an edge is closed up by the chosen
walks from `r` to its two ends.  The edges that cannot be reached from `r` have the label `1`. -/
noncomputable def loopLabel (K : Surface.TwoComplex V) (r a b : V) : EdgePathGroup K r :=
  if h : K.Reachable r a ∧ K.Adj a b then
    ((EdgePathClass.mk h.1.some).comp (.mk h.2.toWalk)).comp
      (EdgePathClass.mk (h.1.trans h.2.reachable).some).inv
  else (1 : EdgePathGroup K r)

/-- The product of these labels along a walk closes up the walk. -/
theorem holonomy_loopLabel {r a b : V} (ha : K.Reachable r a) (hb : K.Reachable r b)
    (p : K.Walk a b) : holonomy (loopLabel K r) p =
      ((EdgePathClass.mk ha.some).comp (.mk p)).comp (EdgePathClass.mk hb.some).inv := by
  induction p with
  | nil => rw [EdgePathClass.comp_nil, EdgePathClass.comp_inv]; rfl
  | cons h p ih =>
    have hv := ha.trans h.reachable
    refine (congrArg₂ EdgePathClass.comp (dif_pos ⟨ha, h⟩) (ih hv hb)).trans ?_
    rw [show EdgePathClass.mk (K := K) (.cons h p) = (EdgePathClass.mk h.toWalk).comp (.mk p) from
      rfl]
    simp only [EdgePathClass.comp_assoc]
    rw [← EdgePathClass.comp_assoc (EdgePathClass.mk hv.some).inv, EdgePathClass.inv_comp,
      EdgePathClass.nil_comp]

/-- The product of these labels along a walk that cannot be reached from `r`. -/
theorem holonomy_loopLabel_of_not {r a b : V} (ha : ¬ K.Reachable r a) (p : K.Walk a b) :
    holonomy (loopLabel K r) p = 1 := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    refine (congrArg₂ _ (dif_neg fun h => ha h.1)
      (ih fun h' => ha (h'.trans h.symm.reachable))).trans (one_mul 1)

/-- The labelling by the edge-path group is a cocycle. -/
theorem isCocycle_loopLabel (r : V) : IsCocycle K (loopLabel K r) := by
  have key : ∀ a (p : K.Walk a a), WalkHomotopic K.cells p .nil →
      holonomy (loopLabel K r) p = 1 := fun a p hp => by
    by_cases ha : K.Reachable r a
    · rw [holonomy_loopLabel ha ha, show EdgePathClass.mk p = .mk .nil from Quot.sound hp,
        EdgePathClass.comp_nil, EdgePathClass.comp_inv]
      rfl
    · exact holonomy_loopLabel_of_not ha p
  refine ⟨fun a b h => ?_, fun a c hc => key a c (.of_mem hc)⟩
  exact (congrArg _ (mul_one _).symm).trans (key a (.cons h (.cons h.symm .nil)) (.step_back h))

/-- When the labellings by the edge-path groups are coboundaries, all closed walks are null. -/
theorem walkHomotopic_nil (h : ∀ r, IsCoboundary K (loopLabel K r)) (r : V) (p : K.Walk r r) :
    WalkHomotopic K.cells p .nil := by
  obtain ⟨f, hf⟩ := h r
  have h1 := holonomy_of_coboundary hf p
  rw [inv_mul_cancel, holonomy_loopLabel (.refl r) (.refl r)] at h1
  have h2 : (EdgePathClass.mk p : EdgePathGroup K r) = EdgePathClass.mk .nil :=
    (conj_eq_one_iff (G := EdgePathGroup K r)).1 h1
  exact (Equivalence.quot_mk_eq_iff ⟨.refl, .symm, .trans⟩ _ _).1 h2

end Published2.Links.TwoComplex
