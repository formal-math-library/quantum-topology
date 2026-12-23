import Canon.Lemmas.Links.Proofs.Heegaard.Code

/-!
# Admissible pointed Heegaard diagrams

A pointed Heegaard diagram is admissible if it has no non-zero periodic domain without negative
coefficients. The definition for combinatorial diagrams asks this of the domains from a generator
to itself, so it asks nothing if there is no generator. Otherwise both definitions agree.

## Main results

* `Published.Links.Heegaard.isAdmissible_code_iff`: the combinatorial diagram of a pointed Heegaard
  diagram is admissible if and only if the diagram is admissible or has no generator.
-/

noncomputable section

open Set Filter Function
open Canon Canon.Floer.Heegaard CurveSystem CurveFrame Nice
open scoped Manifold ContDiff Topology

namespace Published.Links.Heegaard

/-- The boundary of the alpha part of the boundary of a 2-chain at a point is the difference of
the coefficients of the arcs that end and start there. -/
theorem alphaBoundary_eq (P : _root_.PointedHeegaardDiagram) [DecidableEq P.Point]
    (φ : P.Region → ℤ) {a b : P.AlphaArc} {p q r : P.Point} (ha : P.alphaEnds a = some (q, p))
    (hb : P.alphaEnds b = some (p, r)) :
    P.alphaBoundary φ p = P.alphaPart φ a - P.alphaPart φ b := by
  classical
  have key : ∀ x, (P.alphaEnds x).elim 0 (fun e => P.alphaPart φ x *
      ((if e.2 = p then 1 else 0) - (if e.1 = p then 1 else 0))) =
      (if x = a then P.alphaPart φ x else 0) - if x = b then P.alphaPart φ x else 0 := by
    intro x
    rcases h : P.alphaEnds x with _ | ⟨u, v⟩
    · have h1 : x ≠ a := by rintro rfl; simp [ha] at h
      have h2 : x ≠ b := by rintro rfl; simp [hb] at h
      simp [h1, h2]
    · have h1 : v = p ↔ x = a := ⟨fun hv => (P.alpha_head p).unique ⟨u, hv ▸ h⟩ ⟨q, ha⟩,
        fun hx => by subst hx; simp_all⟩
      have h2 : u = p ↔ x = b := ⟨fun hu => (P.alpha_tail p).unique ⟨v, hu ▸ h⟩ ⟨r, hb⟩,
        fun hx => by subst hx; simp_all⟩
      simp only [Option.elim_some, h1, h2]
      split_ifs <;> ring
  refine (Finset.sum_congr rfl fun x _ => key x).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

attribute [local instance] Canon.Floer.Heegaard.PointedHeegaardDiagram.topologicalSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.compactSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.t2Space
  Canon.Floer.Heegaard.PointedHeegaardDiagram.chartedSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.isManifold

/-- The circles of a pointed Heegaard diagram can be directed. -/
theorem nonempty_curveFrame (D : Canon.Floer.Heegaard.PointedHeegaardDiagram) :
    Nonempty (D.curves.CurveFrame D.orientation) :=
  exists_frame D.isTransverse D.alpha_circle D.beta_circle D.alpha_disjoint D.beta_disjoint

variable (D : Canon.Floer.Heegaard.PointedHeegaardDiagram)
  (F : D.curves.CurveFrame D.orientation)

/-- The boundary of the alpha part of the boundary of a 2-chain is the same in both diagrams. -/
theorem alphaBoundary_code [DecidableEq (code D F).Point] (φ : D.curves.Chain)
    (p : D.curves.crossings) :
    (code D F).alphaBoundary φ p = D.curves.alphaVertexBoundary D.orientation φ p := by
  obtain ⟨q, hq⟩ := (bijective_next F true).2 p
  have ha : arcEnds F true (.inl q) = some (q, p) := (arcEnds_eq_some F).2 ⟨rfl, hq⟩
  rw [alphaBoundary_eq (code D F) φ (a := .inl q) ha (b := .inl p) rfl,
    alphaVertexBoundary_eq (dartChart F.isTransverse p)]
  simp only [quadrantMult_dartChart F.isTransverse φ (p, _)]
  show φ (arcSide F true true (.inl q)) - φ (arcSide F true false (.inl q)) -
    (φ (dartRegion F.isTransverse _) - φ (dartRegion F.isTransverse _)) = _
  rw [(arcSide_of_arcEnds F ha true).2, (arcSide_of_arcEnds F ha false).2]
  simp only [dartOf]
  cases signOf F true p <;> simp [quad] <;> ring

theorem basepoint_code (φ : D.curves.Chain) (i : Fin D.numBasepoints) :
    φ ((code D F).basepoint i) = D.curves.mult φ (D.curves.base i) := by
  rw [mult, dif_pos (D.base_mem_complement i)]
  rfl

/-- The combinatorial diagram has a generator if the diagram has one. -/
theorem nonempty_generator_code : Nonempty (code D F).Generator ↔ Nonempty D.curves.Generator := by
  classical
  constructor
  · rintro ⟨x⟩
    choose f hf hfi using x.alpha_mem
    have hinj : Injective f := fun i j h => by rw [← hfi i, h, hfi j]
    have himg : Finset.univ.image f = x.points :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => hf i) (by
        rw [Finset.card_image_of_injective _ hinj, x.card_points, Finset.card_univ,
          Fintype.card_fin])
    have hsurj : Surjective fun i => (code D F).betaOf (f i) := fun j => by
      obtain ⟨p, hp, rfl⟩ := x.beta_mem j
      rw [← himg, Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      exact ⟨i, rfl⟩
    exact ⟨⟨fun i => Subtype.val (f i), Equiv.ofBijective _
      (Finite.surjective_iff_bijective.1 hsurj), fun i =>
        ⟨(circleOf_eq_iff F).1 (hfi i), mem_circle_circleOf F false (f i)⟩⟩⟩
  · rintro ⟨x⟩
    obtain ⟨σ, hσ⟩ := x.exists_perm
    let f : Fin (D.genus + D.numBasepoints - 1) → D.curves.crossings := fun i =>
      ⟨x.point i, mem_iUnion.2 ⟨i, (hσ i).1⟩, mem_iUnion.2 ⟨_, (hσ i).2⟩⟩
    have hα : ∀ i, circleOf F true (f i) = i := fun i => (circleOf_eq_iff F).2 (hσ i).1
    have hβ : ∀ i, circleOf F false (f i) = σ i := fun i => (circleOf_eq_iff F).2 (hσ i).2
    refine ⟨⟨Finset.univ.map ⟨f, fun i j h => by rw [← hα i, h, hα j]⟩, ?_,
      fun i => ⟨f i, ?_, hα i⟩,
      fun j => ⟨f (σ.symm j), ?_, (hβ _).trans (σ.apply_symm_apply j)⟩⟩⟩
    · exact (Finset.card_map _).trans (Finset.card_fin _)
    · exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩

/-- The positive periodic domains are the same in both diagrams. -/
theorem mem_domainsZero_code [DecidableEq (code D F).Point] (x : (code D F).Generator)
    (φ : D.curves.Chain) :
    φ ∈ (code D F).domainsZero x x ↔ D.curves.IsPeriodicDomain D.orientation φ :=
  ⟨fun h => ⟨fun p hp => (alphaBoundary_code D F φ ⟨p, hp⟩).symm.trans
      ((congrFun h.1 ⟨p, hp⟩).trans (sub_self _)),
    fun i => (basepoint_code D F φ i).symm.trans (h.2 i)⟩,
  fun h => ⟨funext fun p : D.curves.crossings => (alphaBoundary_code D F φ p).trans
      ((h.1 p p.2).trans (sub_self _).symm),
    fun i => (basepoint_code D F φ i).trans (h.2 i)⟩⟩

/-- `PointedHeegaardDiagram.IsAdmissible` holds for the combinatorial diagram of a pointed Heegaard
diagram if and only if the diagram has no generator or
`Canon.Floer.Heegaard.PointedHeegaardDiagram.IsAdmissible` holds for it. -/
theorem isAdmissible_code_iff [DecidableEq (code D F).Point] :
    (code D F).IsAdmissible ↔ IsEmpty D.curves.Generator ∨ D.IsAdmissible := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty D.curves.Generator with hemp | hne
    · exact .inl hemp
    obtain ⟨x⟩ := (nonempty_generator_code D F).2 hne
    exact .inr fun φ hφ hpos => h x φ ((mem_domainsZero_code D F x φ).2 hφ) hpos
  · intro h x φ hφ hpos
    have hne := (nonempty_generator_code D F).1 ⟨x⟩
    exact h.resolve_left (not_isEmpty_iff.2 hne) φ ((mem_domainsZero_code D F x φ).1 hφ) hpos

end Published.Links.Heegaard

end
