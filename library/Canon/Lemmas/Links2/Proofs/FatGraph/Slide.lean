/-
Split vertices and slides of fat graphs, in the proofs and in the official sense.
-/
import Canon.Lemmas.Links2.Proofs.Surface.FatGraph
import Canon.Lemmas.Surface.FatGraph.Collapse.Slide
import Canon.Published2.FatGraphMove

/-!
# Split vertices and slides of fat graphs

The proofs on mapping classes split a vertex of a fat graph by a new edge that has two neighbouring
darts at its far end.  This is an official expansion of the vertex.  They also slide a dart along
the dart before it, while officially links slide along the edge after them.  So the official slide
leads back from the new graph to the old one.

## Main results

* `Published2.Links.FatGraph.exists_split_equiv`: split vertices are expanded vertices.
* `Published2.Links.FatGraph.exists_slide_equiv`: official slides undo the slides of the proofs.
-/

open Equiv Equiv.Perm Function

namespace Published2.Links.FatGraph

open SurfaceFatGraph (toFatGraph)
open Surface.FatGraph (splitVertexGraph slideGraph)

/-- If the links of two official fat graphs correspond, with their cyclic orders, then so do the
vertices, provided that every vertex meets a link. -/
theorem exists_vertex_equiv {V W L K : Type*} {Γ : FatGraph V L} {Δ : FatGraph W K}
    (hΓ : Surjective Γ.target) (hΔ : Surjective Δ.target) (δ : L ≃ K)
    (h : ∀ i, Δ.next (δ i) = δ (Γ.next i)) :
    ∃ ν : V ≃ W, ∀ i, Δ.target (δ i) = ν (Γ.target i) := by
  have key (i j) : Γ.target i = Γ.target j ↔ Δ.target (δ i) = Δ.target (δ j) := by
    constructor <;> intro hij
    · exact (Γ.sameCycle i j hij).rel_of_forall_rel_apply
        (r := fun i j => Δ.target (δ i) = Δ.target (δ j))
        ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
        fun i => by rw [← h, Δ.target_next]
    · have := (Δ.sameCycle _ _ hij).rel_of_forall_rel_apply
        (r := fun k l => Γ.target (δ.symm k) = Γ.target (δ.symm l))
        ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
        fun k => by
          obtain ⟨i, rfl⟩ := δ.surjective k
          rw [h, δ.symm_apply_apply, δ.symm_apply_apply, Γ.target_next]
      simpa using this
  have hν (i) : Δ.target (δ i) = Δ.target (δ (surjInv hΓ (Γ.target i))) :=
    (key _ _).1 (surjInv_eq hΓ _).symm
  refine ⟨.ofBijective (fun v => Δ.target (δ (surjInv hΓ v))) ⟨fun v w hvw => ?_, fun w => ?_⟩, hν⟩
  · rw [← surjInv_eq hΓ v, ← surjInv_eq hΓ w]
    exact (key _ _).2 hvw
  · obtain ⟨k, rfl⟩ := hΔ w
    obtain ⟨i, rfl⟩ := δ.surjective k
    exact ⟨Γ.target i, (hν i).symm⟩

/-- Two darts in one cycle of the rotation start at one vertex. -/
theorem target_toFatGraph {G : Surface.FatGraph} {a b : G.Dart} (h : G.SameVertex a b) :
    (toFatGraph G).target a = (toFatGraph G).target b :=
  Quotient.sound h

variable (G : Surface.FatGraph) (a : G.Dart)

/-- The dart before and the dart after a dart start at one vertex. -/
theorem sameVertex_around : G.SameVertex (G.σ⁻¹ a) (G.σ a) :=
  sameCycle_apply_right.2 ⟨1, by simp⟩

/-- The official fat graph in which the vertex of the dart `a` is expanded, so that `a` and the next
dart belong to the new vertex. -/
noncomputable abbrev expanded :
    FatGraph (Option (Quotient (SameCycle.setoid G.σ))) (G.Dart ⊕ Bool) :=
  FatGraphMove.expand (toFatGraph G) (G.σ⁻¹ a) (G.σ a) (target_toFatGraph (sameVertex_around G a))

open Classical in
/-- Every vertex of the expanded graph meets a link. -/
theorem surjective_target_expanded : Surjective (expanded G a).target := by
  rintro (_ | v)
  · exact ⟨.inr true, rfl⟩
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
  have h := sameVertex_around G a
  by_cases hd : d ∈ G.σ.arc (G.σ⁻¹ a) (G.σ a)
  · have hd' : G.SameVertex (G.σ⁻¹ a) d := h.trans (sameCycle_of_mem_arc G.σ h hd)
    exact ⟨.inr false, congrArg some (target_toFatGraph hd')⟩
  · exact ⟨.inl d, if_neg hd⟩

open Classical in
/-- The cyclic orders after the expansion are those of the split graph. -/
theorem next_expanded (i : G.Dart ⊕ Bool) : (expanded G a).next (i.map id not) =
    ((splitVertexGraph G a).σ i).map id not := by
  set δ : G.Dart ⊕ Bool → G.Dart ⊕ Bool := Sum.map id not
  have hδ (x y z) : δ (Equiv.swap x y z) = Equiv.swap (δ x) (δ y) (δ z) :=
    ((Sum.map_injective.2 ⟨injective_id, Bool.not_injective⟩).swap_apply x y z).symm
  have hδ' (x : G.Dart ⊕ Bool) : δ (x.map G.σ id) = (δ x).map G.σ id := by
    rcases x with x | x <;> rfl
  rw [Surface.FatGraph.CanSlide.split_σ_apply, hδ', hδ, hδ, hδ]
  change _ = Sum.map G.σ id (Equiv.swap (.inl (G.σ⁻¹ a)) (.inr false)
    (Equiv.swap (.inl (G.σ a)) (.inr true) (Equiv.swap (.inr false) (.inr true) (δ i))))
  rw [Equiv.swap_comm (.inr false : G.Dart ⊕ Bool)]
  rfl

/-- **Split vertices**: the graph of the proofs in which the vertex of a dart `a` is split is the
official one in which this vertex is expanded, with `a` and the next dart at the new vertex.  The
two ends of the new edge are named the other way round, and there are no marks. -/
theorem exists_split_equiv :
    (expanded G a).marked = ∅ ∧ (expanded G a).markedVertices = ∅ ∧
    (∀ i, (expanded G a).reverse (i.map id not) =
      ((toFatGraph (splitVertexGraph G a)).reverse i).map id not) ∧
    (∀ i, (expanded G a).next (i.map id not) =
      ((toFatGraph (splitVertexGraph G a)).next i).map id not) ∧
    ∃ ν : Quotient (SameCycle.setoid (splitVertexGraph G a).σ) ≃
        Option (Quotient (SameCycle.setoid G.σ)), ∀ i,
      (expanded G a).target (i.map id not) = ν ((toFatGraph (splitVertexGraph G a)).target i) :=
  ⟨rfl, Set.image_empty _, by rintro (i | i) <;> rfl, next_expanded G a, exists_vertex_equiv
    (Γ := toFatGraph (splitVertexGraph G a)) Quotient.mk_surjective
    (surjective_target_expanded G a) (Perm.sumCongr (.refl _) boolNot) (next_expanded G a)⟩

/-! ### Slides -/

variable {G a}

open Classical in
/-- After a slide of the proofs the slid dart is followed by the reverse of the dart along which it
was slid. -/
theorem slideGraph_σ_next (h₂ : G.τ a ≠ G.σ a) (h₃ : G.τ a ≠ G.σ (G.σ a)) :
    (slideGraph G a).σ (G.σ a) = G.τ a := by
  change G.σ (Equiv.swap a (G.σ a) (Equiv.swap (G.σ⁻¹ (G.τ a)) (G.σ a) (G.σ a))) = _
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  · simp
  · exact fun h => h₂ (inv_eq_iff_eq.1 h)
  · exact fun h => h₃ (inv_eq_iff_eq.1 h)

open Classical in
/-- Only the slid dart lies between the dart before it and itself. -/
theorem mem_arc_slideGraph {i : G.Dart} :
    i ∈ (slideGraph G a).σ.arc (G.σ⁻¹ (G.τ a)) (G.σ a) ↔ i = G.σ a := by
  refine ⟨fun h => (SameCycle.eq_of_left h ?_).symm, fun h => h ▸ right_mem_arc _⟩
  rw [IsFixedPt, Perm.mul_apply, Equiv.swap_apply_right]
  exact Surface.FatGraph.CanSlide.slide_σ_pred

variable (h₁ : G.σ a ≠ a) (h₂ : G.τ a ≠ G.σ a) (h₃ : G.τ a ≠ G.σ (G.σ a))

/-- The graph that arises when a dart is slid as in the proofs and then, as an official link, along
the edge after it. -/
noncomputable abbrev slidBack : FatGraph (Quotient (SameCycle.setoid (slideGraph G a).σ)) G.Dart :=
  FatGraphMove.slide (toFatGraph (slideGraph G a)) (G.σ⁻¹ (G.τ a)) (G.σ a)
    (target_toFatGraph ⟨1, Surface.FatGraph.CanSlide.slide_σ_pred⟩)
    (fun h => h₂ ((slideGraph_σ_next h₂ h₃).symm.trans (mem_arc_slideGraph.1 h)))
    fun h => h₁ ((mem_arc_slideGraph.1 h).symm.trans
      ((congrArg G.τ (slideGraph_σ_next h₂ h₃)).trans (G.τ_τ a)))

open Classical in
/-- The official slide gives the old cyclic orders back. -/
theorem next_slidBack : (slidBack h₁ h₂ h₃).next = G.σ := by
  change (slideGraph G a).σ * Equiv.swap (G.σ⁻¹ (G.τ a)) (G.σ a) *
    Equiv.swap (G.σ a) (G.τ ((slideGraph G a).σ (G.σ a))) = _
  rw [slideGraph_σ_next h₂ h₃, G.τ_τ, mul_assoc (G.σ * _), Equiv.swap_mul_self, mul_one,
    Equiv.swap_comm (G.σ a), mul_assoc, Equiv.swap_mul_self, mul_one]

open Classical in
/-- Every vertex meets a link after the official slide. -/
theorem surjective_target_slidBack : Surjective (slidBack h₁ h₂ h₃).target := by
  intro v
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
  by_cases hd : d = G.σ a
  · subst hd
    refine ⟨G.τ a, (if_neg fun h => h₂ (mem_arc_slideGraph.1 h)).trans (target_toFatGraph ?_)⟩
    rw [← slideGraph_σ_next h₂ h₃]
    exact sameCycle_apply_left.2 (SameCycle.refl _ _)
  · exact ⟨d, if_neg fun h => hd (mem_arc_slideGraph.1 h)⟩

/-- **Slides**: when the proofs slide the dart after `a` along `a`, the official slide of this dart
along the edge after it gives the old graph back, without marks.  The dart must be different from
`a` and from the reverse of `a`, and must not already come before the latter. -/
theorem exists_slide_equiv :
    (slidBack h₁ h₂ h₃).marked = ∅ ∧ (slidBack h₁ h₂ h₃).markedVertices = ∅ ∧
    (slidBack h₁ h₂ h₃).reverse = (toFatGraph G).reverse ∧
    (slidBack h₁ h₂ h₃).next = (toFatGraph G).next ∧
    ∃ ν : Quotient (SameCycle.setoid (slideGraph G a).σ) ≃ Quotient (SameCycle.setoid G.σ),
      ∀ i, (toFatGraph G).target i = ν ((slidBack h₁ h₂ h₃).target i) :=
  ⟨rfl, rfl, rfl, next_slidBack h₁ h₂ h₃, exists_vertex_equiv (surjective_target_slidBack h₁ h₂ h₃)
    Quotient.mk_surjective (.refl _) (DFunLike.congr_fun (next_slidBack h₁ h₂ h₃).symm)⟩

end Published2.Links.FatGraph
