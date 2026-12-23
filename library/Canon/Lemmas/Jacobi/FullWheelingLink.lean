import Canon.Jacobi.FullWheeling
import Canon.Jacobi.BoundaryConnectedProjection
import Canon.Jacobi.CompletedWheeling
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.FullSymmetrization
import Canon.Lemmas.Jacobi.FullWheeling
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.RingTheory.GradedCompletionExpMem

/-!
# The Wheeling map of all open diagrams and that of the diagrams with a leg on every component

The library has two symmetrization maps and two Wheeling maps. Those of Chmutov, Duzhin and
Mostovoy act on the open Jacobi diagrams in which every connected component has a leg, and a
gluing that leaves a component without legs is not counted; those of Bar-Natan, Le and Thurston
act on all open diagrams, and a component without legs is kept beside the skeleton. This file
links them: on the diagrams with a leg on every component the two symmetrization maps agree, the
two operators of a strutless diagram agree up to the diagrams with a vacuum component, and the
Wheeling map of the first kind is the part without vacuum components of the Wheeling map of the
second kind.

## Main definitions

* `Jacobi.OpenSpace.strutlessSpan k`: the combinations of the strutless diagrams with a leg on
  every component.

## Main statements

* `Jacobi.FullOpenSpace.symmetrization_ofOpen`: the two symmetrization maps agree on the
  diagrams with a leg on every component, on the circle and on the interval.
* `Jacobi.FullOpenSpace.dropVacuum_symmetrization_diffOp`: for a combination `c` of strutless
  diagrams, `χ ∘ ∂_c` of the diagrams with a leg on every component is the part without vacuum
  components of `χ ∘ ∂_c` of all open diagrams.
* `Jacobi.component_wheelsElement_mem_strutlessSpan`: the terms of the wheels element are
  combinations of strutless diagrams.
* `Jacobi.FullOpenSpace.dropVacuum_wheeling_map_ofOpenAlgHom`: the link of the two Wheeling
  maps.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open TangleSpace

section ring

variable {k : Type*} [CommRing k]

/-- The graph of a diagram with one site, its vertices and legs numbered and the legs then
renamed by `σ`, placed on the skeleton component, is the diagram with its legs listed in the
order given by the numbering and `σ`. -/
theorem of_placed_relabel_graph (closed : Unit → Bool) (T : TangleDiagram Unit) {n m : ℕ}
    (eV : T.V ≃ Fin n) (eL : T.L ≃ Fin m) (σ : Equiv.Perm (Fin m)) :
    SupportSpace.of k closed (placed (((T.graph.relabel eV).relabelLegs eL).relabelLegs σ)) =
      SupportSpace.of k closed
        (T.setLegs () ((List.finRange m).map (eL.trans σ).symm)).toSupport := by
  have hperm : ((List.finRange m).map (eL.trans σ).symm).Perm (T.legs ()) := by
    refine List.perm_of_nodup_nodup_toFinset_eq
      ((List.nodup_finRange m).map (eL.trans σ).symm.injective) (T.legs_nodup ()) ?_
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ => T.mem_legs_unit x, fun _ => ⟨(eL.trans σ) x, by simp⟩⟩
  refine SupportSpace.of_iso ⟨eV, eL.trans σ, ?_, fun x => ?_⟩
  · change ((T.graph.relabel eV).relabelLegs eL).relabelLegs σ = T.graph.map _
    rw [Diagram.relabelLegs_relabel_eq_map, Diagram.relabelLegs, Diagram.map_map]
    congr 1
    ext x
    rcases x with ⟨v, i⟩ | l <;> rfl
  · have hl : (T.setLegs () ((List.finRange m).map (eL.trans σ).symm)).toSupport.legs x =
        (List.finRange m).map (eL.trans σ).symm := T.setLegs_legs_self hperm
    have hmap : (placed (((T.graph.relabel eV).relabelLegs eL).relabelLegs σ)).legs x =
        ((T.setLegs () ((List.finRange m).map (eL.trans σ).symm)).toSupport.legs x).map
          (eL.trans σ) := by
      rw [hl, List.map_map]
      change List.finRange m = _
      have : (⇑(eL.trans σ) ∘ ⇑(eL.trans σ).symm) = id := by
        funext y
        simp
      rw [this, List.map_id]
    rw [hmap]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-- The sum over all orders of the legs of the graph of a diagram with one site, placed on the
skeleton component, is the sum over the orderings of the list of its legs. -/
theorem sum_of_placed_relabel_graph (closed : Unit → Bool) (T : TangleDiagram Unit) {n m : ℕ}
    (eV : T.V ≃ Fin n) (eL : T.L ≃ Fin m) :
    ∑ σ : Equiv.Perm (Fin m), SupportSpace.of k closed
        (placed (((T.graph.relabel eV).relabelLegs eL).relabelLegs σ)) =
      ((T.legs ()).permutations.map fun l =>
        SupportSpace.of k closed (T.setLegs () l).toSupport).sum := by
  have hm : (T.legs ()).length = m := by
    have h1 : T.numLegs () = Fintype.card T.L := T.numLegs_unit
    have h2 : Fintype.card T.L = m := by simpa using Fintype.card_congr eL
    exact h1.trans h2
  rw [List.sum_map_permutations_eq_sum_equiv (T.legs_nodup ()) T.mem_legs_unit hm]
  refine Fintype.sum_equiv ((Equiv.inv (Equiv.Perm (Fin m))).trans
    (Equiv.equivCongr (Equiv.refl (Fin m)) eL.symm)) _ _ fun σ => ?_
  rw [of_placed_relabel_graph, List.ofFn_eq_map]
  rfl

end ring

variable {k : Type*} [Field k] [CharZero k]

/-- The symmetrization map of all open diagrams agrees, on the diagrams with a leg on every
component, with the symmetrization map of these diagrams: both average the diagrams in which the
legs are put on the skeleton component in all orders. The component is the circle when
`closed ()` is true and the interval otherwise. -/
theorem symmetrization_ofOpen (closed : Unit → Bool)
    (hs : ((fun _ : Unit => SiteKind.asterisk) () = SiteKind.asterisk ∧
        skeletonKinds closed () = SiteKind.interval) ∨
      (((fun _ : Unit => SiteKind.asterisk) () = SiteKind.asterisk ∨
        (fun _ : Unit => SiteKind.asterisk) () = SiteKind.circledAsterisk) ∧
        skeletonKinds closed () = SiteKind.circle))
    (hκ : ∀ t : Unit, t ≠ () → skeletonKinds closed t = (fun _ : Unit => SiteKind.asterisk) t)
    (x : OpenSpace k) :
    symmetrization k closed (ofOpen k x) =
      SupportSpace.ofTangle (closed := closed)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (skeletonKinds closed) hs hκ x) := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
  | hof T =>
    have h : symmetrizationAt k () (fun _ => SiteKind.asterisk) (skeletonKinds closed) hs hκ
        (TangleSpace.of k _ T) = ((T.numLegs ()).factorial : k)⁻¹ •
          ((T.legs ()).permutations.map fun l =>
            TangleSpace.of k (skeletonKinds closed) (T.setLegs () l)).sum :=
      TangleSpace.lift_of _ _ _ _ _ _ T
    rw [ofOpen_of, cls, symmetrization_of, sum_of_placed_relabel_graph, h, map_smul,
      map_list_sum, List.map_map, T.numLegs_unit]
    congr 2
    refine List.map_congr_left fun l _ => ?_
    exact (SupportSpace.ofTangle_of (closed := closed) (T.setLegs () l)).symm

/-- On the diagrams with a leg on every component, the symmetrization map of all open diagrams
onto the circle is the symmetrization map `χ : B → A` of these diagrams. -/
theorem symmetrization_ofOpen_circle (x : OpenSpace k) :
    symmetrization k (fun _ : Unit => true) (ofOpen k x) =
      SupportSpace.ofTangle (closed := fun _ : Unit => true)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) x) :=
  symmetrization_ofOpen (fun _ : Unit => true) _ _ x

/-- On the diagrams with a leg on every component, the symmetrization map of all open diagrams
onto the interval is the symmetrization map of these diagrams onto the interval. -/
theorem symmetrization_ofOpen_interval (x : OpenSpace k) :
    symmetrization k (fun _ : Unit => false) (ofOpen k x) =
      SupportSpace.ofTangle (closed := fun _ : Unit => false)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) x) :=
  symmetrization_ofOpen (fun _ : Unit => false) _ _ x

/-! ### The operators of a strutless diagram -/

/-- The symmetrization of a graph with a trivalent vertex that is joined to no leg, that is,
with a component without legs, is a combination of diagrams with a vacuum component. -/
theorem dropVacuum_symmetrization_cls_eq_zero (closed : Unit → Bool) {V L : Type*} [Fintype V]
    [Fintype L] (G : Diagram V L) (h : ∃ v : V, ∀ l : L, ¬ G.Linked (Sum.inl v) (Sum.inr l)) :
    SupportSpace.dropVacuum k closed (symmetrization k closed (cls k G)) = 0 := by
  classical
  rw [cls, symmetrization_of, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  intro σ _
  rw [SupportSpace.dropVacuum_of, if_neg]
  intro hbc
  have hG : ((G.relabel (Fintype.equivFin V)).relabelLegs (Fintype.equivFin L)).relabelLegs σ =
      G.map (Equiv.sumCongr (Equiv.prodCongr (Fintype.equivFin V) (Equiv.refl (Fin 3)))
        ((Fintype.equivFin L).trans σ)) := by
    rw [Diagram.relabelLegs_relabel_eq_map, Diagram.relabelLegs, Diagram.map_map]
    congr 1
    ext x
    rcases x with ⟨v, i⟩ | l <;> rfl
  have hbc' : ∀ w : Fin (Fintype.card V), ∃ l' : Fin (Fintype.card L),
      (((G.relabel (Fintype.equivFin V)).relabelLegs (Fintype.equivFin L)).relabelLegs σ).Linked
        (Sum.inl w) (Sum.inr l') := hbc
  rw [hG] at hbc'
  obtain ⟨v, hv⟩ := h
  obtain ⟨l, hl⟩ := (Diagram.forall_exists_linked_map_iff G _ _).mp hbc' v
  exact hv l hl

end FullOpenSpace

namespace SupportSpace

variable {k : Type*} [CommRing k] {X : Type}

/-- A Jacobi diagram on a skeleton, in which every component has a univalent vertex, has no
vacuum component: its class is fixed by the map that kills the diagrams with a vacuum
component. -/
theorem dropVacuum_ofTangle (closed : X → Bool) (y : TangleSpace k (skeletonKinds closed)) :
    dropVacuum k closed (ofTangle y) = ofTangle y := by
  classical
  induction y using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]
  | hof T =>
    rw [ofTangle_of, dropVacuum_of, if_pos]
    exact T.linked_leg

end SupportSpace

namespace FullOpenSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k]

/-- The operator of a strutless diagram `C` on all open diagrams and its operator on the diagrams
with a leg on every component agree, after symmetrization, up to the diagrams with a vacuum
component: a gluing of `C` into `D` either gives a diagram with a leg on every component, which
both operators count, or a diagram with a component without legs, which the first operator
keeps and whose symmetrization has a vacuum component. -/
theorem dropVacuum_symmetrization_diffOp_of_of (closed : Unit → Bool)
    (hs : ((fun _ : Unit => SiteKind.asterisk) () = SiteKind.asterisk ∧
        skeletonKinds closed () = SiteKind.interval) ∨
      (((fun _ : Unit => SiteKind.asterisk) () = SiteKind.asterisk ∨
        (fun _ : Unit => SiteKind.asterisk) () = SiteKind.circledAsterisk) ∧
        skeletonKinds closed () = SiteKind.circle))
    (hκ : ∀ t : Unit, t ≠ () → skeletonKinds closed t = (fun _ : Unit => SiteKind.asterisk) t)
    (C D : TangleDiagram Unit) (hC : C.graph.LegsOnVertices) :
    SupportSpace.dropVacuum k closed (symmetrization k closed
        (diffOp k (ofOpen k (TangleSpace.of k _ C)) (ofOpen k (TangleSpace.of k _ D)))) =
      SupportSpace.ofTangle (closed := closed)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (skeletonKinds closed) hs hκ
          (Jacobi.diffOp k () (Or.inl rfl) (TangleSpace.of k _ C) (TangleSpace.of k _ D))) := by
  classical
  rw [ofOpen_of, ofOpen_of, diffOp_cls_cls, map_sum, map_sum, Jacobi.diffOp_of_of]
  unfold TangleDiagram.diffOp
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hφ : C.GlueAdmissible D φ
  · have h := symmetrization_ofOpen closed hs hκ (TangleSpace.of k _ (C.glueInto D φ hφ))
    rw [ofOpen_of] at h
    rw [dif_pos ⟨fun l => D.mem_legs_unit (φ l), hφ⟩, ← h]
    change SupportSpace.dropVacuum k closed
      (symmetrization k closed (cls k (C.glueInto D φ hφ).graph)) = _
    rw [h, SupportSpace.dropVacuum_ofTangle]
  · rw [dif_neg fun h => hφ h.2, map_zero, map_zero]
    refine dropVacuum_symmetrization_cls_eq_zero closed _ ?_
    by_contra hno
    refine hφ ⟨(C.graph.sum D.graph).glueValid_of_involutive (Diagram.matching_matching φ),
      Diagram.glueProper_sum_matching hC D.graph φ, fun v => ?_⟩
    by_contra hv
    exact hno ⟨v, fun l hl => hv ⟨l, hl⟩⟩

end FullOpenSpace

namespace OpenSpace

open TangleSpace TangleDiagram

variable (k : Type*) [CommRing k]

/-- The combinations of the strutless open diagrams with a leg on every component: the span of
the classes of the diagrams in which every leg is joined by its edge to a trivalent vertex. -/
def strutlessSpan : Submodule k (OpenSpace k) :=
  Submodule.span k {x | ∃ C : TangleDiagram Unit, C.graph.LegsOnVertices ∧
    x = TangleSpace.of k _ C}

variable {k}

/-- The class of a strutless diagram is a combination of strutless diagrams. -/
theorem of_mem_strutlessSpan {C : TangleDiagram Unit} (hC : C.graph.LegsOnVertices) :
    TangleSpace.of k _ C ∈ strutlessSpan k :=
  Submodule.subset_span ⟨C, hC, rfl⟩

variable [Invertible (2 : k)]

/-- The empty diagram is strutless, and the disjoint union of two strutless diagrams is
strutless: the combinations of strutless diagrams are closed under the product. -/
instance strutlessSpan.gradedMonoid :
    SetLike.GradedMonoid (fun _ : ℕ => strutlessSpan k) where
  one_mem := by
    rw [OpenSpace.one_def]
    exact of_mem_strutlessSpan fun l => l.elim
  mul_mem := fun _ _ x y hx hy => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨D, hD, rfl⟩ := hy
        rw [OpenSpace.of_mul_of]
        exact of_mem_strutlessSpan (hC.sum hD)
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
      | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x x' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

end OpenSpace

/-- Every term of the wheels element of the algebra of the open diagrams with a leg on every
component is a combination of strutless diagrams: the products of wheels are strutless. -/
theorem component_wheelsElement_mem_strutlessSpan (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    GradedCompletion.component _ d (wheelsElement k) ∈ OpenSpace.strutlessSpan k := by
  obtain ⟨P, hΩ, -, -, hP⟩ := exists_wheelsElement_eq_exp k
  rw [hΩ]
  refine GradedCompletion.component_exp_mem (𝒮 := fun _ : ℕ => OpenSpace.strutlessSpan k) P
    (fun m => ?_) d
  rw [hP]
  exact Submodule.smul_mem _ _
    (OpenSpace.of_mem_strutlessSpan (C := wheelDiagram m) fun l => ⟨(l, 0), rfl⟩)

namespace FullOpenSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k]

/-- The operator link. For a combination `c` of strutless open diagrams with a leg on every
component and any combination `y` of such diagrams, the operator of `c` on all open diagrams,
followed by the symmetrization and by the removal of the diagrams with a vacuum component, is
the operator `Jacobi.diffOp` of `c` followed by the symmetrization of the diagrams with a leg on
every component. -/
theorem dropVacuum_symmetrization_diffOp (closed : Unit → Bool)
    (hs : ((fun _ : Unit => SiteKind.asterisk) () = SiteKind.asterisk ∧
        skeletonKinds closed () = SiteKind.interval) ∨
      (((fun _ : Unit => SiteKind.asterisk) () = SiteKind.asterisk ∨
        (fun _ : Unit => SiteKind.asterisk) () = SiteKind.circledAsterisk) ∧
        skeletonKinds closed () = SiteKind.circle))
    (hκ : ∀ t : Unit, t ≠ () → skeletonKinds closed t = (fun _ : Unit => SiteKind.asterisk) t)
    {c : OpenSpace k} (hc : c ∈ OpenSpace.strutlessSpan k) (y : OpenSpace k) :
    SupportSpace.dropVacuum k closed (symmetrization k closed
        (diffOp k (ofOpen k c) (ofOpen k y))) =
      SupportSpace.ofTangle (closed := closed)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (skeletonKinds closed) hs hκ
          (Jacobi.diffOp k () (Or.inl rfl) c y)) := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨C, hC, rfl⟩ := hc
    induction y using TangleSpace.induction_on with
    | h0 => simp only [map_zero]
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul r y hy => simp only [map_smul, hy]
    | hof D => exact dropVacuum_symmetrization_diffOp_of_of closed hs hκ C D hC
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add c c' _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | smul r c _ h => simp only [map_smul, LinearMap.smul_apply, h]

/-- The operator link on the circle: for a combination `c` of strutless diagrams, `χ ∘ ∂_c` on
the diagrams with a leg on every component is the part without vacuum components of `χ ∘ ∂_c`
on all open diagrams. -/
theorem dropVacuum_symmetrization_diffOp_circle {c : OpenSpace k}
    (hc : c ∈ OpenSpace.strutlessSpan k) (y : OpenSpace k) :
    SupportSpace.dropVacuum k (fun _ : Unit => true) (symmetrization k (fun _ : Unit => true)
        (diffOp k (ofOpen k c) (ofOpen k y))) =
      SupportSpace.ofTangle (closed := fun _ : Unit => true)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (Jacobi.diffOp k () (Or.inl rfl) c y)) :=
  dropVacuum_symmetrization_diffOp (fun _ : Unit => true) _ _ hc y

/-! ### The two Wheeling maps -/

omit [CharZero k] in
/-- A combination of diagrams of degree `d` with one site is a combination of diagrams with at
most `4 * d` legs: a diagram of degree `d` has `2 * d` vertices. -/
theorem degreePart_le_legsLE (κ : Unit → SiteKind) (d : ℕ) :
    TangleSpace.degreePart k κ d ≤ TangleSpace.legsLE k κ () (4 * d) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  refine TangleSpace.of_mem_legsLE k κ () D ?_
  have h1 : D.numLegs () = Fintype.card D.L := D.numLegs_unit
  obtain ⟨r, hr⟩ := D.even_card_halfEdge
  unfold TangleDiagram.degree at hD
  omega

/-- **The link of the two Wheeling maps.** Let `x` be a series of open diagrams with a leg on
every component. The Wheeling map `Υ = χ ∘ ∂_Ω` of all open diagrams, applied to `x` seen as a
series of open diagrams, and the Wheeling map of the diagrams with a leg on every component,
applied to `x`, have the same terms up to the diagrams with a vacuum component: the term of
degree `d` of the second is the term of degree `d` of the first with the diagrams with a vacuum
component removed. -/
theorem dropVacuum_wheeling_map_ofOpenAlgHom
    (x : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (d : ℕ) :
    SupportSpace.dropVacuum k (fun _ : Unit => true)
        ((wheeling k (GradedCompletion.map (ofOpenAlgHom k) (ofOpenAlgHom_mem_degreePart k) x) :
          ℕ → SupportSpace k (fun _ : Unit => true)) d) =
      SupportSpace.ofTangle (closed := fun _ : Unit => true)
        (GradedCompletion.component (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle))
          d (completedWheeling k x)) := by
  have hx : GradedCompletion.component _ d x ∈
      TangleSpace.legsLE k (fun _ : Unit => SiteKind.asterisk) () (4 * d) :=
    degreePart_le_legsLE _ d (GradedCompletion.component_mem d x)
  have hR : GradedCompletion.component
      (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) d (completedWheeling k x) =
      ∑ m ∈ Finset.range (4 * d + 1),
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (Jacobi.diffOp k () (Or.inl rfl)
            (GradedCompletion.component _ m (wheelsElement k))
            (GradedCompletion.component _ d x)) := by
    rw [completedWheeling, LinearMap.comp_apply, _root_.Jacobi.completedSymmetrization,
      GradedCompletion.component_mapL, GradedCompletion.component_mapL,
      wheelingMap_eq_diffOpUpTo k () (Or.inl rfl) hx, diffOpUpTo_apply, LinearMap.sum_apply,
      map_sum]
  rw [hR, wheeling_apply_eq_sum, GradedCompletion.component_map,
    ← map_ofOpenAlgHom_wheelsElement, map_sum, map_sum]
  refine Eq.trans ?_ (map_sum (SupportSpace.ofClosedSpace k) _ _).symm
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [GradedCompletion.component_map]
  exact dropVacuum_symmetrization_diffOp_circle
    (component_wheelsElement_mem_strutlessSpan k m) _

end FullOpenSpace

end Jacobi

end
