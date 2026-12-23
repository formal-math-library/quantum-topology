/-
Capped pieces of the nodes of a glued diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Based
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Steps

/-!
# Capped pieces of nodes

The circles of a capped piece are some of the glued circles, so a system of the right piece is a
family of circles of each capped piece that crosses its lower circles, and a witness of the glued
diagram is one of the capped piece.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.isCircleWitness_of_subfamilies`: witnesses of fewer circles.
* `FloerTheory.BorderedUniqueness.Cap.upper_cappedBased_rightDiagram`: the upper circles.
* `FloerTheory.BorderedUniqueness.Cap.capped_of_node`: the capped pieces of a node.
* `FloerTheory.BorderedUniqueness.Cap.crossesLower_of_capped`: crossings from both capped pieces.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness CutFamily IsWitness IsPeriodicLift liftValue)
open FarFloer.Based.Isotopy (IsDiagramFamily)
open FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

section Subfamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m n' m' : ℕ} {b Q : Set S}
  {a : Fin n → Circle → S} {c : Fin m → Circle → S} {a' : Fin n' → Circle → S}
  {c' : Fin m' → Circle → S}

omit [ChartedSpace ℂ S] in
/-- A family of cuts along circles has one along some of them. -/
theorem exists_subfamily {F : CutFamily S (Fin n)} (hF : range F.curve = range (range ∘ a))
    (hd : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)))
    (ha : range (range ∘ a') ⊆ range (range ∘ a)) :
    ∃ k : Fin n' → Fin n, Injective k ∧ ∃ F' : CutFamily S (Fin n'),
      F'.curve = range ∘ a' ∧ ∀ v x, F.combo (extend k v 0) x = F'.combo v x := by
  choose k hk using fun i => (hF.ge (ha (mem_range_self i)) : range (a' i) ∈ range F.curve)
  have hinj : Injective k := fun i j h => by
    by_contra hne
    have : range (a' i) = range (a' j) := (hk i).symm.trans ((congrArg F.curve h).trans (hk j))
    have hdd : Disjoint (range (a' i)) (range (a' j)) := hd hne
    rw [this, disjoint_self] at hdd
    exact (range_nonempty (a' j)).ne_empty hdd
  refine ⟨k, hinj,
    ⟨F.curve ∘ k, F.cut ∘ k, fun i => F.isCut _, F.disjoint.comp_of_injective hinj,
      fun i => F.isConnected _⟩, funext hk, fun v x => ?_⟩
  refine (Fintype.sum_of_injective k hinj _ _ (fun j hj => ?_) fun i => ?_).symm
  · rw [extend_apply' _ _ _ hj]
    simp
  · simp [hinj.extend_apply]

omit [ChartedSpace ℂ S] in
/-- **A witness serves fewer circles.** -/
theorem isCircleWitness_of_subfamilies (h : IsCircleWitness b Q a c)
    (hda : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)))
    (hdc : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (ha : range (range ∘ a') ⊆ range (range ∘ a)) (hc : range (range ∘ c') ⊆ range (range ∘ c)) :
    IsCircleWitness b Q a' c' := by
  obtain ⟨hoff, F, G, hF, hG, hw⟩ := h
  obtain ⟨k, hk, F', hF', hcF⟩ := exists_subfamily hF hda ha
  obtain ⟨l, hl, G', hG', hcG⟩ := exists_subfamily hG hdc hc
  refine ⟨hoff.mono_right (union_subset_union ?_ ?_), F', G', congrArg range hF',
    congrArg range hG', fun v w L hL hpos => ?_⟩
  · exact iUnion_subset fun i => by
      obtain ⟨j, hj⟩ := ha (mem_range_self i)
      exact hj.symm.subset.trans (subset_iUnion (fun j => range (a j)) j)
  · exact iUnion_subset fun i => by
      obtain ⟨j, hj⟩ := hc (mem_range_self i)
      exact hj.symm.subset.trans (subset_iUnion (fun j => range (c j)) j)
  have hval : ∀ x, liftValue F G (extend k v 0) (extend l w 0) L x = liftValue F' G' v w L x :=
    fun x => by simp only [liftValue, hcF, hcG]
  obtain ⟨hv, hw'⟩ := hw (extend k v 0) (extend l w 0) L
    ⟨fun x => by rw [hcF, hcG]; exact hL.1 x, fun y hy => (hval y).trans (hL.2 y hy)⟩
    fun q hq => (hpos q hq).trans_eq (hval q).symm
  exact ⟨funext fun i => (hk.extend_apply v 0 i).symm.trans (congrFun hv _),
    funext fun i => (hl.extend_apply w 0 i).symm.trans (congrFun hw' _)⟩

end Subfamily

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {c : Fin H.genus → Circle → GluedSurface L H}

/-- The upper circles of a capped piece of a system are the system. -/
theorem upper_cappedBased_rightDiagram (h : IsRightSystem L H c) (hx : CrossesLower L H c)
    (i : Fin 2) : (cappedBased L (rightDiagram h hx) i).upper = c :=
  funext fun j => funext fun s => (right L H).right_inv (h.mem_target j s).1

/-- **The capped pieces of a node**: the system crosses the lower circles and keeps the witness. -/
theorem capped_of_node (h : IsRightNode L H Q c) (i : Fin 2) :
    IsDiagramFamily (cappedBased L H i) c ∧
      CurveFamily.Crosses (cappedBased L H i).lower c ∧
      IsCircleWitness (range (cappedBased L H i).w) Q (cappedBased L H i).lower c := by
  have hu := upper_cappedBased_rightDiagram h.system h.crosses i
  refine ⟨⟨h.system.isSmoothEmbedding, h.system.disjoint, fun m hm => ?_, fun p hp => ?_⟩,
    fun k j s t e => h.crosses _ j s t e, ?_⟩
  · refine (cappedBased L h.diagram i).w_notMem m (Or.inr ?_)
    rw [hu]
    exact hm
  · have hD := (cappedBased L h.diagram i).upper_component p
    rw [hu] at hD
    exact hD hp
  refine isCircleWitness_of_subfamilies h.witness (fun k l hkl => ?_) h.system.disjoint ?_ ?_
  · exact (cappedBased L H i).lower_disjoint hkl
  · rintro _ ⟨k, rfl⟩
    exact ⟨pieceLower L H i (.inr k), congrArg range (lower_pieceLower L H i k)⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨(upperIndex L H).symm (.inr j), ?_⟩
    show range (Sum.elim _ c (upperIndex L H _)) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- A system off the fixed side crosses the glued lower circles when it crosses those of both
capped pieces. -/
theorem crossesLower_of_capped (hc : Disjoint (fixedSide L H) (circleSet c))
    (h : ∀ i, CurveFamily.Crosses (cappedBased L H i).lower c) : CrossesLower L H c := by
  rintro ((a | a) | l) j u t e
  · exact absurd (left_mem_fixedSide L H (alpha_notMem L a u))
      fun hm => disjoint_left.1 hc hm (mem_iUnion.2 ⟨j, t, e.symm⟩)
  · have hk := h 0 (finSumFinEquiv (.inr a)) j
    simp only [comp_apply, cappedIndex, Equiv.symm_apply_apply, Sum.elim_inr] at hk
    exact hk u t e
  · have hk := h l (finSumFinEquiv (.inl 0)) j
    simp only [comp_apply, cappedIndex, Equiv.symm_apply_apply, Sum.elim_inl] at hk
    exact hk u t e

end FloerTheory.BorderedUniqueness.Cap

end
