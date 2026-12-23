/-
The fundamental group of the union with a simply connected open set.
-/
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Lemmas.FundamentalGroup.UnionKernel

/-!
# Attaching a simply connected open set

Let `U` and `O` be open sets with a path connected overlap, `O` simply connected and `U` path
connected.  Then the fundamental group of `U ∪ O` is a quotient of that of `U`.  If every closed
curve of the overlap is a power of one of them, then this curve is the only relator.

## Main results

* `FundamentalGroup.surjective_map_inclusion_union`
* `FundamentalGroup.ker_map_inclusion_union`
-/

open Set unitInterval Function

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {U O : Set X}

/-- **Attaching a simply connected open set** along a path connected overlap: the group of the
first open set maps onto that of the union. -/
theorem surjective_map_inclusion_union (hU : IsOpen U) (hO : IsOpen O) (hOs : IsSimplyConnected O)
    (hUO : IsPathConnected (U ∩ O)) (y : ↥U) :
    Surjective (map (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ O)) y) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ γ =>
  have hemb : Topology.IsEmbedding (Subtype.val : ↥(U ∪ O) → X) := .subtypeVal
  have himg : ∀ {s : Set X}, s ⊆ U ∪ O → (Subtype.val : ↥(U ∪ O) → X) '' (Subtype.val ⁻¹' s) = s :=
    fun hs => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hs]
  obtain ⟨q, hq, hγq⟩ := exists_homotopic_forall_mem (J := Unit)
    (A := (Subtype.val : ↥(U ∪ O) → X) ⁻¹' U) (B := fun _ => Subtype.val ⁻¹' O)
    (hU.preimage continuous_subtype_val) (fun _ => hO.preimage continuous_subtype_val)
    (fun _ _ h => (h rfl).elim) (fun x => x.2.imp id fun h => ⟨(), h⟩)
    (fun _ => by rwa [← hemb.isSimplyConnected_image, himg subset_union_right])
    (fun _ => by
      rw [← preimage_inter]
      rwa [hemb.isInducing.isPathConnected_iff, himg (inter_subset_left.trans subset_union_left)])
    y.2 y.2 γ
  let q' : Path y y := (q.map continuous_subtype_val).subtypeMk hq
  exact ⟨fromPath (Path.Homotopic.Quotient.mk q'), (Path.Homotopic.Quotient.eq.2 hγq).symm⟩

/-- **Attaching a simply connected open set** whose overlap has only powers of one closed curve
kills exactly the normal closure of this curve. -/
theorem ker_map_inclusion_union (hU : IsOpen U) (hO : IsOpen O) (hUc : IsPathConnected U)
    (hOs : IsSimplyConnected O) (c : C(Circle, ↥U)) (hc : ∀ z, (c z : X) ∈ O)
    (hover : ∀ γ : C(Circle, ↥U), (∀ z, (γ z : X) ∈ O) →
      ∃ β : C(Circle, Circle), γ.Homotopic (c.comp β))
    {y : ↥U} {r : FundamentalGroup ↥U y} (hr : RepresentsLoop r c) :
    (map (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ O)) y).ker =
      Subgroup.normalClosure {r} := by
  refine le_antisymm (fun g hg => ?_) (Subgroup.normalClosure_le_normal ?_)
  · refine (QuotientGroup.eq_one_iff g).1 (map_eq_one_of_map_inclusion_union hU hO hUc
      (QuotientGroup.mk' (Subgroup.normalClosure {r})) (fun γ hγ => ?_) hg)
    obtain ⟨β, hβ⟩ := hover γ hγ
    have hr1 : QuotientGroup.mk' (Subgroup.normalClosure {r}) r = 1 :=
      (QuotientGroup.eq_one_iff r).2 (Subgroup.subset_normalClosure rfl)
    exact ((KillsLoop.of_representsLoop hr hr1).comp_circleMap β).of_homotopic hβ.symm
  · have : SimplyConnectedSpace ↥O := hOs
    let c' : C(Circle, ↥O) := ⟨fun z => ⟨(c z).1, hc z⟩, by fun_prop⟩
    obtain ⟨g, hg⟩ := exists_representsLoop (c' 1) c'
    have hn := (hg.eq_one_iff_nullhomotopic.1 (Subsingleton.elim _ _)).comp_right
      (ContinuousMap.inclusion (subset_union_right : O ⊆ U ∪ O))
    exact singleton_subset_iff.2 ((hr.map _).eq_one_iff_nullhomotopic.2 hn)

end FundamentalGroup
