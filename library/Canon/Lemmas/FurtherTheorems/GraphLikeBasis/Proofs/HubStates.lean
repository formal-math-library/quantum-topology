/-
States of a graph whose edges all end in one vertex.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ContractionStates

/-!
# States round a vertex

The curves of a state in the disc of a vertex join different edges there.  Strands which run
straight through some of these edges continue the curves to the other ends of the edges.

## Main results

* `FurtherTheorems.GraphLikeBasis.joinsApart_hub`: the curves join different edges.
-/

open scoped Manifold ContDiff
open Set Function TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {σ : Fin nE → ℕ} {D : ∀ e, Diagram (σ e) (σ e)}
  {C : Set F}

/-- **States round a vertex.**  If the strands run straight through some edges at a vertex, which
are no loops, then the curves in its disc and these strips join points of different edges. -/
theorem joinsApart_hub (hC : G.IsTangleState σ D C) {v : Fin nV} (hv : (G.halfEdges v).card ≠ 1)
    (s : Finset (G.halfEdges v)) (hl : ∀ h ∈ s, G.ends h.1.1 (!h.1.2) ≠ v)
    (hD : ∀ h ∈ s, D h.1.1 = Diagram.id _) :
    JoinsApart (C ∩ (G.disc v ∪ ⋃ h ∈ s, edgeStrip G h.1.1))
      fun h => range (G.endPoint σ h.1.1 (if h ∈ s then !h.1.2 else h.1.2)) := by
  classical
  have hend : ∀ {h : Fin nE × Bool}, h ∈ G.halfEdges v → G.ends h.1 h.2 = v := fun hh =>
    (Finset.mem_filter.1 hh).2
  have hinj : ∀ h ∈ s, ∀ h' : G.halfEdges v, h'.1.1 = h.1.1 → h' = h := fun h hh h' he => by
    refine Subtype.ext (Prod.ext he ((Bool.eq_or_eq_not h'.1.2 h.1.2).resolve_right fun h2 => ?_))
    exact hl h hh (by rw [← h2, ← he, hend h'.2])
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, if_false] at hx ⊢
    obtain ⟨h, hh, h', hh', hne, j, j', hj⟩ := hC.2.2.2 v hv x hx
    refine ⟨⟨h, hh⟩, ⟨h', hh'⟩, fun h => hne (congrArg Subtype.val h), _, ⟨j, rfl⟩, _,
      ⟨j', rfl⟩, ?_⟩
    rw [← hj, vertexPoints_eq_iUnion]
  | insert h₀ s hh₀ ih =>
    have h0 := Finset.mem_insert_self h₀ s
    have hA := ih (fun h hh => hl h (Finset.mem_insert_of_mem hh))
      (fun h hh => hD h (Finset.mem_insert_of_mem hh))
      (fun h hh => hinj h (Finset.mem_insert_of_mem hh))
    have hne : ∀ h ∈ s, h.1.1 ≠ h₀.1.1 := fun h hh he => hh₀ (hinj h₀ h0 h he ▸ hh)
    have hsd : ∀ (h : G.halfEdges v) b, range (G.endPoint σ h.1.1 b) ⊆ edgeStrip G h.1.1 := by
      rintro h b _ ⟨j, rfl⟩
      exact G.endPoint_mem_strip _ _ _ _
    have hds : ∀ h : G.halfEdges v, range (G.endPoint σ h.1.1 h.1.2) ⊆ G.disc v := by
      rintro h _ ⟨j, rfl⟩
      have := G.strip_end_mem_disc h.1.1 h.1.2 (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo j))
      rwa [hend h.2] at this
    have h1 := hA.union (i₀ := h₀) (L := edgeStrip G h₀.1.1)
      (S' := range (G.endPoint σ h₀.1.1 !h₀.1.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Finset.set_biUnion_insert, union_left_comm, union_comm (edgeStrip G _)]
      convert h1 using 1
      funext h
      by_cases hh : h = h₀
      · subst hh
        simp
      · simp [hh]
    · exact (isCompact_disc G v).isClosed.union
        (s.finite_toSet.isClosed_biUnion fun h _ => (isCompact_strip G _).isClosed)
    · exact (isCompact_strip G _).isClosed
    · exact finite_iUnion fun h => finite_range _
    · intro h
      by_cases hh : h ∈ s
      · rw [if_pos hh]
        exact (hsd h _).trans ((subset_biUnion_of_mem (u := fun h : G.halfEdges v =>
          edgeStrip G h.1.1) hh).trans subset_union_right)
      · rw [if_neg hh]
        exact (hds h).trans subset_union_left
    · intro h hh
      refine (disjoint_strip_strip G fun he => hh ?_).mono (hsd h _) (hsd h₀ _)
      exact hinj h₀ h0 h he
    · have h2 : (⋃ h ∈ s, edgeStrip G h.1.1) ∩ edgeStrip G h₀.1.1 = ∅ :=
        (disjoint_iUnion₂_left.2 fun h hh => disjoint_strip_strip G (hne h hh)).inter_eq
      have h3 := strip_inter_disc_ends G (e := h₀.1.1) (b := h₀.1.2)
        (by rw [hend h₀.2]; exact (hl h₀ h0).symm)
      rw [hend h₀.2] at h3
      rw [if_neg hh₀, ← hC.2.1, inter_assoc, union_inter_distrib_right, h2, union_empty, inter_comm
        (G.disc v), h3]
    · exact finite_range _
    · refine disjoint_union_right.2 ⟨?_, ?_⟩
      · refine (G.disjoint_disc _ _ (hl h₀ h0)).mono_left ?_
        rintro _ ⟨j, rfl⟩
        exact G.strip_end_mem_disc _ _ (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo j))
      · exact disjoint_iUnion₂_right.2 fun h hh =>
          (disjoint_strip_strip G (hne h hh).symm).mono_left (hsd h₀ _)
    · intro y hy
      obtain ⟨j, hj⟩ := exists_endPoint_of_id hC (hD h₀ h0) hy h₀.1.2
      rw [if_neg hh₀]
      exact ⟨_, ⟨j, rfl⟩, _, ⟨j, rfl⟩, hj⟩

end FurtherTheorems.GraphLikeBasis
