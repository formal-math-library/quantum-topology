/-
The inner part of a banded graph with a fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkCut

/-!
# The inner part of a banded graph

A surface retracts by deformation onto a banded graph with a fork.  Without its univalent vertices
and their edges, and without the vertex of the fork and its third edge, the graph is still a
deformation retract.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFork.exists_card_ne_one`: no edge joins two univalent vertices.
* `FurtherTheorems.GraphLikeBasis.IsFork.isDeformationRetract_inner`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool}

/-- In a connected banded graph with a fork no edge joins two univalent vertices. -/
theorem IsFork.exists_card_ne_one [T2Space F] [PreconnectedSpace F] (hf : IsFork G h₁ h₂ h₃)
    (hr : Topology.IsDeformationRetract G.support) (e : Fin nE) :
    ∃ b, (G.halfEdges (G.ends e b)).card ≠ 1 := by
  by_contra! h
  obtain ⟨r, hr, ⟨H⟩⟩ := hr
  have hs : IsPreconnected G.support := by
    have hrange : r '' univ = G.support := by
      rw [image_univ]
      exact Subset.antisymm (range_subset_iff.2 hr) fun x hx => ⟨x, (H.fst_eq_snd hx).symm⟩
    rw [← hrange]
    exact isPreconnected_univ.image _ r.continuous.continuousOn
  have key := (Standardisation.Extraction.iff_of_isPreconnected_support G hs
    (fun v => ∃ b, v = G.ends e b) (fun e' => ?_) (G.ends e false) (G.ends h₃.1 h₃.2)).1 ⟨_, rfl⟩
  · obtain ⟨b, hb⟩ := key
    have := hf.card
    rw [hb, h b] at this
    omega
  · have hb : ∀ b b', G.ends e' b = G.ends e b' → e' = e := fun b b' hbb =>
      congrArg Prod.fst (eq_of_card_eq_one (h := (e, b')) (h' := (e', b)) (h b') hbb)
    constructor
    · rintro ⟨b, hbb⟩
      exact ⟨true, by rw [hb _ _ hbb]⟩
    · rintro ⟨b, hbb⟩
      exact ⟨false, by rw [hb _ _ hbb]⟩

/-- **The inner part** of a banded graph with a fork is a deformation retract. -/
theorem IsFork.isDeformationRetract_inner [T2Space F] [PreconnectedSpace F]
    (hf : IsFork G h₁ h₂ h₃) (hr : Topology.IsDeformationRetract G.support)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) :
    Topology.IsDeformationRetract (partSupport G
      {u | (G.halfEdges u).card ≠ 1 ∧ u ≠ G.ends h₃.1 h₃.2}
      {e | e ≠ h₃.1 ∧ ∀ b, (G.halfEdges (G.ends e b)).card ≠ 1}) := by
  classical
  -- without some univalent vertices
  have key : ∀ U : Finset (Fin nV), (∀ u ∈ U, (G.halfEdges u).card = 1) →
      Topology.IsDeformationRetract (partSupport G {u | u ∉ U} {e | ∀ b, G.ends e b ∉ U}) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have h1 : {u : Fin nV | u ∉ (∅ : Finset (Fin nV))} = univ := by ext; simp
      have h2 : {e | ∀ b, G.ends e b ∉ (∅ : Finset (Fin nV))} = univ := by ext; simp
      rwa [h1, h2, partSupport_univ]
    | insert u U hu ih =>
      intro hU
      obtain ⟨⟨e, b⟩, heb⟩ := Finset.card_eq_one.1 (hU u (Finset.mem_insert_self u U))
      have hm : (e, b) ∈ G.halfEdges u := heb ▸ Finset.mem_singleton_self _
      obtain rfl : G.ends e b = u := (Finset.mem_filter.1 hm).2
      have hcard := hU _ (Finset.mem_insert_self _ U)
      have hend : ∀ e' b', G.ends e' b' = G.ends e b → e' = e ∧ b' = b := fun e' b' h =>
        Prod.ext_iff.1 (eq_of_card_eq_one (h := (e, b)) (h' := (e', b')) hcard h)
      have hother : (G.halfEdges (G.ends e !b)).card ≠ 1 := by
        obtain ⟨b', hb'⟩ := hf.exists_card_ne_one hr e
        rcases Bool.eq_or_eq_not b' b with rfl | rfl
        exacts [absurd hcard hb', hb']
      have hoU : G.ends e (!b) ∉ U := fun h => hother (hU _ (Finset.mem_insert_of_mem h))
      have h1 := GraphLikeBasis.isDeformationRetract_partSupport (fun e' _ b' h => hend e' b' h)
        (V := {u | u ∉ U}) (E := {e | ∀ b, G.ends e b ∉ U}) hu hoU (fun b' => by
          rcases Bool.eq_or_eq_not b' b with rfl | rfl
          exacts [hu, hoU]) (ih fun v hv => hU v (Finset.mem_insert_of_mem hv))
      convert h1 using 2
      · ext v
        simp [and_comm]
      · ext e'
        simp only [Finset.mem_insert, not_or, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
        constructor
        · intro h
          exact ⟨fun b' => (h b').2, fun he => (h b).1 (by rw [he])⟩
        · rintro ⟨h, he⟩ b'
          exact ⟨fun h' => he (hend e' b' h').1, h b'⟩
  have h1 := key (Finset.univ.filter fun u => (G.halfEdges u).card = 1) (by simp)
  have h3 : (G.halfEdges (G.ends h₃.1 h₃.2)).card ≠ 1 := by rw [hf.card]; norm_num
  -- without the vertex of the fork
  have h2 := GraphLikeBasis.isDeformationRetract_partSupport (e := h₃.1) (b := h₃.2)
    (fun e he b h => ?_) (by simpa using h3) (by simpa using hw) (fun b => by
      rcases Bool.eq_or_eq_not b h₃.2 with rfl | rfl
      · simpa using h3
      · simpa using hw) h1
  · convert h2 using 2
    · ext v
      simp
    · ext e
      simp [and_comm]
  · have hm : (e, b) ∈ G.halfEdges (G.ends h₃.1 h₃.2) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [hf.eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd hf.left (by simpa using he !b)
    · exact absurd hf.right (by simpa using he !b)
    · exact ⟨rfl, rfl⟩

end FurtherTheorems.GraphLikeBasis
