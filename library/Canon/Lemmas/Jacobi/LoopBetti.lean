/-
The loop degree of a connected Jacobi diagram as the dimension of the space of its cycles.
-/
import Canon.Jacobi.LoopPart
import Mathlib.LinearAlgebra.Trace

/-!
# The loop degree is the first Betti number

A cycle of a finite graph is a combination of its half-edges, each read as the edge that starts
there, with opposite coefficients on the two halves of every edge and without boundary.  The
dimension of the space of cycles is the first Betti number of the graph.

## Main definitions

* `Jacobi.Diagram.cycles`: the cycles of the graph of a diagram, with rational coefficients.

## Main results

* `Jacobi.TangleDiagram.hasLoopDegree_iff_finrank_cycles`: the loop degree is the dimension of the
  space of cycles.
* `Jacobi.MarkedOpenDiagram.isLoopGraph_iff_finrank_cycles`: the same for the trivalent graphs of
  marked open diagrams, a circle without vertices among them.
* `Jacobi.component_loopPart_eq_sum`: the part of loop degree `n` of a combination of connected
  diagrams is that of the diagrams with the first Betti number `n`.
-/

noncomputable section

namespace Jacobi

open Finsupp

section Chains

variable {H N : Type*} [Fintype H]

/-- The chains that are opposite on the two halves of every edge have one dimension for each
edge. -/
private theorem two_mul_finrank_odd {σ : H → H} (hσ : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) :
    2 * Module.finrank ℚ (LinearMap.ker (LinearMap.id + lmapDomain ℚ ℚ σ)) = Fintype.card H := by
  classical
  set T := lmapDomain ℚ ℚ σ with hT
  have hTT : ∀ f, T (T f) = f := fun f => by
    rw [hT, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp,
      show σ ∘ σ = id from funext hσ, mapDomain_id]
  have hP : LinearMap.IsProj (LinearMap.ker (LinearMap.id + T))
      ((2⁻¹ : ℚ) • (LinearMap.id - T)) := by
    refine ⟨fun f => ?_, fun f hf => ?_⟩
    · rw [LinearMap.mem_ker]
      simp [hTT]
    · have h : T f = -f := (neg_eq_of_add_eq_zero_right hf).symm
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, h, sub_neg_eq_add]
      rw [← two_smul ℚ f, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have htr : LinearMap.trace ℚ _ T = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℚ Finsupp.basisSingleOne, Matrix.trace]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp [hT, hne x]
  have h := hP.trace
  rw [map_smul, map_sub, htr, sub_zero, LinearMap.trace_id, Module.finrank_finsupp_self,
    smul_eq_mul] at h
  have h2 : (Fintype.card H : ℚ) =
      2 * Module.finrank ℚ (LinearMap.ker (LinearMap.id + T)) := by
    rw [← h]
    ring
  exact_mod_cast h2.symm

/-- The dimension of the space of cycles of a connected graph is the number of edges less that of
vertices plus one. -/
private theorem two_mul_finrank_cycles [Fintype N] {σ : H → H} {p : H → N} {a₀ : N}
    (hσ : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x)
    (hc : ∀ a, Relation.ReflTransGen (fun a b => ∃ x, p x = a ∧ p (σ x) = b) a₀ a) :
    2 * Module.finrank ℚ ↥(LinearMap.ker (LinearMap.id + lmapDomain ℚ ℚ σ) ⊓
        LinearMap.ker (lmapDomain ℚ ℚ p)) + 2 * Fintype.card N = Fintype.card H + 2 := by
  set A := LinearMap.ker (LinearMap.id + lmapDomain ℚ ℚ σ) with hA
  set B := (lmapDomain ℚ ℚ p).domRestrict A with hB
  set ε : (N →₀ ℚ) →ₗ[ℚ] ℚ := linearCombination ℚ fun _ => 1 with hε
  have hεp : ∀ f, ε (lmapDomain ℚ ℚ p f) = linearCombination ℚ (fun _ => 1) f := fun f => by
    rw [hε, lmapDomain_apply, linearCombination_mapDomain]
    rfl
  have hle : LinearMap.range B ≤ LinearMap.ker ε := by
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    rw [LinearMap.mem_ker, hB, LinearMap.domRestrict_apply, hεp]
    have h := congrArg (linearCombination ℚ fun _ : H => (1 : ℚ)) (LinearMap.mem_ker.mp hf)
    rw [LinearMap.add_apply, LinearMap.id_apply, map_add, lmapDomain_apply,
      linearCombination_mapDomain, map_zero] at h
    have h' : linearCombination ℚ (fun _ : H => (1 : ℚ)) f +
      linearCombination ℚ (fun _ : H => (1 : ℚ)) f = 0 := h
    linarith
  have hstep : ∀ a, single a (1 : ℚ) - single a₀ 1 ∈ LinearMap.range B := fun a => by
    induction hc a with
    | refl => rw [sub_self]; exact Submodule.zero_mem _
    | tail _ h ih =>
      obtain ⟨x, rfl, rfl⟩ := h
      have hx : single (σ x) (1 : ℚ) - single x 1 ∈ A := by
        rw [hA, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_sub,
          lmapDomain_apply, lmapDomain_apply, mapDomain_single, mapDomain_single, hσ]
        abel
      have := Submodule.add_mem _ ih (LinearMap.mem_range_self B ⟨_, hx⟩)
      rw [hB, LinearMap.domRestrict_apply, map_sub, lmapDomain_apply, lmapDomain_apply,
        mapDomain_single, mapDomain_single] at this
      convert this using 1
      abel
  have hge : LinearMap.ker ε ≤ LinearMap.range B := fun v hv => by
    have key : ∀ v : N →₀ ℚ, v - ε v • single a₀ 1 ∈ LinearMap.range B := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        have := Submodule.add_mem _ hf hg
        rw [map_add, add_smul]
        convert this using 1
        abel
      | single a c =>
        have := Submodule.smul_mem _ c (hstep a)
        simpa [hε, smul_sub] using this
    have := key v
    rwa [LinearMap.mem_ker.mp hv, zero_smul, sub_zero] at this
  have h1 := LinearMap.finrank_range_add_finrank_ker B
  have h2 := LinearMap.finrank_range_add_finrank_ker ε
  have h3 : LinearMap.range ε = ⊤ :=
    LinearMap.range_eq_top.mpr fun c => ⟨single a₀ c, by simp [hε]⟩
  have h4 : Module.finrank ℚ (LinearMap.ker B) =
      Module.finrank ℚ ↥(A ⊓ LinearMap.ker (lmapDomain ℚ ℚ p)) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
    rfl
  rw [h3, finrank_top, Module.finrank_self, Module.finrank_finsupp_self] at h2
  rw [hle.antisymm hge, h4] at h1
  have h5 := two_mul_finrank_odd hσ hne
  rw [← hA] at h5
  omega

end Chains

namespace Diagram

variable {V L : Type*}

/-- The **cycles** of the graph of a diagram with rational coefficients: the combinations of its
half-edges, each read as the edge that starts there, with opposite coefficients on the two halves
of every edge and without boundary. -/
def cycles (G : Diagram V L) : Submodule ℚ (HalfEdge V L →₀ ℚ) :=
  LinearMap.ker (LinearMap.id + lmapDomain ℚ ℚ G.pair) ⊓ LinearMap.ker (lmapDomain ℚ ℚ vertexOf)

/-- The first Betti number of a connected graph from the numbers of vertices and legs. -/
theorem Connected.two_mul_finrank_cycles_add [Fintype V] [Fintype L] {G : Diagram V L}
    (hG : G.Connected) :
    2 * Module.finrank ℚ G.cycles + Fintype.card L = Fintype.card V + 2 := by
  obtain ⟨⟨a₀⟩, hG⟩ := hG
  have h := two_mul_finrank_cycles G.pair_pair G.pair_ne (p := vertexOf) (a₀ := a₀) (hG a₀)
  have hH : Fintype.card (HalfEdge V L) = Fintype.card V * 3 + Fintype.card L := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hH, Fintype.card_sum] at h
  unfold cycles
  omega

end Diagram

open TangleSpace

/-- **The loop degree is the first Betti number** of the graph, and is given to the connected
diagrams alone. -/
theorem TangleDiagram.hasLoopDegree_iff_finrank_cycles {S : Type} (D : TangleDiagram S) (n : ℕ) :
    D.HasLoopDegree n ↔ D.graph.Connected ∧ Module.finrank ℚ D.graph.cycles = n := by
  refine and_congr_right fun hD => ?_
  have := hD.two_mul_finrank_cycles_add
  omega

/-- **The loop graphs by the first Betti number**, which a leg on every edge does not change. -/
theorem MarkedOpenDiagram.isLoopGraph_iff_finrank_cycles {k : Type*} [CommRing k]
    (M : MarkedOpenDiagram k) (n : ℕ) :
    M.IsLoopGraph n ↔ (M.attachGraph fun _ => 1).Connected ∧
      Module.finrank ℚ (M.attachGraph fun _ => 1).cycles = n := by
  refine and_congr_right fun hM => ?_
  have := hM.two_mul_finrank_cycles_add
  rw [Fintype.card_sum] at this
  omega

open Classical in
/-- **The loop parts by the first Betti number.** If the term of degree `d` of a series is a
combination of connected diagrams, then that of its part of loop degree `n` is the combination of
those among them whose graphs have the first Betti number `n`. -/
theorem component_loopPart_eq_sum {k : Type*} [CommRing k] [Invertible (2 : k)]
    {X : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} {d : ℕ} {ι : Type*}
    {s : Finset ι} {c : ι → k} {D : ι → TangleDiagram Unit} (hD : ∀ i ∈ s, (D i).graph.Connected)
    (hX : GradedCompletion.component _ d X = ∑ i ∈ s, c i • of k _ (D i)) (n : ℕ) :
    GradedCompletion.component _ d (loopPart k n X) =
      ∑ i ∈ s with Module.finrank ℚ (D i).graph.cycles = n, c i • of k _ (D i) := by
  rw [show GradedCompletion.component _ d (loopPart k n X) = _ from
    GradedCompletion.component_mapL _ _ d X, hX, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, loopComponent_of]
  simp only [TangleDiagram.hasLoopDegree_iff_finrank_cycles, hD i hi, true_and]
  split_ifs <;> simp

end Jacobi
