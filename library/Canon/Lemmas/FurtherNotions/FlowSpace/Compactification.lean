/-
The compactification of a set with a Gromov product.
-/
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Compactification by a Gromov product

Let `p` be a symmetric function on pairs of points with `min (p x y) (p y z) ≤ p x z + δ`.  The sets
where `p` is large, with the diagonal, are a uniform structure.  If finitely many points are close
to all others in each of these sets, then the completion is a compact metric space, and a group that
changes `p` by bounded amounts acts on it.

## Main results

* `FurtherNotions.FlowSpace.exists_compactification`
-/

open Set Filter Topology Uniformity UniformSpace

namespace FurtherNotions.FlowSpace

universe u v

/-- A set with a Gromov product is dense in a compact metric space where two points are close
exactly if their product is large; a group that changes products by bounded amounts acts on it. -/
theorem exists_compactification {G : Type u} {X : Type v} [Group G] [MulAction G X]
    {p : X → X → ℝ} {δ : ℝ} (hsymm : ∀ x y, p x y = p y x)
    (hmin : ∀ x y z, min (p x y) (p y z) ≤ p x z + δ)
    (hfin : ∀ r, ∃ F : Set X, F.Finite ∧ ∀ x, ∃ y ∈ F, x = y ∨ r ≤ p x y)
    (hact : ∀ g : G, ∃ C, ∀ x y, p x y ≤ p (g • x) (g • y) + C) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : MulAction G Z)
      (_ : ContinuousConstSMul G Z) (ι : X → Z), (∀ (g : G) x, ι (g • x) = g • ι x) ∧
      DenseRange ι ∧ (∀ r, ∃ ε > 0, ∀ x y, dist (ι x) (ι y) < ε → x = y ∨ r ≤ p x y) ∧
      ∀ ε > 0, ∃ r, ∀ x y, r ≤ p x y → dist (ι x) (ι y) < ε := by
  let V : ℕ → SetRel X X := fun n => {q | q.1 = q.2 ∨ n ≤ p q.1 q.2}
  have hV : Antitone V := fun m n h q hq => hq.imp_right fun hq => (Nat.cast_le.2 h).trans hq
  have hb : (⨅ n, 𝓟 (V n)).HasBasis (fun _ => True) V := hasBasis_iInf_principal hV.directed_ge
  let U : UniformSpace X := .ofCore
    { uniformity := ⨅ n, 𝓟 (V n)
      refl := hb.ge_iff.2 fun n _ => by
        rintro ⟨x, y⟩ (rfl : x = y)
        exact Or.inl rfl
      symm := (hb.tendsto_iff hb).2 fun n _ => ⟨n, trivial, fun q hq => hq.imp Eq.symm fun h => by
        rwa [hsymm]⟩
      comp := hb.ge_iff.2 fun n _ => by
        refine mem_of_superset (mem_lift' (hb.mem_of_mem (i := n + ⌈δ⌉₊) trivial)) ?_
        rintro ⟨x, z⟩ ⟨y, h1, h2⟩
        simp only [V, mem_ofPred_eq, Nat.cast_add] at h1 h2 ⊢
        rcases h1 with rfl | h1
        · exact h2.imp_right fun h => le_trans (by simp) h
        rcases h2 with rfl | h2
        · exact Or.inr (le_trans (by simp) h1)
        have := (le_min h1 h2).trans (hmin x y z)
        exact Or.inr (by linarith [Nat.le_ceil δ]) }
  have hU : (𝓤 X).HasBasis (fun _ => True) V := hb
  have : (𝓤 X).IsCountablyGenerated :=
    inferInstanceAs (IsCountablyGenerated (⨅ n, 𝓟 (V n)))
  let m := UniformSpace.pseudoMetricSpace X
  have : UniformContinuousConstSMul G X := ⟨fun g => by
    obtain ⟨C, hC⟩ := hact g
    refine (hU.tendsto_iff hU).2 fun n _ => ⟨n + ⌈C⌉₊, trivial, fun q hq => ?_⟩
    simp only [V, mem_ofPred_eq, Nat.cast_add] at hq ⊢
    refine hq.imp (congrArg _) fun hq => ?_
    linarith [Nat.le_ceil C, hC q.1 q.2]⟩
  have htb : TotallyBounded (univ : Set X) := by
    refine hU.totallyBounded_iff.2 fun n _ => ?_
    obtain ⟨F, hF, h⟩ := hfin n
    refine ⟨F, hF, fun x _ => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h x
    exact mem_iUnion₂.2 ⟨y, hy, hxy⟩
  refine ⟨Completion X, inferInstance, ?_, inferInstance, inferInstance, (↑),
    fun g x => Completion.coe_smul g x, Completion.denseRange_coe, fun r => ?_, fun ε hε => ?_⟩
  · have h1 := (htb.image (Completion.uniformContinuous_coe X)).closure
    rw [image_univ, Completion.denseRange_coe.closure_range] at h1
    exact ⟨h1.isCompact_of_isClosed isClosed_univ⟩
  · obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 (hU.mem_of_mem (i := ⌈r⌉₊) trivial)
    refine ⟨ε, hε, fun x y hxy => ?_⟩
    rw [Completion.dist_eq] at hxy
    exact (h hxy).imp_right (Nat.le_ceil r).trans
  · obtain ⟨n, -, hn⟩ := hU.mem_iff.1 (Metric.dist_mem_uniformity hε)
    refine ⟨n, fun x y hxy => ?_⟩
    rw [Completion.dist_eq]
    exact hn (show (x, y) ∈ V n from Or.inr hxy)

end FurtherNotions.FlowSpace
