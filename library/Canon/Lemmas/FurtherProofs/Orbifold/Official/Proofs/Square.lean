/-
The square of the differential of the instanton complex of a marked bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TorusSet
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ClassNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwistedFibre
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.VertexCobordism
import Canon.Lemmas.FurtherProofs.WebHomology.SharpIrreducible

/-!
# The square of the differential of a marked bifold

The official complex of a marked bundle is the quotient of a complex over the orbifold.  There the
square of the differential is zero, so this is true for the official differential.

## Main results

* `FurtherProofs.Orbifold.Official.IsQuotient.differential_differential`: one bundle.
* `InstantonWeb.FloerData.differential_comp_self`: **the square of the differential.**
* `InstantonWeb.SharpData.differential_comp_self`: the complex of `J♯` of a web.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

/-- The square of the differential of a quotient of a complex. -/
theorem IsQuotient.differential_differential {X C : Type*} [Fintype X]
    {d : (C →₀ ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2} {D : Matrix X X (ZMod 2)} {p : X → C}
    {Γ : Subgroup (Equiv.Perm X)} (h : IsQuotient d D p Γ) (hD : D * D = 0) (s : X) :
    d (d (.single (p s) 1)) = 0 := by
  classical
  have h1 (v : X →₀ ZMod 2) : d (v.mapDomain p) =
      (∑ t, v t • Finsupp.equivFunOnFinite.symm (D t)).mapDomain p := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      simp only [Finsupp.mapDomain_add, map_add, hv, hw, Finsupp.add_apply, add_smul,
        Finset.sum_add_distrib]
    | single t c =>
      rw [← Finsupp.smul_single_one t c, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
        map_smul, h.differential_eq, ← Finsupp.mapDomain_smul]
      congr 1
      rw [Finset.sum_eq_single t (fun u _ hu => by simp [hu.symm]) (by simp)]
      simp
  rw [h.differential_eq, h1]
  convert Finsupp.mapDomain_zero
  ext t
  simpa [Matrix.mul_apply, Finsupp.finsetSum_apply] using congrFun₂ hD s t

end FurtherProofs.Orbifold.Official

namespace InstantonWeb.FloerData

open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {K U w : Set M}
  {a : FloerData (𝓡 3) K U w}

local instance : BorelSpace M := ⟨rfl⟩

/-- **The square of the differential** is zero if the critical connections have no automorphisms but
the identity. -/
theorem differential_comp_self_of_isFree (hf : Official.IsFree a) :
    a.differential ∘ₗ a.differential = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨S, ⟨hS', hSK⟩, hS⟩ := exists_isSmoothTerm a.metric a.isOriented a.convex_domain
    a.perturbation c.spin c.isConnection
  obtain ⟨hN, hN'⟩ := isRegularModTwo_markedSlice (isSlight_compl_regular a.atlas) hS hS'
  obtain ⟨B, hB, hBK, hπ⟩ := FurtherProofs.InstantonKnot.exists_isClosed_allAvoid a.perturbation
  obtain ⟨Γ, hΓ⟩ := exists_isQuotient hS hf hN
  have hc' := GaugeAnalysis.BifoldConnection.isIso_refl c
  obtain ⟨b, -, hb⟩ := exists_carries (c' := c) hS hc'.1 hc'.2.2 hc
  refine hb ▸ hΓ.differential_differential (hN.differential_mul_self hN' hB
    (compl_compl B ▸ hSK _ hπ) (fun y hy => ?_) fun y hy => ?_) ⟦b⟧
  · obtain ⟨V, hV, hi⟩ := (lift_mem_regular_iff_notMem (A := a.atlas) y).2
      (hBK.notMem_of_mem_left hy)
    refine ⟨V, hV, fun u _ => le_trans (encard_le_one_iff.2 fun v v' hv hv' => ?_) one_le_two⟩
    exact hi hv.1 hv'.1 (hv.2.trans hv'.2.symm)
  · refine isTwistedAt_quaternionBundle a.metric a.isOriented a.convex_domain c.isConnection ?_
    by_contra h
    obtain ⟨V, hV, hi⟩ := (lift_mem_regular_iff_notMem (A := a.atlas) y).2 h
    exact hy V hV hi

/-- **The square of the differential** is zero if the marking is strong: no marked connection has an
automorphism but the identity. -/
theorem differential_comp_self (h : ∀ (c : MarkedConnection a.atlas U w)
    (τ : FrameZeroForm a.atlas), c.IsIso c τ → ∀ i, ∀ x ∈ a.atlas.domain i, τ i x = 1) :
    a.differential ∘ₗ a.differential = 0 :=
  differential_comp_self_of_isFree fun c => h c.1

/-- So the homology is that of a complex: all boundaries are cycles. -/
theorem range_differential_le_cycles (h : ∀ (c : MarkedConnection a.atlas U w)
    (τ : FrameZeroForm a.atlas), c.IsIso c τ → ∀ i, ∀ x ∈ a.atlas.domain i, τ i x = 1) :
    LinearMap.range a.differential ≤ a.cycles :=
  LinearMap.range_le_ker_iff.2 (differential_comp_self h)

end InstantonWeb.FloerData

/-- **The square of the differential** of the complex of `J♯` is zero, for every web. -/
theorem InstantonWeb.SharpData.differential_comp_self {K : Web} (a : SharpData K) :
    a.data.differential ∘ₗ a.data.differential = 0 := by
  have : ConnectedSpace ThreeSphere := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact FloerData.differential_comp_self_of_isFree (FurtherProofs.WebHomology.isFree_data a)
