/-
The second cohomology modulo two of an oriented integral homology sphere.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualityClosed
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.AlgebraicTopology.PrismCochain
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Manifold3.HomologySphere

/-!
# Second cohomology modulo two of a homology sphere

In a path connected space choose a one-simplex from a base point to every point.  A one-simplex
minus the two chosen simplices at its ends is a cycle.  If all one-cycles bound, an integral
one-cocycle is therefore a coboundary, and so by Poincaré duality all two-cycles of an oriented
integral homology sphere bound.  Then the value of a two-cocycle on a chain bounding the
one-cycle of a simplex gives a cochain with that coboundary.

* `GaugeAnalysis.HomologySphereFrame.exists_coboundary_eq_of_acyclic`: cocycles of degree two are
  coboundaries when one- and two-cycles bound.
* `GaugeAnalysis.HomologySphereFrame.exists_coboundary_eq_modTwo`: so `H²(M; ℤ/2) = 0` for an
  oriented integral homology sphere `M`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Finsupp
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.HomologySphereFrame

variable {X : Type} [TopologicalSpace X]

/-- A path as a singular one-simplex, with its two end points as faces. -/
theorem exists_simplex_of_joined {a b : X} (h : Joined a b) :
    ∃ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      (TopCat.toSSet.obj (TopCat.of X)).δ 1 σ =
          SingularSimplex.ofMap (ContinuousMap.const _ a) ∧
        (TopCat.toSSet.obj (TopCat.of X)).δ 0 σ =
          SingularSimplex.ofMap (ContinuousMap.const _ b) := by
  let γ := h.somePath
  have hc : Continuous fun s : stdSimplex ℝ (Fin 2) => γ.extend ((s : Fin 2 → ℝ) 1) :=
    γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)
  refine ⟨SingularSimplex.ofMap ⟨_, hc⟩, ?_, ?_⟩ <;>
    rw [SingularSimplex.δ_ofMap] <;>
    refine congrArg _ (ContinuousMap.ext fun s => ?_) <;>
    rw [Subsingleton.elim s (stdSimplex.vertex 0)] <;>
    simp [stdSimplex.map_vertex, Fin.succAbove]

/-- In a path connected space there is a section of the boundary on one-chains, up to a multiple
of a base point: a map `s` of chains with `∂ (σ - s (∂ σ)) = 0` for every one-simplex `σ`. -/
theorem exists_cone [PathConnectedSpace X] :
    ∃ s : singularChain X 0 →ₗ[ℤ] singularChain X 1, ∀ c : singularChain X 1,
      singularChainBoundary X 1 (c - s (singularChainBoundary X 1 c)) = 0 := by
  obtain ⟨p⟩ : Nonempty X := PathConnectedSpace.nonempty
  choose γ hγ₁ hγ₀ using fun b : X => exists_simplex_of_joined (PathConnectedSpace.joined p b)
  have hpoint : ∀ v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌,
      SingularSimplex.ofMap (ContinuousMap.const _
        (SingularSimplex.toMap v (stdSimplex.vertex 0))) = v := fun v =>
    SingularSimplex.ext_toMap fun t => by
      rw [SingularSimplex.toMap_ofMap]
      exact congrArg (SingularSimplex.toMap v) (Subsingleton.elim _ _)
  let s : singularChain X 0 →ₗ[ℤ] singularChain X 1 :=
    Finsupp.linearCombination ℤ fun v =>
      single (γ (SingularSimplex.toMap v (stdSimplex.vertex 0))) 1
  let base := SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 1)) p)
  have hσ : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      singularChainBoundary X 1 (single σ 1) =
        single ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) 1 -
          single ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) 1 := fun σ => by
    refine (singularChainBoundary_single_succ 0 σ 1).trans ?_
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  have hs : ∀ v, singularChainBoundary X 1 (s (single v 1)) = single v 1 - single base 1 := by
    intro v
    simp only [s, Finsupp.linearCombination_single, one_smul]
    rw [hσ, hγ₀, hγ₁, hpoint]
  refine ⟨s, fun c => ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    simp only [map_add, map_sub] at h₁ h₂ ⊢
    linear_combination (norm := module) h₁ + h₂
  | single σ r =>
    rw [← Finsupp.smul_single_one σ r, map_smul, map_smul, ← smul_sub, map_smul]
    refine smul_eq_zero_of_right r ?_
    rw [map_sub, hσ, map_sub, map_sub, hs, hs]
    abel

/-- **Cocycles of degree two are coboundaries** when every cycle of degree one and two bounds. -/
theorem exists_coboundary_eq_of_acyclic [PathConnectedSpace X] {A : Type*} [CommRing A]
    (h₁ : ∀ z : singularChain X 1, singularChainBoundary X 1 z = 0 →
      ∃ a, singularChainBoundary X 2 a = z)
    (h₂ : ∀ z : singularChain X 2, singularChainBoundary X 2 z = 0 →
      ∃ a, singularChainBoundary X 3 a = z)
    {φ : singularCochain X A 2} (hφ : φ ∈ singularCocyclesB A X A 2) :
    ∃ ψ, singularCoboundary A X A 1 ψ = φ := by
  obtain ⟨s, hs⟩ := exists_cone (X := X)
  choose d hd using fun σ => h₁ _ (hs (single σ 1))
  let ev : singularChain X 2 →ₗ[ℤ] A := Finsupp.linearCombination ℤ φ
  have hkill : ∀ e : singularChain X 3, ev (singularChainBoundary X 3 e) = 0 := fun e => by
    induction e using Finsupp.induction_linear with
    | zero => simp
    | add e₁ e₂ h₁ h₂ => simp [h₁, h₂]
    | single τ r =>
      rw [← Finsupp.smul_single_one τ r, map_smul, map_smul]
      refine smul_eq_zero_of_right r ?_
      have h := congrFun (mem_singularCocycles_iff.1 hφ) τ
      rw [singularCoboundary_apply_eq_sum] at h
      show Finsupp.linearCombination ℤ φ _ = 0
      rw [singularChainBoundary_single_succ 2 τ 1, map_sum, ← h.trans (Pi.zero_apply τ)]
      simp only [map_zsmul, Finsupp.linearCombination_single, one_smul]
  refine ⟨fun σ => ev (d σ), funext fun τ => ?_⟩
  let D : singularChain X 2 :=
    ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) • d ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)
  have hτ : singularChainBoundary X 2 (single τ 1) =
      ∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
        single ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) 1 :=
    singularChainBoundary_single_succ 1 τ 1
  have hD : singularChainBoundary X 2 (D - single τ 1) = 0 := by
    have h0 : singularChainBoundary X 1 (singularChainBoundary X 2 (single τ 1)) = 0 :=
      singularChainBoundary_singularChainBoundary_succ 1 _
    have hsum : singularChainBoundary X 2 D = singularChainBoundary X 2 (single τ 1) -
        s (singularChainBoundary X 1 (singularChainBoundary X 2 (single τ 1))) := by
      simp only [D, hτ, map_sum, map_zsmul, hd, smul_sub, Finset.sum_sub_distrib]
    rw [map_sub, hsum, h0, map_zero, sub_zero, sub_self]
  obtain ⟨e, he⟩ := h₂ _ hD
  have hev : ev D = φ τ := by
    have := hkill e
    rwa [he, map_sub, sub_eq_zero, Finsupp.linearCombination_single, one_smul] at this
  rw [singularCoboundary_apply_eq_sum, ← hev]
  simp only [D, map_sum, map_zsmul]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **`H²(M; ℤ/2) = 0`** for an oriented integral homology sphere. -/
theorem exists_coboundary_eq_modTwo (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {φ : singularCochain M (ZMod 2) 2}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) M (ZMod 2) 2) :
    ∃ ψ, singularCoboundary (ZMod 2) M (ZMod 2) 1 ψ = φ := by
  obtain ⟨-, -, -, -, hconn, hH⟩ := hM
  have := hconn
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 hconn
  have h₁ : ∀ z : singularChain M 1, singularChainBoundary M 1 z = 0 →
      ∃ a, singularChainBoundary M 2 a = z := fun z hz => by
    obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff z 0 hz (map_zero _)).1
      (@Subsingleton.elim ((singularChainComplexB ℤ M).homology 1) hH _ _)
    exact ⟨a, ha.trans (sub_zero z)⟩
  refine exists_coboundary_eq_of_acyclic h₁ (fun z hz => ?_) hφ
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨μ, hμ⟩ :=
    Manifold.exists_isFundamentalCycle_of_compactSpace o (finrank_euclideanSpace_fin (𝕜 := ℝ))
  obtain ⟨α, hα, a, ha⟩ :=
    Manifold.IsFundamentalCycle.exists_capChain_sub_eq_boundary (o := o) hμ
      (p := 0) (q := 1) rfl hz
  -- an integral one-cocycle is a coboundary
  obtain ⟨s, hs⟩ := exists_cone (X := M)
  have hα' : α ∈ singularCoboundariesB ℤ M ℤ 1 := by
    let ev : singularChain M 1 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ α
    refine mem_singularCoboundaries_succ_iff.2
      ⟨fun v => ev (s (single v 1)), funext fun σ => ?_⟩
    obtain ⟨b, hb⟩ := h₁ _ (hs (single σ 1))
    have h0 : ev (singularChainBoundary M 2 b) = 0 := by
      show Finsupp.linearCombination ℤ α _ = 0
      rw [← linearCombination_singularCoboundary, mem_singularCocycles_iff.1 hα]
      simp
    rw [hb, map_sub, sub_eq_zero, Finsupp.linearCombination_single, one_smul,
      singularChainBoundary_single_succ, map_sum, map_sum] at h0
    rw [singularCoboundary_apply_eq_sum, h0]
    simp only [map_zsmul]
  have hbz : singularChainBoundary M 3 μ = 0 := Manifold.IsFundamentalCycle.boundary_eq_zero hμ
  obtain ⟨b, hb⟩ := exists_singularChainBoundary_eq_capChain_sub_left 2 1 3 rfl
    (α := α) (α' := 0) (by simpa using hα') μ hbz
  refine ⟨b - a, ?_⟩
  rw [map_sub, hb, ha]
  simp [capChain, Finsupp.linearCombination_apply]

end GaugeAnalysis.HomologySphereFrame

end
