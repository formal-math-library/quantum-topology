/-
Regular trajectories of singular connections and operators which are onto between Sobolev spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.FramingForms
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Framing
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice
import Canon.Lemmas.FurtherProofs.SingularForms.SobolevDomain

/-!
# Regular trajectories on Sobolev spaces

A trajectory of the perturbed Chern-Simons functional is regular if its linearised operator is onto
on the smooth sections which decay exponentially.  When the critical points are non-degenerate, this
holds exactly when the operator is onto between the Sobolev spaces of the metric and of the model
connection.

## Main results

* `SingularInstanton.IsFlowLine.isRegularPath_iff_surjOn`.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set Filter SingularInstanton
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- A map of good sections is onto exactly when the operator is which realises it after isomorphisms
of the spaces. -/
private theorem surjective_iff_surjOn {U P W E W' E' : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup P] [Module ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [CompleteSpace W'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {U₀ : Submodule ℝ U} {P₀ : Submodule ℝ P} {Q₀ : Set (U → ℝ)}
    (R : FloerAnalysis.Orientation.Realisation U₀ P₀ Q₀ W' E') {D : U → P} {L : W →L[ℝ] E}
    (hL : L.IsFredholm) (a : W' ≃L[ℝ] W) (b : E ≃L[ℝ] E')
    (h : R.Realises D (b.toContinuousLinearMap ∘L L ∘L a.toContinuousLinearMap)) :
    Function.Surjective L ↔ SurjOn D U₀ P₀ := by
  have h1 := SeidelSmith.StripIndex.surjective_iff _ h (FloerAnalysis.isFredholm_equiv_comp hL a b).1
  have h2 : Function.Surjective (b.toContinuousLinearMap ∘L L ∘L a.toContinuousLinearMap) ↔
      Function.Surjective L :=
    (b.comp_surjective (L ∘ a)).trans (a.surjective_comp L)
  exact h2.symm.trans h1

section Slice

variable {N : SliceDatum (𝓡 3)} [Nonempty N.Slice] {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ht : N.term.IsTrajectory X Y a)
  (hN : N.term.IsRegular) {c : ℝ →ᵇ N.ZeroTerm}
  (hc : ∀ t, c t = N.term.limitTerm (ht.isFlowLine.isConnectionPath.isConnection t))
include hN hc

/-- The operator of a trajectory between non-degenerate critical points is Fredholm, and it is onto
exactly when the trajectory is regular. -/
private theorem isFredholm_line : (N.line c).IsFredholm ∧
    (N.term.IsOntoAlong ht.isFlowLine.isConnectionPath ↔ Function.Surjective (N.line c)) := by
  have : SecondCountableTopology N.Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) N.Slice
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  have hF := SliceDatum.isField_pathForm hE ht
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have e := (SliceDatum.operator_eq hF hC).symm.trans
      (SliceDatum.operator_eq_line ht.isFlowLine.isConnectionPath hF hc)
  exact e ▸ ⟨ht.isFredholm_sliceDeriv hE hN hF.1 hF.2 hC,
    ht.isOntoAlong_iff_surjective hE hN hF.2 hC⟩

/-- **Regular trajectories over the orbifold** are those along which the linearised operator is onto
between the spaces of square integrable sections. -/
private theorem isOntoAlong_iff {V : Set ℍ[ℝ]} {G : Gram} {𝒮 : WeightedSpaces N V G}
    {D : PairPath → PairPath} (hD : 𝒮.IsLine D c) :
    N.term.IsOntoAlong ht.isFlowLine.isConnectionPath ↔
      SurjOn ((cylinderData V G).extend D 0) ((cylinderData V G).domain D 0)
        ((cylinderData V G).values 0) := by
  obtain ⟨h1, h2⟩ := isFredholm_line ht hN hc
  have h4 : c - .const ℝ ((0 : ℝ) • .id ℝ _) = c := by
    ext t x
    simp
  have h5 := hD.realises 0
  rw [h4, SliceDatum.pairLine_eq] at h5
  rw [h2, hD.domain_eq, ← 𝒮.coe_values]
  exact surjective_iff_surjOn _ h1 _ _ h5

end Slice

end FurtherProofs.Orbifold

namespace SingularInstanton

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {A₀ α β : Form} {f : Form → ℝ} {A : ℝ → Form}

/-- **A trajectory is regular exactly when its linearised operator `D_A : L²₁ → L²` is onto.**  The
domain consists of the square integrable sections over the cylinder whose covariant derivatives
are square integrable, for the metric and the model connection. -/
theorem IsFlowLine.isRegularPath_iff_surjOn (hA : IsFlowLine Γ.complement G A₀ f α β A)
    (hf : IsTame Γ.complement G A₀ f) (hG : IsOrbifoldMetric Γ G) (hA₀ : IsSingularModel Γ A₀)
    (h : ∀ β ∈ criticalSet Γ.complement G A₀ f, HasInjectiveHessian Γ.complement G A₀ f β)
    (hα : α ∈ criticalSet Γ.complement G A₀ f) (hβ : β ∈ criticalSet Γ.complement G A₀ f) :
    IsRegularPath Γ.complement G A₀ f A ↔
      SurjOn ((cylinderData Γ.complement G).extend (linearizedOperator Γ.complement G f A) 0)
        ((cylinderData Γ.complement G).sobolevSpace (fun _ x => productGram (G x))
          (fun _ => (0, A₀)) 0)
        ((cylinderData Γ.complement G).values 0) := by
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  obtain ⟨N, R, r, v, -, _, hN, hT, -, hv⟩ := hf.exists_sliceDatum hG hA₀ J
  obtain ⟨𝒮, h𝒮⟩ := hN.exists_weightedSpaces
  have : Nonempty N.Slice := by
    obtain ⟨x, hx⟩ := ComplementaryLemmas.nonempty_complement Γ
    obtain ⟨y, -⟩ := hN.subset_range hx
    exact ⟨y⟩
  have ht := hN.isTrajectory_toForm hT hα.1 hβ.1 hA
  have hc := ht.isFlowLine.isConnectionPath
  obtain ⟨c, hc', -⟩ := hN.exists_limitTerm_path hT hα.1 hβ.1 hA hc (hN.isConnection_toForm hα.1)
    (hN.isConnection_toForm hβ.1)
  have hw := hN.isReading.smoothOn_unitField (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) J
  have e : transitionOperator Γ.complement G f (unitField G J.toFun) A (fun _ => 0) =
      linearizedOperator Γ.complement G f A := by
    funext u t
    simp [transitionOperator, linearizedOperator]
  have hD := h𝒮.isLine_transitionOperator hN hT hw hv hA.2.2.1 hc (continuous_const (y := 0))
    (c := c) fun t => by simp [hc']
  have h1 := (hN.isElliptic_transitionOperator hT hw hv hA.2.2.1 hc hc' (continuous_const (y := 0))
    (fun _ => ⟨le_rfl, zero_le_one⟩) 0).1
  rw [e] at hD h1
  have hq := isQuadratic_cylinderData Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter
    (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    fun _ => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG
  rw [← h1.domain_eq hq hq (isOpenPart_cylinderData Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter), hN.isRegularPath_iff hT hA.2.2.1 hc]
  exact isOntoAlong_iff ht (hN.isRegular hT h) hc' hD

end SingularInstanton
