/-
The signs of trajectories and their orientations by the translations of time.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Signs
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices

/-!
# Trajectories and the translations of time

A trajectory of index one is oriented by the translations of time.  The sign of this orientation and
those of framings of the two ends give the sign of the trajectory.

## Main result

* `SingularInstanton.AuxData.IsReadOver.isTrajectorySign_iff`: **the sign of a trajectory.**
-/

open scoped Manifold Quaternion Topology
open Set Filter SingularInstanton
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.AuxData.IsReadOver

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)}
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]}
  {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric} {α β : Form} {ι : Type*}
  {x : ι → N.ZeroTerm} {ε₀ : ℝ} {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i j : ι}

/-- **The sign of a trajectory** is the product of the signs of framings of its ends and of its
orientation by the translations of time. -/
theorem isTrajectorySign_iff (h : a.IsReadOver J N R r v 𝒮)
    (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hα : α ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
    (hi : N.term.limitTerm (h.isSphere.isConnection_toForm hα.1) = x i)
    (hj : N.term.limitTerm (h.isSphere.isConnection_toForm hβ.1) = x j) {A : a.paths α β}
    (hA : IsFlowLine Γ.complement a.metric M a.perturbation α β A) {κ : a.PathOrientation α β}
    (hκ : κ.IsTranslation A) {s : ℤ} (hs : κ.orientation A =
      (cylinderData Γ.complement a.metric).signClass
        (linearizedOperator Γ.complement a.metric a.perturbation A)
          (𝒮.HasSign (h.pathTerm hα.1 hβ.1 A) (ς (.inl j) (.inl i))) s)
    {p q : Border PairPath PairPath} {sp sq τ : ℤ}
    (hp : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric J.toFun) α) p)
    (hq : (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric J.toFun) β) q)
    (hp' : 𝒮.HasSign (v.switch (x i)) (ς (.inl i) (.inr i)) p sp)
    (hq' : 𝒮.HasSign (v.switch (x j)) (ς (.inl j) (.inr j)) q sq) :
    IsTrajectorySign Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) p q A τ ↔
      τ = s * sp * sq := by
  obtain ⟨b, hb, hm, hn, hv⟩ := hκ
  rw [hs] at hb
  have hc := h.isPathOver hα.1 hβ.1 A
  obtain ⟨⟨c, hc₁⟩, h1⟩ := h.isReadBy.isTransportSign_path_iff h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq hc.mem
      hc.isEndedPath.isConnectionPath (a := h.pathTerm hα.1 hβ.1 A) (fun _ => rfl)
      (hi ▸ (h.tendsto_pathTerm hα.1 hβ.1 A).1) (hj ▸ (h.tendsto_pathTerm hα.1 hβ.1 A).2) hς
  have h2 : IsTrajectorySign Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) p q
      A (s * sp * sq) :=
    ⟨b, c, hm, hn, hb.1, hv, hc₁, (h1 c hc₁ hb.1.1 hp.1 hq.1 hb.2 hp' hq').2 (by
      rw [Border.productSign, hm, zero_mul, pow_zero, one_mul])⟩
  obtain ⟨C, _, cls, σ₀, σ, ε, k, -, h3⟩ := ha.exists_isCountedBy ⟨α, hα⟩ J
  have h4 (τ : ℤ) := h3.isTrajectorySign_iff (τ := τ)
    ⟨hα, hβ, rfl, rfl, hA, b, by simp [hm, hn], hb.1⟩ hp hq
  exact ⟨fun h5 => ((h4 _).1 h5).trans ((h4 _).1 h2).symm, fun e => e ▸ h2⟩

end SingularInstanton.AuxData.IsReadOver
