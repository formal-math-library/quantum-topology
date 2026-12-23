/-
Spectral flows of paths of interactions in the quasi-local algebra.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.GeneratingInteraction
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet

/-!
# Spectral flows in the quasi-local algebra

The spectral flows of a path of interactions in growing volumes converge, when the pieces of its
generators have bounds with summable pair sums, and an interaction generates the limit.

* `FurtherTheorems.SpectralFlow.pathTerm`: the terms of the path in the quasi-local algebra.
* `FurtherTheorems.SpectralFlow.exists_isEvolution_flow`: the spectral flow in a volume.
* `FurtherTheorems.SpectralFlow.exists_interaction_flow`: the interaction that generates the limit.
-/

open Set Filter MeasureTheory LatticeDynamics Quantum.Lattice Quantum.SpectralFlow
open scoped CStarAlgebra Topology

namespace FurtherTheorems.SpectralFlow

/-- A solution for all times is a propagator on the unit interval. -/
theorem IsEvolution.isPropagator {A : Type*} [CStarAlgebra A] {D : ℝ → A} {U : ℝ → ℝ → A}
    (h : IsEvolution D U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : IsPropagator D s (U s) :=
  ⟨hs, fun t _ => h.mem_unitary s t, h.self s, fun t _ => by
    rw [neg_I_smul_mul_eq_generatorField]; exact (h.hasDerivAt s t).hasDerivWithinAt⟩

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ℝ → ∀ X : Finset V, VolumeOp d X}

/-- The terms of a path of interactions in the quasi-local algebra, as functions of the clamped
parameter. -/
noncomputable def pathTerm (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) (X : Finset V) (r : ℝ) : A :=
  ι X (Φ (clamp r) X)

/-- The terms of a continuous self-adjoint path are local terms. -/
theorem isTermFamily_pathTerm (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hc : ∀ X, ContinuousOn (fun s => Φ s X) (Icc 0 1)) {b : Finset V → ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ b X) :
    IsTermFamily (localRange ι) id b (pathTerm ι Φ) where
  mem X _ := apply_mem_localRange X _
  isSelfAdjoint X r := (hsa _ (clamp_mem r) X).map _
  continuous X := (map_continuous (ι X)).comp ((hc X).comp_continuous continuous_clamp clamp_mem)
  norm_le X r := (NonUnitalStarAlgHom.norm_apply_le (ι X) _).trans (hb _ (clamp_mem r) X)

/-- The Hamiltonian of a volume is the sum of the terms inside it. -/
theorem map_volumeHamiltonian (hι : IsQuasiLocalAlgebra d ι) (Ψ : ∀ X : Finset V, VolumeOp d X)
    (Λ : Finset V) :
    ι Λ (Quantum.Lattice.volumeHamiltonian Ψ Λ) = ∑ X ∈ Λ.powerset, ι X (Ψ X) := by
  rw [Quantum.Lattice.volumeHamiltonian, map_sum,
    ← Finset.sum_coe_sort Λ.powerset fun X => ι X (Ψ X)]
  exact Finset.sum_congr rfl fun X _ => hι.apply_includeOp _ _

/-- The derivatives of a self-adjoint path are self-adjoint. -/
theorem isSelfAdjoint_derivInteraction (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hd : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (X : Finset V) : IsSelfAdjoint (derivInteraction Φ s X) := by
  have h := ((hd X).differentiableOn one_ne_zero s hs).hasDerivWithinAt
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one s hs)
    (h.star.congr (fun r hr => ((hsa r hr X).star_eq).symm) ((hsa s hs X).star_eq).symm) h

/-- The derivatives of a continuously differentiable path are continuous. -/
theorem continuousOn_derivInteraction (hd : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (X : Finset V) : ContinuousOn (fun s => derivInteraction Φ s X) (Icc 0 1) :=
  (hd X).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- The images of the terms of a continuously differentiable path are differentiable. -/
theorem hasDerivWithinAt_map (hd : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) (X : Finset V)
    {B : Type*} [CStarAlgebra B] (f : VolumeOp d X →⋆ₐ[ℂ] B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => f (Φ r X)) (f (derivInteraction Φ r X)) (Icc 0 1) r :=
  (({ f.toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous f } :
    VolumeOp d X →L[ℝ] B).hasFDerivAt).comp_hasDerivWithinAt r
      (((hd X).differentiableOn one_ne_zero r hr).hasDerivWithinAt)

/-- **The spectral flow in a volume** is the conjugation by the solutions for the generator of the
terms inside it. -/
theorem exists_isEvolution_flow (hι : IsQuasiLocalAlgebra d ι)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hd : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) {W : ℝ → ℝ} (hW : Integrable W)
    (Λ : Finset V) :
    ∃ U : ℝ → ℝ → A, IsEvolution (fun r => smearedEvolution W (∑ X ∈ Λ.powerset, pathTerm ι Φ X r)
        (∑ X ∈ Λ.powerset, pathTerm ι (derivInteraction Φ) X r)) U ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
        flow (-W) (fun r => ι Λ (Quantum.Lattice.volumeHamiltonian (Φ r) Λ)) s t a =
          star (U s t) * a * U s t := by
  set D : ℝ → A := fun r => smearedEvolution W (∑ X ∈ Λ.powerset, pathTerm ι Φ X r)
    (∑ X ∈ Λ.powerset, pathTerm ι (derivInteraction Φ) X r) with hD
  have hcont : ∀ {Ψ : ℝ → ∀ X : Finset V, VolumeOp d X},
      (∀ X, ContinuousOn (fun s => Ψ s X) (Icc 0 1)) →
      Continuous fun r => ∑ X ∈ Λ.powerset, pathTerm ι Ψ X r := fun h =>
    continuous_finsetSum _ fun X _ =>
      (map_continuous (ι X)).comp ((h X).comp_continuous continuous_clamp clamp_mem)
  have hself : ∀ {Ψ : ℝ → ∀ X : Finset V, VolumeOp d X},
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Ψ s X)) → ∀ r,
      IsSelfAdjoint (∑ X ∈ Λ.powerset, pathTerm ι Ψ X r) := fun h r =>
    isSelfAdjoint_sum _ fun X _ => (h _ (clamp_mem r) X).map _
  have hDc : Continuous D := continuous_smearedEvolution hW (hcont fun X => (hd X).continuousOn)
    (hself hsa) (hcont (continuousOn_derivInteraction hd))
  have hDs : ∀ r, IsSelfAdjoint (D r) := fun r => isSelfAdjoint_smearedEvolution W (hself hsa r)
    (hself (fun s hs => isSelfAdjoint_derivInteraction hsa hd hs) r)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hDc.continuousOn
  have hDK : ∀ r, ‖D r‖ ≤ K.toNNReal := fun r => by
    have h := hK _ (clamp_mem r)
    simp only [hD, pathTerm, clamp_of_mem (clamp_mem r)] at h ⊢
    exact h.trans (le_max_left _ _)
  obtain ⟨U, h1, h2, h3, h4, -⟩ := exists_propagator hDc hDs hDK
  have hU : IsEvolution D U := ⟨h1, h2, h3, h4⟩
  refine ⟨U, hU, fun s hs t ht a => flow_neg_eq_conj (hU.isPropagator hs) (fun r hr => ?_) ht a⟩
  have hder : HasDerivWithinAt (fun r => ι Λ (Quantum.Lattice.volumeHamiltonian (Φ r) Λ))
      (∑ X ∈ Λ.powerset, ι X (derivInteraction Φ r X)) (Icc 0 1) r := by
    simp only [map_volumeHamiltonian hι]
    exact HasDerivWithinAt.fun_sum fun X _ => hasDerivWithinAt_map hd X (ι X) hr
  rw [generator_eq_smearedEvolution, hder.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr),
    map_volumeHamiltonian hι]
  simp only [hD, pathTerm, clamp_of_mem hr]

variable {b c : Finset V → ℝ} {W : ℝ → ℝ} {F F' : V → V → ℝ} {K K' : ℝ} {β : Finset V × ℕ → ℝ}

/-- **The generating interaction of the spectral flow.** For bounds `β` of the pieces of the terms
of the generators with summable pair sums, there is a continuous path of self-adjoint interactions
`Ψ` with bounds that have all pair sums of `β`.  Along volumes growing to the whole space the
spectral flows converge to a continuous cocycle of automorphisms generated by `Ψ`, which is also
the limit of the flows of `Ψ` in all finite sets. -/
theorem exists_interaction_flow (G : SiteGeometry V) (hι : IsQuasiLocalAlgebra d ι)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hd : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ b X)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖derivInteraction Φ s X‖ ≤ c X) (hF : IsSummableWeight F)
    (hK0 : 0 ≤ K) (hK : HasPairSums id b F K) (hW : Integrable W) (hβ0 : ∀ q, 0 ≤ β q)
    (hβ : ∀ Λ Y, Y ⊆ Λ → ∀ n r, ‖termPiece G hι.isLocalNet_localRange W Λ
      (∑ X ∈ Λ.powerset, pathTerm ι Φ X r) Y (pathTerm ι (derivInteraction Φ) Y r) n‖ ≤ β (Y, n))
    (hF' : IsSummableWeight F') (hK'0 : 0 ≤ K')
    (hK' : HasPairSums (fun q : Finset V × ℕ => thicken G q.1 q.2) β F' K') :
    ∃ (Ψ : ℝ → ∀ X : Finset V, VolumeOp d X) (b' : Finset V → ℝ),
      (∀ s X, IsSelfAdjoint (Ψ s X)) ∧ (∀ X, Continuous fun s => Ψ s X) ∧
      (∀ s X, ‖Ψ s X‖ ≤ b' X) ∧
      (∀ F'' K'', HasPairSums (fun q : Finset V × ℕ => thicken G q.1 q.2) β F'' K'' →
        HasPairSums id b' F'' K'') ∧
      ∀ Λ : ℕ → Finset V, Tendsto Λ atTop atTop → ∃ α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A,
        (∀ a : A, TendstoUniformlyOn (fun n (p : ℝ × ℝ) => flow (-W)
          (fun r => ι (Λ n) (Quantum.Lattice.volumeHamiltonian (Φ r) (Λ n))) p.1 p.2 a)
          (fun p => α p.1 p.2 a) atTop (Icc 0 1 ×ˢ Icc 0 1)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ a, α s s a = a) ∧
        (∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
          α s t a = α s r (α r t a)) ∧
        (∀ a : A, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (Icc 0 1 ×ˢ Icc 0 1)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (X : Finset V) (a : VolumeOp d X), ∃ e : A,
          Tendsto (fun n => ι (Λ n) (Quantum.Lattice.volumeHamiltonian (Ψ t) (Λ n)) * ι X a -
            ι X a * ι (Λ n) (Quantum.Lattice.volumeHamiltonian (Ψ t) (Λ n))) atTop (𝓝 e) ∧
          HasDerivWithinAt (fun r => α s r (ι X a)) (α s t (Complex.I • e)) (Icc 0 1) t) ∧
        ∀ U : ∀ X : Finset V, ℝ → ℝ → VolumeOp d X, (∀ X, ∀ s ∈ Icc (0 : ℝ) 1,
          IsPropagator (fun r => Quantum.Lattice.volumeHamiltonian (Ψ r) X) s (U X s)) →
          ∀ a : A, TendstoUniformlyOn (fun X (p : ℝ × ℝ) =>
            star (ι X (U X p.1 p.2)) * a * ι X (U X p.1 p.2))
            (fun p => α p.1 p.2 a) atTop (Icc 0 1 ×ˢ Icc 0 1) := by
  have hP := hι.isLocalNet_localRange
  obtain ⟨Ψ₀, b', hΨ, hpair, hlim⟩ := exists_generatingInteraction G hP hι.dense hF hK0 hK
    (isTermFamily_pathTerm hsa (fun X => (hd X).continuousOn) hb)
    (isTermFamily_pathTerm (fun s hs => isSelfAdjoint_derivInteraction hsa hd hs)
      (continuousOn_derivInteraction hd) hc) hW hβ0 hβ hF' hK'0 hK'
  have hpre : ∀ r X, ∃ w : VolumeOp d X, ι X w = Ψ₀ X r := fun r X => hΨ.mem X r
  choose Ψ hΨ₁ using hpre
  have hsum : ∀ r Λ, ι Λ (Quantum.Lattice.volumeHamiltonian (Ψ r) Λ) =
      ∑ X ∈ Λ.powerset, Ψ₀ X r := fun r Λ => by simp only [map_volumeHamiltonian hι, hΨ₁]
  refine ⟨Ψ, b', fun s X => hι.injective X ?_, fun X => ?_, fun s X => ?_, hpair, fun Λ hΛ => ?_⟩
  · rw [map_star, hΨ₁, (hΨ.isSelfAdjoint X s).star_eq]
  · rw [← (AddMonoidHomClass.isometry_of_norm (ι X) (hι.norm_apply X)).comp_continuous_iff]
    exact (hΨ.continuous X).congr fun s => (hΨ₁ s X).symm
  · rw [← hι.norm_apply, hΨ₁]
    exact hΨ.norm_le X s
  · choose U hU hflow using fun n => exists_isEvolution_flow hι hsa hd hW (Λ n)
    obtain ⟨α, hα, h1, h2, h3, h4⟩ := hlim Λ hΛ U hU
    refine ⟨α, fun a => (hα a).congr (.of_forall fun n p hp => (hflow n _ hp.1 _ hp.2 a).symm),
      h1, h2, h3, fun s hs t ht X a => ?_, fun U' hU' a => ?_⟩
    · obtain ⟨e, he, hder⟩ := exists_hasDerivWithinAt_limit hP hF' hK'0 (hpair _ _ hK') hΨ hΛ h4 h3
        hs ht (apply_mem_localRange X a)
      refine ⟨e, he.congr fun n => ?_, hder⟩
      rw [hsum, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    · choose Y hY using fun X : Finset V => hΨ.exists_isEvolution X.powerset
      refine (h4 Y hY a).congr (.of_forall fun X p hp => ?_)
      have h : ι X (U' X p.1 p.2) = Y X p.1 p.2 :=
        ((hU' X _ hp.1).map (ι X)).eqOn (((hY X).isPropagator hp.1).congr fun r _ => hsum r X) hp.2
      simp only [h]

end FurtherTheorems.SpectralFlow
