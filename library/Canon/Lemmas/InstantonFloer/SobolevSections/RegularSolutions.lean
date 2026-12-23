/-
Solutions of class `L²_k` over the cylinder are regular exactly when the trajectories are.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.RegularSobolev
import Canon.Lemmas.InstantonFloer.SobolevSections.SmoothSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.SobolevSolutions

/-!
# Regular solutions of class `L²_k` over the cylinder

Let the critical points of the perturbed Chern-Simons functional be non-degenerate.  The moduli
spaces over the cylinder are regular if the linearised operator is onto from `L²_k` to `L²_{k-1}` at
every solution of class `L²_k`.  A gauge transformation carries such a solution to a trajectory, so
it is enough to ask this of the trajectories, on the smooth sections that decay.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isSobolevRegular_of_mem_cylinderSolutions`: over the orbifold.
* `SingularInstanton.forall_isSobolevRegular_iff`: **regular moduli spaces.**
-/

open scoped Manifold Quaternion
open SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {V : Set ℍ[ℝ]} {G R : Gram} {A₀ α β : Form}
  {r : N.Slice → ℍ[ℝ]} {f : Form → ℝ} {A : PairPath} {k : ℕ}

/-- **Solutions of class `L²_k` over the orbifold** are regular if all trajectories are. -/
theorem isSobolevRegular_of_mem_cylinderSolutions (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hN : N.term.IsRegular)
    (hr : ∀ X Y a (h : N.term.IsTrajectory X Y a),
      N.term.IsOntoAlong h.isFlowLine.isConnectionPath) (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) (hk : 3 ≤ k) (hA : A ∈ cylinderSolutions V G A₀ f α β k) :
    IsSobolevRegular V G A₀ f α β k A := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  obtain ⟨b, hb, hbα, hbβ, hbr⟩ := h.exists_isConnectionPath_joining hα.1 hβ.1
  let X : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hα.1).2 hα.2⟩
  let Y : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hβ.1).2 hβ.2⟩
  have h1 := h.exists_isSolutionOn_of_mem_cylinderSolutions hf hN hα hβ (X := X) (Y := Y) rfl rfl hb
    hbα hbβ hbr hk hA
  obtain ⟨J, hJ, ⟨c, hcX, hc, u, hu⟩, hJA⟩ := h1
  obtain ⟨C, hC⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC' := N.bundle.cylinder.imaginaryForms.isEmbedded hC
  have hbb := (QuaternionBundle.Ends.isField_of_mem_constant
    (SliceDatum.pathForm_mem_constant (X := X) (Y := Y) hb hbα hbβ)).2
  exact (h.isSobolevRegular_iff (X := X) (Y := Y) hb hbα hbβ hbr hf hbb hC' hJA hJ).2 fun y hy =>
    SliceDatum.exists_gaugedDeriv_eq hN hr (X := X) (Y := Y) hb hbα hbβ hbb hC' hc hcX (by omega) hJ
      hu hy

omit [ConnectedSpace N.Slice] in
/-- Trajectories over the orbifold are regular if the trajectories of singular connections are. -/
private theorem isOntoAlong_of_forall_isRegularPath (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term)
    (hr : ∀ α ∈ criticalSet V G A₀ f, ∀ β ∈ criticalSet V G A₀ f, ∀ A : ℝ → Form,
      IsFlowLine V G A₀ f α β A → IsRegularPath V G A₀ f A)
    {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.term.IsTrajectory X Y a) : N.term.IsOntoAlong ha.isFlowLine.isConnectionPath := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hc := ha.isFlowLine.isConnectionPath.isConnection
  obtain ⟨hX, hl⟩ := ha.exists_orderSize_left_le hE
  obtain ⟨hY, hr'⟩ := ha.exists_orderSize_right_le hE
  have h1 := hr _ (h.add_ofForm_mem_criticalSet hf hX) _ (h.add_ofForm_mem_criticalSet hf hY) _
    (h.isFlowLine_ofForm hf ha.isFlowLine hX.1 hY.1 hl hr')
  have e : a = fun t => toForm V R r N.bundle (A₀ + ofForm V R r (a t) - A₀) :=
    funext fun t => by rw [add_sub_cancel_left, h.toForm_ofForm (hc t)]
  have h2 (b) (hb : N.bundle.IsConnectionPath b) (e : a = b) (h1 : N.term.IsOntoAlong hb) :
      N.term.IsOntoAlong ha.isFlowLine.isConnectionPath := by
    subst e
    exact h1
  exact h2 _ (e ▸ ha.isFlowLine.isConnectionPath) e
    ((h.isRegularPath_iff hf (fun t => h.add_ofForm_mem (hc t)) _).1 h1)

end FurtherProofs.Orbifold.IsSphere

namespace SingularInstanton

variable {n k : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {A₀ : Form} {f : Form → ℝ}

/-- **Regular moduli spaces.**  Every solution of class `L²_k` over the cylinder is regular exactly
when every trajectory is. -/
theorem forall_isSobolevRegular_iff (hf : IsTame Γ.complement G A₀ f) (hG : IsOrbifoldMetric Γ G)
    (hA₀ : IsSingularModel Γ A₀)
    (h : ∀ β ∈ criticalSet Γ.complement G A₀ f, HasInjectiveHessian Γ.complement G A₀ f β)
    (hk : 3 ≤ k) :
    (∀ α ∈ criticalSet Γ.complement G A₀ f, ∀ β ∈ criticalSet Γ.complement G A₀ f,
      ∀ A ∈ cylinderSolutions Γ.complement G A₀ f α β k,
        IsSobolevRegular Γ.complement G A₀ f α β k A) ↔
      ∀ α ∈ criticalSet Γ.complement G A₀ f, ∀ β ∈ criticalSet Γ.complement G A₀ f,
        ∀ A : ℝ → Form, IsFlowLine Γ.complement G A₀ f α β A →
          IsRegularPath Γ.complement G A₀ f A := by
  refine ⟨fun h1 α hα β hβ A hA => (hA.isSobolevRegular_iff hf hG hA₀ h hα hβ (by omega)).1
    (h1 α hα β hβ _ (hA.mem_cylinderSolutions hf hG hA₀ hα hβ hk)), fun h1 α hα β hβ A hA => ?_⟩
  obtain ⟨N, R, r, _, _, hN, hT⟩ := hf.exists_connected_sliceDatum hG hA₀
  exact hN.isSobolevRegular_of_mem_cylinderSolutions hT (hN.isRegular hT h)
    (fun X Y a => hN.isOntoAlong_of_forall_isRegularPath hT h1) hα hβ hk hA

end SingularInstanton
