/-
The components of holomorphic discs in a suspension.
-/
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Setting

/-!
# Components of discs

A holomorphic disc in the suspension has holomorphic components in the two planes.  Its component in
the fibre is holomorphic for the structures of the fibre wherever the structure of the suspension is
the product.

## Main results

* `SeidelSmith.mfderiv_joined`: derivatives of maps into a product with joined charts.
* `SeidelSmith.IsSuspension.isHolomorphicDisk_planes`: the components in the planes.
* `SeidelSmith.IsSuspension.mfderiv_fibre_I`: the component in the fibre.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Separating tuples is complex linear. -/
theorem joinEquiv_symm_smul {d n : ℕ} (c : ℂ) (v : Fin (d + n) → ℂ) :
    (joinEquiv d n).symm (c • v) = c • (joinEquiv d n).symm v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, joinEquiv_smul, ContinuousLinearEquiv.apply_symm_apply]

section Joined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {G N : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [TopologicalSpace N] [ChartedSpace G N] {f : N → M × B} {z : N}

/-- The components of a smooth map into a product with joined charts are smooth. -/
theorem contMDiffAt_joined (hf : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin (d + n) → ℂ) ∞ f z) :
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) ∞ (fun z => (f z).1) z ∧
      ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin n → ℂ) ∞ (fun z => (f z).2) z := by
  have h := (contMDiff_ofJoined (d := d) (n := n) (f z)).comp z hf
  exact ⟨contMDiffAt_fst.comp z h, contMDiffAt_snd.comp z h⟩

/-- The derivatives of the components of a map into a product with joined charts. -/
theorem mfderiv_joined (hf : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Fin (d + n) → ℂ) f z)
    (v : TangentSpace 𝓘(ℝ, G) z) :
    (joinEquiv d n).symm (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, Fin (d + n) → ℂ) f z v) =
      ((mfderiv 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) (fun z => (f z).1) z v : Fin d → ℂ),
        (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, Fin n → ℂ) (fun z => (f z).2) z v : Fin n → ℂ)) := by
  have h1 := ((hasMFDerivAt_joinFst (n := n) (f z)).comp z hf.hasMFDerivAt).mfderiv
  have h2 := ((hasMFDerivAt_joinSnd (d := d) (f z)).comp z hf.hasMFDerivAt).mfderiv
  exact Prod.ext (congrArg (fun L : G →L[ℝ] Fin d → ℂ => L v) h1).symm
    (congrArg (fun L : G →L[ℝ] Fin n → ℂ => L v) h2).symm

end Joined

variable {d : ℕ} {M : Type*} [TopologicalSpace M] {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}

/-- The component of a disc in the first plane. -/
def planeFst (u : C(closedBall (0 : ℂ) 1, M × PlanePair)) :
    C(closedBall (0 : ℂ) 1, puncturedPlane) :=
  ContinuousMap.comp ⟨fun p : M × PlanePair => p.2.1, continuous_snd.fst⟩ u

/-- The component of a disc in the second plane. -/
def planeSnd (u : C(closedBall (0 : ℂ) 1, M × PlanePair)) :
    C(closedBall (0 : ℂ) 1, puncturedPlane) :=
  ContinuousMap.comp ⟨fun p : M × PlanePair => p.2.2, continuous_snd.snd⟩ u

/-- The component of a disc in the fibre. -/
def fibrePart (u : C(closedBall (0 : ℂ) 1, M × PlanePair)) : C(closedBall (0 : ℂ) 1, M) :=
  ContinuousMap.comp ⟨fun p : M × PlanePair => p.1, continuous_fst⟩ u

/-- The components in the planes of a Whitney disc between the two subsets. -/
theorem isWhitneyDisk_planes {L₀ L₁ : Set M} {F : ℝ → M → M} {x y : M × PlanePair}
    (hw : IsWhitneyDisk (restingSet L₀) (movingSet F L₁) x y u) :
    IsWhitneyDisk realLine unitCircle x.2.1 y.2.1 (planeFst u) ∧
      IsWhitneyDisk realLine unitCircle x.2.2 y.2.2 (planeSnd u) :=
  ⟨⟨fun z hz => congrArg (fun p => p.2.1) (hw.1 z hz),
      fun z hz => congrArg (fun p => p.2.1) (hw.2.1 z hz),
      fun z hz hz' => (hw.2.2.1 z hz hz').2.1, fun z hz hz' => (hw.2.2.2 z hz hz').1⟩,
    fun z hz => congrArg (fun p => p.2.2) (hw.1 z hz),
    fun z hz => congrArg (fun p => p.2.2) (hw.2.1 z hz),
    fun z hz hz' => (hw.2.2.1 z hz hz').2.2, fun z hz hz' => (hw.2.2.2 z hz hz').2.1⟩

/-- The endomorphisms of the suspension in components. -/
theorem joinEquiv_symm_shearedMap (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b : (Fin (1 + 1) → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin (d + (1 + 1)) → ℂ) :
    (joinEquiv d (1 + 1)).symm (shearedMap A b v) =
      (A ((joinEquiv d (1 + 1)).symm v).1 + b ((joinEquiv d (1 + 1)).symm v).2,
        Complex.I • ((joinEquiv d (1 + 1)).symm v).2) :=
  (joinEquiv d (1 + 1)).symm_apply_apply _

variable [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- The components in the planes of a holomorphic disc are holomorphic. -/
theorem IsSuspension.isHolomorphicDisk_planes (hA : IsSuspension J O A)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A u) :
    IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath puncturedPlane) (planeFst u) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath puncturedPlane) (planeSnd u) := by
  have hat : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) ∞
      (diskExtension u) z := fun z hz => hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)
  have h1 : diskExtension (planeFst u) = fun z => (diskExtension u z).2.1 :=
    funext fun z => MaslovTransport.diskExtension_comp _ u z
  have h2 : diskExtension (planeSnd u) = fun z => (diskExtension u z).2.2 :=
    funext fun z => MaslovTransport.diskExtension_comp _ u z
  have key : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) (fun z => (diskExtension u z).2) z Complex.I =
        complexStructure PlanePair (diskExtension u z).2
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) (fun z => (diskExtension u z).2) z (1 : ℂ)) :=
    fun z hz => by
      have hd := (hat z hz).mdifferentiableAt (by simp)
      have h3 := mfderiv_joined hd Complex.I
      obtain ⟨b, hb⟩ := hA.exists_shear _ (MultiplicityPositive.stripCoordinate_mem_Icc hz)
        (diskExtension u z)
      rw [hu.2 z hz, hb] at h3
      exact (congrArg Prod.snd h3).symm.trans ((congrArg Prod.snd (joinEquiv_symm_shearedMap _ b
        _)).trans (congrArg (fun w => Complex.I • w.2) (mfderiv_joined hd (1 : ℂ))))
  have hat' := fun z hz => (contMDiffAt_joined (hat z hz)).2
  have key' : ∀ z ∈ ball (0 : ℂ) 1, (joinEquiv 1 1).symm
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) (fun z => (diskExtension u z).2) z Complex.I) =
        Complex.I • (joinEquiv 1 1).symm
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) (fun z => (diskExtension u z).2) z (1 : ℂ)) :=
    fun z hz => (congrArg (joinEquiv 1 1).symm (key z hz)).trans (joinEquiv_symm_smul Complex.I _)
  unfold IsHolomorphicDisk
  rw [h1, h2]
  refine ⟨⟨fun z hz => (contMDiffAt_joined (hat' z hz)).1.contMDiffWithinAt, fun z hz => ?_⟩,
    fun z hz => (contMDiffAt_joined (hat' z hz)).2.contMDiffWithinAt, fun z hz => ?_⟩
  · have hd := (hat' z hz).mdifferentiableAt (by simp)
    exact (congrArg Prod.fst (mfderiv_joined hd Complex.I)).symm.trans
      ((congrArg Prod.fst (key' z hz)).trans
        (congrArg (fun w => Complex.I • w.1) (mfderiv_joined hd (1 : ℂ))))
  · have hd := (hat' z hz).mdifferentiableAt (by simp)
    exact (congrArg Prod.snd (mfderiv_joined hd Complex.I)).symm.trans
      ((congrArg Prod.snd (key' z hz)).trans
        (congrArg (fun w => Complex.I • w.2) (mfderiv_joined hd (1 : ℂ))))

/-- Where the structure is the product, the component in the fibre is holomorphic. -/
theorem IsSuspension.mfderiv_fibre_I (hA : IsSuspension J O A)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hO : diskExtension u z ∉ O) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun z => (diskExtension u z).1) z Complex.I =
      J (bend (diskExtension u z).2) (stripCoordinate z) (diskExtension u z).1
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun z => (diskExtension u z).1) z (1 : ℂ)) := by
  have hd := (hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have h3 := mfderiv_joined hd Complex.I
  rw [hu.2 z hz, hA.eq_product _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hO] at h3
  refine (congrArg Prod.fst h3).symm.trans ((congrArg Prod.fst (joinEquiv_symm_shearedMap _ 0
    _)).trans ?_)
  rw [zero_apply, add_zero]
  exact congrArg (fun w => J (bend (diskExtension u z).2) (stripCoordinate z)
    (diskExtension u z).1 w.1) (mfderiv_joined hd (1 : ℂ))

end SeidelSmith
