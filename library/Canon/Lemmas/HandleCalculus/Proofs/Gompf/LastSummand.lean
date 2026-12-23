/-
The summand off a part over which a map of four-manifolds has a section.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Move
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.NullFrames
import Canon.Lemmas.HandleCalculus.Proofs.Wall.PlanesStable
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# The last summand

Let a map `f : M → N` of closed four-manifolds be an isomorphism of fundamental groups, and let `M`
be the connected sum of `N` and `X` such that `f` is the identity on `N` outside a ball.  Then `X`
is simply connected.  If no turn bounds in `M`, then the form of `X` is even.

## Main results

* `HandleCalculus.Gompf.simplyConnectedSpace_summand`: the summand is simply connected.
* `HandleCalculus.Gompf.hasEvenForm_summand`: its form is even.
-/

open Set Function Filter Topology Metric Canon
open BordismB (IsInteriorSum IsSumData)
open HandleCalculus.Wall
open FurtherTheorems.StableTheory (FourOver InjectiveOnLoops SurjectiveOnPaths)
open Path.Homotopic.Quotient
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A map which is one to one on closed curves is one to one on classes of paths. -/
theorem homotopic_of_injectiveOnLoops {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    {f : C(X, K)} (hf : InjectiveOnLoops f) {x y : X} {p q : Path x y}
    (h : (p.map f.continuous).Homotopic (q.map f.continuous)) : p.Homotopic q := by
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap (p.trans q.symm)
  have hr := FundamentalGroup.representsLoop_fromPath _ γ hγ
  have h1 : mk (p.trans q.symm) = mk (Path.refl x) := hr.eq_one_iff_nullhomotopic.2
    (hf γ ((hr.map f).eq_one_iff_nullhomotopic.1 ?_))
  · rw [mk_trans, mk_symm, mk_refl] at h1
    refine Path.Homotopic.Quotient.exact ?_
    rw [← trans_refl (mk p), ← symm_trans (mk q), ← trans_assoc, h1, refl_trans]
  · show mk ((p.trans q.symm).map f.continuous) = mk (Path.refl (f x))
    rw [Path.map_trans, mk_trans, Path.Homotopic.Quotient.eq.2 h, ← Path.map_symm, mk_symm,
      trans_symm, mk_refl]

/-- A map is onto on classes of paths if it is so after a map which is one to one on closed
curves. -/
theorem surjectiveOnPaths_of_comp {U X K : Type*} [TopologicalSpace U] [TopologicalSpace X]
    [TopologicalSpace K] {f : C(X, K)} {i : C(U, X)} (hf : InjectiveOnLoops f)
    (hfi : SurjectiveOnPaths (f.comp i)) : SurjectiveOnPaths i := fun x y p => by
  obtain ⟨σ, hσ⟩ := hfi x y (p.map f.continuous)
  exact ⟨σ, homotopic_of_injectiveOnLoops hf hσ⟩

/-- Paths are pushed off a ball. -/
theorem surjectiveOnPaths_compl_ball {X : Type*} [TopologicalSpace X] [T2Space X]
    [PathConnectedSpace X] {φ : EuclideanSpace ℝ (Fin 4) → X} (hφ : IsOpenEmbedding φ) {r : ℝ}
    (hr : 0 ≤ r) :
    SurjectiveOnPaths (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(φ '' closedBall 0 r)ᶜ, X)) :=
  fun x y p => by
    obtain ⟨q, hq, hpq⟩ := Path.exists_homotopic_forall_notMem_image_closedBall
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hφ hr x.2 y.2 p
    exact ⟨q.subtypeMk hq, hpq.symm⟩

/-- A space is simply connected if a constant map to it is onto on classes of paths. -/
theorem simplyConnectedSpace_of_const {U X : Type*} [TopologicalSpace U] [TopologicalSpace X]
    [PathConnectedSpace X] [Nonempty U] {x₀ : X}
    (h : SurjectiveOnPaths (ContinuousMap.const U x₀)) : SimplyConnectedSpace X := by
  obtain ⟨u⟩ := ‹Nonempty U›
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  let α := PathConnectedSpace.somePath x₀ x
  obtain ⟨σ, hσ⟩ := h u u ((α.trans γ).trans α.symm)
  have h1 : mk ((α.trans γ).trans α.symm) = Path.Homotopic.Quotient.refl x₀ :=
    (Path.Homotopic.Quotient.eq.2 hσ).symm.trans (mk_refl x₀ ▸ congrArg mk (Path.ext rfl))
  rw [mk_trans, mk_trans, mk_symm] at h1
  refine Path.Homotopic.Quotient.exact ?_
  rw [← symm_trans_trans (mk α) (mk γ), ← trans_refl ((mk α).trans (mk γ)), ← symm_trans (mk α),
    ← trans_assoc _ _ (mk α), h1, refl_trans, symm_trans, mk_refl]

variable {N X : ClosedFour} {A : FourOver N.carrier}
  {o : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
  {i₁ : EuclideanSpace ℝ (Fin 4) → N.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → X.carrier}
  {j₁ : N.carrier → A.space.carrier} {j₂ : X.carrier → A.space.carrier}

/-- **The last summand is simply connected.** -/
theorem simplyConnectedSpace_summand [ConnectedSpace N.carrier] (hA : IsAdmissible A)
    (hd : IsSumData o X N A.space i₁ i₂ j₁ j₂)
    (hj : ∀ x ∉ i₁ '' ball 0 2, A.map (j₁ x) = x) : SimplyConnectedSpace X.carrier := by
  have := hA.connectedSpace
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) A.space.carrier
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) N.carrier
  have hn := isNeck_of_sumData hd
  -- the part of the other summand on which the map is the identity
  let U := (i₁ '' closedBall 0 2)ᶜ
  have hU : ∀ x ∈ U, x ≠ i₁ 0 := fun x hx h => hx ⟨0, by simp, h.symm⟩
  let s : C(↥U, A.space.carrier) := ⟨U.domRestrict j₁, continuousOn_iff_continuous_domRestrict.1
    fun x hx => (hd.smooth₁ ⟨x, hU x hx⟩).contMDiffAt.continuousAt.continuousWithinAt⟩
  have hs : SurjectiveOnPaths s := surjectiveOnPaths_of_comp hA.injectiveOnLoops <| by
    convert surjectiveOnPaths_compl_ball hn.left zero_le_two using 1
    exact ContinuousMap.ext fun x => hj x fun h => x.2 (image_mono ball_subset_closedBall h)
  -- the collapse to the last summand
  obtain ⟨c, F, hF1, hF0, -, hc, -, -⟩ := hn.symm.exists_collapse
  have hcs : c.comp s = ContinuousMap.const ↥U (i₂ 0) := ContinuousMap.ext fun x =>
    hc _ fun h => x.2 (image_mono (closedBall_subset_closedBall one_le_two) h)
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 4)) 2
  have hne : Nonempty ↥U := ⟨⟨i₁ v, fun ⟨w, hw, h⟩ =>
    hv.not_ge (mem_closedBall_zero_iff.1 (hd.left_inj h ▸ hw))⟩⟩
  have hcX : ∀ x, Joined (i₂ 0) x := fun x => by
    by_cases hx : x = i₂ 0
    · exact hx ▸ Joined.refl _
    · obtain ⟨u⟩ := hne
      have h1 := (PathConnectedSpace.joined (s u) (j₂ x)).map c.continuous
      rw [show c (s u) = i₂ 0 from DFunLike.congr_fun hcs u, ← hF0 ⟨x, hx⟩] at h1
      exact h1.trans ⟨⟨F.comp ⟨fun t => (t, ⟨x, hx⟩), by fun_prop⟩, rfl, hF1 _⟩⟩
  have : PathConnectedSpace X.carrier := ⟨⟨i₂ 0⟩, fun x y => (hcX x).symm.trans (hcX y)⟩
  let t : C(↥({i₂ 0}ᶜ : Set X.carrier), A.space.carrier) := ⟨_, hn.emb₂.continuous⟩
  have ht : SurjectiveOnPaths (c.comp t) := by
    have h1 := surjectiveOnPaths_compl_ball hn.right le_rfl
    rw [closedBall_zero, image_singleton] at h1
    exact h1.of_homotopic (.symm ⟨⟨F, hF0, hF1⟩⟩)
  have : Nonempty ↥({i₂ 0}ᶜ : Set X.carrier) :=
    ⟨⟨i₂ v, fun h => by simp [hd.right_inj h] at hv; linarith⟩⟩
  exact simplyConnectedSpace_of_const (hcs ▸ (SurjectiveOnPaths.of_comp ht).comp hs)

/-- **The form of the last summand is even.** -/
theorem hasEvenForm_summand {M : ClosedFour} [ConnectedSpace M.carrier]
    [SimplyConnectedSpace X.carrier] (h : IsInteriorSum X N M) {x : M.carrier}
    (hx : ¬TurnBounds univ x) : HasEvenForm X := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  have hn := isNeck_of_sumData hd
  have hS : IsSimplyConnected (j₂ '' {i₂ 0}ᶜ) := by
    rw [← range_domRestrict]
    have : SimplyConnectedSpace ↥({i₂ 0}ᶜ : Set X.carrier) :=
      isSimplyConnected_compl_centre hn.right
    exact hn.emb₂.isEmbedding.toHomeomorph.toHomotopyEquiv.symm.simplyConnectedSpace
  have : SimplyConnectedSpace ↥(j₂ '' {i₂ 0}ᶜ) := hS
  obtain ⟨w, hw, -⟩ := exists_isTurnOdd_nullhomotopic (S := j₂ '' {i₂ 0}ᶜ)
    (fun γ => (Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace γ).comp_right _) hx
  exact hasEvenForm_of_isSpinOn isPlanesStable_of_simplyConnected.exists_planes.1
    (isSpinOn_univ_of_compl_singleton (x := i₂ 0) (IsSpinOn.pull ⟨w, hw⟩ isOpen_compl_singleton
      (fun y hy => ((hd.smooth₂ ⟨y, hy⟩).contMDiffAt.of_le (by simp)).contMDiffWithinAt)
      hd.preserves₂ (mapsTo_image _ _)))

end HandleCalculus.Gompf
