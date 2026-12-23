/-
Crossing boxes from functions that cut out the feet of the saddles.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.SmoothDiagram

/-!
# Crossing boxes from functions

Let two smooth functions on the surface between the graphs of a flow vanish, near a common point,
exactly at the lower and at the upper feet, with independent differentials.  Then these functions
and the time are the coordinates of a crossing box at every point of the orbit.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_isCrossingBox`.
-/

noncomputable section

open Set Filter Function Module Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three real numbers as a point of the space. -/
def triple : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
    ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])

theorem triple_apply (p : ℝ × ℝ × ℝ) : triple p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := by
  ext i
  fin_cases i <;> rfl

/-- In every orientation of a space of dimension three there is a basis that goes to the unit
vectors, up to the sign of the first one. -/
theorem exists_basis_unit {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (o : Orientation ℝ V (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ V, b.orientation = o ∧
      ∃ σ : ℝ, σ * σ = 1 ∧ ∀ k, L (b k) =
        (if Fin.cast finrank_euclideanSpace_fin k = 0 then σ else 1) •
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := by
  set b := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map L.symm).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) with hb
  have hLb : ∀ k, L (b k) = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) :=
    fun k => by simp [hb]
  rcases b.orientation_eq_or_eq_neg o with h | h
  · exact ⟨b, h.symm, 1, one_mul 1, fun k => by simp [hLb]⟩
  · refine ⟨b.unitsSMul (update 1 (Fin.cast finrank_euclideanSpace_fin.symm 0) (-1)),
      (b.orientation_neg_single _).trans h.symm, -1, by norm_num, fun k => ?_⟩
    have hk : k = Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3) ↔
        Fin.cast finrank_euclideanSpace_fin k = (0 : Fin 3) :=
      ⟨fun h => by rw [h]; rfl, fun h => by rw [← h]; rfl⟩
    rw [Basis.unitsSMul_apply, update_apply]
    by_cases h0 : Fin.cast finrank_euclideanSpace_fin k = (0 : Fin 3)
    · rw [if_pos (hk.2 h0), if_pos h0, neg_one_smul, ← hLb]
      simp
    · rw [if_neg (mt hk.1 h0), if_neg h0, one_smul, ← hLb, Pi.one_apply, one_smul]

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : X × ℝ → M.carrier}

/-- Two functions of the foot of a point, and its time. -/
def footCoords [Nonempty X] (C : X × ℝ → M.carrier) (f g : X → ℝ) (t : ℝ) (x : M.carrier) :
    EuclideanSpace ℝ (Fin 3) :=
  triple (f (coords C x).1, g (coords C x).1, (coords C x).2 - t)

namespace IsFlowCollar

variable (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
include hC

theorem footCoords_collar [Nonempty X] (f g : X → ℝ) (t : ℝ) (y : X) (s : ℝ) :
    footCoords C f g t (C (y, s)) = triple (f y, g y, s - t) := by
  rw [footCoords, hC.coords_collar]

/-- Two functions with independent differentials and the time are coordinates near an orbit. -/
theorem exists_footChart [Nonempty X] {f g : X → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g) {z : X}
    (hd : ∀ v : TangentSpace (𝓡 2) z, mfderiv (𝓡 2) 𝓘(ℝ) f z v = (0 : ℝ) →
      mfderiv (𝓡 2) 𝓘(ℝ) g z v = (0 : ℝ) → v = 0)
    {N : Set X} (hN : IsOpen N) (hz : z ∈ N) (t : ℝ) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier, C (z, t) ∈ e.source ∧
      e.source ⊆ C '' (N ×ˢ univ) ∧ EqOn e (footCoords C f g t) e.source := by
  set U := C '' (N ×ˢ univ)
  have hU : IsOpen U := hC.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (hN.prod isOpen_univ)
  have hzU : C (z, t) ∈ U := ⟨_, ⟨hz, mem_univ _⟩, rfl⟩
  have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (footCoords C f g t) U := fun x hx => by
    have h := hC.contMDiffAt_coords (image_subset_range _ _ hx)
    exact (triple.contMDiff.contMDiffAt.comp x ((hf.contMDiffAt.comp x h.fst).prodMk_space
      ((hg.contMDiffAt.comp x h.fst).prodMk_space
        (h.snd.sub contMDiffAt_const)))).contMDiffWithinAt
  have hFd : MDifferentiableAt (𝓡 3) (𝓡 3) (footCoords C f g t) (C (z, t)) :=
    (hF.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hzero : ∀ w : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) (footCoords C f g t) (C (z, t)) w = (0 : EuclideanSpace ℝ (Fin 3)) →
        w = 0 := by
    intro w hw
    obtain ⟨⟨v, c⟩, rfl⟩ :=
      ((hC.isLocalDiffeomorph (z, t)).mfderivToContinuousLinearEquiv (by simp)).surjective w
    have h1 : ∀ i, ∀ k : X × ℝ → ℝ, (∀ p, footCoords C f g t (C p) i = k p) →
        mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) k (z, t) (v, c) = (0 : ℝ) := fun i k hk => by
      have h := ((EuclideanSpace.proj i).hasMFDerivAt.comp (z, t) (hFd.hasMFDerivAt.comp (z, t)
        ((hC.isLocalDiffeomorph (z, t)).mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
      rw [← funext hk]
      exact (congrArg (fun A => A (v, c)) h).trans
        ((congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hw).trans (map_zero _))
    have hcomp : ∀ {k : X → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ k →
        mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) (fun p : X × ℝ => k p.1) (z, t) (v, c) =
          mfderiv (𝓡 2) 𝓘(ℝ) k z v := fun {k} hk => by
      have h := ((hk.mdifferentiable (by simp) z).hasMFDerivAt.comp (z, t)
        (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) (z, t))).mfderiv
      exact congrArg (fun A => A (v, c)) h
    have hE : ∀ p, footCoords C f g t (C p) = WithLp.toLp 2 ![f p.1, g p.1, p.2 - t] := fun p =>
      (hC.footCoords_collar f g t p.1 p.2).trans (triple_apply _)
    have hv := hd v ((hcomp hf).symm.trans (h1 0 _ fun p => by rw [hE]; rfl))
      ((hcomp hg).symm.trans (h1 1 _ fun p => by rw [hE]; rfl))
    have hc : c = 0 := by
      have h := h1 2 (fun p => p.2 - t) fun p => by rw [hE]; rfl
      have h' := ((hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (z, t)).sub
        (hasMFDerivAt_const t (z, t))).mfderiv
      exact (sub_zero c).symm.trans ((congrArg (fun A => A (v, c)) h').symm.trans h)
    rw [hv, hc]
    exact map_zero _
  have hb : Bijective (fderiv ℝ (footCoords C f g t ∘ (extChartAt (𝓡 3) (C (z, t))).symm)
      (extChartAt (𝓡 3) (C (z, t)) (C (z, t)))) := by
    have hinj : Injective (fderiv ℝ (footCoords C f g t ∘ (extChartAt (𝓡 3) (C (z, t))).symm)
        (extChartAt (𝓡 3) (C (z, t)) (C (z, t)))) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        refine hzero v (Eq.trans ?_ hv)
        rw [hFd.mfderiv]
        simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
        rfl
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨e, hze, hsub, hev, he, hei⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv hU hzU hF hb
  exact ⟨e, e.mem_maximalAtlas_of_contMDiffOn he hei, hze, fun x hx => (hsub hx).1, hev⟩

variable [IsManifold (𝓡 2) ∞ X] [T2Space X]

/-- **Two functions and the time are the coordinates of a crossing box.** -/
theorem exists_isCrossingBox (hH : H.HasBranchesToExtrema) {f g : X → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g) {z : X}
    (hfz : ∀ᶠ y in 𝓝 z, y ∈ upperFeet H C ↔ f y = 0)
    (hgz : ∀ᶠ y in 𝓝 z, y ∈ lowerFeet H C ↔ g y = 0)
    (hd : ∀ v : TangentSpace (𝓡 2) z, mfderiv (𝓡 2) 𝓘(ℝ) f z v = (0 : ℝ) →
      mfderiv (𝓡 2) 𝓘(ℝ) g z v = (0 : ℝ) → v = 0)
    {q q' : M.carrier} (hq : q ∈ H.zeros 1) (hzq : z ∈ comingFrom C q)
    (hq' : q' ∈ H.zeros 2) (hzq' : z ∈ goingTo C q') (t : ℝ) :
    ∃ e, IsCrossingBox H q q' (C (z, t)) e := by
  have : Nonempty X := ⟨z⟩
  have hq2 : q' ∈ H.reverse.zeros 1 := (H.reverse_zeros (show 1 ≤ 3 by omega)).symm ▸ hq'
  -- near the point only the feet of the two saddles
  have hlow := hC.eventually_mem_comingFrom_iff hH hq hzq
  have hupp := hC.reverse.eventually_mem_comingFrom_iff hH.reverse hq2
    ((comingFrom_timeReversed q').symm ▸ hzq')
  rw [lowerFeet_reverse, comingFrom_timeReversed] at hupp
  obtain ⟨N, hN, hNo, hz⟩ := eventually_nhds_iff.1 ((hfz.and hgz).and (hlow.and hupp))
  -- the sign of the first function gives the coordinates the right orientation
  obtain ⟨e₀, he₀, hz₀, -, hev₀⟩ := hC.exists_footChart hf hg hd hNo hz t
  have hm₀ := Canon.MorseDynamics.mdifferentiable_chart he₀
  obtain ⟨b, hb, σ, hσ, hLb⟩ := exists_basis_unit (hm₀.mfderiv hz₀).toLinearEquiv
    ((Manifold.Orientation.ofOther M.orientation).toFun (C (z, t)))
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hf' : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun y => σ * f y := contMDiff_const.mul hf
  have hd' : ∀ v : TangentSpace (𝓡 2) z, mfderiv (𝓡 2) 𝓘(ℝ) (fun y => σ * f y) z v = (0 : ℝ) →
      mfderiv (𝓡 2) 𝓘(ℝ) g z v = (0 : ℝ) → v = 0 := fun v hv => hd v (by
    have h := ((hf.mdifferentiable (by simp) z).hasMFDerivAt.const_smul σ).mfderiv
    have h' := (congrArg (fun A => A v) h).symm.trans hv
    exact (smul_eq_zero.1 h').resolve_left hσ0)
  obtain ⟨e, he, hze, hsub, hev⟩ := hC.exists_footChart hf' hg hd' hNo hz t
  have hsymm : ∀ x ∈ e.source, ∃ y s, y ∈ N ∧ C (y, s) = x ∧ e x = triple (σ * f y, g y, s - t) :=
    fun x hx => by
      obtain ⟨⟨y, s⟩, ⟨hy, -⟩, rfl⟩ := hsub hx
      exact ⟨y, s, hy, rfl, (hev hx).trans (hC.footCoords_collar _ g t y s)⟩
  refine ⟨e, he, hze, ?_, ?_, fun x hx => ?_, fun x hx k hk => ?_, fun x hx k hk => ?_⟩
  · rw [hev hze, hC.footCoords_collar, sub_self,
      (hN z hz).1.1.1 ⟨q', hq', hzq'⟩, (hN z hz).1.2.1 ⟨q, hq, hzq⟩, mul_zero]
    exact map_zero _
  · refine ⟨b, fun k => ?_, hb⟩
    let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      triple.comp ((σ • EuclideanSpace.proj 0).prod
        ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2)))
    have hS : ∀ x, S x = WithLp.toLp 2 ![σ * x 0, x 1, x 2] := fun x => triple_apply _
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) e (C (z, t))
        (S.comp (mfderiv (𝓡 3) (𝓡 3) e₀ (C (z, t)))) := by
      refine (S.hasMFDerivAt.comp _
        (hm₀.mdifferentiableAt hz₀).hasMFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hze, e₀.open_source.mem_nhds hz₀] with x hx hx₀
      obtain ⟨y, s, hy, rfl, hex⟩ := hsymm x hx
      rw [hex, comp_apply, hev₀ hx₀, hC.footCoords_collar, hS, triple_apply, triple_apply]
      simp
    rw [h1.mfderiv]
    refine (congrArg S (hLb k)).trans ?_
    rw [hS]
    generalize Fin.cast finrank_euclideanSpace_fin k = j
    ext i
    fin_cases j <;> fin_cases i <;> simp [hσ]
  · obtain ⟨y, s, hy, rfl, hex⟩ := hsymm x hx
    have h1 := H.isFlow.isIntegralCurve (C (y, 0)) s
    rw [show (fun r => H.flow r (C (y, 0))) = fun r => C (y, r) from funext (hC.flow_eq y)] at h1
    have h2 := ((Canon.MorseDynamics.mdifferentiable_chart he).mdifferentiableAt
      hx).hasMFDerivAt.comp s h1
    have h3 : HasDerivAt (fun r : ℝ => triple (σ * f y, g y, r - t)) (triple (0, 0, 1)) s :=
      triple.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s (σ * f y)).prodMk
        ((hasDerivAt_const s (g y)).prodMk ((hasDerivAt_id s).sub_const t)))
    have h4 := hasMFDerivAt_unique h2 (h3.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq (by
      filter_upwards [(hC.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun r : ℝ => (y, r))).continuousAt.preimage_mem_nhds
          (e.open_source.mem_nhds hx)] with r hr
      exact (hev hr).trans (hC.footCoords_collar _ g t y r)))
    have h5 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h4
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) e (C (y, s))) (one_smul ℝ _).symm).trans (h5.trans ?_)
    show (1 : ℝ) • triple (0, 0, 1) = _
    rw [one_smul, triple_apply]
    ext i
    fin_cases i <;> simp
  · obtain ⟨y, s, hy, rfl, hex⟩ := hsymm x hx
    rw [hC.tendsto_atBot_iff, hex, triple_apply]
    show _ ↔ k = q ∧ g y = 0
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have h1 : y ∈ lowerFeet H C := ⟨k, hk, h⟩
      exact ⟨eq_of_mem_comingFrom h ((hN y hy).2.1.2 h1), (hN y hy).1.2.1 h1⟩
    · exact h1 ▸ (hN y hy).2.1.2 ((hN y hy).1.2.2 h2)
  · obtain ⟨y, s, hy, rfl, hex⟩ := hsymm x hx
    rw [hC.tendsto_atTop_iff, hex, triple_apply]
    show _ ↔ k = q' ∧ σ * f y = 0
    rw [mul_eq_zero_iff_left hσ0]
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have h1 : y ∈ upperFeet H C := ⟨k, hk, h⟩
      exact ⟨tendsto_nhds_unique h ((hN y hy).2.2.2 h1), (hN y hy).1.1.1 h1⟩
    · exact h1 ▸ (hN y hy).2.2.2 ((hN y hy).1.1.2 h2)

end IsFlowCollar

end FurtherProofs.TautFoliation

end
