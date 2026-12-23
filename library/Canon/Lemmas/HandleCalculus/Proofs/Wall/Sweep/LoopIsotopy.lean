/-
Isotopies of closed four-manifolds which carry a circle round a cylinder of curves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Approximation
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy

/-!
# Carrying a circle round a cylinder of curves

A continuous family of closed curves in a closed four-manifold which begins and ends at one
embedded circle is followed, up to a homotopy fixed at the ends, by an ambient isotopy: in
dimension four the family may be taken embedded, and isotopy extension applies.

## Main results

* `HandleCalculus.Wall.exists_ambientIsotopy_of_cylinder`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour}

/-- Regularity of a closed curve does not depend on the atlas of the four-manifold. -/
theorem isRegularAt_overEuclidean_iff {c : Circle → Z.carrier}
    (hc : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c) (s : ℝ) :
    IsRegularAt (𝓡 4) (fun θ => (Manifold.OverEuclidean.diffeomorph 4 Z.carrier ∞ (c θ) :
      Manifold.OverEuclidean 4 Z.carrier)) s ↔ IsRegularAt (𝓡∂ 4) c s := by
  set e := Manifold.OverEuclidean.diffeomorph 4 Z.carrier ∞
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 4) (fun u => c (Circle.exp u)) s :=
    (contMDiff_comp_circleExp hc).mdifferentiableAt (by simp)
  have h : mfderiv 𝓘(ℝ) (𝓡 4) (fun u => e (c (Circle.exp u))) s =
      (mfderiv (𝓡∂ 4) (𝓡 4) e (c (Circle.exp s))).comp
        (mfderiv 𝓘(ℝ) (𝓡∂ 4) (fun u => c (Circle.exp u)) s) :=
    mfderiv_comp s (e.contMDiff.mdifferentiableAt (by simp)) hd
  rw [IsRegularAt, IsRegularAt, h]
  exact ⟨fun hi x y hxy => hi (congrArg (mfderiv (𝓡∂ 4) (𝓡 4) e (c (Circle.exp s))) hxy),
    fun hi => ((e.mfderivToContinuousLinearEquiv (by simp) _).injective).comp hi⟩

/-- A regular closed curve has injective differential. -/
theorem IsEmbeddedLoop.injective_mfderiv {c : Circle → Z.carrier}
    (hce : IsEmbeddedLoop (𝓡∂ 4) c) (hc : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c) (θ : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡∂ 4) c θ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = θ := ⟨_, Circle.exp_arg θ⟩
  have hexp := Manifold.isLocalDiffeomorph_circleExp (n := ∞) s
  have h : mfderiv 𝓘(ℝ) (𝓡∂ 4) (fun u => c (Circle.exp u)) s =
      (mfderiv (𝓡 1) (𝓡∂ 4) c (Circle.exp s)).comp (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp s) :=
    mfderiv_comp s (hc.mdifferentiableAt (by simp))
      (hexp.contMDiffAt.mdifferentiableAt (by simp))
  intro x y hxy
  obtain ⟨x', rfl⟩ := ((hexp.mfderivToContinuousLinearEquiv (by simp)).surjective) x
  obtain ⟨y', rfl⟩ := ((hexp.mfderivToContinuousLinearEquiv (by simp)).surjective) y
  refine congrArg _ (hce.2 s ?_)
  rw [h]
  exact hxy

/-- **Carrying a circle round a cylinder.**  A continuous family of closed curves which is one
embedded smooth circle outside the unit interval of parameters is homotopic, rel the ends, to the
track of the circle under an ambient isotopy which brings it back to itself point by point; the
isotopy has support in any open set which holds the curves. -/
theorem exists_ambientIsotopy_of_cylinder {F : ℝ × Circle → Z.carrier} (hF : Continuous F)
    {U : Set Z.carrier} (hU : IsOpen U) (hFU : ∀ p, F p ∈ U)
    {c : Circle → Z.carrier} (hc : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c) (hce : IsEmbeddedLoop (𝓡∂ 4) c)
    (hout : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ θ, F (t, θ) = c θ) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (τ : ℝ → ℝ),
      IsAmbientIsotopy Z U Φ ∧ Continuous τ ∧ (∀ t ≤ -1, τ t = 0) ∧ (∀ t, 2 ≤ t → τ t = 1) ∧
      (∀ θ, Φ 1 (c θ) = c θ) ∧
      IsMovedWithin (Ioo (-1) 2) F fun p => Φ (τ p.1) (c p.2) := by
  let e := Manifold.OverEuclidean.diffeomorph 4 Z.carrier ∞
  let c' : Circle → Manifold.OverEuclidean 4 Z.carrier := fun θ => e (c θ)
  have hout' : ∀ t, t ∉ Ioo (0 : ℝ) 1 → (fun θ => (e (F (t, θ)) :
      Manifold.OverEuclidean 4 Z.carrier)) = c' := fun t ht =>
    funext fun θ => congrArg e (hout t ht θ)
  have hce' : IsEmbeddedLoop (𝓡 4) c' :=
    ⟨fun p q h => hce.1 (e.injective h), fun s => (isRegularAt_overEuclidean_iff hc s).2 (hce.2 s)⟩
  obtain ⟨G, hG, hFG, hGU, hemb⟩ := exists_isEmbeddedLoop_family_of_continuous (by norm_num : 3 < 4)
    (F := fun p => (e (F p) : Manifold.OverEuclidean 4 Z.carrier)) (e.continuous.comp hF)
    (show (-1 : ℝ) < 0 by norm_num) (show (1 : ℝ) < 2 by norm_num)
    ((e.contMDiff.comp (hc.comp contMDiff_snd)).contMDiffOn.congr fun p hp => congrArg e
      (hout p.1 (fun h => hp.1 (Ioo_subset_Icc_self h)) p.2))
    (fun t ht => (hout' t ht).symm ▸ hce')
    (e.toHomeomorph.isOpenMap _ hU) fun p => ⟨F p, hFU p, rfl⟩
  have hGout : ∀ t, t ∉ Ioo (-1 : ℝ) 2 → ∀ θ, G (t, θ) = e (c θ) := fun t ht θ =>
    (hFG.apply_eq ht).trans (congrArg e (hout t
      (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩) θ))
  let F' : ℝ × Circle → Z.carrier := fun p => e.symm (G (3 * p.1 - 1, p.2))
  have hF' : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡∂ 4) ∞ F' := e.symm.contMDiff.comp (hG.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd))
  have hF'emb : ∀ t, IsEmbeddedLoop (𝓡∂ 4) fun θ => F' (t, θ) := fun t => by
    refine ⟨fun p q h => (hemb _).1 (e.symm.injective h), fun s => ?_⟩
    have hs : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ fun θ => F' (t, θ) :=
      hF'.comp (contMDiff_const.prodMk contMDiff_id)
    rw [← isRegularAt_overEuclidean_iff hs]
    have : (fun θ => (e (F' (t, θ)) : Manifold.OverEuclidean 4 Z.carrier)) =
        fun θ => G (3 * t - 1, θ) := funext fun θ => e.apply_symm_apply _
    rw [this]
    exact (hemb _).2 s
  obtain ⟨Φ, σ, hΦ, hσ, hσ0, hσ1, hσI, htrack⟩ := exists_ambientIsotopy_of_family (F := F')
    isOpen_univ hF'.contMDiffOn isCompact_univ Subset.rfl
    (fun t _ => (hF'emb t).1.injOn)
    (fun t _ θ _ => (hF'emb t).injective_mfderiv (hF'.comp (contMDiff_const.prodMk contMDiff_id)) θ)
    hU fun t _ θ _ => by
      obtain ⟨z, hz, hze⟩ := hGU (3 * t - 1, θ)
      show e.symm (G _) ∈ U
      rw [← hze]
      exact (e.symm_apply_apply z).symm ▸ hz
  have hend : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ θ, F' (t, θ) = c θ := fun t ht θ => by
    show e.symm _ = _
    rw [hGout _ (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩), e.symm_apply_apply]
  have hΦc : ∀ t θ, Φ t (c θ) = F' (σ t, θ) := fun t θ => by
    rw [← htrack t θ trivial, hend 0 (by simp)]
  set τ : ℝ → ℝ := fun t => max 0 (min 1 ((t + 1) / 3)) with hτ
  refine ⟨Φ, τ, hΦ, by fun_prop, fun t ht => ?_, fun t ht => ?_, fun θ => ?_, ?_⟩
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · show max 0 (min 1 ((t + 1) / 3)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [hΦc, hσ1, hend 1 (by simp)]
  obtain ⟨h₁, h₂, ⟨K⟩⟩ := hFG
  have hcont : Continuous fun p : ℝ × Circle => Φ (τ p.1) (c p.2) :=
    hΦ.contMDiff.continuous.comp (f := fun p : ℝ × Circle => (τ p.1, c p.2))
      (((by fun_prop : Continuous τ).comp continuous_fst).prodMk
        (hc.continuous.comp continuous_snd))
  have hFs : IsMovedWithin (Ioo (-1) 2) F fun p => e.symm (G p) :=
    ⟨hF, e.symm.continuous.comp hG.continuous, ⟨{
      toFun := fun x => e.symm (K x)
      continuous_toFun := e.symm.continuous.comp K.continuous
      map_zero_left := fun p => by
        show e.symm (K (0, p)) = F p
        rw [K.apply_zero]
        exact e.symm_apply_apply _
      map_one_left := fun p => by
        show e.symm (K (1, p)) = e.symm (G p)
        rw [K.apply_one]
        rfl
      prop' := fun s p hp => by
        show e.symm (K (s, p)) = F p
        rw [K.eq_fst s hp]
        exact e.symm_apply_apply _ }⟩⟩
  refine hFs.trans ⟨e.symm.continuous.comp hG.continuous, hcont, ⟨{
    toFun := fun x =>
      e.symm (G ((1 - (x.1 : ℝ)) * x.2.1 + (x.1 : ℝ) * (3 * σ (τ x.2.1) - 1), x.2.2))
    continuous_toFun := e.symm.continuous.comp (hG.continuous.comp
      (by have := hσ.continuous; fun_prop))
    map_zero_left := fun p => by simp
    map_one_left := fun p => by
      show _ = Φ (τ p.1) (c p.2)
      rw [hΦc]
      simp [F']
    prop' := fun s p hp => ?_ }⟩⟩
  show e.symm (G _) = e.symm (G p)
  refine congrArg e.symm ?_
  rw [hGout p.1 hp.1]
  refine hGout _ (fun h => hp.1 ?_) p.2
  have hs0 := s.2.1
  have hs1 := s.2.2
  rcases le_or_gt p.1 (-1) with hle | hgt
  · rw [show τ p.1 = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)), hσ0] at h
    nlinarith [h.1]
  refine ⟨hgt, ?_⟩
  by_contra hge
  rw [show τ p.1 = 1 from by
    show max 0 (min 1 ((p.1 + 1) / 3)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one], hσ1] at h
  nlinarith [h.2]

end HandleCalculus.Wall
