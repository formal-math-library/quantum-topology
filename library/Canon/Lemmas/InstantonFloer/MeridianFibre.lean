import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.SurfaceThickening
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks

/-!
# Meridian disks are the fibre discs of tubular neighbourhoods

Kronheimer and Mrowka, *Khovanov homology is an unknot-detector*, Section 4.3, add to a link in a
closed oriented 3-manifold the boundary of a standard disk of a tubular neighbourhood, and a radius
of this disk.  `SingularInstanton.MeridianDisk` asks for an embedded disk that the link meets in its
centre only, and crosses there.  This file proves that these disks are the standard ones: a small
concentric part is a fibre disc of a tube, and a diffeomorphism that fixes the link stretches this
part to the whole disk.

## Main results

* `SingularInstanton.MeridianDisk.exists_tube_fibre`: a meridian disk is a fibre disc of a tubular
  neighbourhood.
* `SingularInstanton.exists_meridianDisk_iff_exists_tube`: the meridian disks are the fibre discs.
* `SingularInstanton.MeridianDisk.exists_arcLink_iff_exists_tube`: so the links with an arc of the
  meridian disks are those of the fibre discs.
-/

open Function Set Metric Manifold Topology Filter
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The discs of a tube may be embedded into one another and moved along the link. -/
theorem exists_reparam (T : Tube L) {a : Fin n → ℂ → ℝ} {b : Fin n → ℂ → ℂ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (ha0 : ∀ i, a i 0 = 0)
    (hb0 : ∀ i, b i 0 = 0) (hbi : ∀ i, Injective (b i))
    (hbd : ∀ i w, Injective (fderiv ℝ (b i) w)) :
    ∃ T' : Tube L, ∀ i s w, T' i (s, w) = T i (s + a i w, b i w) := by
  let F : Fin n → ℝ × ℂ → ℝ × ℂ := fun i p => (p.1 + a i p.2, b i p.2)
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    (contDiff_fst.add ((ha i).comp contDiff_snd)).prodMk ((hb i).comp contDiff_snd)
  have hFd : ∀ i p, Injective (fderiv ℝ (F i) p) := fun i p => by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => a i p.2) _ p := HasFDerivAt.comp (g := a i) p
      ((ha i).differentiable (by simp) p.2).hasFDerivAt hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => b i p.2) _ p := HasFDerivAt.comp (g := b i) p
      ((hb i).differentiable (by simp) p.2).hasFDerivAt hasFDerivAt_snd
    have h3 : HasFDerivAt (F i) _ p := (hasFDerivAt_fst.add h1).prodMk h2
    have h4 : ∀ x : ℝ × ℂ, fderiv ℝ (F i) p x =
        (x.1 + fderiv ℝ (a i) p.2 x.2, fderiv ℝ (b i) p.2 x.2) := fun x => by
      rw [h3.fderiv]
      simp
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [h4] at hx
    have h5 : x.2 = 0 := hbd i p.2 ((congrArg Prod.snd hx).trans (map_zero _).symm)
    have h6 := congrArg Prod.fst hx
    simp only [h5, map_zero, add_zero] at h6
    exact Prod.ext h6 h5
  exact ⟨{  toFun := fun i p => T i (F i p)
            contMDiff' := fun i => by
              have h := (T.contMDiff_self i).comp (hF i).contMDiff
              rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
            periodic' := fun i s w => by
              show T i (s + 2 * Real.pi + a i w, b i w) = T i (s + a i w, b i w)
              rw [add_right_comm, T.periodic]
            mfderiv_injective' := fun i p => by
              have h := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := T i) (g := F i) (w := p)
                ((T.contMDiff_self i).mdifferentiable (by simp) _)
                ((hF i).differentiable (by simp) p).hasFDerivAt
              have h1 : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => T i (F i p)) p) := by
                rw [h]
                exact (T.mfderiv_self_injective i _).comp (hFd i p)
              rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
            injective' := fun i j s s' w w' h => by
              obtain ⟨rfl, h1, k, h2⟩ := T.injective h
              have h3 : w = w' := hbi i h1
              subst h3
              exact ⟨rfl, rfl, k, by rw [← h2]; ring⟩
            core' := fun i s => by
              show T i (s + a i 0, b i 0) = L i s
              rw [ha0, hb0, add_zero, T.core] }, fun i s w => rfl⟩

end Knot.Tube

namespace SingularInstanton

open FurtherTheory FurtherProofs.SingularDetection

namespace MeridianDisk

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ}
  {v : TangentSpace (𝓡 3) (K i t)}

/-- A meridian disk of a link in an oriented 3-manifold has a thickening with its axis in the
link. -/
theorem exists_axis_thickening [T2Space M] (o : Orientation (𝓡 3) M)
    (D : MeridianDisk K i t v) :
    ∃ q : ℝ × ℂ → M, (∀ w, q (0, w) = D w) ∧ (∀ s, q (s, 0) = K i (t + s)) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q (0, w) := by
  obtain ⟨T, hT0, hTs, hTo, -, -⟩ := Manifold.exists_thickening o finrank_euclideanSpace_fin
    ((isCompact_closedBall (0 : ℂ) 1).image D.contMDiff.continuous)
    fun x _ => BoundarylessManifold.isInteriorPoint' x
  set p : ℝ × ℂ → M := T D
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ p := fun x => hTs D x.2 (D.contMDiff x.2) x.1
  have hpd : ∀ w ∈ closedBall (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ p (0, w) :=
    fun w hw => (hTo D w (D.contMDiff w) (D.mfderiv_injective (mem_closedBall_zero_iff.1 hw))
      (mem_image_of_mem D hw)).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' _)
      (Eventually.of_forall fun x => hp x)
  obtain ⟨Ψ, hΨ0, hΨ⟩ := hpd 0 (mem_closedBall_self zero_le_one)
  -- the link in the coordinates of the thickening
  let c : ℝ → ℝ × ℂ := fun s => Ψ.symm (K i (t + s))
  let W : Set ℝ := {s | K i (t + s) ∈ Ψ.target}
  have hKt : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => K i (t + s) :=
    (K.contMDiff i).comp (contDiff_const.add contDiff_id).contMDiff
  have hW : IsOpen W := Ψ.open_target.preimage hKt.continuous
  have hp0 : ∀ w, p (0, w) = D w := fun w => hT0 D w
  have hpK : p (0, 0) = K i (t + 0) := by rw [hp0, add_zero, D.apply_zero]
  have h0W : (0 : ℝ) ∈ W := by
    show K i (t + 0) ∈ Ψ.target
    rw [← hpK, hΨ hΨ0]
    exact Ψ.map_source hΨ0
  have hc : ContDiffOn ℝ ∞ c W := contMDiffOn_iff_contDiffOn.1
    (Ψ.symm.contMDiffOn.comp hKt.contMDiffOn fun s hs => hs)
  have hpc : ∀ s ∈ W, p (c s) = K i (t + s) := fun s hs =>
    (hΨ (Ψ.map_target hs)).trans (Ψ.right_inv hs)
  have hc0 : c 0 = (0, 0) := by
    show Ψ.symm (K i (t + 0)) = (0, 0)
    rw [← hpK, hΨ hΨ0]
    exact Ψ.left_inv hΨ0
  have hcd : HasDerivAt c (deriv c 0) 0 :=
    ((hc.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)).hasDerivAt
  -- the differential of the thickening along the disk
  let p' : ℝ × ℂ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) p x
  have hpD : ∀ w u, p' (0, w) (0, u) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w u := fun w u => by
    have h1 := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := p) (g := fun w : ℂ => ((0 : ℝ), w))
      (w := w) (hp.mdifferentiable (by simp) _) (hasFDerivAt_prodMk_right (0 : ℝ) w)
    have h2 : (fun w : ℂ => p (0, w)) = D := funext hp0
    rw [h2] at h1
    exact (congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h1).symm
  -- the link crosses the disk
  have hne : (deriv c 0).1 ≠ 0 := fun h => by
    refine D.mfderiv_ne (deriv c 0).2 ((hpD 0 _).symm.trans ?_)
    have h1 := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := p) (g := c) (w := 0)
      (hp.mdifferentiable (by simp) _) hcd.hasFDerivAt
    have h2 := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := K i) (g := fun s => t + s) (w := 0)
      ((K.contMDiff i).mdifferentiable (by simp) _) ((hasFDerivAt_id (0 : ℝ)).const_add t)
    have h3 : (fun s => p (c s)) =ᶠ[𝓝 0] fun s => K i (t + s) := by
      filter_upwards [hW.mem_nhds h0W] with s hs using hpc s hs
    let K' : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) s
    have h4 : p' (c 0) (deriv c 0) = K' (t + 0) 1 :=
      (congrArg (p' (c 0)) (one_smul ℝ (deriv c 0)).symm).trans
        (congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1)
          (h1.symm.trans (h3.mfderiv_eq.trans h2)))
    have h5 : deriv c 0 = (0, (deriv c 0).2) := Prod.ext h rfl
    rw [hc0, add_zero, h5] at h4
    exact h4
  -- the thickening with its axis moved to the link
  let F : ℝ × ℂ → ℝ × ℂ := fun x => ((c x.1).1, x.2 + (c x.1).2)
  have hF0 : ∀ w, F (0, w) = (0, w) := fun w => by simp [F, hc0]
  have hFd : ∀ w, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ F (0, w) := fun w => by
    have hFc : ∀ x : ℝ × ℂ, x.1 ∈ W → ContDiffAt ℝ ∞ F x := fun x hx => by
      have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => c x.1) x :=
        ContDiffAt.comp (g := c) x (hc.contDiffAt (hW.mem_nhds hx)) contDiffAt_fst
      exact h1.fst.prodMk (contDiffAt_snd.add h1.snd)
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' _) ?_ ?_
    · filter_upwards [(hW.preimage continuous_fst).mem_nhds
        (show ((0, w) : ℝ × ℂ).1 ∈ W from h0W)] with x hx using (hFc x hx).contMDiffAt
    · have h1 : HasFDerivAt (fun x : ℝ × ℂ => c x.1) _ (0, w) :=
        HasFDerivAt.comp (g := c) ((0, w) : ℝ × ℂ) hcd.hasFDerivAt hasFDerivAt_fst
      have h2 : HasFDerivAt F _ (0, w) := h1.fst.prodMk (hasFDerivAt_snd.add h1.snd)
      have h3 : ∀ x : ℝ × ℂ, fderiv ℝ F (0, w) x =
          (x.1 * (deriv c 0).1, x.2 + x.1 • (deriv c 0).2) := fun x => by
        rw [h2.fderiv]
        simp
      rw [mfderiv_eq_fderiv]
      have h4 : Injective (fderiv ℝ F (0, w)) := (injective_iff_map_eq_zero _).2 fun x hx => by
        rw [h3] at hx
        have h5 : x.1 = 0 := (mul_eq_zero.1 (congrArg Prod.fst hx)).resolve_right hne
        have h6 := congrArg Prod.snd hx
        simp only [h5, zero_smul, add_zero] at h6
        exact Prod.ext h5 h6
      exact ⟨h4, (fderiv ℝ F (0, w)).toLinearMap.injective_iff_surjective.1 h4⟩
  classical
  refine ⟨fun x => if x.1 ∈ W then p (F x) else K i (t + x.1), fun w => ?_, fun s => ?_,
    fun w hw => ?_⟩
  · simp only [if_pos h0W, hF0, hp0]
  · by_cases hs : s ∈ W
    · simp only [if_pos hs, F, zero_add]
      exact hpc s hs
    · simp only [if_neg hs]
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hFd w).comp (𝓡 3) _ (g := p) (by rw [hF0]; exact hpd w hw)) ?_
    filter_upwards [(hW.preimage continuous_fst).mem_nhds (show ((0, w) : ℝ × ℂ).1 ∈ W from h0W)]
      with x hx
    exact (if_pos hx).symm

/-- A small concentric part of a meridian disk is a fibre disc of a tube. -/
theorem exists_tube_eq_univBall (T : Knot.Tube K) (D : MeridianDisk K i t v) :
    ∃ (T' : Knot.Tube K) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
      ∀ w : ℂ, T' i (t, w) = D (OpenPartialHomeomorph.univBall (0 : ℂ) r w) := by
  obtain ⟨Ψ, hΨ0, hΨ⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) (t, 0) :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => (T.contMDiff_self i).contMDiffAt)
      (T.mfderiv_self_bijective i _)
  -- the disk in the coordinates of the tube
  let g : ℂ → ℝ × ℂ := fun z => Ψ.symm (D z)
  let W : Set ℂ := {z | D z ∈ Ψ.target}
  have hW : IsOpen W := Ψ.open_target.preimage D.contMDiff.continuous
  have hTD : T i (t, 0) = D 0 := by rw [T.core, D.apply_zero]
  have h0W : (0 : ℂ) ∈ W := by
    show D 0 ∈ Ψ.target
    rw [← hTD, hΨ hΨ0]
    exact Ψ.map_source hΨ0
  have hg : ContDiffOn ℝ ∞ g W := contMDiffOn_iff_contDiffOn.1
    (Ψ.symm.contMDiffOn.comp D.contMDiff.contMDiffOn fun z hz => hz)
  have hTg : ∀ z ∈ W, T i (g z) = D z := fun z hz =>
    (hΨ (Ψ.map_target hz)).trans (Ψ.right_inv hz)
  have hg0 : g 0 = (t, 0) := by
    show Ψ.symm (D 0) = (t, 0)
    rw [← hTD, hΨ hΨ0]
    exact Ψ.left_inv hΨ0
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((hg.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)).hasFDerivAt
  -- its disc coordinate is a local diffeomorphism
  have hb0 : Injective (fderiv ℝ (fun z => (g z).2) 0) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 : fderiv ℝ (fun z => (g z).2) 0 x = (fderiv ℝ g 0 x).2 := by
      rw [hgd.snd.fderiv]
      rfl
    have h2 := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := T i) (g := g) (w := 0)
      ((T.contMDiff_self i).mdifferentiable (by simp) _) hgd
    have h3 : (fun z => T i (g z)) =ᶠ[𝓝 0] D := by
      filter_upwards [hW.mem_nhds h0W] with z hz using hTg z hz
    let T' : ℝ × ℂ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun x => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x
    let D' : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0
    let K' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t
    have h4 : ∀ x, T' (t, 0) (fderiv ℝ g 0 x) = D' x := fun x => by
      have h5 : T' (g 0) (fderiv ℝ g 0 x) = D' x :=
        congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ x) (h2.symm.trans h3.mfderiv_eq)
      rwa [hg0] at h5
    have h5 : ∀ a : ℝ, T' (t, 0) (a, 0) = a • K' 1 := fun a => by
      have h6 : K' 1 = T' (t, 0) (1, 0) := mfderiv_core_apply_one T i t
      rw [h6, ← map_smul]
      simp
    have h6 : D' x = (fderiv ℝ g 0 x).1 • K' 1 := by
      rw [← h4, ← h5]
      exact congrArg _ (Prod.ext rfl (h1.symm.trans hx))
    have h7 : (fderiv ℝ g 0 x).1 = 0 := by
      by_contra h
      refine D.mfderiv_ne ((fderiv ℝ g 0 x).1⁻¹ • x) ?_
      show D' ((fderiv ℝ g 0 x).1⁻¹ • x) = K' 1
      rw [map_smul, h6, smul_smul, inv_mul_cancel₀ h, one_smul]
    refine D.mfderiv_injective (w := 0) (by simp) ?_
    show D' x = D' 0
    rw [h6, h7, zero_smul, map_zero]
  obtain ⟨Φ, hΦ0, hΦ⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (g z).2) 0 := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      ?_ ?_
    · filter_upwards [hW.mem_nhds h0W] with z hz
      exact (hg.contDiffAt (hW.mem_nhds hz)).snd.contMDiffAt
    · rw [mfderiv_eq_fderiv]
      exact ⟨hb0, (fderiv ℝ (fun z => (g z).2) 0).toLinearMap.injective_iff_surjective.1 hb0⟩
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hW.mem_nhds h0W) (Φ.open_source.mem_nhds hΦ0))
  have hr' : 0 < min r 1 := lt_min hr one_pos
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) (min r 1)
  have hu : ∀ w, u w ∈ W ∩ Φ.source := fun w =>
    hrW (ball_subset_ball (min_le_left r 1) (ThinTube.univBall_mem_ball hr' w))
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 (min r 1)
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hgu : ContDiff ℝ ∞ fun w => g (u w) := hg.comp_contDiff hus fun w => (hu w).1
  have key : ∀ j, ∃ (a : ℂ → ℝ) (b : ℂ → ℂ), ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ a 0 = 0 ∧ b 0 = 0 ∧
      Injective b ∧ (∀ w, Injective (fderiv ℝ b w)) ∧
        (j = i → ∀ w, T i (t + a w, b w) = D (u w)) := fun j => by
    by_cases hj : j = i
    · refine ⟨fun w => (g (u w)).1 - t, fun w => (g (u w)).2, hgu.fst.sub contDiff_const, hgu.snd,
        by simp [hu0, hg0], by simp [hu0, hg0], fun w w' h => ?_, fun w => ?_, fun _ w => ?_⟩
      · have h1 : (g (u w)).2 = (g (u w')).2 := h
        have h2 := Φ.injOn (hu w).2 (hu w').2 ((hΦ (hu w).2).symm.trans (h1.trans (hΦ (hu w').2)))
        exact ThinTube.injective_univBall h2
      · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (g z).2) (u w) :=
          ⟨Φ, (hu w).2, hΦ⟩
        have h2 : HasFDerivAt (fun w => (g (u w)).2) _ w :=
          HasFDerivAt.comp (g := fun z => (g z).2) w (mdifferentiableAt_iff_differentiableAt.1
            (h1.mdifferentiableAt (by simp))).hasFDerivAt
            (hus.differentiable (by simp) w).hasFDerivAt
        rw [h2.fderiv]
        have h3 := (h1.mfderivToContinuousLinearEquiv (by simp)).injective
        refine Injective.comp (g := fderiv ℝ (fun z => (g z).2) (u w)) ?_
          (ThinTube.injective_fderiv_univBall hr' w)
        rw [← mfderiv_eq_fderiv]
        exact h3
      · rw [add_sub_cancel]
        exact hTg _ (hu w).1
    · exact ⟨fun _ => 0, id, contDiff_const, contDiff_id, rfl, rfl, injective_id, fun w => by
        rw [fderiv_id]
        exact injective_id, fun h => absurd h hj⟩
  choose a b ha hb ha0 hb0 hbi hbd hab using key
  obtain ⟨T', hT'⟩ := T.exists_reparam ha hb ha0 hb0 hbi hbd
  exact ⟨T', min r 1, hr', min_le_right r 1, fun w => (hT' i t w).trans (hab i rfl w)⟩

/-- A meridian disk is a fibre disc of a tube, once the link has a tube. -/
theorem exists_tube_fibre [T2Space M] (o : Orientation (𝓡 3) M) (T : Knot.Tube K)
    (D : MeridianDisk K i t v) :
    ∃ T' : Knot.Tube K, ∀ w : ℂ, ‖w‖ ≤ 1 → T' i (t, w) = D w := by
  obtain ⟨T₁, r, hr, hr1, hT₁⟩ := D.exists_tube_eq_univBall T
  obtain ⟨q, hqD, hqK, hq⟩ := D.exists_axis_thickening o
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hu : ∀ w, u.symm (u w) = w := fun w => u.left_inv (by simp [u])
  have hub : ∀ w, u w ∈ ball (0 : ℂ) r := ThinTube.univBall_mem_ball hr
  obtain ⟨Ξ, -, hΞK, hΞ⟩ := exists_diffeomorph_stretch o T D hq hqD hqK
    (κ := u '' closedBall 0 1) (U := ball 0 r)
    ((isCompact_closedBall 0 1).image (OpenPartialHomeomorph.continuous_univBall 0 r)) isOpen_ball
    (by rintro _ ⟨w, -, rfl⟩; exact hub w) (mem_ball_self hr)
    OpenPartialHomeomorph.contDiffOn_univBall_symm
    (OpenPartialHomeomorph.univBall_symm_apply_center 0 r) (inv_pos.2 hr)
    (fun z hz w hw => inv_mul_norm_sq_le_inner_univBall_symm hr (mem_ball_zero_iff.1 hz)
      (mem_ball_zero_iff.1 hw))
    (by
      rintro _ ⟨w, -, rfl⟩
      exact ball_subset_closedBall (ball_subset_ball hr1 (hub w))) (by
      rintro _ ⟨w, hw, rfl⟩
      rwa [hu])
  refine ⟨(T₁.mapDiffeo Ξ).copy K fun j s => (hΞK j s).symm, fun w hw => ?_⟩
  show Ξ (T₁ i (t, w)) = D w
  rw [hT₁, hΞ _ (mem_image_of_mem u (mem_closedBall_zero_iff.2 hw)), hu]

end MeridianDisk

/-- **The meridian disks are the fibre discs of tubular neighbourhoods**, in a closed oriented
3-manifold: a map agrees on the closed unit disk with a meridian disk exactly if it does so with a
fibre disc. -/
theorem exists_meridianDisk_iff_exists_tube {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} {d : ℂ → M} :
    (∃ D : MeridianDisk K i t v, ∀ w, ‖w‖ ≤ 1 → D w = d w) ↔
      ∃ T : Knot.Tube K, fibreNormal T i t = v ∧ ∀ w, ‖w‖ ≤ 1 → T i (t, w) = d w := by
  refine ⟨fun ⟨D, h⟩ => ?_, ?_⟩
  · obtain ⟨T₀⟩ := Knot.Link.nonempty_tube_of_compactSpace K o
    obtain ⟨T, hT⟩ := D.exists_tube_fibre o T₀
    refine ⟨T, ?_, fun w hw => (hT w hw).trans (h w hw)⟩
    have h1 : (fun w => T i (t, w)) =ᶠ[𝓝 0] D := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
      exact hT w (mem_closedBall_zero_iff.1 hw)
    exact (congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) h1.mfderiv_eq).trans
      D.mfderiv_one
  · rintro ⟨T, rfl, h⟩
    exact ⟨fibreDisk T i t, h⟩

/-- **The links `K ⊔ L` with their arcs are those of Kronheimer and Mrowka**, in a closed oriented
3-manifold: the last component is the boundary circle of a fibre disc of a tubular neighbourhood of
`K`, and the arc is the radius of this disc that leaves the basepoint with the given normal
vector. -/
theorem MeridianDisk.exists_arcLink_iff_exists_tube {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} {A : ArcLink M (n + 1)} :
    (∃ D : MeridianDisk K i t v, D.arcLink.link = A.link ∧
        ∀ s ∈ Icc (0 : ℝ) 1, D.arcLink.arc s = A.arc s) ↔
      ∃ T : Knot.Tube K, fibreNormal T i t = v ∧ (∀ j : Fin n, A.link j.castSucc = K j) ∧
        (∀ θ : ℝ, A.link (Fin.last n) θ = T i (t, Complex.exp (θ * Complex.I))) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, A.arc s = T i (t, s) := by
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ)‖ ≤ 1 := fun s hs => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  constructor
  · rintro ⟨D, hl, ha⟩
    obtain ⟨T, hv, hT⟩ := (exists_meridianDisk_iff_exists_tube o).1 ⟨D, fun w _ => rfl⟩
    refine ⟨T, hv, fun j => ?_, fun θ => ?_, fun s h => ?_⟩
    · rw [← hl, arcLink_link_castSucc]
    · rw [← hl, arcLink_link_last, hT _ (Complex.norm_exp_ofReal_mul_I θ).le, circle_apply]
    · rw [← ha s h, hT _ (hs s h), arcLink_arc]
  · rintro ⟨T, hv, hK, hL, ha⟩
    obtain ⟨D, hD⟩ := (exists_meridianDisk_iff_exists_tube o).2 ⟨T, hv, fun w _ => rfl⟩
    refine ⟨D, Knot.Link.ext fun j θ => ?_, fun s h => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [arcLink_link_last, hL, circle_apply, hD _ (Complex.norm_exp_ofReal_mul_I θ).le]
      · rw [arcLink_link_castSucc, hK]
    · rw [arcLink_arc, hD _ (hs s h), ha s h]

end SingularInstanton

end
