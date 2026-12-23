/-
A handle over two feet on a band.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CopiedHandle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SecondHandle

/-!
# A handle with both feet on a band

The feet of a handle may be put on a band, half a turn apart: their caps then have opposite
orientations, as the two caps of every handle.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.flip`: the sides of the circle of a cut exchanged.

## Main results

* `FurtherProofs.FloerNaturality.Cut.preservesOrientationAt_disc`: the orientations of the caps;
* `FurtherProofs.FloerNaturality.Cut.exists_cut_of_feet`: the handle.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- An affine map of the plane with a fixed point and negative determinant reverses orientation. -/
theorem preservesOrientationAt_neg_of_det_neg (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    {A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} (hA : LinearMap.det A.toLinearMap < 0) {c p : ℝ × ℝ}
    (hp : A p + c = p) (q : ℝ × ℝ) : PreservesOrientationAt (-o) o (fun q => A q + c) q := by
  have hd : ∀ q, differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => A q + c) q = A := fun q => by
    rw [differential, mfderiv_eq_fderiv, fderiv_add_const, A.fderiv]
  have hb : ∀ q, Bijective (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => A q + c) q) := by
    intro q
    rw [hd]
    exact (A.toLinearMap.equivOfDetNeZero hA.ne).bijective
  rw [preservesOrientationAt_neg_left_iff]
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ (fun y _ =>
    (ContDiff.contMDiff (by fun_prop)).contMDiffAt) (fun y _ => hb y) (mem_univ p) ?_ (mem_univ q)
  refine (preservesOrientationAt_or_neg (hb p)).resolve_left fun h => hA.not_gt ?_
  unfold PreservesOrientationAt at h
  rw [hd, show (fun q => A q + c) p = p from hp] at h
  exact (preservesOrientation_self_iff_det_pos _ _).1 h

namespace Cut

/-- The same cut with the sides of the circle exchanged. -/
def flip {F : BasedSurface} (L : Cut F) : Cut F :=
  { L with
    cap := { L.cap with
      band := fun q => L.cap.band (q.1, -q.2)
      isAnnularBand_band := L.cap.isAnnularBand_band.flip
      band_core := fun t => (congrArg L.cap.band (by simp)).trans (L.cap.band_core t)
      disc₁ := L.cap.disc₂
      disc₂ := L.cap.disc₁
      isLocalDiffeomorph_disc₁ := L.cap.isLocalDiffeomorph_disc₂
      isLocalDiffeomorph_disc₂ := L.cap.isLocalDiffeomorph_disc₁
      injective_disc₁ := L.cap.injective_disc₂
      injective_disc₂ := L.cap.injective_disc₁
      disjoint_discs := L.cap.disjoint_discs.symm
      contMDiffOn_invFun := by rw [pair_comm]; exact L.cap.contMDiffOn_invFun
      mapsTo_toFun := by rw [pair_comm]; exact L.cap.mapsTo_toFun
      mapsTo_invFun := by rw [pair_comm]; exact L.cap.mapsTo_invFun
      rightInvOn := by rw [pair_comm]; exact L.cap.rightInvOn
      toFun_band_pos := fun q hq =>
        (L.cap.toFun_band_neg (q.1, -q.2) (neg_neg_of_pos hq)).trans (by simp)
      toFun_band_neg := fun q hq => L.cap.toFun_band_pos (q.1, -q.2) (neg_pos.2 hq) } }

/-- The two caps have opposite orientations. -/
theorem preservesOrientationAt_disc {F : BasedSurface} (K : Cut F)
    {o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (h : PreservesOrientationAt o K.base.surface.orientation (K.disc true) 0) :
    PreservesOrientationAt (-o) K.base.surface.orientation (K.disc false) 0 := by
  have hB := K.cap.isAnnularBand_band
  have hall : ∀ (o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) b v w,
      PreservesOrientationAt o K.base.surface.orientation (K.disc b) v →
        PreservesOrientationAt o K.base.surface.orientation (K.disc b) w := fun o b v w h =>
    h.of_isPreconnected isPreconnected_univ
      (fun z _ => (K.isLocalDiffeomorph_disc b z).contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential (K.isLocalDiffeomorph_disc b z) (by simp)) (mem_univ v)
      (mem_univ w)
  have hdb : ∀ b v, MDifferentiableAt (𝓡 2) (𝓡 2) (K.disc b) v := fun b v =>
    (K.isLocalDiffeomorph_disc b v).contMDiffAt.mdifferentiableAt (by simp)
  let oB : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := F.surface.orientation.comap K.cap.band
    (hB.contMDiff.of_le (by simp)) hB.bijective_mfderiv
  have hoB : IsOrientationPreserving oB F.surface.orientation K.cap.band :=
    F.surface.orientation.isOrientationPreserving_comap _ _ _
  -- the band on the capped surface
  have hT : ∀ q : ℝ × ℝ, q.2 ≠ 0 → PreservesOrientationAt oB K.base.surface.orientation
      (K.cap.toFun ∘ K.cap.band) q := fun q hq =>
    PreservesOrientationAt.comp (K.cap.preservesOrientationAt _ (K.band_notMem hq)) (hoB q)
      ((CutAndCap.contMDiffAt_toFun (K.band_notMem hq)).mdifferentiableAt (by simp))
      (hB.contMDiff.mdifferentiableAt (by simp))
  have hTd : ∀ q : ℝ × ℝ, q.2 ≠ 0 → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      (K.cap.toFun ∘ K.cap.band) q := fun q hq =>
    ((CutAndCap.contMDiffAt_toFun (K.band_notMem hq)).mdifferentiableAt (by simp)).comp _
      (hB.contMDiff.mdifferentiableAt (by simp))
  have hpos : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1), 0 < q.2 :=
    continuous_snd.continuousAt.eventually_const_lt (by norm_num)
  have hpol : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) turnPolar ((0 : ℝ), (1 : ℝ)) :=
    contDiff_turnPolar.contMDiff.mdifferentiable (by simp) _
  have h1 : PreservesOrientationAt oB o turnPolar ((0 : ℝ), (1 : ℝ)) := by
    refine PreservesOrientationAt.of_comp_left (hall o true 0 _ h) ?_ (hdb _ _) hpol
    refine (hT (0, 1) one_ne_zero).congr ?_
    filter_upwards [hpos] with q hq
    exact (K.cap.toFun_band_pos q hq).symm
  refine hall _ _ _ _ (PreservesOrientationAt.of_comp_right (f := turnPolar)
    (x := ((0 : ℝ), (1 : ℝ))) (preservesOrientationAt_neg_neg_iff.2 h1) ?_ (hdb _ _) hpol)
  let A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : LinearMap.det A.toLinearMap < 0 := by
    rw [det_of_apply_fst (a := 1) (by simp [A])]
    simp [A]
  refine PreservesOrientationAt.congr (PreservesOrientationAt.comp (f := fun q => A q + 0)
    (hT _ (by simp [A])) (preservesOrientationAt_neg_of_det_neg oB hA (p := 0) (by simp) (0, 1))
    (hTd _ (by simp [A])) ?_) ?_
  · exact (ContDiff.contMDiff (n := ∞) (by fun_prop)).mdifferentiable (by simp) _
  · filter_upwards [hpos] with q hq
    refine Eq.trans ?_ (congrArg (K.cap.toFun ∘ K.cap.band)
      (show (q.1, -q.2) = A q + 0 by simp [A]))
    have := K.cap.toFun_band_neg (q.1, -q.2) (neg_neg_of_pos hq)
    rw [neg_neg] at this
    exact this.symm

/-- The coordinates near a foot are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_foot (b : Bool) (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (foot b s) v := by
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ := planeEquiv.trans
    ((if b then .refl ℝ ℝ else .neg ℝ : ℝ ≃L[ℝ] ℝ).prodCongr (.refl ℝ ℝ))
  have hA : foot b s = fun v => A v + (if b then 0 else 1 / 2, s) := by
    funext v
    cases b <;> simp [foot, A, planeEquiv, sub_eq_neg_add, add_comm]
  rw [hA]
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun v => ContDiff.contDiffAt (by fun_prop))
    (A.toContinuousLinearMap.hasFDerivAt.add_const _) A.bijective

/-- **A handle with both feet on a band**, or on its image under a map that is a local
diffeomorphism of the same orientation at both feet. -/
theorem exists_cut_of_feet {F F' : BasedSurface} (L : Cut F') {Φ : ℝ × ℝ → F} {s : ℝ}
    {oB : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    (hΦ : ∀ b, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ (foot b s 0))
    (hoB : ∀ b, PreservesOrientationAt oB F.surface.orientation Φ (foot b s 0))
    (hne : Φ (foot true s 0) ≠ Φ (foot false s 0)) (hw : ∀ b, F.point ≠ Φ (foot b s 0)) :
    ∃ (F₂ : BasedSurface) (K : Cut F₂) (h : K.base = F), ∀ b, ∀ᶠ v in 𝓝 0,
      cast (congrArg (fun F : BasedSurface => (F : Type)) h) (K.disc b v) = Φ (foot b s v) := by
  let f : Bool → EuclideanSpace ℝ (Fin 2) → F := fun b v => Φ (foot b s v)
  have hfd : ∀ b, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (foot b s) 0 := fun b =>
    (isLocalDiffeomorphAt_foot b s 0).contMDiffAt.mdifferentiableAt (by simp)
  have hΦd : ∀ b, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ (foot b s 0) := fun b =>
    (hΦ b).contMDiffAt.mdifferentiableAt (by simp)
  have hf : ∀ b, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f b) 0 := fun b =>
    (isLocalDiffeomorphAt_foot b s 0).comp (hg := hΦ b)
  -- the two discs have opposite orientations
  let A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : LinearMap.det A.toLinearMap < 0 := by
    rw [det_of_apply_fst (a := -1) (by simp [A])]
    simp [A]
  have hopp : ∀ o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      PreservesOrientationAt o F.surface.orientation (f true) 0 →
        PreservesOrientationAt (-o) F.surface.orientation (f false) 0 := fun o ho => by
    have h1 : PreservesOrientationAt o oB (foot true s) 0 :=
      PreservesOrientationAt.of_comp_left (hoB true) ho (hΦd true) (hfd true)
    have h2 : foot false s = (fun q => A q + (1 / 2, 0)) ∘ foot true s := by
      funext v
      simp [foot, A, sub_eq_neg_add]
    have h3 : PreservesOrientationAt (-o) oB (foot false s) 0 := by
      rw [h2]
      exact PreservesOrientationAt.comp (preservesOrientationAt_neg_of_det_neg oB hA
        (p := (1 / 4, 0)) (by simp [A]; norm_num) _) (preservesOrientationAt_neg_neg_iff.2 h1)
        ((ContDiff.contMDiff (n := ∞) (by fun_prop)).mdifferentiable (by simp) _) (hfd true)
    exact PreservesOrientationAt.comp (g := Φ) (hoB false) h3 (hΦd false) (hfd false)
  -- a cut with caps of the same orientations
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Cut F', ∀ b,
      ∃ o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
        PreservesOrientationAt o L₀.base.surface.orientation (L₀.disc b) 0 ∧
          PreservesOrientationAt o F.surface.orientation (f b) 0 := by
    obtain ⟨o, ho⟩ : ∃ o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
        PreservesOrientationAt o L.base.surface.orientation (L.disc true) 0 :=
      ⟨_, L.base.surface.orientation.isOrientationPreserving_comap (L.disc true)
        ((L.isLocalDiffeomorph_disc true).contMDiff.of_le (by simp)) (fun v =>
          bijective_differential (L.isLocalDiffeomorph_disc true v) (by simp)) 0⟩
    have ho' := L.preservesOrientationAt_disc ho
    rcases preservesOrientationAt_or_neg (o := o) (o' := F.surface.orientation)
      (bijective_differential (hf true) (by simp)) with h | h
    · exact ⟨L, fun b => b.casesOn ⟨-o, ho', hopp _ h⟩ ⟨o, ho, h⟩⟩
    · rw [← preservesOrientationAt_neg_left_iff] at h
      refine ⟨L.flip, fun b => b.casesOn ⟨o, ho, ?_⟩ ⟨-o, ho', h⟩⟩
      simpa using hopp _ h
  -- embedded discs
  obtain ⟨U, V, hU, hV, hfU, hfV, hUV⟩ := t2_separation hne
  choose D hD hDi hDr hDf using fun b => exists_plane_of_germ (hf b)
    (O := if b then U else V) (by cases b; exacts [hV.mem_nhds hfV, hU.mem_nhds hfU])
  have ho : ∀ b (o : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))),
      IsOrientationPreserving o L₀.base.surface.orientation (L₀.disc b) →
        IsOrientationPreserving o F.surface.orientation (D b) := fun b o ho v => by
    obtain ⟨o₁, h₁, h₂⟩ := hL₀ b
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (hD b z).contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential (hD b z) (by simp)) (mem_univ 0) ?_ (mem_univ v)
    refine PreservesOrientationAt.congr ?_ (hDf b)
    have h3 : PreservesOrientationAt o o₁ id 0 := PreservesOrientationAt.of_comp_left
      (g := L₀.disc b) h₁ (ho 0) ((L₀.isLocalDiffeomorph_disc b 0).contMDiffAt.mdifferentiableAt
        (by simp)) mdifferentiableAt_id
    exact PreservesOrientationAt.comp (f := id) h₂ h3
      ((hf b).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id
  obtain ⟨F₂, K, h, hK⟩ := exists_cut_of_discs L₀ hD hDi (hUV.mono (hDr true) (hDr false)) ho
    fun b => (hDf b).self_of_nhds ▸ hw b
  exact ⟨F₂, K, h, fun b => (hDf b).mono fun v hv => (hK b v).trans hv⟩

end Cut

end FurtherProofs.FloerNaturality

end
