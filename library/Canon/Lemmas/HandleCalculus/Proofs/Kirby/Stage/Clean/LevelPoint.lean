/-
Coordinates on the column level by its own second coordinate.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Rows
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.NormalForm

/-!
# Coordinates by the second coordinate

Off the axis a point of the level has for coordinates the phase of its first coordinate and its
second coordinate.  The sign of the determinant of the derivative in these coordinates is that of
one explicit linear map into space.

## Main definitions

* `HandleCalculus.Calculus.levelDomain`, `HandleCalculus.Calculus.levelPoint`.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.exists_levelPoint_eq`,
  `HandleCalculus.Calculus.IsColumnLevel.exists_levelCoord`,
  `HandleCalculus.Calculus.IsColumnLevel.fderiv_levelCoord`.
-/

noncomputable section

open Set Metric Function Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open HandleCalculus.HollowCut (bump)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}

/-- The open disc off the closed inner discs of the holes. -/
def levelDomain (k : ℕ) : Set ℂ :=
  {w | ‖w‖ < 1 / 2 ∧ ∀ i, holeRadius k ^ 2 / 4 < ‖w - pairCentre k i‖ ^ 2}

/-- The point of the level with the phase `p.1` and the second coordinate `p.2`. -/
def levelPoint (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier) (β : ℝ → ℝ) (p : ℝ × ℂ) :
    Y.carrier :=
  ψ (planePoint A (p.1, holePush β (pairCentre k) p.2))

/-- The domain is open. -/
theorem isOpen_levelDomain (k : ℕ) : IsOpen (levelDomain k) := by
  simp only [levelDomain, ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm.pow 2))

/-- The level point has period `2π` in the phase. -/
theorem levelPoint_periodic (φ : ℝ) (w : ℂ) :
    levelPoint k A ψ β (φ + 2 * Real.pi, w) = levelPoint k A ψ β (φ, w) := by
  rw [levelPoint, planePoint_periodic]
  rfl

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- Drawn back, the domain lies in the domain of the plane. -/
theorem unpush_mem {w : ℂ} (hw : w ∈ levelDomain k) :
    holePush β (pairCentre k) w ∈ planeDomain k := by
  have hB : ∀ x, holeRadius k ^ 2 ≤ x → β x = x := fun x hx => h.radial.inv_eq_self hx
  have hpos := h.holes.holePush_mapsTo hB h.radial.strictMono_inv (profile k).pos.le (profile k).lt
    (h.radial.inv_map.symm ▸ le_rfl) hw.2
  rw [h.radial.inv_map] at hpos
  refine ⟨?_, fun i e => (hpos i).ne' (by simp [e])⟩
  by_cases hall : ∀ i, holeRadius k ^ 2 ≤ ‖w - pairCentre k i‖ ^ 2
  · rw [holePush_eq_self hB hall h.holes.pos]
    exact hw.1
  · simp only [not_forall, not_le] at hall
    obtain ⟨i, hi⟩ := hall
    refine h.holes.norm_lt (i := i) (h.holes.norm_sq_holePush_le hB h.radial.strictMono_inv hi.le
      ((profile k).pos.trans (hw.2 i)) ?_)
    rw [← h.radial.inv_map]
    exact (h.radial.strictMono_inv (hw.2 i)).le

/-- Pushed, the domain of the plane lies in the domain. -/
theorem push_mem {w : ℂ} (hw : w ∈ planeDomain k) : planePush k α w ∈ levelDomain k := by
  have hpos : ∀ i, 0 < ‖w - pairCentre k i‖ ^ 2 := fun i =>
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i)))
  refine ⟨?_, fun i => h.radial.map_zero ▸ h.holes.holePush_mapsTo h.radial.eq_self
    h.radial.strictMono le_rfl h.holes.pos (h.radial.map_zero.symm ▸ (profile k).pos.le) hpos i⟩
  rcases h.planePush_cases hw with ⟨e, -⟩ | ⟨i, a, -, -, -, hi⟩
  · rw [e]
    exact hw.1
  · exact h.holes.norm_lt (i := i) (pow_le_pow_left₀ (norm_nonneg _) hi 2)

/-- Drawing back and pushing. -/
theorem push_unpush {w : ℂ} (hw : w ∈ levelDomain k) :
    planePush k α (holePush β (pairCentre k) w) = w :=
  h.holes.holePush_holePush (fun _ hx => h.radial.inv_eq_self hx) h.radial.eq_self
    h.radial.strictMono_inv h.radial.rightInverse (profile k).pos.le
    (h.radial.inv_map.symm ▸ le_rfl) hw.2

/-- Pushing and drawing back. -/
theorem unpush_push {w : ℂ} (hw : w ∈ planeDomain k) :
    holePush β (pairCentre k) (planePush k α w) = w :=
  h.holes.holePush_holePush h.radial.eq_self (fun _ hx => h.radial.inv_eq_self hx)
    h.radial.strictMono h.radial.leftInverse le_rfl (h.radial.map_zero.symm ▸ (profile k).pos.le)
    fun i => sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hw.2 i)))

/-- The second coordinate is the coordinate. -/
theorem secondCoord_levelPoint {p : ℝ × ℂ} (hp : p.2 ∈ levelDomain k) :
    secondCoord (j (levelPoint k A ψ β p)) = p.2 := by
  rw [levelPoint, h.secondCoord_planePoint (h.unpush_mem hp), h.push_unpush hp]

/-- The phase is the coordinate. -/
theorem firstCoord_levelPoint {p : ℝ × ℂ} (hp : p.2 ∈ levelDomain k) :
    ∃ a : ℝ, 0 < a ∧ firstCoord (j (levelPoint k A ψ β p)) = a • (Circle.exp p.1 : ℂ) :=
  h.firstCoord_planePoint (p := (p.1, holePush β (pairCentre k) p.2)) (h.unpush_mem hp)

/-- The coordinates are smooth. -/
theorem contMDiffOn_levelPoint :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (levelPoint k A ψ β)
      (univ ×ˢ levelDomain k) := by
  refine h.contMDiffOn_planePoint.comp
    (f := fun p : ℝ × ℂ => (p.1, holePush β (pairCentre k) p.2)) ?_
    fun p hp => ⟨mem_univ _, h.unpush_mem hp.2⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine ContDiffOn.contMDiffOn fun p hp => ContDiffAt.contDiffWithinAt ?_
  exact contDiffAt_fst.prodMk ((contDiffAt_holePush h.radial.contDiff_inv fun i =>
    ⟨(profile k).pos.trans (hp.2.2 i),
      h.radial.inv_map ▸ h.radial.strictMono_inv (hp.2.2 i)⟩).comp p contDiffAt_snd)

/-- The coordinates have bijective differentials. -/
theorem bijective_mfderiv_levelPoint {p : ℝ × ℂ} (hp : p.2 ∈ levelDomain k) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (levelPoint k A ψ β) p) := by
  set G := holePush β (pairCentre k)
  have hG : HasFDerivAt G (fderiv ℝ G p.2) p.2 :=
    ((contDiffAt_holePush h.radial.contDiff_inv fun i =>
      ⟨(profile k).pos.trans (hp.2 i), h.radial.inv_map ▸ h.radial.strictMono_inv (hp.2 i)⟩
      ).differentiableAt (n := ∞) (by simp)).hasFDerivAt
  have hu := h.unpush_mem hp
  have hF := ((h.contDiffAt_planePush hu).differentiableAt (by simp)).hasFDerivAt
  have hcomp : planePush k α ∘ G =ᶠ[𝓝 p.2] id := by
    filter_upwards [(isOpen_levelDomain k).mem_nhds hp] with v hv
    exact h.push_unpush hv
  have hGi : Injective (fderiv ℝ G p.2) := fun a b e => by
    have h1 := (hF.comp p.2 hG).unique ((hasFDerivAt_id p.2).congr_of_eventuallyEq hcomp)
    have h2 : ((fderiv ℝ (planePush k α) (G p.2)).comp (fderiv ℝ G p.2)) a =
        ((fderiv ℝ (planePush k α) (G p.2)).comp (fderiv ℝ G p.2)) b :=
      congrArg (fderiv ℝ (planePush k α) (G p.2)) e
    rw [h1] at h2
    exact h2
  set Ψ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, G q.2)
  have hΨ : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ G p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk (hG.comp p hasFDerivAt_snd)
  have hΨm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Ψ p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΨ.differentiableAt.mdifferentiableAt
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q => ψ (planePoint A q)) (Ψ p) :=
    ((h.contMDiffOn_planePoint).contMDiffAt ((isOpen_univ.prod (isOpen_planeDomain k)).mem_nhds
      ⟨mem_univ _, hu⟩)).mdifferentiableAt (by simp)
  rw [show levelPoint k A ψ β = (fun q => ψ (planePoint A q)) ∘ Ψ from rfl, mfderiv_comp p hd hΨm]
  set L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((fderiv ℝ G p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hLi : Injective L := fun a b e =>
    Prod.ext (congrArg Prod.fst e :) (hGi (congrArg Prod.snd e :))
  refine (h.bijective_mfderiv_planePoint (p := Ψ p) hu).comp ?_
  rw [Cerf.mfderiv_prod_eq_fderiv, hΨ.fderiv]
  exact ⟨hLi, LinearMap.surjective_of_injective (f := L.toLinearMap) hLi⟩

/-- Points with the same coordinates. -/
theorem levelPoint_injective {p p' : ℝ × ℂ} (hp : p.2 ∈ levelDomain k) (hp' : p'.2 ∈ levelDomain k)
    (e : levelPoint k A ψ β p = levelPoint k A ψ β p') :
    p.2 = p'.2 ∧ ∃ z : ℤ, p.1 = p'.1 + z * (2 * Real.pi) := by
  refine ⟨?_, (h.planePoint_injective (p := (p.1, _)) (p' := (p'.1, _)) (h.unpush_mem hp)
    (h.unpush_mem hp') e).2⟩
  rw [← h.secondCoord_levelPoint hp, e, h.secondCoord_levelPoint hp']

/-- Every point off the axis has coordinates. -/
theorem exists_levelPoint_eq {y : Y.carrier} (hy : firstCoord (j y) ≠ 0) :
    secondCoord (j y) ∈ levelDomain k ∧ ∃ φ, levelPoint k A ψ β (φ, secondCoord (j y)) = y := by
  obtain ⟨p, hp, rfl⟩ := h.exists_planePoint_eq hy
  rw [h.secondCoord_planePoint hp]
  refine ⟨h.push_mem hp, p.1, ?_⟩
  rw [levelPoint, h.unpush_push hp]

/-- A map into the level has smooth coordinates near a point off the axis. -/
theorem exists_levelCoord {G : ℝ × ℂ → Y.carrier} {q : ℝ × ℂ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ G) {φ : ℝ}
    (hw : secondCoord (j (G q)) ∈ levelDomain k)
    (e : levelPoint k A ψ β (φ, secondCoord (j (G q))) = G q) :
    ∃ Γ : ℝ × ℂ → ℝ × ℂ, Γ q = (φ, secondCoord (j (G q))) ∧
      (∀ᶠ q' in 𝓝 q, ContDiffAt ℝ ∞ Γ q') ∧
      ∀ᶠ q' in 𝓝 q, (Γ q').2 ∈ levelDomain k ∧ levelPoint k A ψ β (Γ q') = G q' := by
  set p : ℝ × ℂ := (φ, secondCoord (j (G q)))
  have hU : (univ : Set ℝ) ×ˢ levelDomain k ∈ 𝓝 p :=
    (isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds ⟨mem_univ _, hw⟩
  obtain ⟨Φ, hq, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (J := 𝓡 3) (n := ∞) (f := levelPoint k A ψ β) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem hU fun x hx => h.contMDiffOn_levelPoint.contMDiffAt
      ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds hx))
    (h.bijective_mfderiv_levelPoint (p := p) hw)
  have he : levelPoint k A ψ β p = Φ p := hΦ hq
  have ht : G q ∈ Φ.target := by
    rw [← e, he]
    exact Φ.toPartialEquiv.map_source hq
  have hev := hG.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds ht)
  have hΓq : Φ.symm (G q) = p := by
    rw [← e, he]
    exact Φ.toPartialEquiv.left_inv hq
  have hsm : ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ ∞ (fun q' => Φ.symm (G q')) q' := by
    filter_upwards [hev] with q' hq'
    exact Cerf.contDiffAt_of_contMDiffAt_prodModels
      ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hq')).comp q' (hG q'))
  refine ⟨fun q' => Φ.symm (G q'), hΓq, hsm, ?_⟩
  have hU' : Φ.symm (G q) ∈ (univ : Set ℝ) ×ˢ levelDomain k := by
    rw [hΓq]
    exact ⟨mem_univ _, hw⟩
  filter_upwards [hev, hsm.self_of_nhds.continuousAt.preimage_mem_nhds
    ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds hU')] with q' hq' hq''
  exact ⟨hq''.2, (hΦ (Φ.toPartialEquiv.map_target hq')).trans (Φ.toPartialEquiv.right_inv hq')⟩

/-- The derivative of the coordinates, seen in space: the turn of the first coordinate is the
derivative of the phase scaled by the square of its size. -/
theorem fderiv_levelCoord {G : ℝ × ℂ → Y.carrier} {q : ℝ × ℂ} {Γ : ℝ × ℂ → ℝ × ℂ}
    (hΓ : ContDiffAt ℝ ∞ Γ q)
    (hev : ∀ᶠ q' in 𝓝 q, (Γ q').2 ∈ levelDomain k ∧ levelPoint k A ψ β (Γ q') = G q')
    (hF : DifferentiableAt ℝ (fun q' => j (G q')) q) (v : ℝ × ℂ) :
    (starRingEnd ℂ (firstCoord (j (G q))) *
      firstCoord (fderiv ℝ (fun q' => j (G q')) q v)).im =
        ‖firstCoord (j (G q))‖ ^ 2 * (fderiv ℝ Γ q v).1 ∧
      secondCoord (fderiv ℝ (fun q' => j (G q')) q v) = (fderiv ℝ Γ q v).2 := by
  set F := fun q' => j (G q')
  obtain ⟨hq, eq⟩ := hev.self_of_nhds
  obtain ⟨a₀, ha₀, e₀⟩ := h.firstCoord_levelPoint hq
  rw [eq] at e₀
  have hd := hF.hasFDerivAt
  have hΓd := (hΓ.differentiableAt (by simp)).hasFDerivAt
  have hfc : HasFDerivAt (fun q' => firstCoord (F q'))
      ((fderiv ℝ firstCoord (F q)).comp (fderiv ℝ F q)) q :=
    ((Kirby.Straightening.contDiff_firstCoord.differentiable (by simp) _).hasFDerivAt).comp q hd
  have hlin : ∀ v, fderiv ℝ firstCoord (F q) v = firstCoord v := fun v => by
    set L : E4 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := firstCoord
        map_add' := fun v w => by apply Complex.ext <;> simp [firstCoord]
        map_smul' := fun r v => by apply Complex.ext <;> simp [firstCoord] }
    rw [show (firstCoord : E4 → ℂ) = L from rfl, L.fderiv]
  have hlin2 : ∀ v, fderiv ℝ secondCoord (F q) v = secondCoord v := fun v => by
    set L : E4 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := secondCoord
        map_add' := fun v w => by apply Complex.ext <;> simp [secondCoord]
        map_smul' := fun r v => by apply Complex.ext <;> simp [secondCoord] }
    rw [show (secondCoord : E4 → ℂ) = L from rfl, L.fderiv]
  refine ⟨?_, ?_⟩
  · have hne : firstCoord (F q) ≠ 0 := by
      rw [e₀]
      exact smul_ne_zero ha₀.ne' (Circle.coe_ne_zero _)
    set lhs : ℝ × ℂ → ℝ := fun q' => (starRingEnd ℂ (firstCoord (F q)) * firstCoord (F q')).im
    have hl : HasFDerivAt lhs (Complex.imCLM.comp ((starRingEnd ℂ (firstCoord (F q))) •
        (fderiv ℝ firstCoord (F q)).comp (fderiv ℝ F q))) q :=
      Complex.imCLM.hasFDerivAt.comp q (hfc.const_mul (starRingEnd ℂ (firstCoord (F q))))
    have hsize : HasFDerivAt (fun q' => ‖firstCoord (F q')‖)
        (fderiv ℝ (fun q' => ‖firstCoord (F q')‖) q) q :=
      (hfc.differentiableAt.norm ℝ hne).hasFDerivAt
    have hr : HasFDerivAt (fun q' => a₀ * (‖firstCoord (F q')‖ * Real.sin ((Γ q').1 - (Γ q).1)))
        (a₀ • (‖firstCoord (F q)‖ • (Real.cos ((Γ q).1 - (Γ q).1) •
            (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (fderiv ℝ Γ q)) +
          Real.sin ((Γ q).1 - (Γ q).1) • fderiv ℝ (fun q' => ‖firstCoord (F q')‖) q)) q :=
      (hsize.mul ((hΓd.fst.sub_const (Γ q).1).sin)).const_mul a₀
    have heq : lhs =ᶠ[𝓝 q]
        fun q' => a₀ * (‖firstCoord (F q')‖ * Real.sin ((Γ q').1 - (Γ q).1)) := by
      filter_upwards [hev] with q' ⟨hq', eq'⟩
      obtain ⟨a, ha, ea⟩ := h.firstCoord_levelPoint hq'
      rw [eq'] at ea
      show (starRingEnd ℂ (firstCoord (F q)) * firstCoord (F q')).im = _
      rw [e₀, ea, norm_smul, Real.norm_of_nonneg ha.le, Circle.norm_coe, mul_one]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.sin_sub]
      ring
    have e := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq heq)) v
    have hn : ‖firstCoord (F q)‖ = a₀ := by
      rw [e₀, norm_smul, Real.norm_of_nonneg ha₀.le, Circle.norm_coe, mul_one]
    simp only [sub_self, Real.cos_zero, Real.sin_zero, zero_smul, add_zero, one_smul,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hlin,
      Complex.imCLM_apply, hn] at e
    rw [e, hn]
    simp only [ContinuousLinearMap.coe_fst']
    ring
  · have h1 : HasFDerivAt (fun q' => secondCoord (F q'))
        ((fderiv ℝ secondCoord (F q)).comp (fderiv ℝ F q)) q :=
      ((Kirby.Straightening.contDiff_secondCoord.differentiable (by simp) _).hasFDerivAt).comp q hd
    have h2 : HasFDerivAt (fun q' => secondCoord (F q'))
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ Γ q)) q :=
      (hΓd.snd).congr_of_eventuallyEq (hev.mono fun q' ⟨hq', eq'⟩ => by
        show secondCoord (j (G q')) = (Γ q').2
        rw [← eq', h.secondCoord_levelPoint hq'])
    have e := DFunLike.congr_fun (h1.unique h2) v
    simpa [hlin2] using e

end IsColumnLevel

end HandleCalculus.Calculus

end
