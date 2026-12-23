/-
A bend of the first side of the middle piece is realised by a stabilisation.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Move
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Faces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.GeneralBend
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Standard.BendFunction
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Standard.BentSide

/-!
# Bends of the side realised by stabilisations

The piece map of the middle piece pulls the first piece back to one side of a Heegaard splitting of
the boundary of the model.  A bend of this side is moved into the chart of a surface point, where
it is the bend of the half space by a function; putting the blocks of that function in the chart
stabilises the trisection and gives a piece map whose side is the bent one, up to a flow move.

## Main results

* `HandleCalculus.IsPieceMap.exists_boundaryChart`: the chart of the boundary at a surface point.
* `HandleCalculus.IsPieceMap.exists_bendStep`: the stabilisation and the piece map.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold Real

noncomputable section

namespace HandleCalculus

open PieceSplitting Canon Canon.BirthModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- On the boundary of the half space the middle closing meets the first block exactly on the
non-negative half. -/
theorem cornerMap_one_mem_sectorBlock_zero {x : E4} (h3 : x 3 = 0) :
    cornerMap 1 x ∈ sectorBlock 0 ↔ 0 ≤ x 2 := by
  have h : (0 : ℝ) < √3 := by positivity
  rw [mem_sectorBlock_iff, mem_sector_iff, (sectorForm_eq _).1]
  rcases le_or_gt 0 (x 2) with hx | hx
  · refine iff_of_true ?_ hx
    have hz : (⟨x 2, x 3⟩ : ℂ) = (x 2 : ℝ) := Complex.ext (by simp) (by simp [h3])
    simp [cornerMap, hz, Complex.arg_ofReal_of_nonneg hx, splitPlane, abs_of_nonneg hx,
      pairEquiv_apply, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
    field_simp
    exact ⟨by nlinarith, by nlinarith⟩
  · refine iff_of_false ?_ hx.not_ge
    have hz : (⟨x 2, x 3⟩ : ℂ) = (x 2 : ℝ) := Complex.ext (by simp) (by simp [h3])
    simp [cornerMap, hz, Complex.arg_ofReal_of_neg hx, splitPlane, abs_of_neg hx,
      pairEquiv_apply, show 2 * π / 3 + 2 * π / 3 = π / 3 + π by ring, Real.cos_add_pi,
      Real.sin_add_pi]
    intro h'
    field_simp at h'
    nlinarith

/-- The reflected inclusion of three-space as the boundary of the half space. -/
def boundaryLine : E3 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, p 1, -p 2, 0]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }

/-- The values of the inclusion. -/
theorem boundaryLine_apply (p : E3) : boundaryLine p = !₂[p 0, p 1, -p 2, 0] :=
  rfl

/-- The inclusion keeps lengths. -/
theorem norm_boundaryLine (p : E3) : ‖boundaryLine p‖ = ‖p‖ := by
  simp [boundaryLine_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_four]

/-- The inclusion is injective. -/
theorem boundaryLine_injective : Injective boundaryLine :=
  (injective_iff_map_eq_zero boundaryLine).2 fun p h => by
    rwa [← norm_eq_zero, ← norm_boundaryLine, norm_eq_zero]

/-- The half spaces of three-space below a height have the open ones as interiors. -/
theorem interior_setOf_coord_nonpos : interior {p : E3 | p 2 ≤ 0} = {p | p 2 < 0} := by
  have := ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).isOpenMap fun t =>
    ⟨t • EuclideanSpace.single 2 1, by simp⟩).preimage_interior_eq_interior_preimage
    (ContinuousLinearMap.continuous _) (Iic 0)
  rw [interior_Iic] at this
  exact this.symm

/-- A function which is smooth with regular zero level is negative inside where it is not
positive. -/
theorem interior_setOf_nonpos {G : E3 → ℝ} (hG : Continuous G)
    (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0) : interior {p | G p ≤ 0} = {p | G p < 0} := by
  refine subset_antisymm (fun p (hp : p ∈ interior {p | G p ≤ 0}) => ?_)
    (interior_maximal (fun p (hp : G p < 0) => (show G p ≤ 0 from hp.le))
      (isOpen_lt hG continuous_const))
  have hp' : G p ≤ 0 := interior_subset (s := {p | G p ≤ 0}) hp
  refine hp'.lt_of_ne fun h0 => ?_
  refine hreg p h0 (IsLocalMax.fderiv_eq_zero ?_)
  filter_upwards [mem_interior_iff_mem_nhds.1 hp] with q hq using hq.trans h0.ge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] {T : Fin 3 → Set M} {k : ℕ}
  {f : E4 → M}

/-- **The chart of the boundary.**  In the coordinates of the corner the first piece is the lower
half space. -/
theorem IsPieceMap.exists_boundaryChart {a : E4 → E4} (ha : IsOpenEmbedding a)
    (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hapre : a ⁻¹' Trisection.model k = {x : E4 | 0 ≤ x 3}) {φ : E4 → M}
    (hφ : IsTrisectionChart T φ) (hfa : ∀ x : E4, 0 ≤ x 3 → f (a x) = φ (cornerMap 1 x)) :
    ∃ (κ : E3 → (boundary k).carrier) (e : OpenPartialHomeomorph (boundary k).carrier E3),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ κ ∧ IsOpenEmbedding κ ∧
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (boundary k).carrier ∧ e.target = univ ∧
      e.source = range κ ∧ (∀ p, e.symm p = κ p) ∧
      (∀ p, incl (κ p) = a (boundaryLine p)) ∧
      (∀ x y, incl x = a y → ∃ p, κ p = x ∧ boundaryLine p = y) ∧
      (∀ p, f (incl (κ p)) ∈ T 0 ↔ p 2 ≤ 0) := by
  have hfr : a ⁻¹' frontier (Trisection.model k) = {x : E4 | x 3 = 0} := by
    rw [ha.isOpenMap.preimage_frontier_eq_frontier_preimage ha.continuous, hapre]
    have := ((EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).isOpenMap fun t =>
      ⟨t • EuclideanSpace.single 3 1, by simp⟩).preimage_frontier_eq_frontier_preimage
      (ContinuousLinearMap.continuous _) (Ici 0)
    rw [frontier_Ici] at this
    exact this.symm
  have hmem : ∀ p, a (boundaryLine p) ∈ range (incl (k := k)) := fun p => by
    rw [range_incl, ← mem_preimage, hfr]
    simp [boundaryLine_apply]
  choose κ hκ using hmem
  obtain ⟨col, hcol, hcoli, hcol0, -⟩ := exists_collar k
  have hκeq : κ = fun p => (invFun col (a (boundaryLine p))).1 := funext fun p => by
    rw [← hκ p, ← hcol0 (κ p), leftInverse_invFun hcoli]
  have hι : ContMDiff (𝓡 3) (𝓡 4) ∞ fun p => a (boundaryLine p) :=
    hal.contMDiff.comp boundaryLine.contDiff.contMDiff
  have hκs : ContMDiff (𝓡 3) (𝓡 3) ∞ κ := fun p => by
    have hinv : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞ (invFun col) (a (boundaryLine p)) := by
      rw [← hκ p, ← hcol0 (κ p)]
      exact contMDiffAt_invFun hcol hcoli _
    rw [hκeq]
    exact contMDiffAt_fst.comp p (hinv.comp p hι.contMDiffAt)
  have hκi : Injective κ := fun p q h =>
    boundaryLine_injective (ha.injective (by rw [← hκ p, ← hκ q, h]))
  have hκl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ κ := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hκs.contMDiffAt) ?_
    have hd : Injective (mfderiv (𝓡 3) (𝓡 3) κ p) := fun v w hvw => by
      have e₁ := fun v => DFunLike.congr_fun (mfderiv_comp (I := 𝓡 3) p
        (hal.contMDiff.mdifferentiable (by simp) (boundaryLine p))
        (boundaryLine.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) p)) v
      have e₂ := fun v => DFunLike.congr_fun (mfderiv_comp (I := 𝓡 3) p
        (contMDiff_incl.mdifferentiable (by simp) (κ p))
        (hκs.mdifferentiable (by simp) p)) v
      have e : mfderiv (𝓡 3) (𝓡 4) (a ∘ boundaryLine) p v =
          mfderiv (𝓡 3) (𝓡 4) (a ∘ boundaryLine) p w := by
        rw [← show incl ∘ κ = a ∘ boundaryLine from funext hκ]
        exact (e₂ v).trans ((congrArg _ hvw).trans (e₂ w).symm)
      have hL : mfderiv (𝓡 3) (𝓡 4) boundaryLine p = boundaryLine := by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      refine boundaryLine_injective ?_
      have h₂ := ((e₁ v).symm.trans e).trans (e₁ w)
      have h₃ := ((hal (boundaryLine p)).bijective_mfderiv (by simp)).1 h₂
      rwa [hL] at h₃
    exact ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) κ p).toLinearMap) rfl).1 hd⟩
  obtain ⟨e, he, het, hes, heκ⟩ := Bridge.Stable.exists_chart_of_isLocalDiffeomorph hκl hκi
  refine ⟨κ, e, hκl, .of_continuous_injective_isOpenMap hκs.continuous hκi
    hκl.isLocalHomeomorph.isOpenMap, he, het, hes, heκ, hκ, fun x y hxy => ?_, fun p => ?_⟩
  · have hy : y 3 = 0 :=
      (Set.ext_iff.1 hfr y).1 (show a y ∈ frontier (Trisection.model k) by
        rw [← hxy, ← range_incl]; exact mem_range_self x)
    have hy' : boundaryLine !₂[y 0, y 1, -y 2] = y := by
      ext i
      fin_cases i <;> simp [boundaryLine_apply, hy]
    exact ⟨_, incl_injective (by rw [hκ, hy', hxy]), hy'⟩
  · have hp : boundaryLine p 3 = 0 := by simp [boundaryLine_apply]
    rw [hκ p, hfa _ hp.ge, ← mem_preimage, hφ.2.2, cornerMap_one_mem_sectorBlock_zero hp]
    simp [boundaryLine_apply]

variable [T2Space M] [IsManifold (𝓡 4) ∞ M]

/-- **A bend of the side is realised by a stabilisation.** -/
theorem IsPieceMap.exists_bendStep {g : ℕ} {ks : Fin 3 → ℕ} {o : Manifold.Orientation (𝓡 4) M}
    (hT : IsTrisection g ks T) (hf : IsPieceMap T 1 (ks 1) f)
    {V : Set (boundary (ks 1)).carrier}
    (hb : Bridge.Stable.IsBend (interior ((f ∘ incl) ⁻¹' T 0)) V) :
    ∃ T' f', IsStabilisation o T T' ∧ IsPieceMap T' 1 (ks 1) f' ∧
      IsFlowMovable 3 V (interior ((f' ∘ incl) ⁻¹' T' 0)) := by
  have hS : Manifold3.IsSmoothHeegaardSplitting g ((f ∘ incl (k := ks 1)) ⁻¹' T 0)
      ((f ∘ incl (k := ks 1)) ⁻¹' T 2) :=
    hT.isSmoothHeegaardSplitting_faces (c := 1) hf.continuousOn hf.injOn hf.image_eq
      hf.isLocalDiffeomorphOn hf.corner
  set A := (f ∘ incl (k := ks 1)) ⁻¹' T 0
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := hb
  have h0 : (0 : E3) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  set q₀ := ψ.symm 0
  -- the centre of the bend lies on the surface
  have hq₀ : q₀ ∈ A ∩ (f ∘ incl (k := ks 1)) ⁻¹' T 2 := by
    rw [hS.inter_eq_frontier_fst]
    refine frontier_interior_subset ?_
    rw [Bridge.Stable.mem_frontier_iff_flat hψ (fun y hy => (hin y hy).1) (ψ.map_target h0),
      ψ.right_inv h0]
    simp [flat]
  have hqmodel : incl q₀ ∈ Trisection.model (ks 1) :=
    (Model.isClosed_model _).frontier_subset (range_incl ▸ mem_range_self q₀)
  have hqT : f (incl q₀) ∈ ⋂ c', T c' := by
    refine mem_iInter.2 fun c => ?_
    fin_cases c
    exacts [hq₀.1, hf.image_eq ▸ mem_image_of_mem f hqmodel, hq₀.2]
  obtain ⟨a, φ, ha, hal, ha0, hapre, hφ, hfa⟩ := hf.corner _ hqmodel hqT
  obtain ⟨κ, e, hκl, hκe, he, het, hes, heκ, hκ, hκs, hκA⟩ :=
    IsPieceMap.exists_boundaryChart (f := f) ha hal hapre hφ hfa
  have hκU : ∀ p, κ p ∈ interior A ↔ p 2 < 0 := fun p => by
    have hA : κ ⁻¹' A = {p : E3 | p 2 ≤ 0} := Set.ext hκA
    rw [← mem_preimage, hκe.isOpenMap.preimage_interior_eq_interior_preimage hκe.continuous, hA,
      interior_setOf_coord_nonpos]
    rfl
  -- the bend moved into the chart
  obtain ⟨h, hmove, hsub, -⟩ := Bridge.Stable.exists_isMove_shrink hψ (by norm_num : (0 : ℝ) ≤ 128)
    hball (fun y hy => (hin y hy).1) (N := κ '' ball 0 1) (by
      have e0 : κ 0 = q₀ := incl_injective (by rw [hκ, map_zero, ha0])
      show κ '' ball 0 1 ∈ 𝓝 q₀
      rw [← e0]
      exact (hκe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem κ (mem_ball_self one_pos)))
  have hhU : ∀ x, x ∈ interior A ↔ h.symm x ∈ interior A := fun x => by
    conv_lhs => rw [← hmove.1]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (h.symm_apply_apply y).symm ▸ hy,
      fun hy => ⟨_, hy, h.apply_symm_apply x⟩⟩
  set V₁ := h '' V
  have hhV : ∀ x, x ∈ V₁ ↔ h.symm x ∈ V := fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (h.symm_apply_apply y).symm ▸ hy,
      fun hy => ⟨_, hy, h.apply_symm_apply x⟩⟩
  have hsame : ∀ x ∉ κ '' ball 0 1, (x ∈ V₁ ↔ x ∈ interior A) := fun x hx => by
    rw [hhV, hhU x]
    refine Bridge.Stable.mem_iff_of_notMem_core hin hout fun hs => ?_
    by_contra! hlt
    exact hx (hsub ⟨h.symm x, ⟨ψ (h.symm x), mem_closedBall_zero_iff.2 (by linarith),
      ψ.left_inv hs⟩, h.apply_symm_apply x⟩)
  -- the same bend read in three-space
  set χ := e.symm.trans (h.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ)
  have hχs : ∀ p, p ∈ χ.source ↔ h.symm (κ p) ∈ ψ.source := fun p => by simp [χ, het, heκ]
  have hχv : ∀ p, χ p = ψ (h.symm (κ p)) := fun p => by simp [χ, heκ]
  have hχball : closedBall 0 128 ⊆ χ.target := fun y hy => by
    have := image_subset_range _ _ (hsub ⟨_, mem_image_of_mem _ hy, rfl⟩)
    simpa [χ, hes, hball hy] using this
  have hatlas : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3 := by
    refine χ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · refine ((contMDiffOn_of_mem_maximalAtlas hψ).comp
        (h.symm.contMDiff.comp hκl.contMDiff).contMDiffOn fun p hp => (hχs p).1 hp).congr ?_
      exact fun p _ => hχv p
    · refine ((contMDiffOn_of_mem_maximalAtlas he).comp
        (h.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono
          (fun y hy => hy.1.1))) fun y hy => ?_).congr fun y hy => ?_
      · simpa [χ] using hy.2
      · simp [χ]
  have hχin : ∀ p ∈ χ.source, (p ∈ {q : E3 | q 2 < 0} ↔ flat 1 (-1) (χ p) < 0) ∧
      (p ∈ κ ⁻¹' V₁ ↔ height 1 (-1) 0 (χ p) < 0) := fun p hp => by
    rw [hχv, ← (hin _ ((hχs p).1 hp)).1, ← (hin _ ((hχs p).1 hp)).2, mem_preimage, hhV,
      ← hhU, hκU]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hχout : ∀ p ∉ χ.source, (p ∈ κ ⁻¹' V₁ ↔ p ∈ {q : E3 | q 2 < 0}) := fun p hp => by
    rw [mem_preimage, hhV, hout _ ((hχs p).not.1 hp), ← hhU, hκU]
    rfl
  obtain ⟨G, hG, hGout, hreg, hGV⟩ := exists_bendFunction hatlas hχball (fun p hp => by
    obtain ⟨y, hy, rfl⟩ := hp
    obtain ⟨q, hq, hqy⟩ := hsub ⟨_, mem_image_of_mem _ hy, rfl⟩
    have hqe : e (κ q) = q := by rw [← heκ]; exact e.right_inv (by simp [het])
    have : χ.symm y = q := by simp [χ, ← hqy, hqe]
    rwa [this]) hχin hχout
  obtain ⟨f', E, hE, hf', hside, hfar⟩ :=
    hf.exists_bentSide ha hal hapre hφ hfa hG one_pos hGout hreg
  set T' := localReplace T (φ ∘ thirdTurn.symm) (bentBlock G)
  refine ⟨T', f', Trisect.isStabilisation_localReplace_bentBlock hφ hG hGout hreg
    (hGV ▸ ⟨χ, hatlas, hχball, hχin, hχout⟩), hf', ?_⟩
  -- the new side is the moved bend
  suffices interior ((f' ∘ incl (k := ks 1)) ⁻¹' T' 0) = V₁ from this ▸ (hmove.2 V).isFlowMovable
  set A' := (f' ∘ incl (k := ks 1)) ⁻¹' T' 0
  have hold : ∀ x ∉ κ '' ball 0 E, (x ∈ A' ↔ x ∈ A) := fun x hx => by
    refine hfar _ ((Model.isClosed_model _).frontier_subset (range_incl ▸ mem_range_self x)) ?_
    rintro ⟨y, hy, hyx⟩
    obtain ⟨p, rfl, rfl⟩ := hκs x y hyx.symm
    rw [mem_ball_zero_iff, norm_boundaryLine] at hy
    exact hx (mem_image_of_mem κ (mem_ball_zero_iff.2 hy))
  have hnew : ∀ p ∈ ball (0 : E3) E, (κ p ∈ A' ↔ G p ≤ 0) := fun p hp => by
    show f' (incl (κ p)) ∈ T' 0 ↔ _
    rw [hκ, (hside _ (by rwa [norm_boundaryLine, ← mem_ball_zero_iff])
      (by simp [boundaryLine_apply])).2]
    have : (!₂[boundaryLine p 0, boundaryLine p 1, -boundaryLine p 2] : E3) = p := by
      ext i
      fin_cases i <;> simp [boundaryLine_apply]
    rw [this]
  ext x
  by_cases hx : x ∈ κ '' ball 0 E
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [← mem_preimage, hκe.isOpenMap.preimage_interior_eq_interior_preimage hκe.continuous]
    have hloc : p ∈ interior (κ ⁻¹' A') ↔ p ∈ interior {q | G q ≤ 0} := by
      simp only [mem_interior_iff_mem_nhds]
      refine Filter.congr_sets ?_
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq using hnew q hq
    rw [hloc, interior_setOf_nonpos hG.continuous hreg, hGV]
    rfl
  · have hK : IsClosed (κ '' closedBall (0 : E3) 1) :=
      ((isCompact_closedBall _ _).image hκe.continuous).isClosed
    have hxK : x ∉ κ '' closedBall 0 1 := fun hh =>
      hx (image_mono (closedBall_subset_ball hE) hh)
    rw [hsame x fun hh => hx (image_mono (ball_subset_ball hE.le) hh), mem_interior_iff_mem_nhds,
      mem_interior_iff_mem_nhds]
    refine Filter.congr_sets ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
    by_cases hzE : z ∈ κ '' ball 0 E
    · obtain ⟨p, hp, rfl⟩ := hzE
      have hp1 : 1 ≤ ‖p‖ := by
        by_contra! hh
        exact hz (mem_image_of_mem κ (mem_closedBall_zero_iff.2 hh.le))
      exact (hnew p hp).trans ((hGout p hp1).symm ▸ (hκA p).symm)
    · exact hold z hzE

end HandleCalculus

end
