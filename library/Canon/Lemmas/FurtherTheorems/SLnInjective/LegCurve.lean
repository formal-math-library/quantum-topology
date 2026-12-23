/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.UpCurve
import Canon.Lemmas.Skein.SLnCut.LevelClass
import Canon.Lemmas.Skein.Wall.ChartStretch
import Canon.Lemmas.SLnSkein.WebCurve

/-!
# Level legs and the standard strands at a wall

The legs of a level tangle leave the half-box of the tangle along straight lines, the standard
strands at a wall only leave a smaller part of the half-ball of the picture.  In a chart which is
stretched away from the wall and flattened in height the standard strands are level legs.

## Main definitions

* `FurtherTheorems.SLnInjective.legCurve`: a level leg in a chart at the wall.

## Main results

* `FurtherTheorems.SLnInjective.exists_squeeze`: the function that squeezes the chart.
* `FurtherTheorems.SLnInjective.framedPoints_legCurve`: the legs are the strands.
-/

open Set Real Skein Skein.KRel Skein.WallTangle Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {f g : ℝ → ℝ}

/-- A smooth increasing function which is the identity up to `5 / 2` and at most `3` up to `5`. -/
theorem exists_squeeze : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
    (∀ x ≤ 5 / 2, g x = x) ∧ g 5 ≤ 3 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 12 / 5 + x / 10) (1 / 10) t := fun t => by
    simpa using ((hasDerivAt_id t).div_const 10).const_add (12 / 5)
  obtain ⟨g, hg, hg', hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 5 / 2) (b := 13 / 5) (by norm_num) (f₀ := id) (f₁ := fun x => 12 / 5 + x / 10)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) contDiff_id.contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 12 / 5 + x / 10).contDiffOn
    (fun t _ => by simp) (fun t _ => by rw [(hd t).deriv]; norm_num)
    (fun t ht => by simp only [id]; linarith [ht.2])
  exact ⟨g, hg, hg', fun x hx => hl x hx, by rw [hr 5 (by norm_num)]; norm_num⟩

/-- Flattening the heights gives a change of heights. -/
theorem isHeightChange_div_three (hf : IsHeightChange f) : IsHeightChange fun z => f (z / 3) := by
  have hf' : ∀ z, HasDerivAt (fun z => f (z / 3)) (deriv f (z / 3) / 3) z := fun z => by
    have := ((hf.1.differentiable (by simp) (z / 3)).hasDerivAt).comp z
      ((hasDerivAt_id z).div_const 3)
    simpa [div_eq_mul_inv, Function.comp_def] using this
  exact ⟨hf.1.comp (contDiff_id.div_const 3), fun z => (hf' z).deriv ▸ div_pos (hf.2 _) three_pos⟩

/-- In a chart that is stretched away from the wall and flattened in height a level leg runs along
the standard strand. -/
theorem map_stagePoint_eq {X : Type*} {ψ : EuclideanHalfSpace 2 → X} (hg' : ∀ x, 0 < deriv g x)
    (hgid : ∀ x ≤ 5 / 2, g x = x) (y : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Prod.map (ψ ∘ halfPlaneStretch g) (fun z => f (z / 3))
        (modelPoint (stagePoint (fun _ => y) (fun _ => 3 * y) y x)) =
      Prod.map ψ f (halfPoint (g x) y, y * smoothTransition (5 / 2 - g x)) := by
  have h0 : g 0 = 0 := hgid 0 (by norm_num)
  have h2 : smoothTransition (5 / 2 - g x) = smoothTransition (5 / 2 - x) := by
    rcases le_or_gt x (5 / 2) with h | h
    · rw [hgid x h]
    · have h3 := strictMono_of_deriv_pos hg' h
      rw [hgid _ le_rfl] at h3
      rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos
        (by linarith)]
  have h3 : 0 ≤ g x := h0 ▸ (strictMono_of_deriv_pos hg').monotone hx
  have key : ∀ q : EuclideanHalfSpace 2, q.1 = !₂[x, y] →
      halfPlaneStretch g q = halfPoint (g x) y := fun q hq => by
    refine halfPlane_ext ?_ ?_
    · rw [halfPlaneStretch_val_zero hg' h0, hq, coe_halfPoint h3]
      rfl
    · rw [halfPlaneStretch_val_one, hq, coe_halfPoint h3]
      rfl
  refine Prod.ext (congrArg ψ (key _ ?_)) (congrArg f ?_)
  · refine (congrArg Prod.fst (coe_modelPoint (x := stagePoint (fun _ => y) (fun _ => 3 * y) y x)
      hx)).trans ?_
    simp [stagePoint, stageY]
  · show 3 * y * smoothTransition (5 / 2 - x) / 3 = y * smoothTransition (5 / 2 - g x)
    rw [h2]
    ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {ψ : EuclideanHalfSpace 2 → S} {y h : ℝ}

/-- The level leg on the line `y` from the height `h` in a chart at the wall, at the distance
`4 u`. -/
def legCurve (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (y h u : ℝ) :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ f)
    (modelCurve (fun u => stagePoint (fun _ => y) (fun _ => h) y (4 * u)) (fun _ => (0, 1)) u)

/-- The legs of a level tangle. -/
theorem pieceCurve_levelTangle {n m : ℕ} (side : Fin m → Bool) (line hh : Fin m → ℝ)
    (st : Fin m → Fin n) (i : Fin m) (τ : ℝ) :
    pieceCurve ψ f (levelTangle side line line hh st) (.inl i) τ =
      legCurve ψ f (line i) (hh i) (depth (side i) τ) :=
  rfl

/-- From the distance `5 / 2` on a level leg is straight. -/
theorem legCurve_of_le {u : ℝ} (hu : 5 / 2 ≤ 4 * u) : legCurve ψ f y h u =
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ f) (legGerm y u) := by
  have key : ∀ q q' : ModelVec, q = q' →
      (⟨modelPoint q, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) =
        ⟨modelPoint q', ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ := by
    rintro _ _ rfl
    rfl
  exact congrArg _ (key _ _ (by simp [stagePoint, stageY, stageH_of_ge hu]))

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A level leg is a framed curve. -/
theorem isFramedCurve_legCurve (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) (y h : ℝ)
    {T : ℝ} (hT : 0 < T) : IsFramedCurve (legCurve ψ f y h) (Icc 0 T) := by
  have hs := uniqueDiffOn_Icc hT
  have hc : ContDiff ℝ ∞ fun u : ℝ => stagePoint (fun _ => y) (fun _ => h) y (4 * u) :=
    (contDiff_stagePoint contDiff_const contDiff_const y).comp (contDiff_const.mul contDiff_id)
  have hd : ∀ u, HasDerivAt (fun u : ℝ => stagePoint (fun _ => y) (fun _ => h) y (4 * u))
      ((4 : ℝ) • stageVelocity (fun _ => y) (fun _ => h) y (4 * u)) u := fun u =>
    (hasDerivAt_stagePoint contDiff_const contDiff_const y (4 * u)).scomp u
      (by simpa using (hasDerivAt_id u).const_mul (4 : ℝ))
  refine IsFramedCurve.mapCurve (contMDiff_wallChart hψ hf)
    (fun _ _ => injective_mfderiv_wallChart hψ hf _) (WallTangle.uniqueMDiffOn_Icc hT)
    ⟨contMDiffOn_modelPoint_comp hc.contDiffOn fun u hu => ?_,
      continuousOn_modelCurve hc.continuous.continuousOn continuousOn_const, fun u hu => ?_⟩
  · show (0 : ℝ) ≤ 4 * u
    linarith [hu.1]
  · rw [curveVelocity_modelCurve (hd u).differentiableAt.differentiableWithinAt
      (fun u hu => show (0 : ℝ) ≤ 4 * u by linarith [hu.1]) hu, (hd u).hasDerivWithinAt.derivWithin
        (hs u hu)]
    have key : ∀ v : ModelVec, v.1 0 ≠ 0 →
        LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))] := fun v hv => by
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      obtain rfl : a = 0 := by
        simpa [hv] using congrArg (fun v : ModelVec => v.1 0) hab
      simpa using congrArg (fun v : ModelVec => v.2) hab
    exact key _ (by simp [stageVelocity])

/-- **The level legs are the standard strands**, in the stretched and flattened chart. -/
theorem framedPoints_legCurve (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) (hgid : ∀ x ≤ 5 / 2, g x = x)
    (hg3 : g 3 ≤ 3) (y : ℝ) :
    framedPoints (legCurve (ψ ∘ halfPlaneStretch g) (fun z => f (z / 3)) y (3 * y))
        (Icc 0 (5 / 4)) =
      tangentPairMap (Prod.map ψ f) '' (wallStrand y y y ∩ pairsOver {p | p.1.1 0 ≤ g 5}) := by
  have h0 : g 0 = 0 := hgid 0 (by norm_num)
  have hm := strictMono_of_deriv_pos hg'
  have h5 : 0 < g 5 := h0 ▸ hm (by norm_num)
  have hΦ := contMDiff_wallChart hψ hf
  have hsT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  set G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
    halfCurve (fun t => t) (fun t => y + (y - y) * smoothTransition (t - 1))
      fun t => y * smoothTransition (5 / 2 - t) with hG
  have hGs : ∀ s : Set ℝ, (∀ t ∈ s, 0 ≤ t) →
      ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (G t).proj) s := fun s hs =>
    contMDiffOn_halfCurve contDiffOn_id
      (contDiffOn_const.add (contDiffOn_const.mul
        (hsT.comp (contDiff_id.sub contDiff_const)).contDiffOn))
      (contDiffOn_const.mul (hsT.comp (contDiff_const.sub contDiff_id)).contDiffOn) hs
  have hG1 : ∀ t, 0 ≤ t → (G t).proj.1.1 0 = t := fun t ht => by
    show (halfPoint t _).1 0 = t
    rw [coe_halfPoint ht]
    rfl
  have h1 : wallStrand y y y ∩ pairsOver {p | p.1.1 0 ≤ g 5} = framedPoints G (Icc 0 (g 5)) := by
    refine framedPoints_inter_pairsOver (uniqueDiffOn_Icc h5) (fun t ht =>
      (hGs (Ici 0) (fun _ => id) t ht.1).mdifferentiableWithinAt (by simp)) fun t => ?_
    refine and_congr_right fun ht => ?_
    rw [mem_ofPred_eq, hG1 t ht]
  have hφ : ∀ u, HasDerivAt (fun u : ℝ => g (4 * u)) (4 * deriv g (4 * u)) u := fun u => by
    have := ((hg.differentiable (by simp) (4 * u)).hasDerivAt).comp u
      (by simpa using (hasDerivAt_id u).const_mul (4 : ℝ) : HasDerivAt (fun u : ℝ => 4 * u) 4 u)
    simpa [mul_comm, Function.comp_def] using this
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 5 / 4 by norm_num)
  rw [h1, ← framedPoints_mapCurve (fun t _ => hΦ.mdifferentiableAt (by simp)) (fun t ht =>
    (hGs (Icc 0 (g 5)) (fun t ht => ht.1) t ht).mdifferentiableWithinAt (by simp))
    (WallTangle.uniqueMDiffOn_Icc h5)]
  refine framedPoints_eq_of_reparam (φ := fun u => g (4 * u)) hu
    (fun t ht => ((hΦ.comp_contMDiffOn (hGs (Icc 0 (g 5)) fun t ht => ht.1)) t
      ht).mdifferentiableWithinAt (by simp))
    (fun u _ => (hφ u).differentiableAt.differentiableWithinAt) (fun u hu' => ?_) ?_
    (fun u hu' => ?_) fun u hu' => ?_
  · rw [(hφ u).hasDerivWithinAt.derivWithin (hu u hu')]
    exact mul_pos four_pos (hg' _)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu', rfl⟩
      exact ⟨h0 ▸ hm.monotone (show 0 ≤ 4 * u by linarith [hu'.1]),
        hm.monotone (show 4 * u ≤ 5 by linarith [hu'.2])⟩
    · have := intermediate_value_Icc (show (0 : ℝ) ≤ 5 / 4 by norm_num)
        (f := fun u => g (4 * u)) (fun u _ => (hφ u).continuousAt.continuousWithinAt)
      simpa [h0, show (4 : ℝ) * (5 / 4) = 5 by norm_num] using this
  · refine Eq.trans ?_ (map_stagePoint_eq hg' hgid y (show 0 ≤ 4 * u by linarith [hu'.1])).symm
    simp [hG, halfCurve, tangentMap]
  · have hψ' := hψ.comp_halfPlaneStretch hg hg' h0 hg3
    have hf' := isHeightChange_div_three hf
    set p := modelPoint (stagePoint (fun _ => y) (fun _ => 3 * y) y (4 * u)) with hp
    have e1 := mfderiv_vertical (x := p.1) (h := p.2)
      ((contMDiff_wallChart hψ' hf').mdifferentiableAt (by simp)) (fun _ => rfl)
      (hf'.1.differentiable (by simp) p.2).hasDerivAt
    have e2 := mfderiv_vertical (x := (G (g (4 * u))).proj.1) (h := (G (g (4 * u))).proj.2)
      (hΦ.mdifferentiableAt (by simp)) (fun _ => rfl)
      (hf.1.differentiable (by simp) (G (g (4 * u))).proj.2).hasDerivAt
    refine ⟨deriv (fun z => f (z / 3)) p.2 / deriv f (G (g (4 * u))).proj.2,
      div_pos (hf'.2 _) (hf.2 _), e1.trans ?_⟩
    refine Eq.trans ?_ (congrArg (_ • · : EuclideanSpace ℝ (Fin 2) × ℝ → _) e2).symm
    refine Prod.ext (smul_zero _).symm ?_
    exact (div_mul_cancel₀ _ (hf.2 _).ne').symm

end FurtherTheorems.SLnInjective
