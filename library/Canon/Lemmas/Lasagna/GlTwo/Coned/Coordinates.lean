/-
Coordinates and equations of a framed oriented surface of four-space near each of its points.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.OfCobordism
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.BoundaryTangentFlow

/-!
# Coordinates of surfaces of four-space

Near each of its points, boundary points included, a surface of `ℝ⁴` is in some coordinates
`(u, z)` the half plane `z = 0`, `u₀ ≥ 0`, and its positive frames are those whose images are
positive in the `u` plane and complete preimages of the `z` unit vectors to positive frames.

## Main definitions and results

* `Lasagna.GlTwo.spaceTime`: `ℝ⁴` as space and height; `Lasagna.GlTwo.vec`: vectors of tangent vectors.
* `Lasagna.GlTwo.IsCoordinates S Φ`: coordinates of the surface `S`.
* `Lasagna.GlTwo.exists_coordinates`: they exist at every point.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinate plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Four-space as space and height, the last coordinate. -/
def spaceTime : E4 ≃L[ℝ] R3 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 0, x 1, x 2], x 3)
      invFun := fun p => !₂[p.1 0, p.1 1, p.1 2, p.2]
      map_add' := fun x y => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp)
      map_smul' := fun r x => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp)
      left_inv := fun x => PiLp.ext fun i => by fin_cases i <;> simp
      right_inv := fun p => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp) }

/-- The vector of a tangent vector of four-space. -/
def vec (v : TangentBundle (𝓡 4) E4) : E4 := v.2

theorem spaceTime_apply (x : E4) : spaceTime x = (!₂[x 0, x 1, x 2], x 3) := rfl

theorem stCoord_spaceTime (x : E4) (i : Fin 4) : stCoord (spaceTime x) i = x i := by
  fin_cases i <;> simp [stCoord, spaceTime_apply]

/-- The map to the pairs of reals with the second coordinate times `ε = ±1`. -/
def planeSigned (ε : ℝ) (hε : ε * ε = 1) : E2 ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, ε * x 1)
      invFun := fun p => !₂[p.1, ε * p.2]
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun r x => by simp [mul_left_comm]
      left_inv := fun x => PiLp.ext fun i => by
        fin_cases i <;> simp [← mul_assoc, hε]
      right_inv := fun p => by simp [← mul_assoc, hε] }

theorem planeSigned_apply (ε : ℝ) (hε : ε * ε = 1) (x : E2) :
    planeSigned ε hε x = (x 0, ε * x 1) := rfl

/-- Reversing the orientation of the source reverses that of the target. -/
theorem preservesAt_neg_left {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
    {o : Manifold.Orientation (𝓡∂ 2) M} {o' : Manifold.Orientation (𝓡 2) E2} {f : M → E2} {s : M}
    (h : o.PreservesAt (-o') f s) : (-o).PreservesAt o' f s := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, ?_⟩
  refine ((congrArg _ (_root_.Orientation.map_neg A (o.toFun s))).trans
    (_root_.Orientation.reindex_neg _ _)).trans ?_
  exact (congrArg Neg.neg h).trans (neg_neg (o'.toFun (f s)))

/-- Near a point of an oriented surface one sign turns its positive bases into positive bases of
the chart there. -/
theorem exists_chartSign {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (u₀ : S) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ᶠ s in 𝓝 u₀, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) →
      0 < ε * ((show E2 from mfderiv (𝓡∂ 2) (𝓡 2) (extChartAt (𝓡∂ 2) u₀) s (b 0)) 0 *
            (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) (extChartAt (𝓡∂ 2) u₀) s (b 1)) 1 -
          (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) (extChartAt (𝓡∂ 2) u₀) s (b 0)) 1 *
            (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) (extChartAt (𝓡∂ 2) u₀) s (b 1)) 0) := by
  set e := extChartAt (𝓡∂ 2) u₀ with he
  have hsm : ContMDiffAt (𝓡∂ 2) (𝓡 2) 1 e u₀ := contMDiffAt_extChartAt
  have hbij : Bijective (mfderiv (𝓡∂ 2) (𝓡 2) e u₀) :=
    (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (mem_extChartAt_source u₀)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg o (Manifold.Orientation.euclidean 2) hbij with
    h | h
  · refine ⟨1, one_mul 1, ?_⟩
    filter_upwards [h.eventually hsm] with s hs b hb
    rw [one_mul]
    exact (preservesAt_euclidean_iff o b hs).1 hb
  · refine ⟨-1, by norm_num, ?_⟩
    filter_upwards [(preservesAt_neg_left h).eventually hsm] with s hs b hb
    obtain ⟨A, hA, -⟩ := id hs
    set w : Fin 2 → E2 := fun k => mfderiv (𝓡∂ 2) (𝓡 2) e s (b k)
    have hne : w 0 0 * w 1 1 - w 0 1 * w 1 0 ≠ 0 := by
      let L : TangentSpace (𝓡∂ 2) s ≃ₗ[ℝ] E2 := A
      have h1 := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnit_det (b.map L)).ne_zero
      have hL : ∀ k, L (b k) = w k := fun k => hA (b k)
      rw [Basis.det_apply, Matrix.det_fin_two] at h1
      simpa [Basis.toMatrix_apply, hL, mul_comm] using h1
    have hnot : ¬ 0 < w 0 0 * w 1 1 - w 0 1 * w 1 0 := fun hpos => by
      have h1 := (preservesAt_euclidean_iff (-o) b hs).2 hpos
      rw [hb] at h1
      change _ = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (-o.toFun s) at h1
      rw [_root_.Orientation.reindex_neg] at h1
      exact Module.Ray.ne_neg_self _ h1
    show 0 < -1 * (w 0 0 * w 1 1 - w 0 1 * w 1 0)
    rcases hne.lt_or_gt with h1 | h1
    · linarith
    · exact absurd h1 hnot

/-- Coordinates in which the surface `S` is the half plane `z = 0`, `u₀ ≥ 0`. -/
structure IsCoordinates (S : Surface (𝓡 4) E4)
    (Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ))) : Prop where
  /-- The coordinates are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ Φ Φ.source
  /-- The inverse is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ Φ.symm Φ.target
  /-- The points of the surface. -/
  mem_iff : ∀ y ∈ Φ.source, y ∈ S.carrier ↔ (Φ y).2 = 0 ∧ 0 ≤ (Φ y).1.1
  /-- Its boundary points. -/
  mem_boundary_iff : ∀ y ∈ Φ.source, y ∈ S.boundary ↔ (Φ y).2 = 0 ∧ (Φ y).1.1 = 0
  /-- Frames are tangent to the half plane. -/
  tangent : ∀ p ∈ S.frames, p.1.proj ∈ Φ.source →
    (fderiv ℝ Φ p.1.proj (vec p.1)).2 = 0 ∧ (fderiv ℝ Φ p.1.proj (vec p.2)).2 = 0
  /-- Frames completed by preimages of the unit vectors are positive. -/
  positive : ∀ p ∈ S.frames, p.1.proj ∈ Φ.source → ∀ a b, (fderiv ℝ Φ p.1.proj a).2 = (1, 0) →
    (fderiv ℝ Φ p.1.proj b).2 = (0, 1) →
      0 < frameDet (spaceTime (vec p.1)) (spaceTime (vec p.2)) (spaceTime a) (spaceTime b)

/-- **Every point of a surface has coordinates.** -/
theorem exists_coordinates (S : Surface (𝓡 4) E4) {x : E4} (hx : x ∈ S.carrier) :
    ∃ Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ)), x ∈ Φ.source ∧ IsCoordinates S Φ := by
  obtain ⟨S₀, _, _, _, _, _, oS, j, ν, hj, hjinj, hjd, -, -, -, hScar, hSbd, hSfr, -⟩ :=
    S.exists_parametrization'
  rw [hScar] at hx
  obtain ⟨u₀, rfl⟩ := hx
  set e := extChartAt (𝓡∂ 2) u₀ with he
  set a := e u₀ with ha
  obtain ⟨ε, hε, hsign⟩ := exists_chartSign oS u₀
  set A := planeSigned ε hε with hA
  have hrange : range (𝓡∂ 2) = {y : E2 | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hjc : ContDiffOn ℝ ∞ (j ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hj.comp_contMDiffOn (contMDiffOn_extChartAt_symm u₀))
  obtain ⟨U₁, hU₁, haU₁, hU₁t⟩ :=
    mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) u₀)
  rw [hrange] at hU₁t
  obtain ⟨G, O₀, hO₀, haO₀, hG, hGeq⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) (e := EuclideanSpace.single 0 1) (by simp)
      (a := 0) (x := a) (hjc.mono hU₁t) (hU₁.mem_nhds haU₁)
  have hrng : ∀ s ∈ e.source, 0 ≤ e s 0 := fun s hs => by
    have h := extChartAt_target_subset_range u₀ (e.map_source hs)
    rwa [hrange] at h
  have hes : IsOpen (e.source ∩ e ⁻¹' (O₀ ∩ U₁)) :=
    (continuousOn_extChartAt u₀).isOpen_inter_preimage (isOpen_extChartAt_source u₀)
      (hO₀.inter hU₁)
  have hGj : ∀ s ∈ e.source ∩ e ⁻¹' (O₀ ∩ U₁), j s = G (e s) := fun s hs => by
    rw [hGeq _ hs.2.1 (hrng s hs.1)]
    exact congrArg j (e.left_inv hs.1).symm
  -- the chain rule
  have hder : ∀ s ∈ e.source ∩ e ⁻¹' (O₀ ∩ U₁), ∀ v,
      (mfderiv (𝓡∂ 2) (𝓡 4) j s v : E4) =
        fderiv ℝ G (e s) (mfderiv (𝓡∂ 2) (𝓡 2) e s v) := by
    intro s hs v
    have hev : j =ᶠ[𝓝 s] G ∘ e := eventually_of_mem (hes.mem_nhds hs) fun t ht => hGj t ht
    have hGd : MDifferentiableAt (𝓡 2) (𝓡 4) G (e s) :=
      ((hG.contDiffAt (hO₀.mem_nhds hs.2.1)).differentiableAt (by simp)).mdifferentiableAt
    have hed : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e s :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source (𝓡∂ 2)]; exact hs.1)
    have h := congrArg (fun T => T v) (hev.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡 4))
    refine h.trans ?_
    rw [mfderiv_comp s hGd hed, ← mfderiv_eq_fderiv]
    rfl
  -- the map of the half plane
  set O : Set (ℝ × ℝ) := A.symm ⁻¹' (O₀ ∩ U₁)
  have hO : IsOpen O := (hO₀.inter hU₁).preimage A.symm.continuous
  set H : ℝ × ℝ → E4 := fun r => G (A.symm r)
  have hH : ContDiffOn ℝ ∞ H O :=
    (hG.mono inter_subset_left).comp A.symm.contDiff.contDiffOn fun r hr => hr
  have hHd : ∀ r ∈ O, ∀ w, fderiv ℝ H r w = fderiv ℝ G (A.symm r) (A.symm w) := fun r hr w => by
    have h := (((hG.contDiffAt (hO₀.mem_nhds hr.1)).differentiableAt (by simp)).hasFDerivAt).comp r
      A.symm.hasFDerivAt
    rw [show fderiv ℝ H r = _ from h.fderiv]
    rfl
  have hu₀ : u₀ ∈ e.source ∩ e ⁻¹' (O₀ ∩ U₁) := ⟨mem_extChartAt_source u₀, haO₀, haU₁⟩
  have haA : A.symm (A a) = a := A.symm_apply_apply a
  have haO : A a ∈ O := by
    show A.symm (A a) ∈ O₀ ∩ U₁
    rw [haA]
    exact ⟨haO₀, haU₁⟩
  have hHinj : Injective (fderiv ℝ H (A a)) := by
    intro w w' h
    rw [hHd _ haO, hHd _ haO, haA] at h
    refine A.symm.injective ?_
    obtain ⟨v, hv⟩ := (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (mem_extChartAt_source u₀)).bijective.2
      (A.symm w)
    obtain ⟨v', hv'⟩ := (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (mem_extChartAt_source u₀)).bijective.2
      (A.symm w')
    have hv₁ : (mfderiv (𝓡∂ 2) (𝓡 2) e u₀ v : E2) = A.symm w := hv
    have hv₂ : (mfderiv (𝓡∂ 2) (𝓡 2) e u₀ v' : E2) = A.symm w' := hv'
    have hjv : (mfderiv (𝓡∂ 2) (𝓡 4) j u₀ v : E4) = mfderiv (𝓡∂ 2) (𝓡 4) j u₀ v' := by
      rw [hder u₀ hu₀, hder u₀ hu₀, hv₁, hv₂]
      exact h
    rw [← hv₁, ← hv₂, hjd u₀ hjv]
  obtain ⟨ι₀, hι₀⟩ := exists_positive_normal
    ((spaceTime : E4 →L[ℝ] R3 × ℝ).comp (fderiv ℝ H (A a)))
    (spaceTime.injective.comp hHinj)
  set ι : ℝ × ℝ →L[ℝ] E4 := (spaceTime.symm : R3 × ℝ →L[ℝ] E4).comp ι₀
  have hιs : ∀ w, spaceTime (ι w) = ι₀ w := fun w => spaceTime.apply_symm_apply _
  set T : ℝ × ℝ → R3 × ℝ → R3 × ℝ → Prop := fun r a' b' =>
    0 < frameDet (spaceTime (fderiv ℝ H r (1, 0))) (spaceTime (fderiv ℝ H r (0, 1))) a' b'
  set V : Set (ℝ × ℝ) := {r | r ∈ O ∧ T r (ι₀ (1, 0)) (ι₀ (0, 1))}
  have hV : IsOpen V := by
    have hc : ∀ w : ℝ × ℝ, ContinuousOn (fun r => spaceTime (fderiv ℝ H r w)) O := fun w =>
      spaceTime.continuous.comp_continuousOn
        ((hH.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const)
    exact isOpen_setOf_frameDet_pos hO (hc _) (hc _) _ _
  set F : (ℝ × ℝ) × (ℝ × ℝ) → E4 := fun z => H z.1 + ι z.2
  have hF : ContDiffOn ℝ ∞ F (V ×ˢ univ) :=
    (hH.comp contDiff_fst.contDiffOn fun z hz => hz.1.1).add
      (ι.contDiff.comp contDiff_snd).contDiffOn
  have hFd : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), z.1 ∈ O →
      HasFDerivAt F ((fderiv ℝ H z.1).coprod ι) z := fun z hz => by
    refine ((((hH.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      hasFDerivAt_fst).add (ι.hasFDerivAt.comp z hasFDerivAt_snd)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hbij : ∀ r ∈ V, Bijective ((fderiv ℝ H r).coprod ι) := by
    intro r hr
    have hinj : Injective ((fderiv ℝ H r).coprod ι) := by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨⟨p, q⟩, z, t⟩ h
      rw [ContinuousLinearMap.coprod_apply, Knot.continuousLinearMap_apply_prodMk _ p q,
        Knot.continuousLinearMap_apply_prodMk _ z t, ← add_assoc] at h
      have h' := congrArg spaceTime h
      simp only [map_add, map_smul, map_zero, hιs] at h'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := combination_eq_zero hr.2.ne' h'
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [finrank_prod])).1 hinj⟩
  have haV : A a ∈ V := ⟨haO, hι₀⟩
  obtain ⟨Γ, haΓ, hΓV, hΓF, hΓ, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (hV.prod isOpen_univ) (a := (A a, (0 : ℝ × ℝ)))
    (show (A a, (0 : ℝ × ℝ)) ∈ V ×ˢ univ from ⟨haV, mem_univ _⟩) hF
    (A := (LinearEquiv.ofBijective ((fderiv ℝ H (A a)).coprod ι).toLinearMap
      (hbij _ haV)).toContinuousLinearEquiv) (hFd (A a, 0) haO)
  -- the part of the surface
  set W : Set S₀ := (e.source ∩ e ⁻¹' (O₀ ∩ U₁)) ∩
    {s | ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      0 < ε * ((show E2 from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 0)) 0 *
            (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 1)) 1 -
          (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 0)) 1 *
            (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 1)) 0)} ∩
    {s | (A (e s), (0 : ℝ × ℝ)) ∈ Γ.source}
  have hWn : W ∈ 𝓝 u₀ := by
    refine inter_mem (inter_mem (hes.mem_nhds hu₀) hsign) ?_
    exact (A.continuous.continuousAt.comp (continuousAt_extChartAt u₀)).prodMk continuousAt_const
      |>.preimage_mem_nhds (Γ.open_source.mem_nhds haΓ)
  obtain ⟨B, hB, hu₀B, hBW⟩ : ∃ B : Set E4, IsOpen B ∧ j u₀ ∈ B ∧ j ⁻¹' B ⊆ W := by
    obtain ⟨W', hW'W, hW', hu₀'⟩ := mem_nhds_iff.1 hWn
    obtain ⟨B, hB, rfl⟩ :=
      (hj.continuous.isClosedEmbedding hjinj).isEmbedding.isInducing.isOpen_iff.1 hW'
    exact ⟨B, hB, hu₀', hW'W⟩
  set Φ := Γ.symm.restrOpen B hB
  have hslice : ∀ s ∈ W, j s = F (A (e s), 0) := fun s hs => by
    show j s = G (A.symm (A (e s))) + ι 0
    rw [A.symm_apply_apply, map_zero, add_zero, hGj s hs.1.1]
  have hval : ∀ s ∈ W, Γ.symm (j s) = (A (e s), 0) := fun s hs => by
    rw [hslice s hs, ← hΓF]
    exact Γ.left_inv hs.2
  have hsrcV : ∀ y ∈ Γ.target, (Γ.symm y).1 ∈ V := fun y hy => (hΓV (Γ.map_target hy)).1
  have hinv : ∀ y ∈ Γ.target, F (Γ.symm y) = y := fun y hy => by rw [← hΓF, Γ.right_inv hy]
  have hpart : ∀ y ∈ Φ.source, y ∈ range j →
      ∃ s ∈ W, j s = y ∧ Φ y = (A (e s), 0) := by
    rintro _ hy ⟨s, rfl⟩
    exact ⟨s, hBW hy.2, rfl, hval s (hBW hy.2)⟩
  have hconv : ∀ y ∈ Φ.source, (Φ y).2 = 0 → 0 ≤ (Φ y).1.1 → y ∈ range j := by
    intro y hy h2 h1
    set r := (Γ.symm y).1
    have hr : r ∈ O := (hsrcV y hy.1).1
    have hyr : y = G (A.symm r) := by
      have h := (hinv y hy.1).symm
      rwa [show F (Γ.symm y) = H r + ι (Γ.symm y).2 from rfl,
        show (Γ.symm y).2 = 0 from h2, map_zero, add_zero] at h
    have h0 : 0 ≤ A.symm r 0 := h1
    rw [hyr, hGeq _ hr.1 h0]
    exact ⟨_, rfl⟩
  -- the differential on the surface
  have hframe : ∀ p ∈ S.frames, p.1.proj ∈ Φ.source → ∃ s ∈ W, ∃ u w : ℝ × ℝ, j s = p.1.proj ∧
      Γ.symm (j s) = (A (e s), 0) ∧ (vec p.1) = fderiv ℝ H (A (e s)) u ∧
      (vec p.2) = fderiv ℝ H (A (e s)) w ∧ 0 < pairDet u w := by
    intro p hp hpΦ
    rw [hSfr] at hp
    obtain ⟨s, b, hb, rfl⟩ := hp
    have hs : s ∈ W := hBW hpΦ.2
    have hdv : ∀ v, (mfderiv (𝓡∂ 2) (𝓡 4) j s v : E4) =
        fderiv ℝ H (A (e s)) (A (mfderiv (𝓡∂ 2) (𝓡 2) e s v)) := fun v => by
      rw [hder s hs.1.1, hHd _ (by
        show A.symm (A (e s)) ∈ O₀ ∩ U₁
        rw [A.symm_apply_apply]
        exact hs.1.1.2), A.symm_apply_apply]
      exact congrArg _ (A.symm_apply_apply _).symm
    refine ⟨s, hs, _, _, rfl, hval s hs, hdv _, hdv _, ?_⟩
    set w₀ : E2 := mfderiv (𝓡∂ 2) (𝓡 2) e s (b 0)
    set w₁ : E2 := mfderiv (𝓡∂ 2) (𝓡 2) e s (b 1)
    have h : 0 < ε * (w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0) := hs.1.2 b hb
    show 0 < w₀ 0 * (ε * w₁ 1) - ε * w₀ 1 * w₁ 0
    linarith
  -- the differential of the coordinates
  have hΦd : ∀ y ∈ Φ.source, ∀ v,
      fderiv ℝ Φ y ((fderiv ℝ H (Γ.symm y).1).coprod ι v) = v := by
    intro y hy v
    have hz := hsrcV y hy.1
    have hG' : DifferentiableAt ℝ Γ.symm y :=
      (hΓs.contDiffAt (Γ.open_target.mem_nhds hy.1)).differentiableAt (by simp)
    have hev : (Γ.symm ∘ F) =ᶠ[𝓝 (Γ.symm y)] id :=
      eventually_of_mem (Γ.open_source.mem_nhds (Γ.map_target hy.1)) fun z hz => by
        show Γ.symm (F z) = z
        rw [← hΓF, Γ.left_inv hz]
    have h1 := hG'.hasFDerivAt
    rw [show y = F (Γ.symm y) from (hinv y hy.1).symm] at h1
    have h2 := ((h1.comp (Γ.symm y) (hFd _ hz.1)).congr_of_eventuallyEq hev.symm).unique
      (hasFDerivAt_id _)
    have h3 := congrArg (fun L : _ →L[ℝ] _ => L v) h2
    simpa [hinv y hy.1, show fderiv ℝ Φ y = fderiv ℝ Γ.symm y from rfl] using h3
  refine ⟨Φ, ?_, ⟨hΓs.mono inter_subset_left, hΓ.mono fun y hy => hy.1,
    fun y hy => ⟨fun h => ?_, fun h => hScar ▸ hconv y hy h.1 h.2⟩,
    fun y hy => ⟨fun h => ?_, fun h => ?_⟩, fun p hp hpΦ => ?_,
    fun p hp hpΦ a' b' ha' hb' => ?_⟩⟩
  · refine ⟨?_, hu₀B⟩
    show j u₀ ∈ Γ.target
    rw [hslice u₀ (hBW hu₀B), ← hΓF]
    exact Γ.map_source haΓ
  · obtain ⟨s, hs, -, hΦy⟩ := hpart y hy (hScar ▸ h)
    rw [hΦy]
    exact ⟨rfl, hrng s hs.1.1.1⟩
  · rw [hSbd] at h
    obtain ⟨s', hs', rfl⟩ := h
    obtain ⟨s, hs, hsj, hΦy⟩ := hpart _ hy ⟨s', rfl⟩
    obtain rfl := hjinj hsj
    rw [hΦy]
    exact ⟨rfl, (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hs.1.1.1).1 hs'⟩
  · obtain ⟨s, hs, rfl, hΦy⟩ := hpart y hy (hconv y hy h.1 h.2.ge)
    rw [hSbd]
    refine mem_image_of_mem j ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hs.1.1.1).2 ?_)
    rw [hΦy] at h
    exact h.2
  · obtain ⟨s, -, u, w, hsp, hz, e₁, e₂, -⟩ := hframe p hp hpΦ
    have hd := hΦd _ hpΦ
    rw [show Γ.symm p.1.proj = (A (e s), 0) from hsp ▸ hz] at hd
    have h1 := hd (u, 0)
    have h2 := hd (w, 0)
    simp only [ContinuousLinearMap.coprod_apply, map_zero, add_zero] at h1 h2
    rw [e₁, e₂, h1, h2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨s, hs, u, w, hsp, hz, e₁, e₂, huw⟩ := hframe p hp hpΦ
    have hd := hΦd _ hpΦ
    have hrV : A (e s) ∈ V := (hΓV hs.2).1
    rw [show Γ.symm p.1.proj = (A (e s), 0) from hsp ▸ hz] at hd
    set D := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (fderiv ℝ Φ p.1.proj)).comp (spaceTime.symm : R3 × ℝ →L[ℝ] E4)
    have hDH : ∀ v, D (spaceTime (fderiv ℝ H (A (e s)) v)) = 0 := fun v => by
      have h := hd (v, 0)
      simp only [ContinuousLinearMap.coprod_apply, map_zero, add_zero] at h
      simp [D, h]
    have hDι : ∀ v, D (ι₀ v) = v := fun v => by
      have h := hd (0, v)
      simp only [ContinuousLinearMap.coprod_apply, map_zero, zero_add] at h
      simp [D, show spaceTime.symm (ι₀ v) = ι v from rfl, h]
    have hli : ∀ x y : ℝ, x • spaceTime (fderiv ℝ H (A (e s)) (1, 0)) +
        y • spaceTime (fderiv ℝ H (A (e s)) (0, 1)) = 0 → x = 0 ∧ y = 0 := fun x y hxy => by
      have h := combination_eq_zero hrV.2.ne' (x := x) (y := y) (z := 0) (r := 0)
        (by simpa using hxy)
      exact ⟨h.1, h.2.1⟩
    rw [e₁, e₂, Knot.continuousLinearMap_apply_prodMk (fderiv ℝ H (A (e s))) u.1 u.2,
      Knot.continuousLinearMap_apply_prodMk (fderiv ℝ H (A (e s))) w.1 w.2,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul, frameDet_change_left]
    exact mul_pos huw ((frameDet_pos_congr (hDH _) (hDH _) hli (hDι _) (hDι _)
      (by simpa [D] using ha') (by simpa [D] using hb')).1 hrV.2)

end Lasagna.GlTwo

end
