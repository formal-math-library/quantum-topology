/-
A functional along a disc is carried by its new point somewhere in a collar of the strip.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitOuter
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.CollarDirections
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ModelSheets
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.GenericFamily

/-!
# Functionals carried by the new point in a collar

A disc of a split path is, in a collar of one edge of the strip, a solution for the old surface
together with a new point in the torus.  A functional that annihilates the range of the linearised
equation and the velocities of the paths that move the old path in the collar is carried by the new
point there.

## Main definitions

* `FurtherProofs.FloerNaturality.imageCoordinates`: the coordinates of the image of a tuple.

## Main results

* `FurtherProofs.FloerNaturality.flatDeriv_tupleOf_imageCoordinates`: the derivative of the
  splitting through coordinates of a tuple with one new point.
* `FurtherProofs.FloerNaturality.exists_isCarried_collar`: the functional is carried by the new
  point somewhere in the collar.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Frame

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {f : OpenPartialHomeomorph S S'} {W : Set S'} {hW : IsOpen W} {hd : Disjoint f.target W}
  {P : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace S' d) (Fin d → ℂ)}
  {ψ : OpenPartialHomeomorph S' ℂ} {K : ℝ × (Fin d → ℂ) × ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {x₀ : SymmetricProductSpace S d}

variable (f φ x₀) in
/-- The coordinates `φ` of the image under `f` of the tuple with given coordinates at `x₀`. -/
def imageCoordinates (η : Fin d → ℂ) : Fin d → ℂ :=
  φ (SymmetricProductSpace.map f ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm η))

variable (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
  (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
include hf hf'

/-- The change of coordinates is smooth. -/
theorem contDiffAt_imageCoordinates
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S' d))
    {x : SymmetricProductSpace S d} (hx : x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source)
    (hs : ∀ a ∈ points x, a ∈ f.source) (hm : SymmetricProductSpace.map f x ∈ φ.source) :
    ContDiffAt ℝ ∞ (imageCoordinates f φ x₀) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) := by
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (c.map_source hx))
  have hcx : c.symm (c x) = x := c.left_inv hx
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (mapPoints d f) (c.symm (c x)) := by
    rw [hcx]
    exact (contMDiffOn_mapPoints_real hf hf').contMDiffAt ((mapPoints d f).open_source.mem_nhds hs)
  have h3 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ φ (mapPoints d f (c.symm (c x))) := by
    rw [hcx]
    exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hm)
  exact (h3.comp (c x) (h2.comp (c x) h1)).contDiffAt

/-- **Two ways of moving the old points.**  The derivative of the coordinates of a tuple with one
new point, along a motion of the old points, is that of the splitting. -/
theorem flatDeriv_tupleOf_imageCoordinates (h : IsBlockChart P φ ψ K)
    {x : SymmetricProductSpace S d} (hx : x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source) {e : S'}
    (hs : (x, e) ∈ (splitChart f hW hd).source) (hm : SymmetricProductSpace.map f x ∈ φ.source)
    (he : e ∈ ψ.source) (a : Fin d → ℂ) :
    flatDeriv (E := Fin (d + 1) → ℂ) (tupleOf φ ψ) (φ (SymmetricProductSpace.map f x), ψ e)
        (fderiv ℝ (imageCoordinates f φ x₀) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) a, 0) =
      splitDeriv f hW hd (x, e) (flatDeriv (E := Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) a, 0) := by
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀
  have hcx : c.symm (c x) = x := c.left_inv hx
  have hψe : ψ.symm (ψ e) = e := ψ.left_inv he
  have hs' := (mem_splitChart_source f hW hd).1 hs
  have hg : ContDiffAt ℝ ∞ (imageCoordinates f φ x₀) (c x) :=
    contDiffAt_imageCoordinates hf hf' h.others_mem hx hs'.1 hm
  have hcs : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (c.map_source hx))
  -- the derivative through the splitting
  have h1 := flatDeriv_comp_prod (q := (c x, ψ e)) (G := splitChart f hW hd) (g := c.symm)
    (h := ψ.symm) (by
      rw [hcx, hψe]
      exact ((contMDiffOn_splitChart f hW hd hf hf').contMDiffAt
        ((splitChart f hW hd).open_source.mem_nhds hs)).mdifferentiableAt (by simp))
    (hcs.mdifferentiableAt (by simp))
    (((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real h.point_mem)).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source he))).mdifferentiableAt (by simp)) a 0
  -- the derivative through the coordinates of the tuple
  have hev : (fun q : (Fin d → ℂ) × ℂ => splitChart f hW hd (c.symm q.1, ψ.symm q.2)) =ᶠ[
      𝓝 (c x, ψ e)] tupleOf φ ψ ∘ fun q => (imageCoordinates f φ x₀ q.1, q.2) := by
    have h2 : ContinuousAt (fun η => mapPoints d f (c.symm η)) (c x) :=
      ContinuousAt.comp (by
        rw [hcx]
        exact (mapPoints d f).continuousAt hs'.1) hcs.continuousAt
    have h3 : ∀ᶠ η in 𝓝 (c x), mapPoints d f (c.symm η) ∈ φ.source :=
      h2.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [hcx]; exact hm))
    filter_upwards [continuousAt_fst.eventually h3] with q hq
    exact congrArg (fun y => appendPoint (y, ψ.symm q.2)) (φ.left_inv hq).symm
  have hmem : (φ (SymmetricProductSpace.map f x), ψ e) ∈ φ.target ×ˢ ψ.target :=
    ⟨φ.map_source hm, ψ.map_source he⟩
  have hgx : imageCoordinates f φ x₀ (c x) = φ (SymmetricProductSpace.map f x) := by
    rw [imageCoordinates, hcx]
  have hgd : HasFDerivAt (imageCoordinates f φ x₀) (fderiv ℝ (imageCoordinates f φ x₀) (c x))
      (c x) := (hg.differentiableAt (by simp)).hasFDerivAt
  have h4 := (HasFDerivAt.comp (g := imageCoordinates f φ x₀) (f := Prod.fst) ((c x, ψ e) :
    (Fin d → ℂ) × ℂ) hgd hasFDerivAt_fst).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((c x, ψ e) : (Fin d → ℂ) × ℂ)))
  have h5 := mfderiv_comp (I := 𝓘(ℝ, (Fin d → ℂ) × ℂ)) (I' := 𝓘(ℝ, (Fin d → ℂ) × ℂ))
    (I'' := 𝓘(ℝ, Fin (d + 1) → ℂ)) (c x, ψ e) (g := tupleOf φ ψ) (by
      show MDifferentiableAt _ _ _ (imageCoordinates f φ x₀ (c x), ψ e)
      rw [hgx]
      exact (h.contMDiffAt_tupleOf hmem).mdifferentiableAt (by simp))
    h4.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h4.fderiv] at h5
  have h6 := ContinuousLinearMap.ext_iff.1 (hev.mfderiv_eq.trans h5) ((a, 0) : (Fin d → ℂ) × ℂ)
  have h7 : flatDeriv (E := Fin (d + 1) → ℂ) (tupleOf φ ψ) (imageCoordinates f φ x₀ (c x), ψ e)
      (fderiv ℝ (imageCoordinates f φ x₀) (c x) a, 0) = splitDeriv f hW hd (c.symm (c x),
        ψ.symm (ψ e)) (flatDeriv (E := Fin d → ℂ) c.symm (c x) a, flatDeriv ψ.symm (ψ e) 0) :=
    h6.symm.trans h1
  rwa [hgx, hcx, hψe, map_zero] at h7

/-- The change of coordinates has an onto derivative. -/
theorem surjective_fderiv_imageCoordinates (h : IsBlockChart P φ ψ K)
    {x : SymmetricProductSpace S d} (hx : x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source) {e : S'}
    (hs : (x, e) ∈ (splitChart f hW hd).source) (hm : SymmetricProductSpace.map f x ∈ φ.source)
    (he : e ∈ ψ.source) : Function.Surjective
      (fderiv ℝ (imageCoordinates f φ x₀) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x)) := by
  refine LinearMap.surjective_of_injective (f := (fderiv ℝ (imageCoordinates f φ x₀)
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)))
      ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
  have h1 := flatDeriv_tupleOf_imageCoordinates hf hf' h hx hs hm he a
  rw [show fderiv ℝ (imageCoordinates f φ x₀) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) a = 0 from ha,
    Prod.mk_zero_zero, map_zero] at h1
  have h2 := (splitDeriv_inverse f hW hd hf hf' hs).1
    (flatDeriv (E := Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x) a, 0)
  rw [← h1, map_zero] at h2
  have h3 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ))
    ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_source hx)
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h3
  exact h3.injective ((congrArg Prod.fst h2).symm.trans (map_zero _).symm)

end Frame

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A' : AnalyticData (modelDiagram D c hc hdis)} {J' : A'.PathsOf}
  {x y : (modelDiagram D c hc hdis).Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin (D.d + 1) → ℂ) → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1) → Fin (D.d + 1) → ℂ}
  {V' : Set ((ℝ × ℝ) × (Fin (D.d + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {ρ R : ℝ} {ξ : StripSections (D.d + 1) p}
  {l : Lp (Fin (D.d + 1) → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

/-- A functional that annihilates the range of the linearised equation and the velocities of the
split paths is carried by the new point somewhere in the collar. -/
theorem exists_isCarried_collar (hp : 2 < p) (hp' : p ≠ ⊤) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) {J : A.PathsOf}
    (hP : J'.1 = splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1)
    (hu : IsDisc A' J' x y u)
    (hΦ : IsDiscChart (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
      (lowerTorus (modelDiagram D c hc hdis)) (upperTorus (modelDiagram D c hc hdis))
      x.1 y.1 Φ Ψ V' W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
    (hl : ∀ ξ', l (linearisation Φ (splitPath (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) χ J.1) ξ ξ') = 0)
    {V : A.DirectionOf →
      EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hV0 : ∀ (Z : A.DirectionOf) (s : ℝ), (∀ x, Z.1 s x = 0) → ∀ x, V Z s x = 0)
    (hV1 : ∀ Z : A.DirectionOf, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ (splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c)).source, χ q.2 = 1 →
      ∀ (a : Fin D.d → ℂ) (τ : ℂ), V Z s (splitChart (oldPiece c) (isOpen_torusBand c)
          (disjoint_oldPiece_torusBand c) q) (splitDeriv (oldPiece c) (isOpen_torusBand c)
            (disjoint_oldPiece_torusBand c) q (a, τ)) =
        splitDeriv (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) q
          ((Z.1 s q.1 (J.1 s q.1 a) : Fin D.d → ℂ) - J.1 s q.1 (Z.1 s q.1 a), 0))
    (hlV : ∀ (Z : A.DirectionOf) (hm : MemLp (chartVelocity Φ (V Z) (stripForm u) (CR.rep ξ)) p
      (volume.restrict strip)), l (hm.toLp _) = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    {b : ℝ × ℝ → ModelSurface c} {x₀ y₀ : D.Generator}
    (hcol : ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ univ, (v q, b q) ∈ (splitChart (d := D.d) (oldPiece c)
        (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)).source ∧
      splitChart (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) (v q, b q) =
        stripForm u q ∧ χ (b q) = 1)
    (hsol : IsOpenStripSolution (fun s => J.1 (δ * s)) (fun q => v (δ * q.1, δ * q.2)) x₀.1 y₀.1)
    (hnc : ∃ q ∈ Ioo (0 : ℝ) δ ×ˢ univ, v q ≠ x₀.1) :
    ∃ q ∈ Ioo (0 : ℝ) δ ×ˢ univ, IsCarried Φ (CR.rep ξ) (stripForm u) l q (b q) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  have hColo : IsOpen (Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hCol : Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ) ⊆ openStrip :=
    prod_mono (Ioo_subset_Ioo_right hδ.2) Subset.rfl
  have huC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ (stripForm u) openStrip :=
    (IsOpenStripSolution.of_isHolomorphicDisk J'.2.1 hu.1 hu.2).smooth
  obtain ⟨U, hUo, ⟨z, hzU⟩, hUs, hU⟩ := exists_collarDirection J hδ hsol hnc
  have hsrc := fun q hq => (mem_splitChart_source (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c)).1 (hcol q hq).1
  have hband : ∀ e ∈ torusBand c, ∀ y : SymmetricProductSpace D.Surface D.d,
      (∀ a ∈ points y, a ∈ (oldPiece c).source) →
        e ∉ points (SymmetricProductSpace.map (oldPiece c) y) := fun e he y hy hm => by
    rw [points_map] at hm
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hm
    exact disjoint_left.1 (disjoint_oldPiece_torusBand c) ((oldPiece c).map_source (hy a ha)) he
  have hside : torusBand c ⊆ torusSide c := image_mono fun y hy h =>
    hy.2 (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have hz := hUs hzU
  obtain ⟨φ, ψ, K, O, v₁, b₁, h, hzO, hv₁, hb₁, -⟩ := exists_isSheetReading hc hAV hχ hχI hχ0 J huC
    (hCol hz) (x := SymmetricProductSpace.map (oldPiece c) (v z)) (e := b z) (hcol z hz).2.1
    (hband _ (hsrc z hz).2 _ (hsrc z hz).1) (hside (hsrc z hz).2)
  have hO := h.isReading.isOpen
  have hnhds : O ∩ U ∩ b₁ ⁻¹' torusBand c ∈ 𝓝 z :=
    inter_mem (inter_mem (hO.mem_nhds hzO) (hUo.mem_nhds hzU))
      ((h.continuousOn.2.continuousAt (hO.mem_nhds hzO)).preimage_mem_nhds
        ((isOpen_torusBand c).mem_nhds (by rw [hb₁]; exact (hsrc z hz).2)))
  have hsame : ∀ q ∈ O ∩ U ∩ b₁ ⁻¹' torusBand c,
      b₁ q = b q ∧ v₁ q = SymmetricProductSpace.map (oldPiece c) (v q) := fun q hq => by
    have hqC := hUs hq.1.2
    have h1 := congrArg points ((h.mem q hq.1.1).2.2.trans (hcol q hqC).2.1.symm)
    rw [splitChart_apply, points_appendPoint, points_appendPoint] at h1
    have h2 : b₁ q = b q := (Multiset.mem_cons.1 (h1 ▸ Multiset.mem_cons_self _ _)).resolve_right
      (hband _ hq.2 _ (hsrc q hqC).1)
    rw [h2] at h1
    exact ⟨h2, SymmetricProductSpace.ext ((Multiset.cons_inj_right _).1 h1)⟩
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  have hsub : ball z r ⊆ O := fun q hq => (hrO (ball_subset_closedBall hq)).1.1
  refine ⟨z, hz, ?_⟩
  rw [← hb₁, h.isCarried_iff hΦ hsec hzO]
  let w₁ : ℝ × ℝ → (Fin D.d → ℂ) × ℂ := fun q => (φ (v₁ q), ψ (b₁ q))
  have hK : ∀ q ∈ O, ContDiffAt ℝ ∞ K (q.1, w₁ q) := fun q hq =>
    h.isBlockChart.contDiffAt (h.isReading.subset hq).1
      ⟨φ.map_source (h.mem q hq).1, ψ.map_source (h.mem q hq).2.1⟩
  have hF : ContinuousOn (blockFrame Ψ (tupleOf φ ψ) w₁) O :=
    (h.isReading.contDiffOn_readingFrame hΦ hsec).continuousOn.clm_comp continuousOn_const
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    (hF.mono fun q hq => (hrO hq).1.1)
  -- the old points on the collar, through the splitting
  have hsymm : ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ), (splitChart (d := D.d) (oldPiece c)
      (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)).symm (stripForm u q) = (v q, b q) :=
    fun q hq => by
      rw [← (hcol q hq).2.1]
      exact (splitChart _ _ _).left_inv (hcol q hq).1
  have hvc : ContinuousOn v (Ioo (0 : ℝ) δ ×ˢ univ) := by
    refine ((((splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c)).continuousOn_symm.comp (huC.continuousOn.mono hCol)
        fun q hq => ?_).fst).congr fun q hq => (congrArg Prod.fst (hsymm q hq)).symm)
    rw [← (hcol q hq).2.1]
    exact (splitChart _ _ _).map_source (hcol q hq).1
  have hvel : ∀ (Z : A.DirectionOf), ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ),
      flatPath (V Z) q.1 (stripForm u q) (flatDeriv (stripForm u) q (0, 1)) =
        splitDeriv (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) (v q, b q)
          (flatPath Z.1 q.1 (v q) (flatPath J.1 q.1 (v q) (flatDeriv v q (0, 1))) -
            flatPath J.1 q.1 (v q) (flatPath Z.1 q.1 (v q) (flatDeriv v q (0, 1))), 0) := by
    intro Z q hq
    have htgt : stripForm u q ∈ (splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c)).target := by
      rw [← (hcol q hq).2.1]
      exact (splitChart _ _ _).map_source (hcol q hq).1
    have h1 := (mfderiv_eq_splitDeriv (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) hf hf' ((huC.contMDiffAt (isOpen_openStrip.mem_nhds
        (hCol hq))).mdifferentiableAt (by simp)) htgt).2.2 ((0, 1) : ℝ × ℝ)
    have h2 : (fun y => ((splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c)).symm (stripForm u y)).1) =ᶠ[𝓝 q] v :=
      eventually_of_mem (hColo.mem_nhds hq) fun y hy => congrArg Prod.fst (hsymm y hy)
    rw [hsymm q hq, h2.mfderiv_eq] at h1
    refine (congrArg (flatPath (V Z) q.1 (stripForm u q)) h1).trans ?_
    rw [← (hcol q hq).2.1]
    exact hV1 Z q.1 (Ioo_subset_Icc_self (hCol hq).1) (v q, b q) (hcol q hq).1 (hcol q hq).2.2 _ _
  have hpert : ∀ z' ∈ ball z r, ∀ v' : Fin D.d → ℂ,
      ∃ w : ℝ × ℝ → Fin D.d → ℂ, ContinuousAt w z' ∧ w z' = v' ∧ ∀ W ∈ 𝓝 z', ∃ ρ : ℝ × ℝ → ℝ,
        (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z' ∧ Continuous (fun q => ρ q • w q) ∧
        HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
        ∀ hm : MemLp (fun q => blockFrame Ψ (tupleOf φ ψ) w₁ q (ρ q • w q)) p
          (volume.restrict strip), l (hm.toLp _) = 0 := by
    intro z' hz' v'
    have hz'O := hrO (ball_subset_closedBall hz')
    have hz'C := hUs hz'O.1.2
    let ch := extChartAt 𝓘(ℝ, Fin D.d → ℂ) (v z')
    -- where the coordinates at the value serve
    let N : Set (ℝ × ℝ) := ball z r ∩ v ⁻¹' ch.source
    have hNo : IsOpen N := (hvc.mono fun q hq => hUs (hrO (ball_subset_closedBall hq)).1.2)
      |>.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source _)
    have hNO : ∀ q ∈ N, q ∈ O ∩ U ∩ b₁ ⁻¹' torusBand c := fun q hq =>
      hrO (ball_subset_closedBall hq.1)
    have hNm : ∀ q ∈ N, SymmetricProductSpace.map (oldPiece c) (v q) ∈ φ.source ∧
        b q ∈ ψ.source := fun q hq => by
      obtain ⟨h1, h2, -⟩ := h.mem q (hNO q hq).1.1
      rw [(hsame q (hNO q hq)).2] at h1
      rw [(hsame q (hNO q hq)).1] at h2
      exact ⟨h1, h2⟩
    have hz'N : z' ∈ N := ⟨hz', mem_extChartAt_source _⟩
    let Q : ℝ × ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun q =>
      fderiv ℝ (imageCoordinates (oldPiece c) φ (v z')) (ch (v q))
    have hQc : ContinuousOn Q N := fun q hq => by
      have h1 := contDiffAt_imageCoordinates (x₀ := v z') hf hf' h.isBlockChart.others_mem hq.2
        (hsrc q (hUs (hNO q hq).1.2)).1 (hNm q hq).1
      have h2 : ContinuousAt (fun q => ch (v q)) q :=
        (continuousAt_extChartAt' hq.2).comp (hvc.continuousAt (hColo.mem_nhds
          (hUs (hNO q hq).1.2)))
      exact (ContinuousAt.comp (f := fun q => ch (v q)) (h1.fderiv_right (m := 0)
        (by simp)).continuousAt h2).continuousWithinAt
    obtain ⟨a, ha⟩ := surjective_fderiv_imageCoordinates hf hf' h.isBlockChart hz'N.2
      (hcol z' hz'C).1 (hNm z' hz'N).1 (hNm z' hz'N).2 v'
    obtain ⟨w, hwc, hwz, hw⟩ := hU z' hz'O.1.2 a
    refine ⟨fun q => Q q (w q), (hQc.continuousAt (hNo.mem_nhds hz'N)).clm_apply hwc,
      (congrArg (Q z') hwz).trans ha, fun W' hW' => ?_⟩
    obtain ⟨Z, σ, hZ0, hσ0, hσz, hσc, hσs, hσt, hZ⟩ :=
      hw (W' ∩ N) (inter_mem hW' (hNo.mem_nhds hz'N))
    have heq : (fun q => σ q • Q q (w q)) = fun q => Q q (σ q • w q) :=
      funext fun q => (map_smul (Q q) _ _).symm
    obtain ⟨h1, h2⟩ := continuous_apply_of_tsupport hNo hQc hσc (hσt.trans inter_subset_right)
    refine ⟨σ, hσ0, hσz, heq ▸ h1, heq ▸ hσs.of_isClosed_subset (isClosed_tsupport _) h2,
      heq ▸ h2.trans (hσt.trans inter_subset_left), fun hm => ?_⟩
    have hae : (fun q => blockFrame Ψ (tupleOf φ ψ) w₁ q (σ q • Q q (w q)))
        =ᵐ[volume.restrict strip] chartVelocity Φ (V Z) (stripForm u) (CR.rep ξ) := by
      filter_upwards [ae_mem_openStrip] with q hq
      rw [← map_smul]
      show _ = (fibreDeriv Φ (q, CR.rep ξ q)).inverse
        (flatPath (V Z) q.1 (stripForm u q) (flatDeriv (stripForm u) q (0, 1)))
      by_cases hqN : q ∈ N
      · have hqC := hUs (hNO q hqN).1.2
        have h3 := flatDeriv_tupleOf_imageCoordinates hf hf' h.isBlockChart hqN.2 (hcol q hqC).1
          (hNm q hqN).1 (hNm q hqN).2 (σ q • w q)
        have h4 := h.isReading.fibreDeriv_readingFrame hΦ hsec (hNO q hqN).1.1
          (Q q (σ q • w q), 0)
        rw [(hsame q (hNO q hqN)).1, (hsame q (hNO q hqN)).2] at h4
        rw [hvel Z q hqC, hZ q hqC, ← map_smul, ← h3, ← h4, (hΦ.isInvertible _
          (hΦ.rep_mem_source hsec (openStrip_subset_strip hq))).inverse_apply_self]
        rfl
      · have h0 : σ q • w q = 0 := image_eq_zero_of_notMem_tsupport (f := fun q => σ q • w q)
          fun h => hqN (hσt h).2
        have h3 : flatPath (V Z) q.1 (stripForm u q) (flatDeriv (stripForm u) q (0, 1)) = 0 := by
          by_cases hqC : q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ)
          · rw [hvel Z q hqC, hZ q hqC, ← map_smul, h0, map_zero, Prod.mk_zero_zero, map_zero]
          · exact ContinuousLinearMap.ext_iff.1
              (hV0 Z q.1 (hZ0 q.1 fun hs => hqC ⟨hs, mem_univ _⟩) (stripForm u q)) _
        rw [h0, h3, map_zero, map_zero, map_zero]
    exact (congrArg l (MemLp.toLp_congr hm (hm.ae_eq hae) hae)).trans (hlV Z (hm.ae_eq hae))
  have hread := h.isReading
  rw [← hP] at hread hl
  obtain ⟨ha, ha2, hB⟩ := hread.block_coefficients hK
  exact killsBlock_of_bumps hp.le hp' isOpen_ball (convex_ball z r).isPreconnected (hF.mono hsub)
    (fun q hq => hC q (ball_subset_closedBall hq)) (ha.mono hsub) (fun q hq => ha2 q (hsub hq))
    (hB.mono hsub) (fun η hη hc hs hm => hread.block_eq_zero hp hp' hu hΦ hsec hl hK hη hc
      (hs.trans hsub) hm) ⟨ball z r, isOpen_ball, ⟨z, mem_ball_self hr⟩, Subset.rfl, hpert⟩
    (mem_ball_self hr)

end FurtherProofs.FloerNaturality

end
