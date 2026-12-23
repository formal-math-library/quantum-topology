/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsPatch
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Surface.PuncturedBoundary

/-!
# Moving an upward framed end of a web in a chart at the wall

Near an end on a wall an edge with upward framing is given by its coordinates in a chart of the
surface.  It can be moved along straight segments to other coordinates with the same value of a
linear form that increases along the edge.

## Main definitions

* `FurtherTheorems.SLnInjective.upTangent`, `upAt`: the upward framing.
* `FurtherTheorems.SLnInjective.wallAt`, `wallRegion`: points from coordinates.

## Main results

* `FurtherTheorems.SLnInjective.exists_isotopic_interpolate`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture FurtherTheory.CornerGeneration

variable {S : Type*} [TopologicalSpace S] (ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2))

/-- The coordinates of points over the domain of the chart `ch`. -/
def wallRegion : Set ModelVec :=
  {q | 0 ≤ q.1 0 ∧ (𝓡∂ 2).symm q.1 ∈ ch.target}

/-- The point with the coordinates `q` in the chart `ch` and in height. -/
def wallAt (q : ModelVec) : S × ℝ :=
  (ch.symm ((𝓡∂ 2).symm q.1), q.2)

/-- The coordinates of a point. -/
def wallCoord (p : S × ℝ) : ModelVec :=
  ((ch p.1).1, p.2)

variable {ch}

/-- The coordinates of the point with given coordinates. -/
theorem wallCoord_wallAt {q : ModelVec} (hq : q ∈ wallRegion ch) :
    wallCoord ch (wallAt ch q) = q := by
  refine Prod.ext ?_ rfl
  show (ch (ch.symm ((𝓡∂ 2).symm q.1))).1 = q.1
  rw [ch.right_inv hq.2]
  exact congrArg Prod.fst (coe_modelPoint hq.1)

/-- A point over the domain of the chart is the one with its coordinates. -/
theorem wallAt_wallCoord {p : S × ℝ} (hp : p.1 ∈ ch.source) : wallAt ch (wallCoord ch p) = p := by
  refine Prod.ext ?_ rfl
  show ch.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (ch p.1))) = p.1
  rw [(𝓡∂ 2).left_inv, ch.left_inv hp]

/-- The coordinates of a point over the domain of the chart lie in the region. -/
theorem wallCoord_mem {p : S × ℝ} (hp : p.1 ∈ ch.source) : wallCoord ch p ∈ wallRegion ch := by
  refine ⟨(ch p.1).2, ?_⟩
  show (𝓡∂ 2).symm ((𝓡∂ 2) (ch p.1)) ∈ ch.target
  rw [(𝓡∂ 2).left_inv]
  exact ch.map_source hp

/-- The points with coordinates in the region lie over the domain of the chart. -/
theorem wallAt_mem {q : ModelVec} (hq : q ∈ wallRegion ch) : (wallAt ch q).1 ∈ ch.source :=
  ch.map_target hq.2

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The upward unit vector at a point of the thickened surface. -/
def upTangent (p : S × ℝ) : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p :=
  ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))

/-- A point of the thickened surface with upward framing. -/
def upAt (p : S × ℝ) : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  ⟨p, upTangent p⟩

/-- The points of the walls have first coordinate zero. -/
theorem wallAt_mem_boundary_iff {q : ModelVec} (hq : q ∈ wallRegion ch) :
    (wallAt ch q).1 ∈ (𝓡∂ 2).boundary S ↔ q.1 0 = 0 := by
  rw [Surface.mem_boundary_iff_chart ch (wallAt_mem hq)]
  have h1 : (ch (wallAt ch q).1).1 = q.1 := congrArg Prod.fst (wallCoord_wallAt hq)
  rw [h1]

/-- The points with positive first coordinate lie over the interior. -/
theorem wallAt_mem_interior {q : ModelVec} (hq : q ∈ wallRegion ch) (h0 : 0 < q.1 0) :
    (wallAt ch q).1 ∈ (𝓡∂ 2).interior S := by
  rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, wallAt_mem_boundary_iff hq]
  exact h0.ne'

/-- Points depend smoothly on their coordinates. -/
theorem contMDiffOn_wallAt (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Γ : Z → ModelVec} {s : Set Z}
    (hΓ : ContDiffOn ℝ ∞ Γ s) (hm : MapsTo Γ s (wallRegion ch)) :
    ContMDiffOn 𝓘(ℝ, Z) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun z => wallAt ch (Γ z)) s := by
  refine ContMDiffOn.prodMk ?_ hΓ.snd.contMDiffOn
  refine hch.comp (((𝓡∂ 2).contMDiffOn_symm).comp hΓ.fst.contMDiffOn fun z hz => ?_) fun z hz =>
    (hm hz).2
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (hm hz).1

/-- The upward field is continuous. -/
theorem continuous_upAt [IsManifold (𝓡∂ 2) ∞ S] : Continuous (upAt (S := S)) :=
  continuous_verticalField

/-- A curve along which a linear form of the coordinates of the surface increases is nowhere
vertical. -/
theorem linearIndependent_upAt [IsManifold (𝓡∂ 2) ∞ S]
    (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source)
    (hch' : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) {Γ : ℝ → ModelVec} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hΓ : ContDiffOn ℝ ∞ Γ s) (hm : MapsTo Γ s (wallRegion ch)) {t : ℝ}
    (ht : t ∈ s) {β d : ℝ} (hd : HasDerivWithinAt (fun t => (Γ t).1 0 + β * (Γ t).1 1) d s t)
    (hd0 : d ≠ 0) :
    LinearIndependent ℝ ![curveVelocity (fun t => upAt (wallAt ch (Γ t))) s t,
      (upAt (wallAt ch (Γ t))).2] := by
  have hsm := contMDiffOn_wallAt hch' hΓ hm
  set σ : ℝ → S := fun t => (wallAt ch (Γ t)).1 with hσ
  have hσd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) σ s t :=
    ((contMDiff_fst.comp_contMDiffOn hsm) t ht).mdifferentiableWithinAt (by simp)
  -- the linear form on the surface
  set f : S → ℝ := fun z => (ch z).1 0 + β * (ch z).1 1 with hf
  have hfd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f (σ t) := by
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ ch (σ t) :=
      (hch _ (wallAt_mem (hm ht))).contMDiffAt (ch.open_source.mem_nhds (wallAt_mem (hm ht)))
    have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun z : EuclideanHalfSpace 2 => z.1) := (𝓡∂ 2).contMDiff
    have h3 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 + β * x 1 := by fun_prop
    exact ((h3.contMDiff.comp h2).contMDiffAt.comp (σ t) h1).mdifferentiableAt (by simp)
  set v : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity (fun t => upAt (wallAt ch (Γ t))) s t
    with hv
  have hv1 : v.1 = mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) σ s t (1 : ℝ) := by
    have h1 := mfderiv_comp_mfderivWithin t (g := Prod.fst) (mdifferentiableAt_fst
      (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (x := wallAt ch (Γ t)))
      ((hsm t ht).mdifferentiableWithinAt (by simp)) (hs t ht).uniqueMDiffWithinAt
    rw [mfderiv_fst] at h1
    exact (congr($h1 (1 : ℝ))).symm
  have hne : v.1 ≠ 0 := by
    intro h0
    have h1 := mfderiv_comp_mfderivWithin t hfd hσd (hs t ht).uniqueMDiffWithinAt
    have h2 : HasDerivWithinAt (f ∘ σ) d s t := by
      have h3 : ∀ r ∈ s, (f ∘ σ) r = (Γ r).1 0 + β * (Γ r).1 1 := fun r hr => by
        have h4 : (ch (σ r)).1 = (Γ r).1 := congrArg Prod.fst (wallCoord_wallAt (hm hr))
        simp only [hf, Function.comp_apply, h4]
      exact hd.congr h3 (h3 t ht)
    rw [mfderivWithin_eq_fderivWithin] at h1
    have h3 := congr($h1 (1 : ℝ))
    have h4 : fderivWithin ℝ (f ∘ σ) s t (1 : ℝ) = d := by
      rw [← h2.derivWithin (hs t ht)]
      rfl
    have h5 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (σ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) σ s t (1 : ℝ)) = 0 := by
      rw [← hv1, h0]
      exact map_zero _
    exact hd0 (h4.symm.trans (h3.trans h5))
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h1 : x • v + y • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 := hxy
  have h2 : x • v.1 + y • (0 : EuclideanSpace ℝ (Fin 2)) = 0 := congrArg Prod.fst h1
  have h3 : x • v.2 + y • (1 : ℝ) = 0 := congrArg Prod.snd h1
  rw [smul_zero, add_zero] at h2
  have hx : x = 0 := (smul_eq_zero.1 h2).resolve_right hne
  subst hx
  exact ⟨rfl, by simpa using h3⟩

/-- The weight of the new coordinates in the interpolation, at the parameter `u` and the distance
`x` from the end. -/
def endWeight (R u x : ℝ) : ℝ :=
  Real.smoothTransition u * Real.smoothTransition (2 - 2 / R * x)

/-- The weight is between `0` and `1`. -/
theorem endWeight_mem (R u x : ℝ) : endWeight R u x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The weight vanishes from the distance `R` on. -/
theorem endWeight_of_le {R : ℝ} (hR : 0 < R) (u : ℝ) {x : ℝ} (hx : R ≤ x) :
    endWeight R u x = 0 := by
  have h1 : 2 / R * R ≤ 2 / R * x := by gcongr
  have h2 : 2 / R * R = 2 := by field_simp
  rw [endWeight, Real.smoothTransition.zero_of_nonpos (x := 2 - 2 / R * x) (by linarith), mul_zero]

/-- The weight vanishes at the beginning. -/
theorem endWeight_zero (R x : ℝ) : endWeight R 0 x = 0 := by
  rw [endWeight, Real.smoothTransition.zero, zero_mul]

/-- The weight is `1` in the end up to the distance `R / 2`. -/
theorem endWeight_one {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x ≤ R / 2) : endWeight R 1 x = 1 := by
  have h1 : 2 / R * x ≤ 2 / R * (R / 2) := by gcongr
  have h2 : 2 / R * (R / 2) = 1 := by field_simp
  rw [endWeight, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le (by linarith),
    mul_one]

variable [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {j₀ : Fin nE} {b : Bool} {ρ R : ℝ} {N : Set (S × ℝ)}

/-- A function that increases from an end on is strictly monotone up to the direction of time. -/
theorem strictMonoOn_endSign_mul {f d : ℝ → ℝ} (hρ : ρ ≤ 1)
    (hf : ∀ t ∈ endTimes b ρ, HasDerivWithinAt f (d t) (endTimes b ρ) t ∧ 0 < endSign b * d t) :
    StrictMonoOn (fun t => endSign b * f t) (endTimes b ρ) := by
  refine strictMonoOn_of_deriv_pos ?_ (fun t ht =>
    ((hf t ht).1.const_mul (endSign b)).continuousWithinAt) fun t ht => ?_
  · rw [endTimes_eq hρ]
    cases b
    exacts [convex_Ico 0 ρ, convex_Ioc _ 1]
  · rw [(((hf t (interior_subset ht)).1.const_mul (endSign b)).hasDerivAt
      (mem_interior_iff_mem_nhds.1 ht)).deriv]
    exact (hf t (interior_subset ht)).2

/-- **Moving an upward framed end in a chart at the wall.**  The edge `j₀` has near its end `b` the
coordinates `γ` and upward framing, and a linear form increases along it.  It is moved along
straight segments to the coordinates `γ'`, on which the linear form has the same values. -/
theorem exists_isotopic_interpolate (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source)
    (hch' : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) {W : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hW : IsDrawing W c e s) (hρ : ρ < 1) (hR : 0 < R) (hRρ : R < ρ)
    (hcirc : ∀ i t, (c i t).proj ∉ N)
    (honly : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ N → j = j₀ ∧ depth b t < ρ)
    {γ γ' : ℝ → ModelVec} (hγ : ContDiffOn ℝ ∞ γ (endTimes b ρ))
    (hγ' : ContDiffOn ℝ ∞ γ' (endTimes b ρ)) (hγm : MapsTo γ (endTimes b ρ) (wallRegion ch))
    (he : ∀ t ∈ endTimes b ρ, e j₀ t = upAt (wallAt ch (γ t)))
    (hseg : ∀ t ∈ endTimes b ρ, depth b t ≤ R → ∀ w ∈ Icc (0 : ℝ) 1,
      γ t + w • (γ' t - γ t) ∈ wallRegion ch ∧ wallAt ch (γ t + w • (γ' t - γ t)) ∈ N)
    (hpos : ∀ t ∈ endTimes b ρ, 0 < depth b t → 0 < (γ t).1 0 ∧ 0 < (γ' t).1 0)
    (hend : (γ (endTime b)).1 0 = 0 ∧ (γ' (endTime b)).1 0 = 0) {β : ℝ} {d : ℝ → ℝ}
    (hd : ∀ t ∈ endTimes b ρ, HasDerivWithinAt (fun t => (γ t).1 0 + β * (γ t).1 1) (d t)
      (endTimes b ρ) t ∧ 0 < endSign b * d t)
    (hl : ∀ t ∈ endTimes b ρ, (γ' t).1 0 + β * (γ' t).1 1 = (γ t).1 0 + β * (γ t).1 1)
    (hheight : ∀ w ∈ Icc (0 : ℝ) 1, ∀ y, y ≠ (j₀, b) →
      (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e y).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S)
          (wallAt ch (γ (endTime b) + w • (γ' (endTime b) - γ (endTime b)))).1 →
      (endFrame e y).proj.2 ≠ (γ (endTime b) + w • (γ' (endTime b) - γ (endTime b))).2) :
    ∃ (g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (W' : FramedWeb (𝓡∂ 2) S n),
      IsDrawing W' c (update e j₀ g) s ∧ W.Isotopic W' ∧
        (∀ t ∈ endTimes b (R / 2), g t = upAt (wallAt ch (γ' t))) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, R ≤ depth b t → g t = e j₀ t) ∧ W'.vertices = W.vertices ∧
        W'.frames \ pairsOver N = W.frames \ pairsOver N := by
  set Γ : ℝ → ℝ → ModelVec := fun u t => γ t + endWeight R u (depth b t) • (γ' t - γ t) with hΓ
  have hs : UniqueDiffOn ℝ (endTimes b ρ) := uniqueDiffOn_endTimes hρ.le
  have hb : endTime b ∈ endTimes b ρ :=
    ⟨endTime_mem_Icc b, by show depth b (endTime b) < ρ; rw [depth_endTime]; exact hR.trans hRρ⟩
  have hout : ∀ u, ∀ t, R ≤ depth b t → Γ u t = γ t := fun u t h1 => by
    simp only [hΓ, endWeight_of_le hR u h1, zero_smul, add_zero]
  have hm : ∀ u, MapsTo (Γ u) (endTimes b ρ) (wallRegion ch) := fun u t ht => by
    rcases le_total (depth b t) R with h1 | h1
    · exact (hseg t ht h1 _ (endWeight_mem R u _)).1
    · rw [hout u t h1]
      exact hγm ht
  have hΓc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Γ z.1 z.2) (univ ×ˢ endTimes b ρ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => γ z.2) (univ ×ˢ endTimes b ρ) :=
      hγ.comp contDiff_snd.contDiffOn fun z hz => hz.2
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => γ' z.2) (univ ×ˢ endTimes b ρ) :=
      hγ'.comp contDiff_snd.contDiffOn fun z hz => hz.2
    have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => endWeight R z.1 (depth b z.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul ((contDiff_depth b).comp contDiff_snd))))
    exact h1.add (h3.contDiffOn.smul (h2.sub h1))
  have hΓu : ∀ u, ContDiffOn ℝ ∞ (Γ u) (endTimes b ρ) := fun u =>
    hΓc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨trivial, ht⟩
  have hlΓ : ∀ u, ∀ t ∈ endTimes b ρ,
      (Γ u t).1 0 + β * (Γ u t).1 1 = (γ t).1 0 + β * (γ t).1 1 := fun u t ht => by
    have h1 := hl t ht
    simp only [hΓ, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    linear_combination endWeight R u (depth b t) * h1
  have hx0 : ∀ u, ∀ t ∈ endTimes b ρ, 0 < depth b t → 0 < (Γ u t).1 0 := fun u t ht h1 => by
    obtain ⟨h2, h3⟩ := hpos t ht h1
    obtain ⟨h4, h5⟩ := endWeight_mem R u (depth b t)
    have h6 : (Γ u t).1 0 = (1 - endWeight R u (depth b t)) * (γ t).1 0 +
        endWeight R u (depth b t) * (γ' t).1 0 := by
      simp only [hΓ, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      ring
    rw [h6]
    rcases eq_or_lt_of_le h4 with h7 | h7
    · rw [← h7]
      simpa using h2
    · have h8 := mul_pos h7 h3
      have h9 := mul_nonneg (sub_nonneg.2 h5) h2.le
      linarith
  have hxb : ∀ u, (Γ u (endTime b)).1 0 = 0 := fun u => by
    simp only [hΓ, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, hend.1, hend.2, sub_self, mul_zero, add_zero]
  have hmono := strictMonoOn_endSign_mul hρ.le hd
  have hF : IsWallFamily c e j₀ b ρ R N fun u t => upAt (wallAt ch (Γ u t)) := by
    refine ⟨hρ, hR, hRρ, hcirc, honly, contMDiffOn_wallAt hch' hΓc fun z hz => hm z.1 hz.2,
      continuous_upAt.comp_continuousOn (contMDiffOn_wallAt hch' hΓc fun z hz =>
        hm z.1 hz.2).continuousOn, fun u t ht => ?_, fun t ht => ?_, fun u t ht h1 => ?_,
      fun u t ht h1 => (hseg t ht h1 _ (endWeight_mem R u _)).2, fun u t ht t' ht' heq => ?_,
      fun u t ht h1 => wallAt_mem_interior (hm u ht) (hx0 u t ht h1), fun u =>
        (wallAt_mem_boundary_iff (hm u hb)).2 (hxb u), fun u => ⟨1, one_pos, rfl⟩,
      fun u y hy hyb hc => ?_⟩
    · refine linearIndependent_upAt hch hch' hs (hΓu u) (hm u) ht (β := β)
        ((hd t ht).1.congr (hlΓ u) (hlΓ u t ht)) fun h0 => ?_
      have h1 := (hd t ht).2
      rw [h0, mul_zero] at h1
      exact h1.ne rfl
    · rw [he t ht]
      simp only [hΓ, endWeight_zero, zero_smul, add_zero]
    · rw [he t ht, hout u t h1]
    · have h1 : Γ u t = Γ u t' := by
        rw [← wallCoord_wallAt (hm u ht), ← wallCoord_wallAt (hm u ht')]
        exact congrArg _ heq
      refine hmono.injOn ht ht' ?_
      beta_reduce
      rw [← hlΓ u t ht, ← hlΓ u t' ht', h1]
    · exact hheight _ (endWeight_mem R u _) y hy hyb hc
  have hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S := by
    have h1 := hF.boundary 0
    beta_reduce at h1
    have h2 := hF.zero _ hb
    rw [show endFrame e (j₀, b) = e j₀ (endTime b) from rfl, ← h2]
    exact h1
  obtain ⟨g, W', hW', hiso, hg, hg', hv, hfr⟩ := hF.exists_isotopic hW hx
  refine ⟨g, W', hW', hiso, fun t ht => ?_, hg', hv, hfr⟩
  have ht' : t ∈ endTimes b ρ := ⟨ht.1, (show depth b t < R / 2 from ht.2).trans (by linarith)⟩
  rw [hg ht']
  simp only [hΓ, endWeight_one hR (le_of_lt (show depth b t < R / 2 from ht.2)), one_smul,
    add_sub_cancel]

end FurtherTheorems.SLnInjective
