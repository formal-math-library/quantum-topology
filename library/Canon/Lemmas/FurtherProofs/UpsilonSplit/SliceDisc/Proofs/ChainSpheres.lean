/-
The spheres of chains in the exterior of the thin tori.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Tube
import Canon.Lemmas.Knot.AlexanderOne.RimOrientation
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveData
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveRim

/-!
# Chain spheres in the exterior

A chain over the offset curves of compression data keeps away from the pushed surface and, when
the rims are thin enough, from their thin tori: at the radii of these tori it is off the Seifert
surface.  With its fibres shrunk it is a framed immersed sphere of the exterior.

## Main results

* `Knot.AlexanderOne.CutData.OffsetData.exists_rim_width`: the chain avoids thin rims.
* `Knot.AlexanderOne.CutData.exists_framedSphere`: the sphere in the exterior.
-/

open scoped Manifold ContDiff Topology
open Set Real Function Filter Metric TopManifold
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim rimDomain rimFun exterior)
open Knot.AlexanderOne.Chain (MovieChain)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : CutData K}

namespace OffsetData

variable (C : D.OffsetData)

/-- **A chain over the offset curves avoids the pushed surface and the thin rims.** -/
theorem exists_rim_width (Q : MovieChain)
    (label : Fin Q.pieces → Option (Fin D.genus ⊕ Fin D.genus)) (s : Fin Q.pieces → ℝ)
    (hs : ∀ p, s p ≠ 0 ∧ |s p| ≤ C.width) (hcurve : ∀ p, Q.curve p 0 = C.curve (label p))
    (hfield : ∀ p, Q.field p 0 = fun t => s p • D.normal (C.curve (label p) t))
    (hb : Q.slope < Q.base) (hfloor : Q.base + Q.slope / 2 < C.floor)
    (hlow : Q.base + Q.slope / 2 < 3 / 4 * (1 - D.level))
    (htop : ∀ p, 1 - D.level + D.rimScale / 4 < Q.base + Q.slope + Q.raise p ∧
      Q.base + Q.slope + Q.raise p < 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) (ρ : Fin D.genus → OpenPartialHomeomorph Coords
        (EuclideanSpace ℝ (Fin 4))), 0 < η → η ≤ η₀ →
      (Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus) →
      (∀ k, IsRim (ρ k) D.ballCompl) →
      (Pairwise fun i j => Disjoint (ρ i).target (ρ j).target) →
      (∀ k r t a u, 0 < r → ρ k (polarPoint r t, a, u) =
        (1 - D.level + D.rimScale * (r - 1)) •
          (stereoInv (D.band k (t, η * squash a) +
            (η * squash u) • D.normal (D.band k (t, η * squash a))) :
            EuclideanSpace ℝ (Fin 4))) →
      ∀ u, Q.depthMap (u, 0) ∈ {y ∈ D.ballCompl | 0 < Rim.height ρ y} := by
  have hrs0 := D.rimScale_pos
  have hrs1 : D.rimScale ≤ 1 - D.level := min_le_right _ _
  have hpos := Q.point_zero_snd_pos hb
  -- where the core is high it is an offset of a curve
  have hcase : ∀ u, Q.base + Q.slope / 2 < (Q.point (u, 0)).2 →
      ∃ (p : Fin Q.pieces) (a t : ℝ), |a| ≤ 1 ∧
        (Q.point (u, 0)).1 = C.curve (label p) t + (a * s p) • D.normal (C.curve (label p) t) ∧
        (Q.point (u, 0)).2 ≤ Q.base + Q.slope + Q.raise p ∧
        (a = 0 → (Q.point (u, 0)).2 = Q.base + Q.slope + Q.raise p) := fun u hu => by
    set c := Chain.levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) with hc
    have hc2 : 1 / 2 < c := by
      by_contra! h
      rw [Q.point_zero_snd_of_le h] at hu
      have := mul_le_mul_of_nonneg_left h Q.slope_pos.le
      rw [← hc] at hu
      linarith
    obtain ⟨p, hp⟩ := Q.exists_near (MovieChain.abs_coord_le u) (show -3 / 8 ≤ c by linarith)
    refine ⟨p, _, (toComplex (Chain.planePart (u : EuclideanSpace ℝ (Fin 3)))).arg, hp.le, ?_, ?_,
      fun ha => ?_⟩ <;> rw [Q.point_zero_of_near hp, ← hc]
    · simp only [Chain.branch_of_ge (show -1 / 8 ≤ c by linarith), hcurve, hfield, smul_smul]
    · have h1 : c ≤ 1 := cos_le_one _
      have := mul_le_mul_of_nonneg_left h1 Q.slope_pos.le
      have := mul_le_mul_of_nonneg_left (smoothTransition.le_one (2 * c - 1)) (Q.raise_nonneg p)
      simp only [Chain.height]
      linarith
    · have hc1 : c = 1 := by
        rw [hc, Chain.levelTime, show Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) = 2 * (p : ℕ) by
          simpa [sub_eq_zero] using ha]
        rw [show π * (2 * ((p : ℕ) : ℝ)) = ((p : ℕ) : ℝ) * (2 * π) by ring,
          cos_nat_mul_two_pi]
      norm_num [hc1, Chain.height, smoothTransition.one_of_one_le]
  have hoff : ∀ (p : Fin Q.pieces) (a t : ℝ), |a| ≤ 1 → a ≠ 0 →
      C.curve (label p) t + (a * s p) • D.normal (C.curve (label p) t) ∉ D.surface :=
    fun p a t ha ha0 => C.offset_notMem _ _ _
      (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hs p).2)
      (mul_ne_zero ha0 (hs p).1)
  -- at the radii of the tori it is off the surface
  set S := {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    (Q.point (u, 0)).2 ∈ Icc (1 - D.level - D.rimScale / 4) (1 - D.level + D.rimScale / 4)}
  have hcont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Q.point (u, 0) :=
    Q.contMDiff_point.continuous.comp (continuous_id.prodMk continuous_const)
  have hnot : ∀ u ∈ S, (Q.point (u, 0)).1 ∉ D.surface := fun u hu hF => by
    obtain ⟨p, a, t, ha, hx, -, hat⟩ := hcase u (by linarith [hu.1])
    rw [hx] at hF
    by_cases ha0 : a = 0
    · linarith [hat ha0, (htop p).1, hu.2]
    · exact hoff p a t ha ha0 hF
  have hne : D.surface.Nonempty := ⟨_, (C.mem none 0).1⟩
  obtain ⟨d, hd, hdS⟩ := (isClosed_Icc.preimage (continuous_snd.comp hcont)).isCompact
    |>.exists_forall_le' (f := fun u => infDist (Q.point (u, 0)).1 D.surface)
    ((continuous_infDist_pt _).comp (continuous_fst.comp hcont)).continuousOn
    fun u hu => ((D.isSeifert.isCompact.isClosed.notMem_iff_infDist_pos hne).1 (hnot u hu))
  refine ⟨d, hd, fun η ρ hη hηd hηw hρ hdρ hform u => ?_⟩
  have hh := hpos u
  have hlt1 : (Q.point (u, 0)).2 < 1 := by
    rcases le_or_gt (Q.point (u, 0)).2 (Q.base + Q.slope / 2) with h | h
    · linarith [C.floor_le, D.level_pos]
    · obtain ⟨p, a, t, -, -, hle, -⟩ := hcase u h
      linarith [(htop p).2]
  have hball : Q.depthMap (u, 0) ∈ D.ballCompl := by
    refine ⟨mem_ball_zero_iff.2 ?_, fun hp => ?_⟩
    · show ‖depthPoint _‖ < 1
      rwa [norm_depthPoint hh.le]
    obtain ⟨hF, hr⟩ := (D.depthPoint_mem_pushed_iff (x := (Q.point (u, 0)).1) hh).1 hp
    rcases le_or_gt (Q.point (u, 0)).2 (Q.base + Q.slope / 2) with h | h
    · obtain ⟨y, hy, hye⟩ := hp
      have := C.floor_le_norm y hy
      rw [hye, show Q.depthMap (u, 0) = depthPoint (Q.point (u, 0)) from rfl,
        norm_depthPoint hh.le] at this
      linarith
    · obtain ⟨p, a, t, ha, hx, -, hat⟩ := hcase u h
      rw [hx] at hF hr
      by_cases ha0 : a = 0
      · rw [ha0, zero_mul, zero_smul, add_zero, C.depth_eq] at hr
        linarith [hat ha0, (htop p).1]
      · exact hoff p a t ha ha0 hF
  refine ⟨hball, ?_⟩
  rw [Rim.height]
  split_ifs with h
  · refine Rim.clip_pos (lt_of_not_ge fun hle => ?_)
    set k := h.choose
    set q := (ρ k).symm (Q.depthMap (u, 0)) with hq
    have hqd : q ∈ rimDomain := (hρ k).source_eq ▸ (ρ k).map_target h.choose_spec
    obtain ⟨h12, -⟩ := hqd
    have hne0 : q.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h12; linarith
    have hr14 : |‖q.1‖ - 1| ≤ 1 / 4 := by
      have := expNegInvGlue.nonneg (q.2.1 ^ 2 + q.2.2 ^ 2 - 1)
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      simp only [rimFun] at hle
      linarith
    obtain ⟨hr1, hr2⟩ := abs_le.1 hr14
    have he := (ρ k).right_inv h.choose_spec
    rw [← hq, show q = (polarPoint ‖q.1‖ (toComplex q.1).arg, q.2.1, q.2.2) by
      rw [Chain.exists_polarPoint_eq hne0], hform _ _ _ _ _ (by linarith)] at he
    set x := D.band k ((toComplex q.1).arg, η * squash q.2.1)
    have hR : 0 < 1 - D.level + D.rimScale * (‖q.1‖ - 1) := by nlinarith
    obtain ⟨hx, hr⟩ := Prod.ext_iff.1 (Chain.eq_of_depthPoint_eq
      (q := (x + (η * squash q.2.2) • D.normal x, 1 - D.level + D.rimScale * (‖q.1‖ - 1)))
      (q' := Q.point (u, 0)) hR hh he)
    have huS : u ∈ S := by
      show (Q.point (u, 0)).2 ∈ Icc _ _
      rw [← hr]
      constructor <;> nlinarith
    have hsq : ∀ z, |η * squash z| < η := fun z => by
      rw [abs_mul, abs_of_pos hη]
      exact mul_lt_of_lt_one_right hη (abs_squash_lt z)
    have hxF : x ∈ D.surface := by
      show D.band k _ ∈ D.surface
      rw [(D.band_spec k _ _ ((hsq q.2.1).trans_le (hηw k))).1]
      exact Subtype.coe_prop _
    have hdist : dist (x + (η * squash q.2.2) • D.normal x) x < η := by
      obtain ⟨-, -, -, -, hunit, -⟩ := D.isOriented
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hunit x hxF, mul_one, Real.norm_eq_abs]
      exact hsq _
    have := (hdS u huS).trans (infDist_le_dist_of_mem hxF)
    rw [← hx] at this
    linarith
  · exact one_pos

end OffsetData

variable {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

/-- **The sphere in the exterior.**  A chain that lies in the interior of the exterior, with at most
two points of the core over each point and nonzero signs at its double points, is a framed
immersed sphere of the exterior when the fibres are shrunk. -/
theorem exists_framedSphere (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target) (Q : MovieChain)
    (hb : Q.slope < Q.base) (hcore : ∀ u, Q.depthMap (u, 0) ∈ {y ∈ D.ballCompl | 0 < Rim.height ρ y})
    (henc : ∀ y, {u | Q.depthMap (u, 0) = y}.encard ≤ 2)
    (hsign : ∀ u u', u ≠ u' → Q.depthMap (u, 0) = Q.depthMap (u', 0) →
      Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        (Manifold.Orientation.euclidean 4) (fun w => Q.depthMap (w, 0))
        (fun w => Q.depthMap (w, 0)) u u' ≠ 0) :
    letI := Rim.exteriorCharts hρ hd D.isOpen_ballCompl
    haveI := Manifold.SubdomainChart.isManifold
      (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
    ∃ (g : Manifold.FramedImmersedSphere (exterior D.ballCompl ρ))
      (β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ β ∧ β 0 = 0 ∧ Injective β ∧
        ∀ u v, (g.toFun (u, v) : EuclideanSpace ℝ (Fin 4)) = Q.depthMap (u, β v) := by
  have hK := Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl
  let _ := Rim.exteriorCharts hρ hd D.isOpen_ballCompl
  have := Manifold.SubdomainChart.isManifold hK
  have := Rim.isManifold_one_exterior hρ hd D.isOpen_ballCompl
  obtain ⟨β, hβ, hβ0, hβi, htube⟩ := Q.exists_tube hb
    (D.isOpen_ballCompl.inter (isOpen_lt continuous_const (Rim.contDiff_height hρ hd).continuous))
    hcore
  set F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      exterior D.ballCompl ρ :=
    fun q => ⟨Q.depthMap (q.1, β q.2), (htube q.1 q.2).1.1, (htube q.1 q.2).1.2.le⟩
  have hFs : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (Subtype.val ∘ F) :=
    Q.contMDiff_depthMap.comp (contMDiff_fst.prodMk (hβ.contMDiff.comp contMDiff_snd))
  have hF : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F := contMDiffOn_univ.1 fun q _ =>
    Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val hK (hFs q).contMDiffWithinAt
  have hval : ∀ z, MDifferentiableAt (𝓡∂ 4) (𝓡 4)
      (Subtype.val : exterior D.ballCompl ρ → EuclideanSpace ℝ (Fin 4)) z := fun z =>
    (Manifold.SubdomainChart.contMDiff_val hK z).mdifferentiableAt (by simp)
  let g : Manifold.FramedImmersedSphere (exterior D.ballCompl ρ) :=
    { toFun := F
      contMDiff := hF
      bijective_mfderiv := fun q => by
        have h2 := (htube q.1 q.2).2
        rw [show (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
          Q.depthMap (p.1, β p.2)) = Subtype.val ∘ F from rfl] at h2
        erw [mfderiv_comp q (hval (F q)) ((hF q).mdifferentiableAt (by simp))] at h2
        exact (Bijective.of_comp_iff' (Manifold.SubdomainChart.bijective_mfderiv_val hK (F q)) _).1
          h2
      mem_interior := fun q => by
        rw [← ModelWithCorners.compl_boundary]
        erw [Rim.boundary_exterior hρ hd D.isOpen_ballCompl]
        exact fun h => (htube q.1 q.2).1.2.ne' h
      doublePoints := by
        have hzero : ∀ u, (F (u, 0) : EuclideanSpace ℝ (Fin 4)) = Q.depthMap (u, 0) := fun u => by
          simp [F, hβ0]
        refine ⟨fun p => le_trans (encard_le_encard fun u hu => ?_) (henc p), ?_⟩
        · exact (hzero u).symm.trans (congrArg Subtype.val hu.2)
        intro u _ u' _ hne he
        have hf : ∀ w, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun w => F (w, 0)) w := fun w =>
          (hF.comp (contMDiff_id.prodMk contMDiff_const) w).mdifferentiableAt (by simp)
        have hs := hsign u u' hne (by rw [← hzero, ← hzero]; exact congrArg Subtype.val he)
        rw [show (fun w => Q.depthMap (w, 0)) = Subtype.val ∘ fun w => F (w, 0) from
          funext fun w => (hzero w).symm, ← Rim.intersectionSign_exteriorOrientation hρ hd
            D.isOpen_ballCompl (hf u) (hf u')] at hs
        exact ((Manifold.intersectionSign_ne_zero_iff).1 hs).2.2 }
  exact ⟨g, β, hβ, hβ0, hβi, fun _ _ => rfl⟩

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
