/-
Two trefoils of the 3-sphere in disjoint caps, with the surgeries on each of them.
-/
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.DehnSurgery.FarTrefoil
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Manifold.AxisBoost
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold3.LinkingClassSymm
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree
import Canon.Clasper.YSurgery

/-!
# A split pair of trefoils

The trefoil `T(2, 3)` on the Clifford torus and its image under the boost by `49 / 50` along the
first axis lie in the disjoint regions `|x₀| < 3/4` and `x₀ > 3/4` of the 3-sphere.  They form
an algebraically split link, in solid tori with the framing `1`, and the surgery along either of
them gives a manifold which is not simply connected.

## Main definitions and results

* `FurtherTheory.SplitTrefoilPair.pair`, `FurtherTheory.SplitTrefoilPair.pairTube`.
* `FurtherTheory.SplitTrefoilPair.isAlgebraicallySplit_pair`,
  `FurtherTheory.SplitTrefoilPair.hasUnitFraming_pairTube`.
* `FurtherTheory.SplitTrefoilPair.not_simplyConnectedSpace_of_singleton`.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace FurtherTheory

namespace SplitTrefoilPair

open Knot.TorusKnotTube DehnSurgery

/-- The unit sphere of `ℝ⁴`. -/
private abbrev Sphere3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Surgery along the image of a tube under an orientation-preserving diffeomorphism of the
3-sphere gives the same oriented manifold. -/
theorem isOrientedDehnSurgery_mapDiffeo {n : ℕ} {L : Knot.Link (𝓡 3) Sphere3 n}
    {T : Knot.Tube L}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I' : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I' ∞ M] {oM : Manifold.Orientation I' M} {p q : Fin n → ℤ}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM)
    {Φ : Sphere3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Sphere3}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.mapDiffeo Φ) p q oM := by
  obtain ⟨hM, hT, e, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue⟩ := hs
  set c := L.mapDiffeoComplementHomeomorph Φ
  have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ c := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact Φ.symm.contMDiff.comp contMDiff_subtype_val
  have hc : ((Manifold.sphereOrientation 3).restrictOpens
      (L.mapDiffeo Φ).complement).Preserves oU c := by
    have h1 : ((Manifold.sphereOrientation 3).restrictOpens
        (L.mapDiffeo Φ).complement).Preserves (Manifold.sphereOrientation 3)
        (Subtype.val ∘ c) := fun x =>
      Manifold.Orientation.PreservesAt.comp (g := Φ.symm) (f := Subtype.val)
        (hΦ.diffeomorph_symm _) (Manifold.Orientation.restrictOpens_preserves _ _ x)
        (Φ.symm.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have h2 := Manifold.Orientation.Preserves.of_subtype_val_comp
      (hcs.mdifferentiable (by simp)) h1
    have h3 : (Manifold.sphereOrientation 3).restrictOpens L.complement = oU :=
      Manifold.Orientation.Preserves.eq_left (Manifold.Orientation.restrictOpens_preserves _ _) hoU
    rwa [h3] at h2
  refine ⟨hM, hT.mapDiffeo hΦ, e ∘ c, h, r, s, he.comp c.isOpenEmbedding, hes.comp hcs,
    ⟨_, Manifold.Orientation.restrictOpens_preserves _ _, fun x => ?_⟩, hhs, hho, ?_, hdet,
    fun i y t u θ hy => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (g := e) (f := c) (hoe _) (hc x)
      (hes.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))
  · rw [c.surjective.range_comp e]
    exact hcov
  · change e (c y) = _
    refine hglue i (c y) t u θ ?_
    change Φ.symm (y : Sphere3) = _
    rw [hy, Knot.Tube.mapDiffeo_apply, Φ.symm_apply_apply]

/-- The boost by `49 / 50` along the first axis. -/
def shift : Sphere3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Sphere3 :=
  Manifold.axisBoost (h := 49 / 50) (by norm_num)

/-- The boost preserves the orientation. -/
theorem preserves_shift :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) shift :=
  Manifold.preserves_axisBoost _

/-- The tube of the trefoil with the framing `1`. -/
abbrev trefoilTube : Knot.Tube (Knot.torusKnot 2 3 gcd_two_three) :=
  tube 2 3 gcd_two_three (-5)

/-- The tube of the trefoil lies in the band `|x₀| < 3 / 4`. -/
theorem abs_trefoilTube_apply_zero_lt (x : ℝ × ℂ) :
    |(trefoilTube 0 x : EuclideanSpace ℝ (Fin 4)) 0| < 3 / 4 := by
  rw [coe_tube]
  set s := (bend 2 3 (-5) x).im with hs
  set θ := ((3 : ℤ) : ℝ) * x.1 - ((2 : ℤ) : ℝ) * (bend 2 3 (-5) x).re
  have h0 : Knot.TorusKnotTube.tubeFun 2 3 (-5) x 0 = Real.cos (Real.pi / 4 - s) * Real.cos θ := by
    simp [Knot.TorusKnotTube.tubeFun, Knot.torusPoint.apply_zero, s, θ]
  have hlt : |s| < 1 / 28 := by
    have h := abs_im_bend_lt 2 3 (-5) x
    rwa [eps_two_three] at h
  have hsin : |Real.sin (2 * s)| ≤ 1 / 14 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_two]
    linarith
  have hsq : Real.cos (Real.pi / 4 - s) ^ 2 = 1 / 2 + Real.sin (2 * s) / 2 := by
    rw [Real.cos_sq, show 2 * (Real.pi / 4 - s) = Real.pi / 2 - 2 * s by ring,
      Real.cos_pi_div_two_sub]
  rw [h0]
  refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
  rw [mul_pow]
  have hθ : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  nlinarith [(abs_le.1 hsin).1, (abs_le.1 hsin).2, sq_nonneg (Real.cos θ)]

/-- The boost carries the tube into the cap `x₀ > 3 / 4`. -/
theorem lt_shift_trefoilTube_apply_zero (x : ℝ × ℂ) :
    3 / 4 < (shift (trefoilTube 0 x) : EuclideanSpace ℝ (Fin 4)) 0 := by
  have h := abs_lt.1 (abs_trefoilTube_apply_zero_lt x)
  rw [shift, Manifold.coe_axisBoost, Manifold.ballBoost_apply (by norm_num)]
  simp only [Matrix.cons_val_zero]
  rw [lt_div_iff₀ (by linarith [h.1])]
  linarith [h.1]

/-- A point of the band and a boosted one are different. -/
theorem trefoilTube_ne_shift (x y : ℝ × ℂ) : trefoilTube 0 x ≠ shift (trefoilTube 0 y) :=
  fun h => by
    have h1 := (abs_lt.1 (abs_trefoilTube_apply_zero_lt x)).2
    rw [h] at h1
    linarith [lt_shift_trefoilTube_apply_zero y]

/-- The trefoil, and the image of the trefoil under the boost. -/
def pair : Knot.Link (𝓡 3) Sphere3 2 where
  toFun i := if i = 0 then Knot.torusKnot 2 3 gcd_two_three 0
    else (Knot.torusKnot 2 3 gcd_two_three).mapDiffeo shift 0
  contMDiff' i := by
    split_ifs
    · exact (Knot.torusKnot 2 3 gcd_two_three).contMDiff 0
    · exact ((Knot.torusKnot 2 3 gcd_two_three).mapDiffeo shift).contMDiff 0
  periodic' i := by
    split_ifs
    · exact (Knot.torusKnot 2 3 gcd_two_three).periodic 0
    · exact ((Knot.torusKnot 2 3 gcd_two_three).mapDiffeo shift).periodic 0
  mfderiv_ne_zero' i t := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (Knot.torusKnot 2 3 gcd_two_three).mfderiv_ne_zero 0 t
    · obtain rfl := Subsingleton.elim j 0
      exact ((Knot.torusKnot 2 3 gcd_two_three).mapDiffeo shift).mfderiv_ne_zero 0 t
  injective' i j s t h := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [if_pos hi, if_pos hj] at h
      exact ⟨hi.trans hj.symm, ((Knot.torusKnot 2 3 gcd_two_three).injective h).2⟩
    · rw [if_pos hi, if_neg hj, Knot.Link.mapDiffeo_apply, ← trefoilTube.core,
        ← trefoilTube.core] at h
      exact absurd h (trefoilTube_ne_shift _ _)
    · rw [if_neg hi, if_pos hj, Knot.Link.mapDiffeo_apply, ← trefoilTube.core,
        ← trefoilTube.core] at h
      exact absurd h.symm (trefoilTube_ne_shift _ _)
    · rw [if_neg hi, if_neg hj] at h
      refine ⟨?_, (((Knot.torusKnot 2 3 gcd_two_three).mapDiffeo shift).injective h).2⟩
      omega

/-- The tube of the pair: the tube of the trefoil and its image under the boost. -/
def pairTube : Knot.Tube pair where
  toFun i := if i = 0 then trefoilTube 0 else trefoilTube.mapDiffeo shift 0
  contMDiff' i := by
    split_ifs
    · exact trefoilTube.contMDiff 0
    · exact (trefoilTube.mapDiffeo shift).contMDiff 0
  periodic' i t w := by
    split_ifs
    · exact trefoilTube.periodic 0 t w
    · exact (trefoilTube.mapDiffeo shift).periodic 0 t w
  mfderiv_injective' i x := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact trefoilTube.mfderiv_injective 0 x
    · obtain rfl := Subsingleton.elim j 0
      exact (trefoilTube.mapDiffeo shift).mfderiv_injective 0 x
  injective' i j s t w w' h := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [if_pos hi, if_pos hj] at h
      exact ⟨hi.trans hj.symm, (trefoilTube.injective h).2⟩
    · rw [if_pos hi, if_neg hj, Knot.Tube.mapDiffeo_apply] at h
      exact absurd h (trefoilTube_ne_shift _ _)
    · rw [if_neg hi, if_pos hj, Knot.Tube.mapDiffeo_apply] at h
      exact absurd h.symm (trefoilTube_ne_shift _ _)
    · rw [if_neg hi, if_neg hj] at h
      refine ⟨?_, ((trefoilTube.mapDiffeo shift).injective h).2⟩
      omega
  core' i t := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact trefoilTube.core 0 t
    · obtain rfl := Subsingleton.elim j 0
      exact (trefoilTube.mapDiffeo shift).core 0 t

/-- The first solid torus. -/
theorem pairTube_zero : pairTube 0 = trefoilTube 0 := rfl

/-- The second solid torus. -/
theorem pairTube_one : pairTube 1 = trefoilTube.mapDiffeo shift 0 := rfl

/-- The tube of the pair preserves the orientation. -/
theorem preservesOrientation_pairTube :
    pairTube.PreservesOrientation (Manifold.sphereOrientation 3) :=
  Fin.forall_fin_two.2 ⟨preservesOrientation_tube 2 3 gcd_two_three _ 0,
    (preservesOrientation_tube 2 3 gcd_two_three _).mapDiffeo preserves_shift 0⟩

/-- The trefoils do not link: the boosted one contracts in its cap. -/
theorem sphereLinkingNumber_pair : pair.sphereLinkingNumber 0 1 = 0 := by
  let v : unitInterval × ℝ → EuclideanSpace ℝ (Fin 4) := fun p =>
    (1 - (p.1 : ℝ)) • (pair 1 p.2 : EuclideanSpace ℝ (Fin 4)) +
      (p.1 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hb : ∀ t, 3 / 4 < (pair 1 t : EuclideanSpace ℝ (Fin 4)) 0 := fun t => by
    rw [← pairTube.core 1 t, pairTube_one, Knot.Tube.mapDiffeo_apply]
    exact lt_shift_trefoilTube_apply_zero _
  have hv0 : ∀ p, 3 / 4 < v p 0 := fun p => by
    have h1 := hb p.2
    have hle : (pair 1 p.2 : EuclideanSpace ℝ (Fin 4)) 0 ≤ 1 := by
      have h2 := (le_abs_self _).trans
        (PiLp.norm_apply_le (pair 1 p.2 : EuclideanSpace ℝ (Fin 4)) (0 : Fin 4))
      rwa [norm_eq_of_mem_sphere] at h2
    have h3 : v p 0 = (1 - (p.1 : ℝ)) * (pair 1 p.2 : EuclideanSpace ℝ (Fin 4)) 0 + p.1 := by
      simp [v]
    nlinarith [p.1.2.1, p.1.2.2]
  have hne : ∀ p, v p ≠ 0 := fun p h => by
    have := hv0 p
    rw [h] at this
    simp at this
    linarith
  have hnorm : ∀ p, ‖v p‖ ≤ 1 := fun p => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, PiLp.norm_single, norm_one,
      Real.norm_of_nonneg (by linarith [p.1.2.2]), Real.norm_of_nonneg p.1.2.1]
    linarith
  let G : unitInterval × ℝ → Sphere3 := fun p =>
    ⟨‖v p‖⁻¹ • v p, by simp [norm_smul, norm_ne_zero_iff.2 (hne p)]⟩
  have hvc : Continuous v := by
    have hc : Continuous fun p : unitInterval × ℝ => (pair 1 p.2 : EuclideanSpace ℝ (Fin 4)) :=
      continuous_subtype_val.comp ((pair.contMDiff 1).continuous.comp continuous_snd)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hc).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hG : Continuous G := Continuous.subtype_mk
    ((hvc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hvc) _
  refine SkeinStructure.NullType.sphereLinkingNumber_eq_zero_of_contraction pair hG
    (fun u t => ?_) ?_ ?_ ?_
  · apply Subtype.ext
    show ‖v (u, _)‖⁻¹ • v (u, _) = _
    simp [v, G, pair.periodic 1 t]
  · rintro p ⟨t, ht⟩
    have h1 : 3 / 4 < (G p : EuclideanSpace ℝ (Fin 4)) 0 := by
      show 3 / 4 < (‖v p‖⁻¹ • v p) 0
      rw [PiLp.smul_apply, smul_eq_mul]
      have h2 : 1 ≤ ‖v p‖⁻¹ := one_le_inv_iff₀.2 ⟨norm_pos_iff.2 (hne p), hnorm p⟩
      nlinarith [hv0 p]
    rw [← ht, ← pairTube.core 0 t, pairTube_zero] at h1
    linarith [(abs_lt.1 (abs_trefoilTube_apply_zero_lt (t, 0))).2]
  · intro t
    apply Subtype.ext
    show ‖v (0, t)‖⁻¹ • v (0, t) = _
    simp [v, norm_eq_of_mem_sphere]
  · intro t
    apply Subtype.ext
    show ‖v (1, t)‖⁻¹ • v (1, t) = ‖v (1, 0)‖⁻¹ • v (1, 0)
    simp [v]

/-- The pair is algebraically split. -/
theorem isAlgebraicallySplit_pair
    (hS : Manifold3.IsIntegralHomologySphere (𝓡 3) Sphere3) :
    Manifold3.IsAlgebraicallySplit pair := by
  refine ⟨hS, fun i j h => (Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber h).2 ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact sphereLinkingNumber_pair
  · rw [Knot.Link.sphereLinkingNumber_symm]
    exact sphereLinkingNumber_pair
  · exact absurd rfl h

/-- Both trefoils have the framing `1`. -/
theorem hasFraming_pairTube : ∀ i, pairTube.HasFraming i 1 := by
  have h := (Knot.Tube.hasFraming_iff_corePair trefoilTube
    (preservesOrientation_tube 2 3 gcd_two_three _) 0 (2 * 3 + -5)).1
    (hasFraming_tube 2 3 gcd_two_three _)
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    rw [Knot.Tube.hasFraming_iff_corePair _ preservesOrientation_pairTube]
  · rw [show pairTube.corePair 0 = trefoilTube.corePair 0 from Knot.Link.ext fun _ _ => rfl, h]
    norm_num
  · rw [show pairTube.corePair 1 = (trefoilTube.corePair 0).mapDiffeo shift from
      Knot.Link.ext fun _ _ => rfl,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ shift preserves_shift, h]
    norm_num

/-- The tube of the pair is unit-framed. -/
theorem hasUnitFraming_pairTube : pairTube.HasUnitFraming :=
  ⟨fun _ => 1, fun i => by simpa using hasFraming_pairTube i⟩

/-- The surgery along either trefoil gives a manifold which is not simply connected. -/
theorem not_simplyConnectedSpace_of_singleton (i : Fin 2) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Clasper.IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun k : ({i} : Finset (Fin 2)) => pairTube k) oN) : ¬ SimplyConnectedSpace N := by
  obtain ⟨c, e, L, T, hT, hs⟩ := hs
  obtain rfl : c = 1 := by
    have := Fintype.card_congr e
    simpa using this
  have hTi : ∀ j x, T j x = pairTube i x := fun j x => by
    rw [hT j]
    exact congrArg (fun k => pairTube k x) (Finset.mem_singleton.1 (e j).2)
  fin_cases i
  · have hs' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) trefoilTube
        (fun _ => 0) (fun _ => 1) oN :=
      tube_congr T trefoilTube (fun j x => by rw [hTi, Subsingleton.elim j 0]; rfl)
        (P := fun _ T => Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
          (fun _ => 0) (fun _ => 1) oN) hs
    exact hs'.not_simplyConnectedSpace_trefoil_of_ne_zero gcd_two_three one_ne_zero
  · have hs' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) trefoilTube
        (fun _ => 0) (fun _ => 1) oN :=
      tube_congr (T.mapDiffeo shift.symm) trefoilTube (fun j x => by
          rw [Knot.Tube.mapDiffeo_apply, hTi, Subsingleton.elim j 0]
          exact shift.symm_apply_apply _)
        (P := fun _ T => Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
          (fun _ => 0) (fun _ => 1) oN)
        (isOrientedDehnSurgery_mapDiffeo hs fun x => preserves_shift.diffeomorph_symm x)
    exact hs'.not_simplyConnectedSpace_trefoil_of_ne_zero gcd_two_three one_ne_zero

end SplitTrefoilPair

end FurtherTheory

end
