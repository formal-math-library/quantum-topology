/-
Readings of one map of the shell in two charts with one point left out.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellSquare
import Canon.Lemmas.FoamCategories.Ball.ChartConnected
import Canon.Lemmas.Lasagna.GlTwo.Natural.Image
import Canon.Lemmas.Lasagna.GlTwo.Natural.Pulled

/-!
# A change of chart with one point left out

Two charts of the sphere less one point differ by a positive diffeomorphism of space, the end of a
motion from the identity.  Moving a reading along the motion is a square whose two sides are
tracks of paths of charts, so readings of one map of the shell in the two charts agree.

## Main results

* `FloerLinks.Ball.isComparison_of_motion`: the track of a motion between two charts with one
  point left out is a comparison.
* `FloerLinks.Ball.ShellFrame.agree_of_same_point`: the agreement.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- The track of a motion from the identity to the difference of two charts with one point left
out is a comparison of the charts. -/
theorem isComparison_of_motion {N : ℕ} {k : Type} [CommRing k] (hP : HasChartPaths) {Z : BallLink}
    {a a' : LinkChart Z} (hp : a'.point = a.point) (H : Lasagna.SpaceMotion ℝ)
    (hH : ∀ s, IsPositiveDiffeo (H.toFun s)) (h0 : ∀ x, H.toFun 0 x = x)
    (h1 : ∀ x, a'.toFun (H.toFun 1 x) = a.toFun x) {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q} (hq : q ∈ W.dom)
    (hL : W.IsLevelLink q ⟨_, a.link⟩) {P : Knot.LinkCobordism a.link a'.link}
    (hPc : (LevelFamily.moved W (Motion.ofSpaceMotion H) univ isOpen_univ
      fun _ _ _ _ _ _ => mem_univ _).IsPathCobordism (L := ⟨_, a.link⟩) (M := ⟨_, a'.link⟩)
      (fun t => (ramp t, q)) P)
    {g : LinkKhR N k a.link →ₗ[k] LinkKhR N k a'.link} (hg : IsKhRMap N k P g) :
    IsComparison a a' g := by
  set G := Motion.ofSpaceMotion H
  have hmemG : ∀ p : ℝ × R3, p ∈ G.target := fun p => by
    obtain ⟨y, hy⟩ := (hH p.1).2.1.2 p.2
    exact ⟨(p.1, y), mem_univ _, Prod.ext rfl hy⟩
  have hGH : ∀ s y, G.inv (s, H.toFun s y) = y := fun s y =>
    G.inv_apply (p := (s, y)) (mem_univ _)
  have hHG : ∀ s x, H.toFun s (G.inv (s, x)) = x := fun s x => (G.inv_spec (hmemG (s, x))).2
  have hi : ContDiff ℝ ∞ G.inv := contDiffOn_univ.1
    ((eq_univ_of_forall hmemG) ▸ G.contDiffOn_inv)
  have hinv : ∀ s, IsPositiveDiffeo fun x => G.inv (s, x) := fun s => by
    have hs : ContDiff ℝ ∞ fun x => G.inv (s, x) := hi.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨hs, ⟨fun x y e => ?_, fun y => ⟨H.toFun s y, hGH s y⟩⟩, fun x => ?_⟩
    · rw [← hHG s x, ← hHG s y]
      exact congrArg _ e
    · have e := fderiv_comp (g := H.toFun s) (f := fun y => G.inv (s, y)) x
        ((hH s).1.differentiable (by simp) (G.inv (s, x)))
        (hs.differentiable (by simp) x)
      rw [show H.toFun s ∘ (fun y => G.inv (s, y)) = id from funext (hHG s), fderiv_id] at e
      have h2 : LinearMap.det ((fderiv ℝ (H.toFun s) (G.inv (s, x))).toLinearMap ∘ₗ
          (fderiv ℝ (fun y => G.inv (s, y)) x).toLinearMap) = 1 := by
        rw [← ContinuousLinearMap.toLinearMap_comp, ← e]
        exact LinearMap.det_id
      rw [LinearMap.det_comp] at h2
      exact (pos_iff_pos_of_mul_pos (h2 ▸ one_pos)).1 ((hH s).2.2 _)
  set χ : ℝ → R3 → Z.space := fun s x => a.toFun (G.inv (ramp s, x))
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ fun p : ℝ × R3 => χ p.1 p.2 := by
    refine a.isChart'.2.2.1.comp ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hi.comp ((contDiff_ramp.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
  have hpath : BallLink.IsChartPath a a' (fun _ => a.point) χ :=
    ⟨contMDiff_const, hsm, fun s => a.isChart'.comp_diffeo (hinv (ramp s)),
      ⟨1 / 3, by norm_num, fun s hs => ⟨rfl, funext fun x => by
        have e := hGH 0 x
        rw [h0] at e
        simp [χ, ramp_of_le hs.le, e]⟩⟩,
      1 / 3, by norm_num, fun s hs => ⟨hp.symm, funext fun x => by
        simp only [χ, ramp_of_ge (by linarith : 2 / 3 ≤ s)]
        rw [← h1, hHG]⟩⟩
  obtain ⟨φ, hφ⟩ := ((hP Z a a').2 _ χ hpath).1
  refine ⟨_, χ, φ, P, hpath, hφ, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun s x => ?_⟩, hg⟩
  have hmove : ∀ i t, φ.toFun s i t = H.toFun (ramp s) (a.link i t) := fun i t =>
    (hpath.2.2.1 s).2.2.2.1 (((hφ s).2 i t).trans (by
      show _ = a.toFun (G.inv (ramp s, H.toFun (ramp s) (a.link i t)))
      rw [hGH]
      exact (a.isLinkInChart'.2 i t).symm))
  rw [LevelFamily.track_carrier (L := ⟨_, a.link⟩) (L' := ⟨_, a'.link⟩) hq (subset_univ _) hL hPc]
  simp only [Knot.Link.mem_carrier, mem_image]
  constructor
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, hmove i t⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, (hmove i t).symm⟩

namespace ShellFrame

variable {X Y : BallLink} {R : ShellFrame X Y} {D : E₄ → E₄} {q : S₃} {τ τ' : R3 → S₃}
  {N : ℕ} {k : Type} [CommRing k]
variable (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)
include hM hP hind

/-- **Readings of one map in two charts with one point left out agree.** -/
theorem agree_of_same_point {a a' : LinkChart X} {b b' : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} {T' : Knot.LinkCobordism a'.link b'.link}
    (hT : R.IsShellReading D q τ T) (hT' : R.IsShellReading D q τ' T') : Agree N k T T' := by
  obtain ⟨hD, hτ, hq, hab, hTc⟩ := hT
  obtain ⟨_, hτ', _, hab', hTc'⟩ := hT'
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hchg : ∀ x, τ x ∈ range τ' := fun x => by
    rw [hτ'.2.2.1, ← hτ.2.2.1]
    exact mem_range_self x
  set g : R3 → R3 := fun x => invFun τ' (τ x)
  have hτg : ∀ x, τ' (g x) = τ x := fun x => invFun_eq (hchg x)
  have hne : ∀ x, τ x ≠ q := fun x => hτ.2.2.1.le (mem_range_self x)
  have hgs : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1
    ((contMDiffOn_invFun_sphereChart hτ').comp_contMDiff hτ.1 hne)
  have hga : ∀ x, a'.toFun (g x) = a.toFun x := fun x => by rw [hab'.2.1, hab.2.1, hτg]
  have hgb : ∀ x, b'.toFun (g x) = b.toFun x := fun x => by rw [hab'.2.2.2, hab.2.2.2, hτg]
  have hg : IsPositiveDiffeo g := by
    refine ⟨hgs, ⟨fun x y e => hτ.2.1 ?_, fun y => ?_⟩, fun x =>
      det_pos_of_comp_charts a.isChart' a'.isChart' (hgs.differentiable (by simp) x)
        (Eventually.of_forall hga)⟩
    · rw [← hτg, ← hτg, e]
    · obtain ⟨x, hx⟩ : τ' y ∈ range τ := by
        rw [hτ.2.2.1, ← hτ'.2.2.1]
        exact mem_range_self y
      exact ⟨x, by rw [show g x = invFun τ' (τ x) from rfl, hx, leftInverse_invFun hτ'.2.1 y]⟩
  obtain ⟨Hf, hHs, hHd, hH0, hH1⟩ := exists_motion_to_id hg
  let H : Lasagna.SpaceMotion ℝ := ⟨Hf, hHs, fun t => (hHd t).2.1.injective,
    fun t x => ((hHd t).derivEquiv x).injective⟩
  have h0 : ∀ x, H.toFun 0 x = x := fun x => congrFun (hH0 0 (by norm_num)) x
  have h1 : ∀ x, H.toFun 1 x = g x := fun x => congrFun (hH1 1 (by norm_num)) x
  set G := Motion.ofSpaceMotion H
  set W := R.family hD.isShellFamily hτ
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ p ∈ W.dom, ∀ y, (p, y) ∈ W.carrier → (u, y) ∈ G.source :=
    fun _ _ _ _ _ _ => mem_univ _
  set M := LevelFamily.moved W G univ isOpen_univ hA
  set γ : ℝ → ℝ × ℝ := fun t => (0, restProfile t)
  have tγ : W.IsTransversal γ := isTransversal_restProfile hD.isShellFamily hτ I0 hq
  have tγ' := isTransversal_restProfile (R := R) hD.isShellFamily hτ' I0 hq
  have tM : M.IsTransversal fun t => ((1 : ℝ), γ t) :=
    LevelFamily.isTransversal_moved_const tγ (mem_univ _)
  -- the reading in the second chart is the moved reading
  have hback : ∀ x, τ (G.inv (1, x)) = τ' x := fun x => by
    obtain ⟨y, rfl⟩ := (hHd 1).2.1.2 x
    rw [show G.inv (1, Hf 1 y) = y from G.inv_apply (p := ((1 : ℝ), y)) (mem_univ _),
      show Hf 1 y = g y from h1 y, hτg]
  have hcar : ∀ z, pathPoint (fun t => ((1 : ℝ), γ t)) z ∈ M.carrier ↔
      pathPoint γ z ∈ (R.family hD.isShellFamily hτ').carrier := fun z => by
    refine ((LevelFamily.mem_moved_iff (mem_univ _) (tγ.2.2.1 z.2)).trans ?_).trans
      (mem_pulledFamily_iff I0 (restProfile_mem_Icc z.2)).symm
    constructor
    · rintro ⟨y, hy, hyz⟩
      have e := (mem_pulledFamily_iff I0 (restProfile_mem_Icc z.2)).1 hy
      rw [← hyz, show G.toFun ((1 : ℝ), y) = g y from h1 y]
      show D (shellAt (τ' (g y)) _) ∈ R.cone
      rw [hτg]
      exact e
    · intro h
      obtain ⟨y, hy⟩ := hg.2.1.2 z.1
      refine ⟨y, (mem_pulledFamily_iff I0 (restProfile_mem_Icc z.2)).2 ?_, (h1 y).trans hy⟩
      show D (shellAt (τ y) _) ∈ R.cone
      rw [← hτg, hy]
      exact h
  have hpull : LevelFamily.IsPulled (R.family hD.isShellFamily hτ') γ W γ
      fun z => (G.inv (1, z.1), z.2) := by
    intro z hz
    have hm := (hcar z).2 hz
    obtain ⟨hd, hmem, -⟩ := LevelFamily.isPulled_moved (W := W) (G := G) (hD := isOpen_univ)
      (hA := hA) (r := fun _ => (1 : ℝ)) contDiff_const γ z hm
    refine ⟨hd, hmem, ?_⟩
    rintro _ _ ⟨U, f, hf, rfl, rfl⟩ hU
    refine ⟨_, _, ⟨U, f, hf, rfl, rfl⟩, ⟨⟨hU.1.1, ?_, ?_⟩, ?_⟩,
      Eventually.of_forall fun w => ?_⟩
    · show (_, shellAt (τ (G.inv (1, z.1))) _) ∈ shellRegion _
      rw [hback]
      exact hU.1.2.1
    · show D (shellAt (τ (G.inv (1, z.1))) _) ∈ polarDomain _
      rw [hback]
      exact hU.1.2.2
    · show polarChart R.chart (D (shellAt (τ (G.inv (1, z.1))) _)) ∈ U
      rw [hback]
      exact hU.2
    · show f (polarChart R.chart (D (shellAt (τ' w.1) (γ w.2).2))) =
        f (polarChart R.chart (D (shellAt (τ (G.inv (1, w.1))) (γ w.2).2)))
      rw [hback]
  have hS' : M.IsPathCobordism (L := ⟨_, a'.link⟩) (M := ⟨_, b'.link⟩)
      (fun t => ((1 : ℝ), γ t)) T' :=
    hTc'.congr tγ' tM (hpull.agreeAlong (LevelFamily.isPulled_moved contDiff_const γ) tγ.1 hcar)
  have hL := hTc.isLevelLink_zero tγ
  have hL' := hS'.isLevelLink_zero tM
  have hM₀ := hTc.isLevelLink_one tγ
  have hM' := hS'.isLevelLink_one tM
  obtain ⟨hr0, hr1⟩ := tγ.isRegular_ends
  have tP : ∀ p, W.IsRegular p → M.IsTransversal fun t => (ramp t, p) := fun p hp =>
    LevelFamily.isTransversal_moved hp.isTransversal_const contDiff_ramp
      ⟨1 / 3, by norm_num, fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
        fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩ fun _ => mem_univ _
  have hstart : ∀ p, W.IsRegular p → ∀ L : SpaceLink, W.IsLevelLink p L →
      M.IsLevelLink (0, p) L := fun p hp L hl =>
    LevelFamily.isLevelLink_moved (mem_univ _) hp.1 hl
      (by simp [show ∀ y, G.toFun (0, y) = y from h0])
      (fun i s => ⟨i, s, 1, one_pos, (h0 _).symm, by
        rw [one_smul, Motion.spaceDeriv_eq_fderiv _ (mem_univ _),
          show (fun y => G.toFun (0, y)) = id from funext h0, fderiv_id]
        rfl⟩) fun y _ => by
        rw [Motion.spaceDeriv_eq_fderiv _ (mem_univ _),
          show (fun y => G.toFun (0, y)) = id from funext h0, fderiv_id, spaceDet_eq_det]
        simp
  obtain ⟨PL, hPL⟩ := LevelFamily.exists_pathCobordism (tP _ hr0)
    (L := ⟨_, a.link⟩) (M := ⟨_, a'.link⟩) (by rw [ramp_zero]; exact hstart _ hr0 _ hL)
    (by rw [ramp_one]; exact hL')
  obtain ⟨PM, hPM⟩ := LevelFamily.exists_pathCobordism (tP _ hr1)
    (L := ⟨_, b.link⟩) (M := ⟨_, b'.link⟩) (by rw [ramp_zero]; exact hstart _ hr1 _ hM₀)
    (by rw [ramp_one]; exact hM')
  have hsq := isotopicB_moved_square_along (W := W) (G := G) (hD := isOpen_univ)
    (hA := hA) convex_univ subset_rfl (mem_univ _) (fun y _ => h0 y) tγ
    (r := fun _ => (1 : ℝ)) contDiff_const ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ => mem_univ _) hL hM' hTc hS' (PL := PL) (by simpa using hPL)
    (PM := PM) (by simpa using hPM)
  intro u u' f f' hu hu' hf hf'
  obtain ⟨wL, hwL, -⟩ := hM.existsUnique PL
  obtain ⟨wM, hwM, -⟩ := hM.existsUnique PM
  have hcL : IsComparison a a' wL := isComparison_of_motion hP
    (hab'.1.trans hab.1.symm) H hHd h0 (fun x => by rw [h1]; exact hga x) hr0.1 hL hPL hwL
  have hcM : IsComparison b b' wM := isComparison_of_motion hP
    (hab'.2.2.1.trans hab.2.2.1.symm) H hHd h0 (fun x => by rw [h1]; exact hgb x) hr1.1 hM₀ hPM
    hwM
  obtain rfl := (exists_unique_isComparison hM hP hind a a').unique hu hcL
  obtain rfl := (exists_unique_isComparison hM hP hind b b').unique hu' hcM
  have e := (hM.existsUnique _).unique
    (hM.isotopic hsq (hM.stack hwL (hM.stack hf' (hM.cylinder b'.link))))
    (hM.stack (hM.cylinder a.link) (hM.stack hf hwM))
  simpa [LinearMap.id_comp, LinearMap.comp_id] using e.symm

end ShellFrame

end FloerLinks.Ball

end
