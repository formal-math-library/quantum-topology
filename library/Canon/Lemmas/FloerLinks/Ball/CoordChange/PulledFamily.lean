/-
A link cobordism pulled back by a family of maps of the shell.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellMap
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Comap
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.OfCobordism

/-!
# Pulled back cobordisms

A cobordism in a chart of the sphere less a point, laid in the shell, and a family of maps of the
shell give, in a second chart, a family of levels over the time and the height: the points that the
maps carry into the cobordism.  It is considered where the point left out by the second chart is
not carried into the cobordism.

## Main definitions and results

* `FloerLinks.Ball.surfaceCone S q₀ τ₀`: the cobordism laid in four-space.
* `FloerLinks.Ball.pulledFamily S hτ₀ hF hτ`: the family.
* `FloerLinks.Ball.mem_dom_pulledFamily`: the times and heights of the segments off it are in
  its parameters.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2)

/-- The cobordism laid in four-space, off the ray through the point left out. -/
def surfaceCone (q₀ : S₃) (τ₀ : R3 → S₃) : Set E₄ :=
  polarDomain q₀ ∩ {y | polarChart τ₀ y ∈ (LevelFamily.ofCobordism S).carrier}

/-- The map of parameters and space by which the cobordism is pulled back. -/
def pulledMap (τ₀ : R3 → S₃) (F : ℝ → E₄ → E₄) (τ : R3 → S₃) (p : (ℝ × ℝ) × R3) : ℝ × R3 :=
  polarChart τ₀ (F p.1.1 (polarPoint τ (p.1.2, p.2)))

/-- Times and points at which a family of maps is smooth, regular and away from the origin. -/
def shellRegion {F : ℝ → E₄ → E₄} (hF : IsShellFamily F) : Set (ℝ × E₄) :=
  hF.exists_contDiffOn.choose ∩ {z | F z.1 z.2 ≠ 0 ∧
    LinearMap.det (fderiv ℝ (F z.1) z.2 : E₄ →ₗ[ℝ] E₄) ≠ 0}

variable {q₀ q : S₃} {τ₀ τ : R3 → S₃} {F : ℝ → E₄ → E₄} (hF : IsShellFamily F)

/-- The family is smooth on the region. -/
theorem contDiffOn_shellRegion : ContDiffOn ℝ ∞ (uncurry F) (shellRegion hF) :=
  hF.exists_contDiffOn.choose_spec.2.2.mono inter_subset_left

/-- The differential of a stage is that of the family along the space. -/
theorem fderiv_stage {z : ℝ × E₄} (hz : z ∈ hF.exists_contDiffOn.choose) :
    fderiv ℝ (F z.1) z.2 =
      (fderiv ℝ (uncurry F) z).comp (ContinuousLinearMap.inr ℝ ℝ E₄) := by
  obtain ⟨hW, -, hFW⟩ := hF.exists_contDiffOn.choose_spec
  have h : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) z) (z.1, z.2) :=
    ((hFW.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact (h.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv

/-- The region is open. -/
theorem isOpen_shellRegion : IsOpen (shellRegion hF) := by
  obtain ⟨hW, -, hFW⟩ := hF.exists_contDiffOn.choose_spec
  set W := hF.exists_contDiffOn.choose
  have hd : ContinuousOn (fun z : ℝ × E₄ =>
      LinearMap.det (fderiv ℝ (F z.1) z.2 : E₄ →ₗ[ℝ] E₄)) W := by
    refine ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E₄)).comp_continuousOn ?_).congr
      fun z _ => rfl
    refine ((ContinuousLinearMap.compL ℝ E₄ (ℝ × E₄) E₄).flip
      (ContinuousLinearMap.inr ℝ ℝ E₄)).continuous.comp_continuousOn
      (hFW.continuousOn_fderiv_of_isOpen hW (by simp)) |>.congr fun z hz => ?_
    exact fderiv_stage hF hz
  rw [show shellRegion hF = (W ∩ uncurry F ⁻¹' {0}ᶜ) ∩
      (W ∩ (fun z : ℝ × E₄ => LinearMap.det (fderiv ℝ (F z.1) z.2 : E₄ →ₗ[ℝ] E₄)) ⁻¹' {0}ᶜ) by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩]
  exact (hFW.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton).inter
    (hd.isOpen_inter_preimage hW isOpen_compl_singleton)

/-- The times of the unit interval and the shell are in the region. -/
theorem mem_shellRegion {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {y : E₄} (hy : y ∈ roundShell) :
    (u, y) ∈ shellRegion hF :=
  ⟨hF.exists_contDiffOn.choose_spec.2.1 ⟨hu, hy⟩,
    ne_zero_of_mem_roundShell ((hF.isShellMap u hu).bijOn.mapsTo hy),
    ((hF.isShellMap u hu).det_pos y hy).ne'⟩

/-- A stage has bijective differential in the region. -/
theorem bijective_fderiv_shellRegion {z : ℝ × E₄} (hz : z ∈ shellRegion hF) :
    Bijective (fderiv ℝ (F z.1) z.2) :=
  (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hz.2.2).bijective

section

variable (hτ₀ : IsSphereChart q₀ τ₀)
include hτ₀

/-- Off the origin, the points not in the laid cobordism form an open set. -/
theorem isOpen_compl_surfaceCone : IsOpen ({0}ᶜ \ surfaceCone S q₀ τ₀) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨hy0 : y ≠ 0, hyS⟩ := hy
  have hdir : ContinuousAt LinkedBall.radialDir y :=
    (LinkedBall.contMDiffOn_radialDir.continuousOn).continuousAt
      (isOpen_compl_singleton.mem_nhds hy0)
  have hlev : Continuous shellLevel := (continuous_const.mul continuous_norm).sub continuous_const
  set K : Set ℝ := Icc (shellLevel y - 1) (shellLevel y + 1)
  have hA := (LevelFamily.ofCobordism S).proper' K (subset_univ _) isCompact_Icc
  set A := (LevelFamily.ofCobordism S).carrier ∩ K ×ˢ (univ : Set R3)
  by_cases hq : LinkedBall.radialDir y = q₀
  · set C : Set S₃ := (fun p : ℝ × R3 => τ₀ p.2) '' A
    have hC : IsClosed C := (hA.image (hτ₀.1.continuous.comp continuous_snd)).isClosed
    have hyC : LinkedBall.radialDir y ∉ C := by
      rintro ⟨p, -, hp⟩
      have h := mem_range_self (f := τ₀) p.2
      rw [hτ₀.2.2.1, show τ₀ p.2 = q₀ from hp.trans hq] at h
      exact h rfl
    filter_upwards [isOpen_compl_singleton.mem_nhds hy0, hdir.eventually_mem
      (hC.isOpen_compl.mem_nhds hyC), hlev.continuousAt.eventually_mem
        (Ioo_mem_nhds (show shellLevel y - 1 < shellLevel y by linarith)
          (show shellLevel y < shellLevel y + 1 by linarith))] with z hz0 hzC hzl
    refine ⟨hz0, fun hz => hzC ⟨polarChart τ₀ z, ⟨hz.2, Ioo_subset_Icc_self hzl, trivial⟩, ?_⟩⟩
    exact apply_invFun_sphereChart hτ₀ hz.1.2
  · have hyd : y ∈ polarDomain q₀ := ⟨hy0, hq⟩
    have hc : polarChart τ₀ y ∉ A := fun h => hyS ⟨hyd, h.1⟩
    have hcont : ContinuousAt (polarChart τ₀) y := (contDiffOn_polarChart hτ₀).continuousOn.continuousAt
      ((isOpen_polarDomain q₀).mem_nhds hyd)
    filter_upwards [isOpen_compl_singleton.mem_nhds hy0, hcont.eventually_mem
      (hA.isClosed.isOpen_compl.mem_nhds hc), hlev.continuousAt.eventually_mem
        (Ioo_mem_nhds (show shellLevel y - 1 < shellLevel y by linarith)
          (show shellLevel y < shellLevel y + 1 by linarith))] with z hz0 hzA hzl
    exact ⟨hz0, fun hz => hzA ⟨hz.2, Ioo_subset_Icc_self hzl, trivial⟩⟩

end

/-- Times and heights at which all directions are in the region and the point left out is not
carried into the laid cobordism. -/
def pulledParams (q₀ : S₃) (τ₀ : R3 → S₃) (q : S₃) : Set (ℝ × ℝ) :=
  {z | -1 < z.2 ∧ (∀ p : S₃, (z.1, shellAt p z.2) ∈ shellRegion hF) ∧
    F z.1 (shellAt q z.2) ∉ surfaceCone S q₀ τ₀}

/-- Points over parameters and space that the family carries into the domain of the chart. -/
def pulledSource (q₀ : S₃) (τ : R3 → S₃) : Set ((ℝ × ℝ) × R3) :=
  {p | -1 < p.1.2 ∧ (p.1.1, polarPoint τ (p.1.2, p.2)) ∈ shellRegion hF ∧
    F p.1.1 (polarPoint τ (p.1.2, p.2)) ∈ polarDomain q₀}

variable (hτ₀ : IsSphereChart q₀ τ₀) (hτ : IsSphereChart q τ)

include hτ₀ in
/-- The parameters form an open set. -/
theorem isOpen_pulledParams : IsOpen (pulledParams S hF q₀ τ₀ q) := by
  have hR := isOpen_shellRegion hF
  have hsh : Continuous fun w : (ℝ × ℝ) × S₃ => (w.1.1, shellAt w.2 w.1.2) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_shellAt.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hall : ∀ᶠ w in 𝓝 z, ∀ p ∈ (univ : Set S₃), (w.1, shellAt p w.2) ∈ shellRegion hF :=
    isCompact_univ.eventually_forall_of_forall_eventually fun p _ =>
      hsh.continuousAt.eventually_mem (hR.mem_nhds (hz.2.1 p))
  have hq : ∀ᶠ w in 𝓝 z, (w.1, shellAt q w.2) ∈
      shellRegion hF ∩ uncurry F ⁻¹' ({0}ᶜ \ surfaceCone S q₀ τ₀) :=
    (continuous_fst.prodMk (continuous_shellAt.comp (continuous_const.prodMk continuous_snd))
      ).continuousAt.eventually_mem (((contDiffOn_shellRegion hF).continuousOn.isOpen_inter_preimage
        hR (isOpen_compl_surfaceCone S hτ₀)).mem_nhds ⟨hz.2.1 q, (hz.2.1 q).2.1, hz.2.2⟩)
  filter_upwards [hall, hq, (isOpen_Ioi.preimage continuous_snd).mem_nhds hz.1] with w hw hwq hw1
  exact ⟨hw1, fun p => hw p (mem_univ p), hwq.2.2⟩

include hτ in
/-- The source is open. -/
theorem isOpen_pulledSource : IsOpen (pulledSource hF q₀ τ) := by
  have hc : Continuous fun p : (ℝ × ℝ) × R3 => (p.1.1, polarPoint τ (p.1.2, p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk ((contDiff_polarPoint hτ.1).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact (isOpen_Ioi.preimage (continuous_snd.comp continuous_fst)).inter
    (((contDiffOn_shellRegion hF).continuousOn.isOpen_inter_preimage (isOpen_shellRegion hF)
      (isOpen_polarDomain q₀)).preimage hc)

include hτ₀ hτ in
/-- The pulling map is smooth on the source. -/
theorem contDiffOn_pulledMap : ContDiffOn ℝ ∞ (pulledMap τ₀ F τ) (pulledSource hF q₀ τ) :=
  (contDiffOn_polarChart hτ₀).comp
    ((contDiffOn_shellRegion hF).comp (((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_polarPoint hτ.1).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
      ).contDiffOn) fun _ hp => hp.2.1) fun _ hp => hp.2.2

include hτ₀ hτ in
/-- At a fixed time the pulling map has bijective differential. -/
theorem bijective_fderiv_pulledMap_stage {p : (ℝ × ℝ) × R3} (hp : p ∈ pulledSource hF q₀ τ) :
    Bijective fun v : ℝ × R3 => fderiv ℝ (pulledMap τ₀ F τ) p ((0, v.1), v.2) := by
  obtain ⟨⟨u, t⟩, x⟩ := p
  obtain ⟨ht, hR, hD⟩ := hp
  have h1 := (contDiff_polarPoint hτ.1).differentiable (by simp) (t, x)
  have h2 : DifferentiableAt ℝ (F u) (polarPoint τ (t, x)) :=
    (((contDiffOn_shellRegion hF).contDiffAt ((isOpen_shellRegion hF).mem_nhds hR)).differentiableAt
      (by simp)).comp (polarPoint τ (t, x)) ((differentiableAt_const u).prodMk differentiableAt_id)
  have h3 : DifferentiableAt ℝ (polarChart τ₀) (F u (polarPoint τ (t, x))) :=
    ((contDiffOn_polarChart hτ₀).contDiffAt ((isOpen_polarDomain q₀).mem_nhds hD)).differentiableAt
      (by simp)
  have hΦ : DifferentiableAt ℝ (pulledMap τ₀ F τ) ((u, t), x) :=
    ((contDiffOn_pulledMap hF hτ₀ hτ).contDiffAt
      ((isOpen_pulledSource hF hτ).mem_nhds ⟨ht, hR, hD⟩)).differentiableAt (by simp)
  have hι : HasFDerivAt (fun w : ℝ × R3 => (((u, w.1) : ℝ × ℝ), w.2))
      (((0 : ℝ × R3 →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ R3)).prod
        (ContinuousLinearMap.snd ℝ ℝ R3)) (t, x) :=
    ((hasFDerivAt_const u _).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have key : ∀ v : ℝ × R3, fderiv ℝ (pulledMap τ₀ F τ) ((u, t), x) ((0, v.1), v.2) =
      fderiv ℝ (polarChart τ₀) (F u (polarPoint τ (t, x)))
        (fderiv ℝ (F u) (polarPoint τ (t, x)) (fderiv ℝ (polarPoint τ) (t, x) v)) := fun v =>
    DFunLike.congr_fun ((hΦ.hasFDerivAt.comp (f := fun w : ℝ × R3 => (((u, w.1) : ℝ × ℝ), w.2))
      (t, x) hι).unique (h3.hasFDerivAt.comp (f := F u ∘ polarPoint τ) (t, x)
        (h2.hasFDerivAt.comp (t, x) h1.hasFDerivAt))) v
  rw [funext key]
  exact (bijective_fderiv_polarChart hτ₀ hD).comp
    ((bijective_fderiv_shellRegion hF hR).comp (bijective_fderiv_polarPoint hτ ht))

/-- The cobordism pulled back, as a family over the time and the height. -/
def pulledFamily : LevelFamily (ℝ × ℝ) :=
  (LevelFamily.ofCobordism S).comap (pulledSource hF q₀ τ) (isOpen_pulledSource hF hτ)
    (pulledMap τ₀ F τ) (contDiffOn_pulledMap hF hτ₀ hτ) (pulledParams S hF q₀ τ₀ q)
    (isOpen_pulledParams S hF hτ₀) (fun _ _ _ => mem_univ _)
    (fun U g hg p hp hU hc y => by
      obtain ⟨hUo, hgs, -, hsurj⟩ := (LevelFamily.ofCobordism S).isEquation' U g hg
      obtain ⟨w, hw⟩ := hsurj _ ⟨hU, hc⟩ y
      obtain ⟨v, hv⟩ := (bijective_fderiv_pulledMap_stage hF hτ₀ hτ hp).2 w
      refine ⟨((0, v.1), v.2), ?_⟩
      rw [fderiv_comp p ((hgs.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp))
        (((contDiffOn_pulledMap hF hτ₀ hτ).contDiffAt
          ((isOpen_pulledSource hF hτ).mem_nhds hp)).differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply]
      simp only at hv
      rw [hv, hw])
    fun K hK hKc => by
      set B : Set ((ℝ × ℝ) × S₃) := {w | w.1 ∈ K ∧ F w.1.1 (shellAt w.2 w.1.2) ∈ surfaceCone S q₀ τ₀}
      have hsh : Continuous fun w : (ℝ × ℝ) × S₃ => (w.1.1, shellAt w.2 w.1.2) :=
        (continuous_fst.comp continuous_fst).prodMk
          (continuous_shellAt.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      have hKp : IsCompact (K ×ˢ (univ : Set S₃)) := hKc.prod isCompact_univ
      have hFc : ContinuousOn (fun w : (ℝ × ℝ) × S₃ => F w.1.1 (shellAt w.2 w.1.2))
          (K ×ˢ (univ : Set S₃)) :=
        (contDiffOn_shellRegion hF).continuousOn.comp hsh.continuousOn
          fun w hw => (hK hw.1).2.1 w.2
      have hB : IsCompact B := by
        obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.1 hFc _ (isOpen_compl_surfaceCone S hτ₀)
        have : B = (K ×ˢ (univ : Set S₃)) \ O := by
          ext w
          refine ⟨fun hw => ⟨⟨hw.1, trivial⟩, fun hwO => ?_⟩, fun hw => ⟨hw.1.1, ?_⟩⟩
          · have h := (Set.ext_iff.1 hOe w).2 ⟨hwO, hw.1, trivial⟩
            exact h.1.2 hw.2
          · by_contra h
            exact hw.2 ((Set.ext_iff.1 hOe w).1
              ⟨⟨((hK hw.1.1).2.1 w.2).2.1, h⟩, hw.1⟩).1
        exact this ▸ hKp.diff hO
      have hne : ∀ w ∈ B, w.2 ≠ q := fun w hw e => (hK hw.1).2.2 (e ▸ hw.2)
      have hcont : ContinuousOn (fun w : (ℝ × ℝ) × S₃ => (w.1, invFun τ w.2)) B :=
        continuous_fst.continuousOn.prodMk ((contMDiffOn_invFun_sphereChart hτ).continuousOn.comp
          continuous_snd.continuousOn hne)
      convert hB.image_of_continuousOn hcont using 1
      ext ⟨z, x⟩
      constructor
      · rintro ⟨⟨hp, hc⟩, hz, -⟩
        exact ⟨(z, τ x), ⟨hz, hp.2.2, hc⟩, Prod.ext rfl (leftInverse_invFun hτ.2.1 x)⟩
      · rintro ⟨w, hw, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have he' : polarPoint τ (w.1.2, invFun τ w.2) = shellAt w.2 w.1.2 := by
          rw [polarPoint, apply_invFun_sphereChart hτ (hne w hw)]
        refine ⟨⟨⟨(hK hw.1).1, ?_, ?_⟩, ?_⟩, hw.1, trivial⟩
        · rw [he']; exact (hK hw.1).2.1 w.2
        · rw [he']; exact hw.2.1
        · show polarChart τ₀ (F w.1.1 (polarPoint τ (w.1.2, invFun τ w.2))) ∈ _
          rw [he']
          exact hw.2.2

/-- A time and a height of the unit interval at which the segment misses the cobordism are
parameters. -/
theorem mem_dom_pulledFamily {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : F u (shellAt q t) ∉ surfaceCone S q₀ τ₀) :
    (u, t) ∈ (pulledFamily S hF hτ₀ hτ).dom :=
  ⟨by linarith [ht.1], fun p => mem_shellRegion hF hu (shellAt_mem_roundShell p ht), hq⟩

end FloerLinks.Ball

end
