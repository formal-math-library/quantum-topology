/-
An isotopy which moves a compact set off a disc.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ExchangeChart
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.RadialPush
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Clearing a disc

A compact set which misses one interior point of a disc with smooth rim is moved off the whole
disc by an isotopy supported as close to the disc as one likes: in smooth coordinates in which the
disc is round, carry the point to the centre and push radially.

## Main results

* `Sutured.Slides.exists_isotopy_in_coordinates`: families of the plane read in coordinates.
* `Sutured.Slides.exists_isotopy_clearing`: the isotopy.
-/

open Set Function Filter Topology Metric Canon
open scoped Manifold ContDiff
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace Sutured.Slides

/-- A family of the plane supported in the source of smooth coordinates is read in them as an
ambient isotopy of the surface. -/
theorem exists_isotopy_in_coordinates {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℝ, ℂ) ∞ Y] [T2Space Y] (Ψ : OpenPartialHomeomorph ℂ Y)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ Ψ.source)
    (hΨ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target) {U : Set ℂ} (hU : U ⊆ Ψ.source)
    {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily U Θ) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (Ψ '' U)ᶜ, ∀ t, ∀ z ∈ Ψ.source, A.map t (Ψ z) = Ψ (Θ t z) := by
  rcases eq_empty_or_nonempty Ψ.source with he | hne
  · exact ⟨AmbientIsotopy.refl, fun t z hz => absurd hz (he ▸ notMem_empty z)⟩
  let O : TopologicalSpace.Opens ℂ := ⟨Ψ.source, Ψ.open_source⟩
  have : Nonempty O := hne.to_subtype
  obtain ⟨C, hC, hCU, hid⟩ := hΘ.2.2.2
  have hmem : ∀ t (z : O), Θ t z ∈ O := fun t z => (hΘ.mono hU).mapsTo t z.2
  let g : ℝ → O → O := fun t z => ⟨Θ t z, hmem t z⟩
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × O => g q.1 q.2 := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff O _ p).1
      ((hΘ.1.contMDiff.comp (contMDiff_fst.prodMk_space
        ((contMDiff_subtype_val (U := O)).comp contMDiff_snd))) p)
  have hval : ∀ z : O, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) z :=
    fun z => (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hgb : ∀ t, Bijective (g t) := fun t =>
    ⟨fun a b h => Subtype.ext ((hΘ.bijective t).1 (congrArg Subtype.val h)), fun z => by
      obtain ⟨x, hx⟩ := (hΘ.bijective t).2 z
      exact ⟨⟨x, ((hΘ.mono hU).mem_iff t x).1 (hx ▸ z.2)⟩, Subtype.ext hx⟩⟩
  have hgd : ∀ t (z : O), Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g t) z) := fun t z => by
    have h : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Θ t ∘ Subtype.val) z) := by
      rw [mfderiv_comp z ((hΘ.contDiff t).contMDiff.mdifferentiableAt (by simp)) (hval z),
        Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv]
      exact hΘ.bijective_fderiv t z
    have hgt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g t) :=
      hg.comp (contMDiff_const.prodMk contMDiff_id)
    rw [show Θ t ∘ Subtype.val = Subtype.val ∘ g t from rfl,
      mfderiv_comp z (hval _) (hgt.mdifferentiableAt (by simp)),
      Manifold.mfderiv_opens_subtype_val] at h
    exact h
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ Y ∞ :=
    ⟨Ψ.toPartialEquiv, Ψ.open_source, Ψ.open_target, hΨ, hΨ'⟩
  set ψ : O → Y := fun z => Ψ z with hψ
  have hψs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ :=
    hΨ.comp_contMDiff contMDiff_subtype_val fun z => z.2
  have hψd : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z) := fun z => by
    rw [hψ, show (fun z : O => Ψ z) = Ψ ∘ Subtype.val from rfl,
      mfderiv_comp z ((hΨ.contMDiffAt (Ψ.open_source.mem_nhds z.2)).mdifferentiableAt (by simp))
        (hval z), Manifold.mfderiv_opens_subtype_val]
    exact ((show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ (z : ℂ) from
      ⟨Φ, z.2, fun _ _ => rfl⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨A, hA, hAψ, hAid, hAC⟩ := Manifold.exists_diffeomorph_family_extend
    (show IsOpenEmbedding ψ from Ψ.isOpenEmbedding_restrict) hψs hψd hg hgb hgd
    (C := Subtype.val ⁻¹' C) (Subtype.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hU (hCU hz)⟩, rfl⟩]))
    fun t z hz => Subtype.ext (hid t z hz)
  exact ⟨⟨A, hA, fun p =>
      Manifold.contMDiffAt_symm_family hA BoundarylessManifold.isInteriorPoint,
    fun x => hAid 0 (funext fun z => Subtype.ext (hΘ.2.1 z)) x, fun t x hx =>
      hAC t x fun ⟨z, hz, hzx⟩ => hx ⟨z, hCU hz, hzx⟩⟩, fun t z hz => hAψ t ⟨z, hz⟩⟩

/-- **Clearing a disc.**  A compact set missing an interior point of a disc with smooth rim is
carried off the disc by an isotopy supported in a compact set off a given closed set that the disc
misses. -/
theorem exists_isotopy_clearing {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℝ, ℂ) ∞ Y] [T2Space Y] [SecondCountableTopology Y] {g : ℂ → Y}
    (hg : IsDiscMap g) {c : Circle → Y} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hr : g '' sphere 0 1 = range c) {K : Set Y} (hK : IsCompact K) {z₀ : Y}
    (hz₀ : z₀ ∈ g '' ball 0 1) (hz₀K : z₀ ∉ K) {F : Set Y} (hF : IsClosed F)
    (hFD : Disjoint F (g '' closedBall 0 1)) :
    ∃ B : Set Y, IsCompact B ∧ Disjoint B F ∧
      ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) Bᶜ, Disjoint (A.map 1 '' K) (g '' closedBall 0 1) := by
  obtain ⟨Ψ, hsrc, hΨ, hΨ', hcl, -, hball⟩ := exists_discChart hg hc hr
  rw [← hball] at hz₀
  rw [← hcl] at hFD ⊢
  obtain ⟨x₀, hx₀, rfl⟩ := hz₀
  -- a larger round disc in the coordinates
  have hO : IsOpen (Ψ.source ∩ Ψ ⁻¹' Fᶜ) := Ψ.isOpen_inter_preimage hF.isOpen_compl
  have hsub : closedBall (0 : ℂ) 1 ⊆ Ψ.source ∩ Ψ ⁻¹' Fᶜ := fun x hx =>
    ⟨hsrc hx, fun h => disjoint_left.1 hFD h (mem_image_of_mem Ψ hx)⟩
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hO hsub
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  set R : ℝ := 1 + δ
  have hR : 0 < R := by linarith
  have hRO : closedBall (0 : ℂ) R ⊆ Ψ.source ∩ Ψ ⁻¹' Fᶜ := by
    simpa [R, add_comm] using hδO
  set Q : Set ℂ := closedBall 0 R
  have hQs : Q ⊆ Ψ.source := fun x hx => (hRO hx).1
  -- first the point goes to the centre
  obtain ⟨Θ₁, hΘ₁, hΘ₁x⟩ := Manifold.exists_isSupportedFamily_apply_eq (isOpen_ball (x := (0 : ℂ))
    (ε := 1)) (convex_ball _ _).isPreconnected hx₀ (mem_ball_self one_pos)
  have hbs : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball (by linarith)
  set K₁ : Set ℂ := Θ₁ 1 '' (Q ∩ Ψ ⁻¹' K)
  have hK₁c : IsClosed K₁ := by
    have hKQ : IsCompact (Q ∩ Ψ ⁻¹' K) :=
      (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        ((Ψ.continuousOn.mono hQs).preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed)
        inter_subset_left
    exact (hKQ.image (hΘ₁.contDiff 1).continuous).isClosed
  have h0 : (0 : ℂ) ∉ K₁ := by
    rintro ⟨x, ⟨-, hxK⟩, hx⟩
    exact hz₀K ((hΘ₁.bijective 1).1 (hx.trans hΘ₁x.symm) ▸ hxK)
  obtain ⟨η, hη, hηK⟩ := Metric.isOpen_iff.1 hK₁c.isOpen_compl 0 h0
  -- then everything outside a small disc goes beyond the unit circle
  set P : Set ℂ := {y ∈ Q | min η 1 ≤ ‖y‖}
  have hgauge : ∀ y : ℂ, gauge Q y = ‖y‖ / R := fun y => by
    rw [gauge_closedBall hR.le]
  obtain ⟨Θ₂, hΘ₂, hP⟩ := Manifold.exists_supportedFamily_radialPush (Q := Q)
    (N := {y : ℂ | 1 < ‖y‖}) (P := P) (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [interior_closedBall _ hR.ne']; exact mem_ball_self hR)
    (isOpen_lt continuous_const continuous_norm)
    (by
      rw [frontier_closedBall _ hR.ne']
      exact fun y hy => by rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hy]; linarith)
    (fun y hy => hy.1) (b := min η 1 / R / 2) (c := min η 1 / R)
    (div_nonneg (div_nonneg (lt_min hη one_pos).le hR.le) two_pos.le)
    (by
      have : min η 1 / R ≤ 1 := (div_le_one hR).2 ((min_le_right _ _).trans (by linarith))
      linarith)
    (half_lt_self (div_pos (lt_min hη one_pos) hR))
    fun y hy => by
      rw [hgauge]
      gcongr
      exact hy.2
  have hΘ₂' : Manifold.IsSupportedFamily (ball 0 R) Θ₂ :=
    hΘ₂.mono (inter_subset_left.trans (interior_closedBall _ hR.ne').subset)
  obtain ⟨A, hA⟩ := exists_isotopy_in_coordinates Ψ hΨ hΨ' (U := ball 0 R)
    (ball_subset_closedBall.trans hQs) (hΘ₂'.comp (hΘ₁.mono hbs))
  have hB : IsCompact (Ψ '' Q) :=
    (isCompact_closedBall _ _).image_of_continuousOn (Ψ.continuousOn.mono hQs)
  refine ⟨Ψ '' Q, hB, disjoint_left.2 ?_,
    A.restrict (compl_subset_compl.2 (image_mono ball_subset_closedBall)), disjoint_left.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hRO hx).2
  rintro _ ⟨w, hw, rfl⟩ ⟨x, hx, hxw⟩
  have hwQ : w ∈ Ψ '' Q := by
    by_contra h
    have hxw' : Ψ x = A.map 1 w := hxw
    rw [A.map_eq_self 1 w fun h' => h (image_mono ball_subset_closedBall h')] at hxw'
    exact h ⟨x, closedBall_subset_closedBall (by linarith) hx, hxw'⟩
  obtain ⟨y, hy, rfl⟩ := hwQ
  have he : x = Θ₂ 1 (Θ₁ 1 y) :=
    Ψ.injOn (hsrc hx)
      (((hΘ₂'.comp (hΘ₁.mono hbs)).mono (ball_subset_closedBall.trans hQs)).mapsTo 1 (hQs hy))
      (hxw.trans (hA 1 y (hQs hy)))
  have hy₁ : Θ₁ 1 y ∈ P := by
    refine ⟨((hΘ₁.mono (hbs.trans ball_subset_closedBall)).mapsTo 1 hy), ?_⟩
    have : Θ₁ 1 y ∈ K₁ := ⟨y, ⟨hy, hw⟩, rfl⟩
    by_contra hlt
    exact hηK (mem_ball_zero_iff.2 ((not_le.1 hlt).trans_le (min_le_left _ _))) this
  have : 1 < ‖x‖ := he ▸ (hP (mem_image_of_mem _ hy₁)).1
  linarith [mem_closedBall_zero_iff.1 hx]

end Sutured.Slides

end
