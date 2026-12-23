/-
The disc chart of an embedded closed disc.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Witnesses.ConformalParametrisation
import Canon.Lemmas.FloerAnalysis.NICE.ModelChart
import Canon.Models.InvarianceOfDomain.Final

/-!
# Disc charts of embedded closed discs

The conformal parametrisation of an embedded closed disc, extended to the plane by the radial
retraction, is a disc chart with the same interior and boundary.  By invariance of domain the image
of the open disc is open and the closed disc is not the whole surface.
-/

open Complex Metric Topology Filter Set
open scoped Manifold

open FloerAnalysis

namespace FurtherProofs.BorderedCells

/-- A closed disc embedded in a surface has open interior image and is not the whole surface. -/
theorem isOpen_image_ball_and_ne_univ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {e : ℂ → S} (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) :
    IsOpen (e '' ball 0 1) ∧ e '' closedBall 0 1 ≠ univ := by
  refine ⟨InvarianceOfDomain.isOpen_image_of_charted (E := ℂ) (F := ℂ) rfl isOpen_ball
    (he.mono ball_subset_closedBall) (hinj.mono ball_subset_closedBall), fun h => ?_⟩
  set g := Function.invFunOn e (closedBall (0 : ℂ) 1)
  have hg : Continuous g := continuousOn_univ.1
    (h ▸ continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) he hinj)
  have hgi : Function.Injective g := fun x y hxy => by
    obtain ⟨z, hz, rfl⟩ : x ∈ e '' closedBall 0 1 := h ▸ mem_univ x
    obtain ⟨w, hw, rfl⟩ : y ∈ e '' closedBall 0 1 := h ▸ mem_univ y
    rw [show g (e z) = z from hinj.leftInvOn_invFunOn hz,
      show g (e w) = w from hinj.leftInvOn_invFunOn hw] at hxy
    rw [hxy]
  have hopen : IsOpen (closedBall (0 : ℂ) 1) := by
    convert (InvarianceOfDomain.isOpenMap_of_charted (E := ℂ) (F := ℂ) rfl hg hgi).isOpen_range
    ext z
    constructor
    · exact fun hz => ⟨e z, hinj.leftInvOn_invFunOn hz⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨w, hw, rfl⟩ : x ∈ e '' closedBall 0 1 := h ▸ mem_univ x
      rwa [show g (e w) = w from hinj.leftInvOn_invFunOn hw]
  have h1 : (1 : ℂ) ∈ interior (closedBall (0 : ℂ) 1) := hopen.interior_eq.symm ▸ by simp
  rw [interior_closedBall _ one_ne_zero] at h1
  simp at h1

/-- **A disc chart of the closure of a domain** with boundary discs. -/
theorem exists_discChart_closure {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [PreconnectedSpace S] {W : Set S} {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ)
    (hψW : range ψ = W) (hWc : IsCompact (closure W)) (hne : closure W ≠ univ)
    (hloc : HasBoundaryDiscs W) :
    ∃ C : NICE.DiscChart S, BijOn C.param (closedBall 0 1) (closure W) ∧
      BijOn C.param (ball 0 1) W ∧ BijOn C.param (sphere 0 1) (frontier W) := by
  obtain ⟨G, F, hGc, -, hFG, -, hK, hU, hS, hGd, hFd⟩ :=
    exists_conformal_parametrisation_closure hψ hψW hWc hne hloc
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hr : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hrm : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hrc : Continuous r := ((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1)).ne').smul continuous_id
  have he' : EqOn (fun z => G (r z)) G (closedBall 0 1) := fun z hz => congrArg G (hr z hz)
  have hU' := hU.congr (he'.mono ball_subset_closedBall).symm
  exact ⟨⟨fun z => G (r z), F, hGc.comp_continuous hrc hrm,
    hGd.congr (he'.mono ball_subset_closedBall), fun z hz => (congrArg F (he' hz)).trans (hFG z hz),
    hU'.image_eq ▸ hψW ▸ hψ.isOpenMap.isOpen_range, hU'.image_eq ▸ hFd⟩, hK.congr he'.symm, hU',
    hS.congr (he'.mono sphere_subset_closedBall).symm⟩


/-- **A disc chart of an embedded closed disc**, with the same closed disc, interior and
boundary. -/
theorem exists_discChart {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [PreconnectedSpace S] {e : ℂ → S} (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) (ho : IsOpen (e '' ball 0 1))
    (hne : e '' closedBall 0 1 ≠ univ) :
    ∃ C : NICE.DiscChart S, BijOn C.param (closedBall 0 1) (e '' closedBall 0 1) ∧
      BijOn C.param (ball 0 1) (e '' ball 0 1) ∧
      BijOn C.param (sphere 0 1) (e '' sphere 0 1) := by
  obtain ⟨ψ, hψ, hψU, hcl, hfr, hloc⟩ := exists_isOpenEmbedding_of_disc he hinj ho
  rw [← hcl, ← hfr]
  exact exists_discChart_closure hψ hψU
    (hcl ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn he) (hcl ▸ hne) hloc

/-- A half disc embedded at a boundary point, with the open half disc in `W` and the diameter in
the boundary, gives a boundary disc there. -/
theorem exists_boundaryDisc_of_halfDisc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {W : Set S} {z : S} {η : ℂ → S}
    (hη : ContinuousOn η (closedBall 0 1 ∩ {w | 0 ≤ w.im}))
    (hinj : InjOn η (closedBall 0 1 ∩ {w | 0 ≤ w.im})) (h0 : η 0 = z)
    (hin : ∀ w ∈ ball (0 : ℂ) 1, 0 < w.im → η w ∈ W)
    (hfr : ∀ w ∈ closedBall (0 : ℂ) 1, w.im = 0 → η w ∈ frontier W) (hW : IsOpen W)
    (hcov : ∀ᶠ x in 𝓝 z, x ∈ W → x ∈ η '' (closedBall 0 1 ∩ {w | 0 ≤ w.im})) :
    ∃ (e : ℂ → S) (a : ℂ), ContinuousOn e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
      IsOpen (e '' ball 0 1) ∧ a ∈ sphere (0 : ℂ) 1 ∧ e a = z ∧ e '' ball 0 1 ⊆ W ∧
      (∀ᶠ x in 𝓝 z, x ∈ W → x ∈ e '' ball 0 1) ∧
      ∀ᶠ x in 𝓝 z, x ∈ e '' sphere 0 1 → x ∈ frontier W := by
  set H := closedBall (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}
  have hH : IsCompact H :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  have hHi : ball (0 : ℂ) 1 ∩ {w | 0 < w.im} ⊆ interior H :=
    interior_maximal (fun w hw => ⟨ball_subset_closedBall hw.1, (show 0 < w.im from hw.2).le⟩)
      (isOpen_ball.inter (isOpen_lt continuous_const continuous_im))
  have hHi' : interior H ⊆ ball (0 : ℂ) 1 ∩ {w | 0 < w.im} := by
    rw [interior_inter, interior_closedBall _ one_ne_zero]
    exact inter_subset_inter_right _ (Complex.interior_setOfPred_le_im 0).le
  have hne : (interior H).Nonempty :=
    ⟨((1 / 2 : ℝ) : ℂ) * I, hHi ⟨by simp; norm_num, by simp⟩⟩
  obtain ⟨h, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_im_ge 0)) hne hH.isBounded
  rw [hH.isClosed.closure_eq] at hc
  have hsymm : ∀ {A : Set ℂ} {B : Set ℂ}, h '' A = B → h.symm '' B = A := fun {A B} hAB => by
    rw [← hAB, ← image_comp, h.symm_comp_self, image_id]
  have himg : ∀ A : Set ℂ, (fun w => η (h.symm w)) '' A = η '' (h.symm '' A) := fun A => by
    rw [image_image]
  have h0H : (0 : ℂ) ∈ H := ⟨mem_closedBall_self zero_le_one, le_refl (0 : ℝ)⟩
  have h0f : (0 : ℂ) ∈ frontier H :=
    ⟨subset_closure h0H, fun h' => lt_irrefl (0 : ℝ) (hHi' h').2⟩
  have hfar : IsClosed (η '' (H ∩ sphere 0 1)) :=
    ((hH.inter_right isClosed_sphere).image_of_continuousOn (hη.mono inter_subset_left)).isClosed
  have hfar0 : z ∉ η '' (H ∩ sphere 0 1) := by
    rintro ⟨w, hw, hwz⟩
    have : w = 0 := hinj hw.1 h0H (hwz.trans h0.symm)
    simp [this] at hw
  have hkey : ∀ w ∈ frontier H, w ∈ sphere (0 : ℂ) 1 ∨ η w ∈ frontier W := by
    intro w hw
    have hwH : w ∈ H := hH.isClosed.frontier_subset hw
    rcases eq_or_lt_of_le (mem_closedBall.1 hwH.1) with h1 | h1
    · exact Or.inl h1
    · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.im from hwH.2) with h2 | h2
      · exact Or.inr (hfr w hwH.1 h2.symm)
      · exact absurd (hHi ⟨h1, h2⟩) hw.2
  refine ⟨fun w => η (h.symm w), h 0, hη.comp h.symm.continuous.continuousOn fun w hw =>
    (hsymm hc).le (mem_image_of_mem _ hw), fun v hv w hw hvw => h.symm.injective
      (hinj ((hsymm hc).le (mem_image_of_mem _ hv)) ((hsymm hc).le (mem_image_of_mem _ hw)) hvw),
    ?_, hf ▸ mem_image_of_mem h h0f, by simp [h0], ?_, ?_, ?_⟩
  · rw [himg, hsymm hi]
    exact InvarianceOfDomain.isOpen_image_of_charted (E := ℂ) (F := ℂ) rfl isOpen_interior
      (hη.mono interior_subset) (hinj.mono interior_subset)
  · rw [himg, hsymm hi]
    rintro _ ⟨w, hw, rfl⟩
    exact hin w (hHi' hw).1 (hHi' hw).2
  · filter_upwards [hcov, hfar.isOpen_compl.mem_nhds hfar0] with x hx hxfar hxW
    obtain ⟨w, hw, rfl⟩ := hx hxW
    rw [himg, hsymm hi]
    by_contra hwi
    rcases hkey w ⟨subset_closure hw, fun h' => hwi ⟨w, h', rfl⟩⟩ with h1 | h1
    · exact hxfar ⟨w, ⟨hw, h1⟩, rfl⟩
    · exact (hW.frontier_eq ▸ h1).2 hxW
  · filter_upwards [hfar.isOpen_compl.mem_nhds hfar0] with x hxfar hx
    rw [himg, hsymm hf] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact (hkey w hw).resolve_left fun h1 =>
      hxfar ⟨w, ⟨hH.isClosed.frontier_subset hw, h1⟩, rfl⟩

end FurtherProofs.BorderedCells
