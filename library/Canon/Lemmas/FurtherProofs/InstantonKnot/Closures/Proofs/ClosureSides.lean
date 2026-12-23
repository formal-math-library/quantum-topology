/-
The two sides of the surface of a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ClosureFold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.Surface.TypeCompact

/-!
# The two sides of the surface of a closure

The dual map of a closure leaves the sutured manifold through `R₊` with growing angle.  So a collar
of the surface to which it is dual reaches into the upper part of the closure at negative times and
into its lower part at positive times.

## Main results

* `InstantonKnot.eventually_sides`
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

/-- A function that grows outwards has smaller values inside. -/
theorem frequently_lt_of_isOutwardPointing {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {F : M → ℝ} {p : M} (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F p) {ν : TangentSpace I p}
    (hν : Manifold.IsOutwardPointing I p ν)
    (h : 0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) F p ν)) : ∃ᶠ x in 𝓝 p, F x < F p := by
  obtain ⟨-, ε, hε, hin⟩ := hν
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I p p + t • (-@id E ν) ∈ range I := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have := interior_subset (hin t ht.1 ht.2)
    rwa [sub_eq_add_neg, ← smul_neg] at this
  obtain ⟨-, hlim⟩ := Manifold.tendsto_slope_writtenInExtChartAt hF _ hu
  have hc : Tendsto (fun t : ℝ => (extChartAt I p).symm (extChartAt I p p + t • (-@id E ν)))
      (𝓝[>] 0) (𝓝 p) := by
    have h1 : Tendsto (fun t : ℝ => extChartAt I p p + t • (-@id E ν)) (𝓝[>] 0)
        (𝓝 (extChartAt I p p)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have h2 := (continuousAt_extChartAt_symm (I := I) p).tendsto.comp h1
    rwa [extChartAt_to_inv] at h2
  have hneg : (show ℝ from mfderiv I 𝓘(ℝ, ℝ) F p (-@id E ν)) < 0 := by
    have h3 : (show ℝ from mfderiv I 𝓘(ℝ, ℝ) F p (-@id E ν)) =
      -(show ℝ from mfderiv I 𝓘(ℝ, ℝ) F p ν) := map_neg (mfderiv I 𝓘(ℝ, ℝ) F p) ν
    rw [h3]
    exact neg_neg_of_pos h
  refine hc.frequently (Eventually.frequently ?_)
  filter_upwards [hlim.eventually_lt_const hneg, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have h4 : t⁻¹ * (F ((extChartAt I p).symm (extChartAt I p p + t • (-@id E ν))) - F p) < 0 := ht
  linarith [(pos_iff_neg_of_mul_neg h4).1 (inv_pos.2 ht0)]

section

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] [CompactSpace S]

/-- Near the middle of a collar the dual map tells the sides apart, uniformly. -/
theorem IsDual.exists_band {θ : Y → ℂ} {u : S × ℝ → Y} (h : IsDual θ u) (hu : IsOpenEmbedding u) :
    ∃ δ > 0, ∀ p, ∀ t, |t| < δ →
      ((θ (u (p, t))).im < 0 ↔ t < 0) ∧ (0 < (θ (u (p, t))).im ↔ 0 < t) := by
  obtain ⟨δ, hδ, hre⟩ := InstantonKnot.exists_band (P := fun w => 0 < (θ (u w)).re) fun p => by
    have h1 : θ (u (p, 0)) = 1 := (h.eq_one_iff _).2 ⟨p, rfl⟩
    exact (Complex.continuous_re.comp (h.continuous.comp hu.continuous)).continuousAt.eventually
      (lt_mem_nhds (by simp [h1]))
  have h0 : ∀ p, ∀ t, |t| < δ → (θ (u (p, t))).im = 0 → t = 0 := fun p t ht him => by
    have h1 : θ (u (p, t)) = 1 := by
      have h2 := h.norm_eq_one (u (p, t))
      rw [← Complex.re_add_im (θ (u (p, t))), him] at h2
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hre p t ht)] at h2
      exact Complex.ext h2 him
    obtain ⟨p', hp⟩ := (h.eq_one_iff _).1 h1
    exact (Prod.mk.inj (hu.injective hp)).2.symm
  have hc : ∀ p, Continuous fun t => (θ (u (p, t))).im := fun p =>
    Complex.continuous_im.comp (h.continuous.comp (hu.continuous.comp (by fun_prop)))
  have hneg : ∀ p, ∀ t, |t| < δ → t < 0 → (θ (u (p, t))).im < 0 := fun p t ht hlt => by
    by_contra h1
    obtain ⟨s, hs, hs0⟩ := ((h.im_neg p).and (Ioo_mem_nhdsLT hlt)).exists
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs0.1.le (hc p).continuousOn ⟨hs.le, not_lt.1 h1⟩
    have := h0 p r (abs_lt.2 ⟨by linarith [hr.1, (abs_lt.1 ht).1], by linarith [hr.2, hs0.2]⟩) hr0
    linarith [hr.2, hs0.2]
  have hpos : ∀ p, ∀ t, |t| < δ → 0 < t → 0 < (θ (u (p, t))).im := fun p t ht hlt => by
    by_contra h1
    obtain ⟨s, hs, hs0⟩ := ((h.im_pos p).and (Ioo_mem_nhdsGT hlt)).exists
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs0.2.le (hc p).continuousOn ⟨not_lt.1 h1, hs.le⟩
    have := h0 p r (abs_lt.2 ⟨by linarith [hr.1, hs0.1], hr.2.trans_lt (abs_lt.1 ht).2⟩) hr0
    linarith [hr.1, hs0.1]
  have hz : ∀ p, (θ (u (p, 0))).im = 0 := fun p => by simp [(h.eq_one_iff _).2 ⟨p, rfl⟩]
  refine ⟨δ, hδ, fun p t ht => ?_⟩
  rcases lt_trichotomy t 0 with h1 | rfl | h1
  · have := hneg p t ht h1
    exact ⟨iff_of_true this h1, iff_of_false this.not_gt h1.not_gt⟩
  · simp [hz]
  · have := hpos p t ht h1
    exact ⟨iff_of_false this.not_gt h1.not_gt, iff_of_true this h1⟩

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y}

theorem isClosed_corners (γ : SuturedManifold o) : IsClosed γ.corners := by
  refine (isCompact_iUnion fun i => IsCompact.image ?_ (γ.collar i).contMDiff.continuous).isClosed
  rw [show {p : Circle × ℝ | p.2 = 1 ∨ p.2 = -1} = univ ×ˢ ({1, -1} : Set ℝ) by ext; simp]
  exact isCompact_univ.prod (toFinite _).isCompact

theorem contMDiffAt_inclM (C : γ.Closure oY) {x : M} (hx : x ∉ γ.corners) :
    ContMDiffAt (𝓡∂ 3) I ∞ C.inclM x :=
  C.contMDiffOn_inclM.contMDiffAt ((isClosed_corners γ).isOpen_compl.mem_nhds hx)

/-- The points of a collar beyond an annulus. -/
theorem collar_notMem_annuli (i : Fin γ.numAnnuli) {p : Circle × ℝ} (hp : 1 < |p.2|) :
    γ.collar i p ∉ γ.annuli := fun h => by
  obtain ⟨j, p', hp', he⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by_contra fun hij =>
    disjoint_left.1 (γ.collar_disjoint hij) (mem_range_self p') (he ▸ mem_range_self p)
  rw [← (γ.collar_isEmbedding j).injective he] at hp
  exact hp.not_ge (abs_le.2 hp')

theorem corners_subset_annuli : γ.corners ⊆ γ.annuli :=
  iUnion_mono fun i => image_mono fun p hp => by
    rcases (show p.2 = 1 ∨ p.2 = -1 from hp) with h | h <;> simp [h]

variable [T2Space Y] {S : Type*} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
  {T : Type*} [TopologicalSpace T] {f : M → ℝ} {g : ℝ → ℝ}

/-- **The sides of the surface of a closure.** -/
theorem eventually_sides (h : IsHeight γ f g) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    (τ : T ≃ₜ C.T) {u : S × ℝ → Y} (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) :
    (∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), w.2 < 0 → ∃ x, pieces C τ x = u w ∧ 0 < piecesHeight f g x) ∧
      ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), 0 < w.2 → ∃ x, pieces C τ x = u w ∧ piecesHeight f g x < 0 := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  have : CompactSpace T := τ.symm.surjective.compactSpace τ.symm.continuous
  have hu0 : range (fun p => u (p, 0)) = pieces C τ '' {x | piecesHeight f g x = 1} := by
    rw [image_pieces_top h]
    ext y
    rw [← hd.eq_one_iff, C.dual_eq_one]
    rfl
  refine (isFolding_pieces h C τ).eventually_sides (continuous_piecesHeight h) hu hu0
    (fun δ hδ => ?_) ?_
  · obtain ⟨δ', hδ', hsign⟩ := hd.exists_band hu
    set x₀ := γ.collar i (1, 2)
    have hx₀ : x₀ ∈ γ.rPlus := (γ.mem_rPlus_iff i _).2 (by norm_num)
    have hx₀a : x₀ ∉ γ.annuli := collar_notMem_annuli i (by norm_num)
    have hdiff := contMDiffAt_inclM C fun hx => hx₀a (corners_subset_annuli hx)
    have hθ := C.contMDiff_dual.mdifferentiable (by simp) (C.inclM x₀)
    have h1 : C.dual (C.inclM x₀) = 1 := (C.dual_eq_one _).2 (.inl ⟨x₀, hx₀, rfl⟩)
    obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
      (show (𝓡∂ 3).IsBoundaryPoint x₀ from γ.collar_subset i (mem_range_self _))
    have hout := C.dual_outward x₀ ⟨hx₀, hx₀a⟩ ν hν
    rw [angularForm_eq_im h1] at hout
    have hi := hdiff.mdifferentiableAt (by simp)
    let F : M → ℝ := fun x => (C.dual (C.inclM x)).im
    have hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F x₀ :=
      (Complex.imCLM.differentiableAt.mdifferentiableAt).comp x₀ (hθ.comp x₀ hi)
    have hFν : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x₀ ν) = (show ℂ from
        mfderiv I 𝓘(ℝ, ℂ) C.dual (C.inclM x₀) (mfderiv (𝓡∂ 3) I C.inclM x₀ ν)).im :=
      (mfderiv_im (hθ.comp x₀ hi) ν).trans (congrArg Complex.im (mfderiv_comp_apply x₀ hθ hi ν))
    have hfreq := frequently_lt_of_isOutwardPointing hF hν
      (((pos_iff_pos_of_mul_pos hout).1 (by positivity)).trans_eq hFν.symm)
    obtain ⟨p₀, hp₀⟩ := (hd.eq_one_iff _).1 h1
    obtain ⟨x, hx, hx0, ⟨p, t⟩, ht, hxw⟩ := hfreq.and_eventually
      ((h.continuous.continuousAt.eventually (lt_mem_nhds (show 0 < f x₀ by
        rw [(h.eq_one_iff _).2 hx₀]; exact one_pos))).and
      (C.inclM.continuous.continuousAt.eventually ((hu.isOpenMap _ (isOpen_lt continuous_snd.abs
        (continuous_const (y := min δ δ')))).mem_nhds
          ⟨(p₀, 0), by simpa using ⟨hδ, hδ'⟩, hp₀⟩))) |>.exists
    have ht' : |t| < min δ δ' := ht
    have hx' : (C.dual (u (p, t))).im < 0 := by
      have : (C.dual (C.inclM x)).im < (C.dual (C.inclM x₀)).im := hx
      rwa [h1, ← hxw, Complex.one_im] at this
    exact ⟨p, t, ⟨(abs_lt.1 (ht'.trans_le (min_le_left _ _))).1,
      (hsign p t (ht'.trans_le (min_le_right _ _))).1.1 hx'⟩, .inl x, hxw.symm, hx0⟩
  · have : ConnectedSpace C.T := C.isOfType.connectedSpace
    obtain ⟨y⟩ : Nonempty C.T := inferInstance
    let b : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
    have hb : b ∈ closure (Ioi b) := by
      rw [closure_Ioi' ⟨⟨1, by norm_num⟩, show (-1 : ℝ) < 1 by norm_num⟩]
      exact self_mem_Ici
    refine ⟨.inr (b, τ.symm y), (h.eq_neg_one_iff' _ b.2).2 rfl,
      map_mem_closure (f := fun t : Icc (-1 : ℝ) 1 => (.inr (t, τ.symm y) : M ⊕ Icc (-1 : ℝ) 1 × T))
        (by fun_prop) hb fun t ht => ?_⟩
    exact lt_of_le_of_ne (h.neg_one_le' t) fun he => ne_of_gt (show b < t from ht)
      (Subtype.ext ((h.eq_neg_one_iff' t t.2).1 he.symm))

/-- Near the surface of a closure the dual map has negative imaginary part above and positive
imaginary part below. -/
theorem eventually_im_dual (h : IsHeight γ f g) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    (τ : T ≃ₜ C.T) {u : S × ℝ → Y} (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) {y : Y}
    (hy : y ∈ C.surface) : ∀ᶠ y' in 𝓝 y, ∀ x, pieces C τ x = y' →
      (0 < piecesHeight f g x → piecesHeight f g x ≠ 1 → (C.dual y').im < 0) ∧
        (piecesHeight f g x < 0 → piecesHeight f g x ≠ -1 → 0 < (C.dual y').im) := by
  obtain ⟨p, rfl⟩ := (hd.eq_one_iff y).1 ((C.dual_eq_one y).2 hy)
  obtain ⟨δ, hδ, hsign⟩ := hd.exists_band hu
  obtain ⟨h1, h2⟩ := eventually_sides h i C τ hu hd
  have h3 : ∀ᶠ w in 𝓝 (p, (0 : ℝ)), |w.2| < δ :=
    continuous_snd.abs.continuousAt.eventually_lt_const (by simpa using hδ)
  have h0 : ∀ q x, pieces C τ x = u (q, 0) → piecesHeight f g x = 1 ∨ piecesHeight f g x = -1 := by
    intro q x hx
    have : u (q, 0) ∈ pieces C τ '' {x | piecesHeight f g x = 1} := by
      rw [image_pieces_top h]
      exact (C.dual_eq_one _).1 ((hd.eq_one_iff _).2 ⟨q, rfl⟩)
    obtain ⟨x', hx', he⟩ := this
    rcases (isFolding_pieces h C τ).height _ _ (hx.trans he.symm) with h4 | h4 | h4
    exacts [.inl (h4.trans hx'), .inl h4.1, .inr h4.1]
  rw [← hu.map_nhds_eq, eventually_map]
  filter_upwards [h1 p, h2 p, h3] with ⟨q, t⟩ hq1 hq2 ht x hx
  have hh := (isFolding_pieces h C τ).height
  refine ⟨fun h4 h5 => (hsign q t ht).1.2 ?_, fun h4 h5 => (hsign q t ht).2.2 ?_⟩
  · rcases lt_trichotomy t 0 with h6 | rfl | h6
    · exact h6
    · rcases h0 q x hx with h6 | h6
      exacts [absurd h6 h5, absurd h4 (by rw [h6]; norm_num)]
    · obtain ⟨x', hx', h7⟩ := hq2 h6
      rcases hh _ _ (hx.trans hx'.symm) with h8 | h8 | h8
      exacts [absurd h7 (h8 ▸ h4).not_gt, absurd h8.1 h5, absurd h4 (by rw [h8.1]; norm_num)]
  · rcases lt_trichotomy t 0 with h6 | rfl | h6
    · obtain ⟨x', hx', h7⟩ := hq1 h6
      rcases hh _ _ (hx.trans hx'.symm) with h8 | h8 | h8
      exacts [absurd h7 (h8 ▸ h4).not_gt, absurd h4 (by rw [h8.1]; norm_num), absurd h8.1 h5]
    · rcases h0 q x hx with h6 | h6
      exacts [absurd h4 (by rw [h6]; norm_num), absurd h6 h5]
    · exact h6

end FurtherProofs.InstantonKnot
