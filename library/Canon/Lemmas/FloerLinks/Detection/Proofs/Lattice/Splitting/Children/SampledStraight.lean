/-
Lemmas only: a placed sheet is straight near the coarse lines of old sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledFacts
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledRaise
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlanarSector

/-!
# Straight crossings in fine samplings

Where the map is near one in a sector that reaches an old sheet at a fine vertex on two coarse
planes, the third plane is not coarse and the imaginary part depends on the coordinate along its
axis alone, with a derivative that is not zero.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.straight_near_line`,
  `FloerLinks.Lattice.IsPlacedSheet.straight_in_window`
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open FloerLinks.Sampling (point vertexVector coords)
open Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- In a ball where the imaginary part is a function of one coordinate with a positive rate its
other partial derivatives vanish and that one does not. -/
theorem imPartial_of_flat (hN : 0 < N) {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {r : Plane}
    {z : ℝ × ℝ × ℝ} {ρ k : ℝ} (hk : 0 < k)
    (hflat : ∀ x ∈ ball z ρ, ∀ x' ∈ ball z ρ,
      (coords x (Sampling.axisIndex r) = coords x' (Sampling.axisIndex r) →
        (G (latticeSpace N x)).im = (G (latticeSpace N x')).im) ∧
      k * |coords x (Sampling.axisIndex r) - coords x' (Sampling.axisIndex r)| ≤
        |(G (latticeSpace N x)).im - (G (latticeSpace N x')).im|)
    {y : Space} (hy : latticeCoords N y ∈ ball z ρ) :
    imPartial G y r ≠ 0 ∧ ∀ q, q ≠ r → imPartial G y q = 0 := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hcont : ∀ u : Space, Continuous fun t : ℝ => latticeCoords N (y + t • u) := fun u => by
    rw [← hT]
    fun_prop
  have hnear : ∀ u : Space, ∀ᶠ t in 𝓝 (0 : ℝ), latticeCoords N (y + t • u) ∈ ball z ρ := fun u =>
    (hcont u).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hy))
  have hcoord : ∀ (q : Plane) (t : ℝ), coords (latticeCoords N
      (y + t • EuclideanSpace.single (axisIndex q) (1 : ℝ))) (Sampling.axisIndex r) =
        coords (latticeCoords N y) (Sampling.axisIndex r) + if q = r then t * N else 0 := by
    intro q t
    rw [coords_eq_pointCoord, coords_eq_pointCoord, pointCoord_latticeCoords,
      pointCoord_latticeCoords]
    cases q <;> cases r <;> simp [axisIndex, add_mul]
  have hder : ∀ q, HasDerivAt
      (fun t : ℝ => (G (y + t • EuclideanSpace.single (axisIndex q) (1 : ℝ))).im)
      (imPartial G y q) 0 := fun q => by
    have h₁ : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single (axisIndex q) (1 : ℝ))
        (EuclideanSpace.single (axisIndex q) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single (axisIndex q) (1 : ℝ))).const_add y
    have h₂ := (((Complex.imCLM.contDiff.comp hG).differentiable (by simp))
      (y + (0 : ℝ) • EuclideanSpace.single (axisIndex q) (1 : ℝ))).hasFDerivAt
        |>.comp_hasDerivAt 0 h₁
    simpa [imPartial, Function.comp_def] using h₂
  refine ⟨fun h0 => ?_, fun q hq => ?_⟩
  · have h := (hasDerivAt_iff_tendsto_slope.1 (hder r))
    rw [h0] at h
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), k * N ≤
        |slope (fun t : ℝ => (G (y + t • EuclideanSpace.single (axisIndex r) (1 : ℝ))).im)
          0 t| := by
      filter_upwards [(hnear (EuclideanSpace.single (axisIndex r) (1 : ℝ))).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
      have h := (hflat _ ht _ hy).2
      rw [hcoord, if_pos rfl, add_sub_cancel_left, latticeSpace_latticeCoords hN,
        latticeSpace_latticeCoords hN, abs_mul, Nat.abs_cast] at h
      rw [slope_def_field, sub_zero, zero_smul, add_zero, abs_div,
        le_div_iff₀ (abs_pos.2 hne)]
      linarith
    have := ge_of_tendsto (by simpa using h.abs) hev
    linarith [mul_pos hk hN']
  · refine (hder q).unique ?_
    refine (hasDerivAt_const (0 : ℝ) (G y).im).congr_of_eventuallyEq ?_
    filter_upwards [hnear (EuclideanSpace.single (axisIndex q) (1 : ℝ))] with t ht
    have h := (hflat _ ht _ hy).1 (by rw [hcoord, if_neg hq, add_zero])
    rwa [latticeSpace_latticeCoords hN, latticeSpace_latticeCoords hN] at h

/-- **Straight crossings.**  There is a bound, independent of the sampling, such that in fine
samplings a point where the gauge is below it, in a fine sector with an old exposed face at a
vertex on two coarse planes, has the third plane off the coarse ones and the differential of the
imaginary part only along that axis, not zero. -/
theorem IsPlacedSheet.straight_near_line (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ γ, 0 < γ ∧ HoldsForFineSamplings N L c₀ g fun M _R _δ _l =>
      ∀ y ∈ openRegion N L.sheets c₀, ∀ v o a p s s',
        latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
        SameSector (L.refined M).sheets v o a → IsExposed (L.refined M).sheets v a p →
        s ≠ s' → OnCoarse M v s → OnCoarse M v s' → Complex.normSq (g y - 1) < γ →
          ∃ r, r ≠ s ∧ r ≠ s' ∧ ¬OnCoarse M v r ∧ imPartial g y r ≠ 0 ∧
            ∀ q, q ≠ r → imPartial g y q = 0 := by
  classical
  obtain ⟨Rf, μ, hμ, hfar⟩ := h.exists_farMargin hN
  choose! G hGs hGon μσ hμσ hvert Z ρ k hball hline using fun w o =>
    h.exists_sectorMargins hN (w := w) (o := o)
  have hG : ∀ w o, SameRegion L.sheets c₀ (octantCube w o) → ContDiff ℝ ∞ (G w o) ∧
      ∀ o' x, SameSector L.sheets w o o' → x ∈ closedCube (octantCube w o') →
        latticeSpace N x ∈ openRegion N L.sheets c₀ →
          G w o (latticeSpace N x) = g (latticeSpace N x) :=
    fun w o hr => ⟨hGs w o hr, fun o' x hs hx => (hGon w o hr o' x hs hx).2⟩
  let I : Set (Vertex × Octant) :=
    {σ | ‖vertexVector σ.1‖ ≤ max Rf 0 + 1 ∧ SameRegion L.sheets c₀ (octantCube σ.1 σ.2)}
  have : Fintype I := ((finite_sectors (max Rf 0 + 1)).subset fun σ hσ => hσ.1).fintype
  have : Fintype Plane := ⟨planes, mem_planes⟩
  obtain ⟨t, ⟨htI, ht4, htμ⟩, ht⟩ : ∃ d,
      ((∀ σ : I, d ≤ μσ σ.1.1 σ.1.2 / 4) ∧ d ≤ 1 / 4 ∧ d ≤ μ / 2) ∧ d ∈ Ioi (0 : ℝ) := by
    have hev : ∀ a : ℝ, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ a := fun a ha =>
      (eventually_le_nhds ha).filter_mono nhdsWithin_le_nhds
    exact ((eventually_all.2 fun σ : I => hev _ (by have := hμσ _ _ σ.2.2; positivity)).and
      ((hev _ (by norm_num)).and (hev _ (half_pos hμ)))).and self_mem_nhdsWithin |>.exists
  simp only [mem_Ioi] at ht
  refine ⟨t ^ 2, by positivity, 0, fun R _ => ⟨1, one_pos, fun δ _ => ⟨1, one_pos, fun ε _ => ?_⟩⟩⟩
  have hρ : ∀ᶠ M : ℕ in atTop, ∀ σ : I, ∀ q : Plane, ∀ z ∈ Z σ.1.1 σ.1.2 q,
      (1 : ℝ) / M < ρ σ.1.1 σ.1.2 q z / 2 :=
    eventually_all.2 fun σ => eventually_all.2 fun q => (Finset.eventually_all _).2 fun z hz =>
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const
        (half_pos (hball _ _ σ.2.2 q z hz).1)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((h.eventually_close hN hac hG (max Rf 0) ht).and hρ)
  refine ⟨M₀, fun M hMM l _ _ _ y hy v o a p s s' hyo ha hap hss hs hs' hgauge => ?_⟩
  obtain ⟨⟨hM, hclose⟩, hρM⟩ := hM₀ M hMM
  -- the map is near one at the point
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    sub_zero] at hgauge
  have hyi : |(g y).im| < t :=
    abs_lt_of_sq_lt_sq (by nlinarith [mul_self_nonneg ((g y).re - 1)]) ht.le
  have hyr : |(g y).re - 1| < t :=
    abs_lt_of_sq_lt_sq (by nlinarith [mul_self_nonneg (g y).im]) ht.le
  rw [abs_lt] at hyr
  have hyR : ‖latticeCoords N y‖ ≤ max Rf 0 := by
    by_contra hlt
    have hX := latticeSpace_latticeCoords hN y
    have := hfar _ (by rwa [hX]) ((le_max_left _ _).trans_lt (not_le.1 hlt))
    rw [hX] at this
    rcases this with h' | h' <;> linarith
  obtain ⟨hw, hreg, -, hD, -, hvar⟩ := hclose v o a y hy hyo hyR ha
  obtain ⟨hpon, hp'⟩ := (isExposed_refine_iff hM (Layout.mem_refined hM)).1 hap
  set w := coarseCube M v
  set O := coarseOctant M v a
  -- so it is at the vertex of the fine lattice
  set x := (M : ℝ)⁻¹ • vertexVector v
  have hxX : ‖x - latticeCoords N y‖ ≤ 1 / M := by
    rw [norm_sub_rev, one_div]
    exact (mem_closedCube_of_fine hM hyo).2
  obtain ⟨hv, -⟩ := hvar x (hxX.trans (by gcongr; norm_num))
  have hi := abs_le.1 ((Complex.abs_im_le_norm _).trans hv.le)
  have hr' := abs_le.1 ((Complex.abs_re_le_norm _).trans hv.le)
  rw [Complex.sub_im] at hi
  rw [Complex.sub_re] at hr'
  have hyi' := abs_lt.1 hyi
  have hμ' := htI ⟨(w, O), hw, hreg⟩
  have hsmall : |(G w O (latticeSpace N x)).im| < μσ w O :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hsr, hs'r⟩ := exists_plane_ne s s'
  have hfix : ∀ q, q ≠ r → OnCoarse M v q := fun q hq => by
    rcases plane_cases hss hsr hs'r q with rfl | rfl | rfl
    exacts [hs, hs', absurd rfl hq]
  have hcoords : ∀ q, OnCoarse M v q → pointCoord q x = normalCoord q w := fun q hq =>
    pointCoord_smul_vertexVector_of_on hM hq
  by_cases hrc : OnCoarse M v r
  · exfalso
    have hall : ∀ q, OnCoarse M v q := fun q => (eq_or_ne q r).elim (· ▸ hrc) (hfix q)
    have hxw : x = vertexVector w :=
      Prod.ext (hcoords .yz (hall .yz)) (Prod.ext (hcoords .xz (hall .xz))
        (hcoords .xy (hall .xy)))
    rw [hxw] at hsmall hr'
    rcases hvert w O hreg ⟨O, p, .refl, hp'⟩ with h' | h' <;> linarith
  have hpr : p ≠ r := fun e' => hrc (e' ▸ hpon)
  refine ⟨r, hsr.symm, hs'r.symm, hrc, ?_⟩
  rcases hline w O hreg r p hpr hp' x (vertexVector_mem_closedCube hM v a)
      (fun q hq => hcoords q (hfix q hq)) with h' | h' | ⟨z, hz, hzx⟩
  · linarith
  · linarith
  have hmem : latticeCoords N y ∈ ball z (ρ w O r z) := by
    have h₁ := hρM ⟨(w, O), hw, hreg⟩ r z hz
    rw [mem_ball, dist_eq_norm] at hzx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub (latticeCoords N y) x z
    rw [norm_sub_rev] at hxX
    linarith
  obtain ⟨-, hk, hflat⟩ := hball w O hreg r z hz
  obtain ⟨hne, hzero⟩ := imPartial_of_flat hN (hGs w O hreg) hk hflat hmem
  simp only [imPartial, hD] at hne hzero
  exact ⟨hne, hzero⟩

/-- **Straight crossings in the window.**  In fine samplings, at a point with positive real part
and imaginary part at most four times the width, in a fine sector with an old exposed face at a
vertex on two coarse planes, the third plane is not coarse and the partial derivatives along the
two vanish. -/
theorem IsPlacedSheet.straight_in_window (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    HoldsForFineSamplings N L c₀ g fun M _R δ _l =>
      ∀ y ∈ openRegion N L.sheets c₀, 0 < (g y).re → |(g y).im| ≤ 4 * δ → ∀ v o a p s s',
        latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
        SameSector (L.refined M).sheets v o a → IsExposed (L.refined M).sheets v a p →
        s ≠ s' → OnCoarse M v s → OnCoarse M v s' →
          imPartial g y s = 0 ∧ imPartial g y s' = 0 ∧
            ∃ r, r ≠ s ∧ r ≠ s' ∧ ¬OnCoarse M v r := by
  obtain ⟨γ, hγ, R₀, hstr⟩ := h.straight_near_line hN hac
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨δ₀, hδ₀, hstr⟩ := hstr R hR
  refine ⟨min δ₀ (min 1 (γ / 64)), lt_min hδ₀ (lt_min one_pos (by positivity)), fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδlt⟩ := hδ
  simp only [lt_min_iff] at hδlt
  obtain ⟨ε₀, hε₀, hstr⟩ := hstr δ ⟨hδ0, hδlt.1⟩
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨M₀, hstr⟩ := hstr ε hε
  refine ⟨M₀, fun M hMM l h₁ h₂ hl y hy hre him v o a p s s' hyo ha hap hss hs hs' => ?_⟩
  have hg : Complex.normSq (g y - 1) < γ := by
    refine (Canon.Sutured.normSq_sub_one_le_two_mul (h.norm_eq_one y hy) hre.le).trans_lt ?_
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith
  obtain ⟨r, hrs, hrs', hr, -, hzero⟩ :=
    hstr M hMM l h₁ h₂ hl y hy v o a p s s' hyo ha hap hss hs hs' hg
  exact ⟨hzero s hrs.symm, hzero s' hrs'.symm, r, hrs, hrs', hr⟩

end FloerLinks.Lattice

end
