/-
Lemmas only: a direction of growth of a placed sheet that agrees with the sides of the slab.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledFacts
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetSlope

/-!
# Raising directions in fine samplings

In fine samplings, at a point in a sector that sees the slab there is a vector along which the
imaginary part of the map grows at a rate bounded below, which vanishes on the coarse planes if
the sector reaches an old sheet and across an added face points away from the slab above it and
into the slab below it.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.slope_in_window`,
  `FloerLinks.Lattice.IsPlacedSheet.axis_in_window`
* `FloerLinks.Lattice.IsPlacedSheet.raise_near_slab`
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open FloerLinks.Sampling (point vertexVector tilt tiltDeriv coords)
open Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- A vector of space with given components along the axes. -/
theorem exists_axisVector (f : Plane → ℝ) : ∃ Z : Space, ∀ q, Z (axisIndex q) = f q :=
  ⟨!₂[f .xz, f .yz, f .xy], fun q => by cases q <;> simp [axisIndex]⟩

/-- The centres of the two cubes across a face are a fine step apart along its axis. -/
theorem point_sub_point_flip (v : Vertex) (b : Octant) (r q : Plane) :
    pointCoord q (point (M : ℝ)⁻¹ (octantCube v b) -
        point (M : ℝ)⁻¹ (octantCube v (b.flip r))) =
      if q = r then (if b.side r then (1 : ℝ) else -1) / M else 0 := by
  have hs : pointCoord q (point (M : ℝ)⁻¹ (octantCube v b) -
      point (M : ℝ)⁻¹ (octantCube v (b.flip r))) =
        pointCoord q (point (M : ℝ)⁻¹ (octantCube v b)) -
          pointCoord q (point (M : ℝ)⁻¹ (octantCube v (b.flip r))) := by
    cases q <;> rfl
  rw [hs, pointCoord_point, pointCoord_point, normalCoord_octantCube, normalCoord_octantCube]
  by_cases h : q = r
  · subst h
    rw [Octant.side_flip_self, if_pos rfl]
    cases b.side q <;> simp <;> ring
  · rw [b.side_flip_of_ne h, if_neg h, sub_self]

/-- The change of the imaginary part between the centres of the two cubes across a face is that
of a partial derivative between them. -/
theorem exists_im_sub_eq_imPartial {G : Space → ℂ} (hG : ContDiff ℝ ∞ G)
    (v : Vertex) (b : Octant) (r : Plane) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      (G (centrePoint N M (octantCube v b))).im -
          (G (centrePoint N M (octantCube v (b.flip r)))).im =
        (if b.side r then (1 : ℝ) else -1) / M / N * imPartial G (latticeSpace N
          (point (M : ℝ)⁻¹ (octantCube v (b.flip r)) + t • (point (M : ℝ)⁻¹ (octantCube v b) -
            point (M : ℝ)⁻¹ (octantCube v (b.flip r))))) r := by
  set A := point (M : ℝ)⁻¹ (octantCube v (b.flip r))
  set B := point (M : ℝ)⁻¹ (octantCube v b)
  set s : ℝ := (if b.side r then 1 else -1) / M / N
  have hline : ∀ t : ℝ, latticeSpace N (A + t • (B - A)) =
      latticeSpace N A + (t * s) • EuclideanSpace.single (axisIndex r) (1 : ℝ) := by
    intro t
    ext i
    obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
      fin_cases i <;> [exact ⟨.xz, rfl⟩; exact ⟨.yz, rfl⟩; exact ⟨.xy, rfl⟩]
    have hq : pointCoord q (A + t • (B - A)) = pointCoord q A + t * pointCoord q (B - A) := by
      cases q <;> rfl
    rw [latticeSpace_apply, hq, point_sub_point_flip]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, latticeSpace_apply]
    by_cases e : q = r
    · subst e
      simp [s]
      ring
    · have : axisIndex q ≠ axisIndex r := fun h => e (by
        cases q <;> cases r <;> simp_all [axisIndex])
      simp [e, this]
  have hd : ∀ t : ℝ, HasDerivAt (fun t => (G (latticeSpace N (A + t • (B - A)))).im)
      (s * imPartial G (latticeSpace N (A + t • (B - A))) r) t := by
    intro t
    simp only [hline]
    have h₁ : HasDerivAt (fun t : ℝ => latticeSpace N A +
        (t * s) • EuclideanSpace.single (axisIndex r) (1 : ℝ))
        (s • EuclideanSpace.single (axisIndex r) (1 : ℝ)) t := by
      simpa using (((hasDerivAt_id' t).mul_const s).smul_const
        (EuclideanSpace.single (axisIndex r) (1 : ℝ))).const_add (latticeSpace N A)
    have h₂ := (((Complex.imCLM.contDiff.comp hG).differentiable (by simp))
      (latticeSpace N A + (t * s) • EuclideanSpace.single (axisIndex r) (1 : ℝ))).hasFDerivAt
        |>.comp_hasDerivAt t h₁
    rw [map_smul, smul_eq_mul] at h₂
    exact h₂
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (G (latticeSpace N
    (A + t • (B - A)))).im) _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one] at hslope
  exact hslope.symm

/-- **Slopes in the window.**  There is a rate such that in fine samplings, at a point with
positive real part and imaginary part at most four times the width, some partial derivative of
the imaginary part, off the coarse planes if the sector reaches an old sheet, is at least the
rate in absolute value, and a partial derivative as large across an added face points away from
the slab above it and into the slab below it. -/
theorem IsPlacedSheet.slope_in_window (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ m, 0 < m ∧ HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ y ∈ openRegion N L.sheets c₀, 0 < (g y).re → |(g y).im| ≤ 4 * δ → ∀ v o,
        latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
          (∃ q, ((∃ b p, SameSector (L.refined M).sheets v o b ∧
              IsExposed (L.refined M).sheets v b p) → ¬OnCoarse M v q) ∧
            m ≤ |imPartial g y q|) ∧
          ∀ b r, SameSector (L.refined M).sheets v o b →
            ¬IsExposed (L.refined M).sheets v b r →
            octantCube v b ∉ slabCubes N M L c₀ g R δ l →
            octantCube v (b.flip r) ∈ slabCubes N M L c₀ g R δ l → m ≤ |imPartial g y r| →
              0 < (if sheetAbove N M g l (octantCube v b) then 1 else -1) *
                (if b.side r then 1 else -1) * imPartial g y r := by
  classical
  obtain ⟨Rf, μ, hμ, hfar⟩ := h.exists_farMargin hN
  obtain ⟨G, hG, hslope⟩ := h.exists_regularExtensions hN hac
  choose! mσ hmσ hmQ using hslope
  let I : Set (Vertex × Octant) :=
    {σ | ‖vertexVector σ.1‖ ≤ max Rf 0 + 1 ∧ SameRegion L.sheets c₀ (octantCube σ.1 σ.2)}
  have : Fintype I := ((finite_sectors (max Rf 0 + 1)).subset fun σ hσ => hσ.1).fintype
  obtain ⟨m, ⟨hmI, hm1, hmμ⟩, hm⟩ : ∃ d, ((∀ σ : I, d ≤ mσ σ.1.1 σ.1.2) ∧ d ≤ 1 ∧ d ≤ μ) ∧
      d ∈ Ioi (0 : ℝ) := by
    have hev : ∀ a : ℝ, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ a := fun a ha =>
      (eventually_le_nhds ha).filter_mono nhdsWithin_le_nhds
    exact ((eventually_all.2 fun σ : I => hev _ (hmσ _ _ σ.2.2)).and
      ((hev 1 one_pos).and (hev μ hμ))).and self_mem_nhdsWithin |>.exists
  simp only [mem_Ioi] at hm
  refine ⟨m / 2, by positivity, 0, fun R _ => ⟨m / 16, by positivity,
    fun δ hδ => ⟨m / (32 * N), by positivity, fun ε hε => ?_⟩⟩⟩
  obtain ⟨hδ0, hδlt⟩ := hδ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h.eventually_close hN hac hG (max Rf 0)
    (show 0 < m / 8 by positivity))
  refine ⟨M₀, fun M hMM l hl₁ hl₂ hl y hy hre hyim v o hyo => ?_⟩
  obtain ⟨hM, hclose⟩ := hM₀ M hMM
  have hMR : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hyre : 1 / 2 < (g y).re :=
    half_lt_re (h.norm_eq_one y hy) (hyim.trans (by linarith)) hre
  have hyR : ‖latticeCoords N y‖ ≤ max Rf 0 := by
    by_contra hlt
    have hX := latticeSpace_latticeCoords hN y
    have := hfar _ (by rwa [hX]) ((le_max_left _ _).trans_lt (not_le.1 hlt))
    rw [hX] at this
    rcases this with h' | h' <;> linarith
  let expo : Prop :=
    ∃ b p, SameSector (L.refined M).sheets v o b ∧ IsExposed (L.refined M).sheets v b p
  let Q : Plane → Bool := fun q => decide ¬(expo ∧ OnCoarse M v q)
  obtain ⟨b₀, hb₀, hcase⟩ : ∃ b₀, SameSector (L.refined M).sheets v o b₀ ∧
      ((∀ q, Q q = true) ∨ ∃ p, Q p = false ∧
        IsExposed L.sheets (coarseCube M v) (coarseOctant M v b₀) p) := by
    by_cases hx : expo
    · obtain ⟨b, p, hb, hp⟩ := hx
      obtain ⟨hpon, hp'⟩ := (isExposed_refine_iff hM (Layout.mem_refined hM)).1 hp
      exact ⟨b, hb, .inr ⟨p, by simp [Q, hpon]; exact ⟨b, p, hb, hp⟩, hp'⟩⟩
    · exact ⟨o, .refl, .inl fun q => by simp [Q, hx]⟩
  obtain ⟨hw, hreg, -, hD, hsec, hvar⟩ := hclose v o b₀ y hy hyo hyR hb₀
  set G₀ := G (coarseCube M v) (coarseOctant M v b₀)
  have hpart : ∀ x, ‖x - latticeCoords N y‖ ≤ 3 / M → ∀ q,
      |imPartial G₀ (latticeSpace N x) q - imPartial g y q| ≤ m / 8 := fun x hx q => by
    refine le_trans ?_ (hvar x hx).2.le
    have := (fderiv ℝ (fun z => (G₀ z).im) (latticeSpace N x) -
      fderiv ℝ (fun z => (g z).im) y).le_opNorm (EuclideanSpace.single (axisIndex q) (1 : ℝ))
    simpa [imPartial] using this
  have hvX : ‖(M : ℝ)⁻¹ • vertexVector v - latticeCoords N y‖ ≤ 3 / M := by
    rw [norm_sub_rev]
    refine (mem_closedCube_of_fine hM hyo).2.trans ?_
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  -- some allowed partial derivative is large
  obtain ⟨q₀, hq₀, hbig⟩ : ∃ q, Q q = true ∧ m / 2 ≤ |imPartial g y q| := by
    obtain ⟨hv, -⟩ := hvar _ hvX
    have hi := abs_le.1 ((Complex.abs_im_le_norm _).trans hv.le)
    have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans hv.le)
    rw [Complex.sub_im] at hi
    rw [Complex.sub_re] at hr
    have hyi := abs_le.1 hyim
    have hm' := hmI ⟨(coarseCube M v, coarseOctant M v b₀), hw, hreg⟩
    rcases hmQ _ _ hreg Q hcase _ (vertexVector_mem_closedCube hM v b₀) (fun q hq => by
        simp only [Q, decide_eq_false_iff_not, not_not] at hq
        exact pointCoord_smul_vertexVector_of_on hM hq.2) with h' | h' | ⟨q, hq, h'⟩
    · exfalso
      have : |(G₀ (latticeSpace N ((M : ℝ)⁻¹ • vertexVector v))).im| < m :=
        abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    · exfalso
      linarith
    · refine ⟨q, hq, ?_⟩
      have := abs_sub_abs_le_abs_sub
        (imPartial G₀ (latticeSpace N ((M : ℝ)⁻¹ • vertexVector v)) q)
        (imPartial g y q)
      linarith [hpart _ hvX q]
  refine ⟨⟨q₀, fun hx hq => ?_, hbig⟩, fun b r hb hbe hbs hfs hp => ?_⟩
  · simp only [Q, decide_eq_true_eq] at hq₀
    exact hq₀ ⟨hx, hq⟩
  have hfb : SameSector (L.refined M).sheets v o (b.flip r) := hb.trans (SameSector.flip hbe)
  obtain ⟨hbr, hbR, hbre, -⟩ := hl.near v (b.flip r) b (SameSector.flip hbe).symm
    ((mem_slabCubes hM).1 hfs)
  have hvb : δ ≤ |sheetValue N M g l (octantCube v b)| :=
    not_lt.1 fun hlt => hbs ((mem_slabCubes hM).2 ⟨hbr, hbR, hlt, hbre⟩)
  have hvf := abs_lt.1 ((mem_slabCubes hM).1 hfs).2.2.1
  obtain ⟨t, ht, himt⟩ := exists_im_sub_eq_imPartial (N := N) (M := M) (hG _ _ hreg).1 v b r
  rw [show G (coarseCube M v) (coarseOctant M v b₀) = G₀ from rfl, (hsec b hb).2,
    (hsec _ hfb).2] at himt
  set A := point (M : ℝ)⁻¹ (octantCube v (b.flip r))
  set B := point (M : ℝ)⁻¹ (octantCube v b)
  have hmem : A + t • (B - A) ∈ closedBall (latticeCoords N y) (3 / M) := by
    refine (convex_closedBall _ _).add_smul_sub_mem ?_ ?_ ht <;>
      rw [mem_closedBall, dist_eq_norm] <;>
      exact (norm_sub_centre_le hM hyo _).trans (by gcongr; norm_num)
  rw [mem_closedBall, dist_eq_norm] at hmem
  have hξ := abs_le.1 (hpart _ hmem r)
  set ξ := imPartial G₀ (latticeSpace N (A + t • (B - A))) r
  set p := imPartial g y r
  have htilt : |tilt l B - tilt l A| ≤ m / 8 / M / N := by
    rw [Sampling.tilt_sub, Sampling.tiltDeriv_apply]
    calc |∑ k, l.2 k * coords (B - A) k| ≤ 3 * ε * (1 / M) := by
          refine Sampling.abs_sum_mul_le hl₂ fun k => ?_
          obtain ⟨q, rfl⟩ : ∃ q, Sampling.axisIndex q = k := by
            fin_cases k <;> [exact ⟨.yz, rfl⟩; exact ⟨.xz, rfl⟩; exact ⟨.xy, rfl⟩]
          rw [coords_eq_pointCoord, point_sub_point_flip]
          by_cases e : q = r
          · rw [if_pos e]
            cases b.side r <;> simp [neg_div]
          · rw [if_neg e, abs_zero]
            positivity
      _ ≤ m / 8 / M / N := by
          have h₁ := hε.2.le
          rw [le_div_iff₀ (by positivity)] at h₁
          rw [le_div_iff₀ hN', le_div_iff₀ hMR]
          field_simp
          nlinarith [hε.1]
  have hdiff : sheetValue N M g l (octantCube v b) -
      sheetValue N M g l (octantCube v (b.flip r)) =
      (if b.side r then 1 else -1) / M / N * ξ + (tilt l B - tilt l A) := by
    rw [sheetValue, sheetValue, ← himt]
    ring
  have hpos : (0 : ℝ) < M * N := by positivity
  have ht' : |(M * N : ℝ) * (tilt l B - tilt l A)| ≤ m / 8 := by
    rw [abs_mul, abs_of_pos hpos]
    calc (M * N : ℝ) * |tilt l B - tilt l A| ≤ M * N * (m / 8 / M / N) := by gcongr
      _ = m / 8 := by field_simp
  have ht'' := abs_le.1 ht'
  have hscaled : (M * N : ℝ) * (sheetValue N M g l (octantCube v b) -
      sheetValue N M g l (octantCube v (b.flip r))) =
        (if b.side r then 1 else -1) * ξ + M * N * (tilt l B - tilt l A) := by
    rw [hdiff, mul_add]
    congr 1
    field_simp
  rw [le_abs] at hvb
  by_cases habove : 0 < sheetValue N M g l (octantCube v b)
  · rw [show sheetAbove N M g l (octantCube v b) = true from decide_eq_true habove, if_pos rfl,
      one_mul]
    have hd : 0 < sheetValue N M g l (octantCube v b) -
        sheetValue N M g l (octantCube v (b.flip r)) := by
      rcases hvb with h' | h' <;> linarith
    have := mul_pos hpos hd
    rw [hscaled] at this
    rw [le_abs] at hp
    revert this
    cases b.side r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> intro this <;>
      rcases hp with hp | hp <;> linarith
  · rw [show sheetAbove N M g l (octantCube v b) = false from decide_eq_false habove,
      if_neg Bool.false_ne_true]
    have hd : sheetValue N M g l (octantCube v b) -
        sheetValue N M g l (octantCube v (b.flip r)) < 0 := by
      rcases hvb with h' | h' <;> linarith
    have := mul_neg_of_pos_of_neg hpos hd
    rw [hscaled] at this
    rw [le_abs] at hp
    revert this
    cases b.side r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> intro this <;>
      rcases hp with hp | hp <;> linarith

/-- **Raising directions.**  There is a rate such that in fine samplings, at a point in a sector
that sees the slab, some vector raises the imaginary part at that rate, vanishes on the coarse
planes if the sector reaches an old sheet, and across an added face points away from the slab
above it and into the slab below it. -/
theorem IsPlacedSheet.raise_near_slab (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ m, 0 < m ∧ HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ y ∈ openRegion N L.sheets c₀, ∀ v o a,
        latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
        SameSector (L.refined M).sheets v o a → octantCube v a ∈ slabCubes N M L c₀ g R δ l →
          ∃ Z : Space, Z ≠ 0 ∧ m * ‖Z‖ ≤ fderiv ℝ (fun z => (g z).im) y Z ∧
            (∀ b p, SameSector (L.refined M).sheets v o b → IsExposed (L.refined M).sheets v b p →
              ∀ q, OnCoarse M v q → Z (axisIndex q) = 0) ∧
            ∀ b r, SameSector (L.refined M).sheets v o b →
              ¬IsExposed (L.refined M).sheets v b r →
              octantCube v b ∉ slabCubes N M L c₀ g R δ l →
              octantCube v (b.flip r) ∈ slabCubes N M L c₀ g R δ l →
                0 ≤ (if sheetAbove N M g l (octantCube v b) then 1 else -1) *
                  (if b.side r then 1 else -1) * Z (axisIndex r) := by
  classical
  obtain ⟨m, hm, hwin⟩ := h.slope_in_window hN hac
  refine ⟨m, hm, ((h.values_near_slab hN hac).and hwin).mono
    fun M R δ l ⟨hval, hwin⟩ y hy v o a hyo ha hsa => ?_⟩
  obtain ⟨hre, him, -⟩ := hval y hy v o a hyo ha hsa
  obtain ⟨⟨q₀, hq₀, hbig⟩, hsign⟩ := hwin y hy ((by norm_num : (0 : ℝ) < 1 / 4).trans hre)
    (him.trans (by linarith [(abs_nonneg (g y).im).trans him])) v o hyo
  let Q : Plane → Prop := fun q =>
    ((∃ b p, SameSector (L.refined M).sheets v o b ∧ IsExposed (L.refined M).sheets v b p) →
      ¬OnCoarse M v q) ∧ m ≤ |imPartial g y q|
  obtain ⟨Z, hZ⟩ := exists_axisVector fun q => if Q q then imPartial g y q else 0
  have hZd : fderiv ℝ (fun z => (g z).im) y Z = ‖Z‖ ^ 2 := by
    rw [fderiv_im_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have e : ∀ q, Z (axisIndex q) * imPartial g y q = Z (axisIndex q) ^ 2 := fun q => by
      rw [hZ]
      split <;> ring
    rw [Finset.sum_congr rfl fun q _ => e q]
    simp [planes, axisIndex]
    ring
  have hZn : m ≤ ‖Z‖ := by
    have h₁ := PiLp.norm_apply_le Z (axisIndex q₀)
    rw [hZ, if_pos (⟨hq₀, hbig⟩ : Q q₀), Real.norm_eq_abs] at h₁
    linarith
  refine ⟨Z, norm_pos_iff.1 (hm.trans_le hZn), ?_, fun b p hb hp q hq => ?_,
    fun b r hb hbe hbs hfs => ?_⟩
  · rw [hZd, sq]
    exact mul_le_mul_of_nonneg_right hZn (norm_nonneg _)
  · rw [hZ, if_neg fun hQ : Q q => hQ.1 ⟨b, p, hb, hp⟩ hq]
  · rw [hZ]
    by_cases hQ : Q r
    · rw [if_pos hQ]
      exact (hsign b r hb hbe hbs hfs hQ.2).le
    · rw [if_neg hQ, mul_zero]

/-- **The axis of growth in the window.**  In fine samplings, at a point with positive real part
and imaginary part at most four times the width some axis, off the coarse planes if the sector
reaches an old sheet, has a partial derivative bounded below, and across a pair of a slab cube and
one off the slab along it that derivative points to the side of the latter. -/
theorem IsPlacedSheet.axis_in_window (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ m, 0 < m ∧ HoldsForFineSamplings N L c₀ g fun M R δ l =>
      ∀ y ∈ openRegion N L.sheets c₀, 0 < (g y).re → |(g y).im| ≤ 4 * δ → ∀ v o,
        latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
          ∃ q, m ≤ |imPartial g y q| ∧
            ((∃ a p, SameSector (L.refined M).sheets v o a ∧
              IsExposed (L.refined M).sheets v a p) → ¬OnCoarse M v q) ∧
            ∀ b, SameSector (L.refined M).sheets v o b →
              SameSector (L.refined M).sheets v o (b.flip q) →
              octantCube v b ∈ slabCubes N M L c₀ g R δ l →
              octantCube v (b.flip q) ∉ slabCubes N M L c₀ g R δ l →
                (sheetAbove N M g l (octantCube v (b.flip q)) = true ↔
                  ((b.flip q).side q = true ↔ 0 < imPartial g y q)) := by
  obtain ⟨m, hm, R₀, hwin⟩ := h.slope_in_window hN hac
  refine ⟨m, hm, R₀, fun R hR => ?_⟩
  obtain ⟨δ₀, hδ₀, hwin⟩ := hwin R hR
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hwin⟩ := hwin δ hδ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨M₀, hwin⟩ := hwin ε hε
  refine ⟨M₀, fun M hMM l h₁ h₂ hl y hy hre him v o hyo => ?_⟩
  obtain ⟨⟨q, hq, hbig⟩, hsign⟩ := hwin M hMM l h₁ h₂ hl y hy hre him v o hyo
  refine ⟨q, hbig, hq, fun b hb hfb hbs hfs => ?_⟩
  have hac' : IsAcuteAt (L.refined M).sheets v := (hac _).refine hl.pos (Layout.mem_refined hl.pos)
  have hne : ¬IsExposed (L.refined M).sheets v (b.flip q) q := fun he =>
    (hac'.sameSector_flip_iff (o := b) (p := q)).1 (hb.symm.trans hfb) (isExposed_flip_iff.1 he)
  have := hsign (b.flip q) q hfb hne hfs (by rwa [Octant.flip_flip]) hbig
  revert this
  cases sheetAbove N M g l (octantCube v (b.flip q)) <;> cases (b.flip q).side q <;>
    simp only [Bool.false_eq_true, if_false, if_true] <;> intro this <;> constructor <;>
    intro h' <;> (try simp at h' ⊢) <;> linarith

end FloerLinks.Lattice

end
