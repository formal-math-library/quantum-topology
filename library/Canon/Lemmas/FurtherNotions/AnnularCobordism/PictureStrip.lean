/-
A picture between its two levels, as a curve of the plane.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Folding
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Polar

/-!
# Pictures as curves of the plane

In the parametrisation `halfPlane` of the strip between the levels by the plane, a picture is a
closed smooth curve that is vertical far out.  It has finitely many components, and the components
of the part between the levels are the parts of the components.

## Main definitions

* `FurtherNotions.AnnularCobordism.halfPlane`: the parametrisation of the strip.

## Main results

* `FurtherNotions.AnnularCobordism.Picture.finite_components`
* `FurtherNotions.AnnularCobordism.Picture.mem_component_of_halfPlane`
* `FurtherNotions.AnnularCobordism.Picture.exists_isVerticalFrom`
* `FurtherNotions.AnnularCobordism.Picture.exists_isSubmersiveLevelSet`
-/

open Set Function Manifold
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {n m : ℕ}

/-- The point of the half-plane with the given logarithm of the radius and level. -/
def halfPlane (x : ℂ) : ℂ := ⟨Real.exp x.re, level x.im⟩

/-- The parametrisation of the strip is continuous. -/
theorem continuous_halfPlane : Continuous halfPlane :=
  Complex.equivRealProdCLM.symm.continuous.comp ((Real.continuous_exp.comp
    Complex.continuous_re).prodMk (contDiff_level.continuous.comp Complex.continuous_im))

/-- In the window around a half-plane a surface of revolution is the product of its picture and a
line. -/
theorem polarWindow_mem_revolve {P : Set ℂ} {θ s : ℝ} {x : ℂ} :
    polarWindow θ (x, s) ∈ revolve P ↔ halfPlane x ∈ P := by
  rw [revolve, mem_preimage, polarWindow, profile_polar]
  rfl

/-- The parameter of a point of the half-plane between the levels. -/
def halfPlaneInv (p : ℂ) : ℂ := ⟨Real.log p.re, Real.tan (π * (p.im - 1 / 2))⟩

/-- The parameter of the point with the parameter `x` is `x`. -/
theorem halfPlaneInv_halfPlane (x : ℂ) : halfPlaneInv (halfPlane x) = x := by
  have h1 : π * (level x.im - 1 / 2) = Real.arctan x.im := by
    rw [level]
    field_simp
    ring
  exact Complex.ext (Real.log_exp x.re) ((congrArg Real.tan h1).trans (Real.tan_arctan x.im))

/-- A point of the strip is the point with its parameter. -/
theorem halfPlane_halfPlaneInv {p : ℂ} (hp : p ∈ halfSlab) : halfPlane (halfPlaneInv p) = p := by
  obtain ⟨y, hy⟩ := exists_level hp.2
  have h1 : halfPlane ⟨Real.log p.re, y⟩ = p := Complex.ext (Real.exp_log hp.1) hy
  rw [← h1, halfPlaneInv_halfPlane]

/-- The parametrisation takes its values between the levels `0` and `1`. -/
theorem halfPlane_mem_halfSlab (x : ℂ) : halfPlane x ∈ halfSlab :=
  ⟨Real.exp_pos _, level_mem _⟩

/-- The half-plane between the levels `0` and `1` is open. -/
theorem isOpen_halfSlab : IsOpen halfSlab :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-- The parameter of a point of the strip depends continuously on the point. -/
theorem continuousOn_halfPlaneInv : ContinuousOn halfPlaneInv halfSlab := by
  refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((Complex.continuous_re.continuousOn.log fun p hp => hp.1.ne').prodMk
      (Real.continuousOn_tan_Ioo.comp (by fun_prop) fun p hp => ?_))
  have h1 := hp.2
  constructor <;> nlinarith [Real.pi_pos]

/-- The points of a compact subset of the strip have compact set of parameters. -/
theorem isCompact_preimage_halfPlane {A : Set ℂ} (hA : IsCompact A) (h : A ⊆ halfSlab) :
    IsCompact (halfPlane ⁻¹' A) :=
  (hA.image_of_continuousOn (continuousOn_halfPlaneInv.mono h)).of_isClosed_subset
    (hA.isClosed.preimage continuous_halfPlane) fun x hx => ⟨_, hx, halfPlaneInv_halfPlane x⟩

/-- The parametrisation of the strip is smooth and has a surjective differential. -/
theorem surjective_fderiv_halfPlane (x : ℂ) :
    ContDiff ℝ ∞ halfPlane ∧ Surjective (fderiv ℝ halfPlane x) := by
  have h0 : ContDiff ℝ ∞ halfPlane := Complex.equivRealProdCLM.symm.contDiff.comp
    ((Real.contDiff_exp.comp Complex.reCLM.contDiff).prodMk
      (contDiff_level.comp Complex.imCLM.contDiff))
  refine ⟨h0, fun v => ⟨⟨v.re / Real.exp x.re, v.im / (1 / (1 + x.im ^ 2) / π)⟩, ?_⟩⟩
  have h1 : HasFDerivAt (fun x : ℂ => Real.exp x.re) (Real.exp x.re • Complex.reCLM) x :=
    (Complex.reCLM.hasFDerivAt (x := x)).exp
  have h2 : HasFDerivAt (fun x : ℂ => level x.im) ((1 / (1 + x.im ^ 2) / π) • Complex.imCLM) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := level) (f := fun x : ℂ => x.im) x
      (hasDerivAt_level x.im) Complex.imCLM.hasFDerivAt
  have h3 := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp x (h1.prodMk h2)
  have h4 : fderiv ℝ halfPlane x = _ := h3.fderiv
  rw [h4]
  exact Complex.ext (mul_div_cancel₀ v.re (Real.exp_ne_zero _))
    (mul_div_cancel₀ v.im (by positivity))

/-- A dotted surface in the thickened annulus keeps away from the axis. -/
theorem exists_norm_bounds {C D : Curve annulus} (W : DottedSurface C D) :
    ∃ a b : ℝ, 0 < a ∧ ∀ q ∈ W.carrier, a ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ b := by
  obtain ⟨K, hK, hKM, hWK⟩ := W.exists_isCompact
  obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
  obtain ⟨a, ha, haK⟩ := hK.exists_forall_le' (f := fun z : ℂ => ‖z‖) (a := 0)
    continuous_norm.continuousOn fun z hz => norm_pos_iff.2 (hKM hz)
  exact ⟨a, b, ha, fun q hq => ⟨haK _ (hWK hq).1, hb _ (hWK hq).1⟩⟩

/-- In polar coordinates a surface between round curves is bounded in the real direction, and
consists of vertical planes far out in the imaginary direction. -/
theorem exists_standard (W : DottedSurface (roundCurve n) (roundCurve m)) :
    ∃ R : ℝ, ∀ θ x, (polar (θ, x) ∈ W.carrier → |x.re| ≤ R) ∧
      (x.im < -R → (polar (θ, x) ∈ W.carrier ↔ ∃ i < n, Real.exp x.re = i + 1)) ∧
      (R < x.im → (polar (θ, x) ∈ W.carrier ↔ ∃ i < m, Real.exp x.re = i + 1)) := by
  obtain ⟨a, b, ha, hab⟩ := exists_norm_bounds W
  obtain ⟨ε, hε, hcol⟩ := W.exists_collar
  have hn : ∀ θ x, ‖(polar (θ, x)).1‖ = Real.exp x.re := fun θ x =>
    congrArg Complex.re (profile_polar (θ, x))
  obtain ⟨y₁, hy₁⟩ := exists_level (t := min ε (1 / 2))
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨y₂, hy₂⟩ := exists_level (t := max (1 - ε) (1 / 2))
    ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num)⟩
  refine ⟨max (max |Real.log a| |Real.log b|) (max |y₁| |y₂|),
    fun θ x => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 := hab _ hx
    rw [hn] at h1
    have h2 := (Real.log_le_iff_le_exp ha).2 h1.1
    have h3 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1.2)).2 h1.2
    exact (abs_le_max_abs_abs h2 h3).trans (le_max_left _ _)
  · have h1 : x.im < y₁ := by
      linarith [le_max_right (max |Real.log a| |Real.log b|) (max |y₁| |y₂|),
        le_max_left |y₁| |y₂|, neg_abs_le y₁]
    have h2 := (strictMono_level h1).trans_le (hy₁.le.trans (min_le_left _ _))
    refine ((hcol _ _).1 h2).trans ?_
    rw [← hn θ x]
    rfl
  · have h1 : y₂ < x.im := by
      linarith [le_max_right (max |Real.log a| |Real.log b|) (max |y₁| |y₂|),
        le_max_right |y₁| |y₂|, le_abs_self y₂]
    have h2 := ((le_max_left _ _).trans hy₂.ge).trans_lt (strictMono_level h1)
    refine ((hcol _ _).2 h2).trans ?_
    rw [← hn θ x]
    rfl

namespace Picture

variable (α : Picture n m)

/-- Between the levels a picture is a regular zero set. -/
theorem exists_isSubmersiveLevelSet :
    ∃ g : ℂ → ℝ, IsSubmersiveLevelSet (halfPlane ⁻¹' α.carrier) g := by
  refine IsHypersurface.exists_isSubmersiveLevelSet (fun x hx => ?_)
    (α.isClosed.preimage continuous_halfPlane)
  obtain ⟨hs, hd⟩ := surjective_fderiv_halfPlane x
  obtain ⟨U, f, hU, hxU, hf, hdf, hz⟩ := α.isCurveAt _ hx
  refine ⟨halfPlane ⁻¹' U, f ∘ halfPlane, hU.preimage continuous_halfPlane, hxU,
    hf.comp hs.contDiffOn fun _ h => h, fun y hy => ?_, fun h0 => hdf ?_⟩
  · have := Set.ext_iff.1 hz (halfPlane y)
    simp only [mem_inter_iff, show halfPlane y ∈ U from hy, and_true] at this
    exact this
  · rw [fderiv_comp x ((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      (hs.differentiable (by simp) x)] at h0
    ext v
    obtain ⟨w, rfl⟩ := hd v
    exact DFunLike.congr_fun h0 w

/-- Between the levels a picture is vertical far out. -/
theorem exists_isVerticalFrom : ∃ R₀, ∀ R, R₀ ≤ R → IsVerticalFrom (halfPlane ⁻¹' α.carrier) R := by
  obtain ⟨R, hR⟩ := exists_standard α.surface
  have h : ∀ x, polar (0, x) ∈ α.surface.carrier ↔ halfPlane x ∈ α.carrier := fun x => by
    rw [← polarWindow_zero]
    exact polarWindow_mem_revolve
  refine ⟨R + 1, fun R' hR' => ⟨fun p hp => ?_, fun x y y' hy hy' hxy => ?_,
    fun x y y' hy hy' hxy => ?_⟩⟩
  · linarith [(hR 0 p).1 ((h p).2 hp)]
  · exact (h _).1 (((hR 0 ⟨x, y'⟩).2.2 (by
      show R < y'
      linarith)).2 (((hR 0 ⟨x, y⟩).2.2 (by
        show R < y
        linarith)).1 ((h _).2 hxy)))
  · exact (h _).1 (((hR 0 ⟨x, y'⟩).2.1 (by
      show y' < -R
      linarith)).2 (((hR 0 ⟨x, y⟩).2.1 (by
        show y < -R
        linarith)).1 ((h _).2 hxy)))

/-- A component of a picture is connected between the levels. -/
theorem mem_component_of_halfPlane {x y : ℂ} (hx : halfPlane x ∈ α.carrier)
    (hy : halfPlane y ∈ connectedComponentIn α.carrier (halfPlane x)) :
    y ∈ connectedComponentIn (halfPlane ⁻¹' α.carrier) x := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  obtain ⟨ε, hε, hcol⟩ := α.exists_collar
  have hlx := level_mem x.im
  have hly := level_mem y.im
  obtain ⟨δ, hδ, hδε, hδx, hδy⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (δ ≤ level x.im ∧ level x.im ≤ 1 - δ) ∧
      (δ ≤ level y.im ∧ level y.im ≤ 1 - δ) := by
    obtain ⟨δ, hδ, h⟩ := exists_between (lt_min hε (lt_min (lt_min hlx.1 (sub_pos.2 hlx.2))
      (lt_min hly.1 (sub_pos.2 hly.2))))
    simp only [lt_min_iff] at h
    exact ⟨δ, hδ, h.1, ⟨h.2.1.1.le, by linarith [h.2.1.2]⟩, ⟨h.2.2.1.le, by linarith [h.2.2.2]⟩⟩
  -- the picture is drawn between two levels
  let c : ℂ → ℂ := fun p => ⟨p.re, max δ (min p.im (1 - δ))⟩
  have hc : Continuous c := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (by fun_prop))
  have hc1 : ∀ p : ℂ, δ ≤ p.im → p.im ≤ 1 - δ → c p = p := fun p h1 h2 =>
    Complex.ext rfl (by
      show max δ (min p.im (1 - δ)) = p.im
      rw [min_eq_left h2, max_eq_right h1])
  have hδ1 : δ ≤ 1 - δ := hδx.1.trans hδx.2
  have hcα : ∀ p ∈ α.carrier, c p ∈ α.carrier := fun p hp => by
    rcases le_total δ p.im with h1 | h1
    · rcases le_total p.im (1 - δ) with h2 | h2
      · rwa [hc1 p h1 h2]
      · have h3 : c p = ⟨p.re, 1 - δ⟩ := Complex.ext rfl (by
          show max δ (min p.im (1 - δ)) = 1 - δ
          rw [min_eq_right h2, max_eq_right hδ1])
        rw [h3]
        exact ((hcol ⟨p.re, 1 - δ⟩).2 (by
          show 1 - ε < 1 - δ
          linarith)).2 (((hcol p).2 (by linarith)).1 hp)
    · have h3 : c p = ⟨p.re, δ⟩ := Complex.ext rfl
        (max_eq_left ((min_le_left _ _).trans h1))
      rw [h3]
      exact ((hcol ⟨p.re, δ⟩).1 hδε).2 (((hcol p).1 (by linarith)).1 hp)
  have hcs : MapsTo c α.carrier halfSlab := fun p hp =>
    ⟨ha.trans_le (hab p hp).1, hδ.trans_le (le_max_left _ _),
      (max_le hδ1 (min_le_right _ _)).trans_lt (by linarith)⟩
  have hsub := connectedComponentIn_subset α.carrier (halfPlane x)
  have h1 : IsPreconnected ((halfPlaneInv ∘ c) '' connectedComponentIn α.carrier (halfPlane x)) :=
    isPreconnected_connectedComponentIn.image _
      (continuousOn_halfPlaneInv.comp hc.continuousOn (hcs.mono_left hsub))
  refine h1.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hx, ?_⟩ ?_ ⟨_, hy, ?_⟩
  · rw [comp_apply, hc1 _ hδx.1 hδx.2, halfPlaneInv_halfPlane]
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, comp_apply, halfPlane_halfPlaneInv (hcs (hsub hp))]
    exact hcα p (hsub hp)
  · rw [comp_apply, hc1 _ hδy.1 hδy.2, halfPlaneInv_halfPlane]

/-- A compact component of a picture lies between the levels. -/
theorem component_subset_halfSlab {p : ℂ} (hc : IsCompact (connectedComponentIn α.carrier p)) :
    connectedComponentIn α.carrier p ⊆ halfSlab := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  obtain ⟨ε, hε, hcol⟩ := α.exists_collar
  intro q hq
  have hqα := connectedComponentIn_subset _ _ hq
  rw [connectedComponentIn_eq hq] at hc
  refine ⟨ha.trans_le (hab q hqα).1, ?_, ?_⟩
  · by_contra! h1
    exact not_isCompact_of_ray (Or.inl fun t ht => ((hcol _).1 (by
      show t < ε
      linarith)).2 (((hcol q).1 (by linarith)).1 hqα)) hc
  · by_contra! h1
    exact not_isCompact_of_ray (Or.inr fun t ht => ((hcol _).2 (by
      show 1 - ε < t
      linarith)).2 (((hcol q).2 (by linarith)).1 hqα)) hc

/-- The compact components are the same between the levels. -/
theorem isCompact_component_iff {x : ℂ} (hx : halfPlane x ∈ α.carrier) :
    IsCompact (connectedComponentIn (halfPlane ⁻¹' α.carrier) x) ↔
      IsCompact (connectedComponentIn α.carrier (halfPlane x)) := by
  constructor
  · intro hc
    have hK := hc.image continuous_halfPlane
    refine hK.of_isClosed_subset (isClosed_connectedComponentIn α.isClosed _) fun p hp => ?_
    by_contra hpK
    obtain ⟨q, hq, hqs, hqK⟩ := isPreconnected_connectedComponentIn (F := α.carrier)
      (x := halfPlane x) halfSlab _ isOpen_halfSlab hK.isClosed.isOpen_compl
      (fun q hq => or_iff_not_imp_right.2 fun h => by
        obtain ⟨y, -, rfl⟩ := not_notMem.1 h
        exact halfPlane_mem_halfSlab y)
      ⟨_, mem_connectedComponentIn hx, halfPlane_mem_halfSlab x⟩ ⟨p, hp, hpK⟩
    refine hqK ⟨halfPlaneInv q, α.mem_component_of_halfPlane hx ?_, halfPlane_halfPlaneInv hqs⟩
    rwa [halfPlane_halfPlaneInv hqs]
  · intro hc
    refine (isCompact_preimage_halfPlane hc (α.component_subset_halfSlab hc)).of_isClosed_subset
      (isClosed_connectedComponentIn (α.isClosed.preimage continuous_halfPlane) _) ?_
    rw [← image_subset_iff]
    refine (isPreconnected_connectedComponentIn.image _
      continuous_halfPlane.continuousOn).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact connectedComponentIn_subset (halfPlane ⁻¹' α.carrier) _ hy

/-- A picture has no compact components if there are none between the levels. -/
theorem not_isCompact_component (h : ∀ x ∈ halfPlane ⁻¹' α.carrier,
    ¬ IsCompact (connectedComponentIn (halfPlane ⁻¹' α.carrier) x)) {p : ℂ} (hp : p ∈ α.carrier) :
    ¬ IsCompact (connectedComponentIn α.carrier p) := fun hc => by
  have hx := halfPlane_halfPlaneInv (α.component_subset_halfSlab hc (mem_connectedComponentIn hp))
  rw [← hx] at hp hc
  exact h _ hp ((α.isCompact_component_iff hp).2 hc)

/-- Every component of a picture comes between the levels. -/
theorem exists_mem_halfSlab {p : ℂ} (hp : p ∈ α.carrier) :
    ∃ q ∈ connectedComponentIn α.carrier p, q ∈ halfSlab := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  obtain ⟨ε, hε, hcol⟩ := α.exists_collar
  have hre := ha.trans_le (hab p hp).1
  obtain ⟨δ, hδ, hδε⟩ := exists_between (lt_min hε one_half_pos)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδε
  rcases le_or_gt p.im 0 with h | h
  · exact ⟨⟨p.re, δ⟩, mem_component_of_vertical (isPreconnected_Iic (a := δ))
      (mem_Iic.2 (by linarith)) (fun t ht => ((hcol ⟨p.re, t⟩).1 ((mem_Iic.1 ht).trans_lt h1)).2
        (((hcol p).1 (by linarith)).1 hp)) (mem_Iic.2 le_rfl), hre, hδ, by
          show δ < 1
          linarith⟩
  · rcases lt_or_ge p.im 1 with h' | h'
    · exact ⟨p, mem_connectedComponentIn hp, hre, h, h'⟩
    · exact ⟨⟨p.re, 1 - δ⟩, mem_component_of_vertical (isPreconnected_Ici (a := 1 - δ))
        (mem_Ici.2 (by linarith)) (fun t ht => ((hcol ⟨p.re, t⟩).2 (by
          show 1 - ε < t
          linarith [mem_Ici.1 ht])).2 (((hcol p).2 (by linarith)).1 hp)) (mem_Ici.2 le_rfl), hre, by
          show 0 < 1 - δ
          linarith, by
          show 1 - δ < 1
          linarith⟩

/-- A picture has finitely many components. -/
theorem finite_components : (connectedComponentIn α.carrier '' α.carrier).Finite := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  have hQ : IsCompact (α.carrier ∩ Icc a b ×ℂ Icc 0 1) :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_left α.isClosed
  choose! V hV hpV hVα using fun p hp => exists_inter_subset_component (α.isCurveAt p hp) hp
  obtain ⟨T, hT, hTf, hTQ⟩ := hQ.elim_finite_subcover_image (b := α.carrier) (c := V)
    (fun p hp => hV p hp) fun p hp => mem_biUnion hp.1 (hpV p hp.1)
  refine (hTf.image (connectedComponentIn α.carrier)).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, -, hq0, hq1⟩ := α.exists_mem_halfSlab hp
  have hqα := connectedComponentIn_subset _ _ hq
  obtain ⟨r, hr, hqr⟩ := mem_iUnion₂.1 (hTQ ⟨hqα, hab q hqα, hq0.le, hq1.le⟩)
  rw [connectedComponentIn_eq hq]
  exact ⟨r, hr, connectedComponentIn_eq (hVα r (hT hr) ⟨hqα, hqr⟩)⟩

/-- There are at most as many components between the levels. -/
theorem ncard_components_le :
    (connectedComponentIn (halfPlane ⁻¹' α.carrier) '' (halfPlane ⁻¹' α.carrier)).Finite ∧
      (connectedComponentIn (halfPlane ⁻¹' α.carrier) '' (halfPlane ⁻¹' α.carrier)).ncard ≤
        (connectedComponentIn α.carrier '' α.carrier).ncard := by
  have h : ∀ B ∈ connectedComponentIn (halfPlane ⁻¹' α.carrier) '' (halfPlane ⁻¹' α.carrier),
      ∃ x, halfPlane x ∈ α.carrier ∧ connectedComponentIn (halfPlane ⁻¹' α.carrier) x = B :=
    fun B hB => hB
  choose! x hx hxB using h
  have h1 : InjOn (fun B => connectedComponentIn α.carrier (halfPlane (x B)))
      (connectedComponentIn (halfPlane ⁻¹' α.carrier) '' (halfPlane ⁻¹' α.carrier)) :=
    fun B hB B' hB' h => by
      rw [← hxB B hB, ← hxB B' hB']
      refine connectedComponentIn_eq (α.mem_component_of_halfPlane (hx B hB) ?_)
      rw [show connectedComponentIn α.carrier (halfPlane (x B)) = _ from h]
      exact mem_connectedComponentIn (hx B' hB')
  exact ⟨.of_injOn (fun B hB => mem_image_of_mem _ (hx B hB)) h1 α.finite_components,
    ncard_le_ncard_of_injOn _ (fun B hB => mem_image_of_mem _ (hx B hB)) h1 α.finite_components⟩

end Picture

end FurtherNotions.AnnularCobordism
