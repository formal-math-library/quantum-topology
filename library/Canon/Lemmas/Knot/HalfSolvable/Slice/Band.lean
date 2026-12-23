/-
A zero-framed tube of a knot and a band about its surface in the exterior.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.HalfSolvable.Slice.BandExistence
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Surface.TypeCompact

/-!
# A band about a surface in the exterior of its boundary

A compact oriented surface bounded by a knot of `ℝ³` is, in the exterior of a thin zero-framed
tube of the knot in the 3-sphere, the middle level of an open band that meets the boundary torus
in the open half of it on the side of the surface
(`Knot.IsSeifertMatrix.IsOrientedSurface.exists_band`).
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A loop that is the image of a null-homologous loop is null-homologous. -/
theorem SliceBand.abelianization_eq_one_of_eq_comp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x : X} (γ : Path x x) {y : Y} (ℓ : Path y y)
    (h : ∀ s, ℓ s = f (γ s))
    (h1 : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
  obtain rfl : f x = y := by rw [← ℓ.source, h 0, γ.source]
  have he : ℓ = γ.map f.continuous := Path.ext (funext h)
  subst he
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous)) =
      FundamentalGroup.map f x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := rfl
  rw [h2, ← Abelianization.map_of, h1, map_one]

/-- The homeomorphisms of the line onto `(-1, 1)`, one over each point, are a homeomorphism of the
product. -/
theorem SliceBand.isOpenEmbedding_prod_tilt {X : Type*} [TopologicalSpace X] {μ : X → ℝ}
    (hμ : Continuous μ) (h0 : ∀ x, 0 ≤ μ x) :
    IsOpenEmbedding fun q : X × ℝ =>
      ((q.1, ⟨tilt (μ q.1) q.2, abs_lt.1 (abs_tilt_lt_one (h0 q.1) q.2)⟩) :
        X × Ioo (-1 : ℝ) 1) := by
  let e : X × ℝ ≃ₜ X × Ioo (-1 : ℝ) 1 :=
    { toFun := fun q => (q.1, ⟨tilt (μ q.1) q.2, abs_lt.1 (abs_tilt_lt_one (h0 q.1) q.2)⟩)
      invFun := fun q => (q.1, untilt (μ q.1) q.2)
      left_inv := fun q => Prod.ext rfl (untilt_tilt (h0 q.1) q.2)
      right_inv := fun q => Prod.ext rfl (Subtype.ext (tilt_untilt (h0 q.1) (abs_lt.2 q.2.2)))
      continuous_toFun := continuous_fst.prodMk ((continuousOn_tilt.comp_continuous
        ((hμ.comp continuous_fst).prodMk continuous_snd) fun q =>
          ⟨h0 q.1, mem_univ _⟩).subtype_mk _)
      continuous_invFun := continuous_fst.prodMk (continuousOn_untilt.comp_continuous
        ((hμ.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)) fun q =>
          abs_lt.2 q.2.2) }
  exact e.isOpenEmbedding

/-- The band of `Knot.IsSeifertMatrix.IsOrientedSurface.exists_band`, for a tube transferred to
the sphere from a tube of the knot in `ℝ³`; it misses the pole. -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_band_toSphere
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        (hF : IsSeifertMatrix.IsOrientedSurface k F ν) {Q : Set (EuclideanSpace ℝ (Fin 3))}
        (hQ : IsCompact Q)
    (hQk : Disjoint Q k.carrier) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (T₀ : Tube k) (δ : ℝ) (β : C(F × ℝ, T₀.toSphere.exterior)),
      T₀.toSphere.IsZeroFramed ∧ 0 < δ ∧ δ ≤ δ₀ ∧ IsOpenEmbedding β ∧
      Disjoint T₀.toSphere.closedTube (stereoInv '' Q) ∧
      (∀ q, (β q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range stereoInv) ∧
      (∀ (p : F) (t s : ℝ), (p : EuclideanSpace ℝ (Fin 3)) = k 0 t →
        (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₀.toSphere 0
            (t, Complex.exp (Real.arctan s * Complex.I))) ∧
      (∀ (p : F) (s : ℝ), (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
          T₀.toSphere.boundaryTorus 0 → (p : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier) ∧
      ∀ (p : F) (s : ℝ), (p : EuclideanSpace ℝ (Fin 3)) ∈ Q →
        (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv
            ((p : EuclideanSpace ℝ (Fin 3)) + (δ * (s / (1 + |s|))) • ν p) := by
  obtain ⟨g, hg⟩ := hF.1
  have hcs : CompactSpace F := hg.compactSpace
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hcs
  obtain ⟨D, T₀, hDδ, hT₀, hDQ, hdQ⟩ := SliceBand.exists_coords hF hFc hQ hQk hδ₀
  have hr := D.radius_pos
  set T : Tube k.toSphere := T₀.toSphere with hTd
  have hdisc : ∀ (t : ℝ) (w : ℂ), ∃ z : ℂ,
      ‖z‖ = √2 * D.radius / √(1 + ‖w‖ ^ 2) * ‖w‖ ∧
        (‖w‖ = 1 → z = (D.radius : ℂ) * w) ∧
        T 0 (t, w) = stereoInv (SliceBand.push ν (D.collar (z.re, t), z.im)) := by
    intro t w
    obtain ⟨z, hz, he⟩ := hT₀ t w
    refine ⟨z, by rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)], fun hw => ?_, congrArg stereoInv he⟩
    have h2 : √2 * D.radius / √(1 + 1 ^ 2) = D.radius := by norm_num
    rw [hz, hw, h2]
  have hnorm : ∀ {x z : ℝ}, 0 ≤ x → z = √2 * D.radius / √(1 + x ^ 2) * x →
      (z ≤ D.radius ↔ x ≤ 1) ∧ (z < D.radius ↔ x < 1) ∧ (z = D.radius ↔ x = 1) := by
    intro x z hx hz
    have hs : 0 < √(1 + x ^ 2) := by positivity
    have key : ∀ y, √2 * D.radius * y / √(1 + y ^ 2) = D.radius * √(2 * y ^ 2 / (1 + y ^ 2)) ∨
        y < 0 := by
      intro y
      by_cases hy : 0 ≤ y
      · left
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hy]
        ring
      · exact Or.inr (not_le.1 hy)
    have hz' : z = D.radius * √(2 * x ^ 2 / (1 + x ^ 2)) := by
      rcases key x with h | h
      · rw [hz, ← h]; ring
      · linarith
    have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [hz']
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_le_iff_le_one_right hr, Real.sqrt_le_one, div_le_one h1]
      constructor <;> intro h <;> nlinarith
    · rw [mul_lt_iff_lt_one_right hr, Real.sqrt_lt' one_pos, one_pow, div_lt_one h1]
      constructor <;> intro h <;> nlinarith
    · rw [mul_eq_left₀ hr.ne', Real.sqrt_eq_one, div_eq_one_iff_eq h1.ne']
      constructor <;> intro h <;> nlinarith
  -- a point of a tube disc seen in the band
  have hoff : ∀ (p : F) {u : ℝ}, |u| ≤ 1 →
      stereoInv (D.bandPush ((p : EuclideanSpace ℝ (Fin 3)), u)) ∈ T.exterior ∧
        (|u| < 1 → stereoInv (D.bandPush ((p : EuclideanSpace ℝ (Fin 3)), u)) ∈ T.boundaryTorus 0 →
          (p : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier) := by
    intro p u hu
    constructor
    · intro hmem
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hmem
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨z, hz, -, hz'⟩ := hdisc t w
      rw [hz'] at he
      exact absurd ((hnorm (norm_nonneg w) hz).2.1.2 (by simpa using hw))
        (not_lt.2 (D.radius_le_of_bandPush_eq p.2 hu (stereoInv_injective he).symm).1)
    · intro hu' hmem
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, he⟩ := hmem
      obtain ⟨z, hz, -, hz'⟩ := hdisc t w
      rw [hz'] at he
      exact (D.radius_le_of_bandPush_eq p.2 hu (stereoInv_injective he).symm).2
        ((hnorm (norm_nonneg w) hz).2.2.2 (by simpa using hw)) hu'
  -- the closed band
  set g₁ : F × Icc (-1 : ℝ) 1 → T.exterior := fun q =>
    ⟨stereoInv (D.bandPush ((q.1 : EuclideanSpace ℝ (Fin 3)), (q.2 : ℝ))),
      (hoff q.1 (abs_le.2 q.2.2)).1⟩ with hg₁
  have hg₁c : Continuous g₁ :=
    (continuous_stereoInv.comp (D.continuousOn_bandPush.comp_continuous
      (f := fun q : F × Icc (-1 : ℝ) 1 => ((q.1 : EuclideanSpace ℝ (Fin 3)), (q.2 : ℝ)))
          (by fun_prop)
      fun q => ⟨q.1.2, mem_univ _⟩)).subtype_mk _
  have hg₁i : Function.Injective g₁ := fun q q' h => by
    have h' := D.injOn_bandPush (x₁ := ((q.1 : EuclideanSpace ℝ (Fin 3)), (q.2 : ℝ))) ⟨q.1.2, q.2.2⟩
      (x₂ := ((q'.1 : EuclideanSpace ℝ (Fin 3)), (q'.2 : ℝ))) ⟨q'.1.2, q'.2.2⟩
      (stereoInv_injective (congrArg Subtype.val h))
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2)
  set g₂ : F × Ioo (-1 : ℝ) 1 → T.exterior :=
    g₁ ∘ Prod.map id (inclusion Ioo_subset_Icc_self) with hg₂
  have hg₂e : IsEmbedding g₂ :=
    (hg₁c.isClosedEmbedding hg₁i).isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion _))
  have hg₂o : IsOpen (range g₂) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro - ⟨⟨p, u⟩, rfl⟩
    have hO : ∀ (t : ℝ) (z : ℂ), ‖z‖ < D.radius →
        SliceBand.push ν (D.collar (z.re, t), z.im) ∉ stereoInv ⁻¹' T.exterior := by
      intro t z hz hmem
      -- the disc coordinate of the point
      set c := √(2 * D.radius ^ 2 - ‖z‖ ^ 2) with hc
      have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
      set w : ℂ := (c⁻¹ : ℝ) * z with hw
      obtain ⟨z', hz', -, he⟩ := hdisc t w
      obtain ⟨z'', hz'', he'⟩ := hT₀ t w
      have hwn : ‖w‖ = ‖z‖ / c := by
        rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hc0]
        ring
      have hc2 : c ^ 2 = 2 * D.radius ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
      have hw1 : ‖w‖ < 1 := by
        rw [hwn, div_lt_one hc0, hc]
        exact Real.lt_sqrt_of_sq_lt (by nlinarith [norm_nonneg z])
      have hzz : z'' = z := by
        have h1 : √(1 + ‖w‖ ^ 2) = √2 * D.radius / c := by
          have h2 : 1 + ‖w‖ ^ 2 = (√2 * D.radius / c) ^ 2 := by
            rw [hwn, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp
            linarith
          rw [h2, Real.sqrt_sq (by positivity)]
        rw [hz'', h1, hw, div_div_cancel₀ (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hc0.ne', Complex.ofReal_one, one_mul]
      refine hmem (mem_iUnion.2 ⟨0, (t, w), ⟨mem_univ _, by simpa using hw1⟩, ?_⟩)
      rw [← hzz]
      exact congrArg stereoInv he'
    have h1 := D.image_bandPush_mem_nhdsWithin p.2 (u := (u : ℝ)) (abs_lt.2 u.2) hO
    obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.1 h1
    obtain ⟨V', hV'o, hV'⟩ := isEmbedding_stereoInv.isInducing.isOpen_iff.1 hVo
    have hrange : IsOpen (range stereoInv) := by
      rw [range_stereoInv_eq_compl_pole]
      exact isOpen_compl_singleton
    refine mem_of_superset (((hV'o.inter hrange).preimage continuous_subtype_val).mem_nhds
      (x := g₂ (p, u)) ⟨?_, mem_range_self _⟩) ?_
    · show D.bandPush ((p : EuclideanSpace ℝ (Fin 3)), (u : ℝ)) ∈ stereoInv ⁻¹' V'
      rw [hV']
      exact hVm
    · rintro ⟨x, hx⟩ ⟨hxV, y, rfl⟩
      obtain ⟨⟨p', u'⟩, ⟨hp', hu'⟩, he⟩ := hVs ⟨hV' ▸ hxV, hx⟩
      exact ⟨(⟨p', hp'⟩, ⟨u', hu'⟩), Subtype.ext (congrArg stereoInv he)⟩
  have hμ : Continuous fun p : F => D.level p :=
    continuousOn_iff_continuous_domRestrict.1 D.continuousOn_level
  have hβe := (IsOpenEmbedding.mk hg₂e hg₂o).comp
    (SliceBand.isOpenEmbedding_prod_tilt hμ fun p => D.level_nonneg p.2)
  have hknot : ∀ (p : F) (t u : ℝ), (p : EuclideanSpace ℝ (Fin 3)) = k 0 t →
      D.bandPush ((p : EuclideanSpace ℝ (Fin 3)), u) =
          SliceBand.push ν (D.collar (D.radius * √(1 - u ^ 2), t), D.radius * u) ∧
        D.level p = 0 := by
    intro p t u hp
    have hw := D.width_pos
    obtain ⟨hm, hh⟩ := D.collar_mem 0 t le_rfl (by linarith)
    rw [D.collar_zero, ← hp] at hm hh
    constructor
    · unfold SliceBand.Coords.bandPush
      rw [D.moved_eq_collar hm (by rw [hh]; linarith) (t := t)
        (by rw [hh, D.collar_zero]; exact hp.symm) u, hh, SliceBand.shift_zero]
    · rw [SliceBand.Coords.level, if_pos hm.2, hh, SliceBand.fade_zero, sub_self]
  refine ⟨T₀, D.radius, ⟨_, hβe.continuous⟩, ?_, hr, hDδ, hβe, ?_, fun _ => mem_range_self _,
    ?_, ?_, ?_⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    let u0 : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    have hjm : ∀ p : F, (g₂ (p, u0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        (range (k.toSphere 0))ᶜ := by
      rintro p ⟨t, ht⟩
      have h := (g₂ (p, u0)).2
      rw [← ht, ← T.core, T.apply_mem_exterior_iff] at h
      simp at h
      linarith
    let j : C(F, ↥(range (k.toSphere 0))ᶜ) :=
      ⟨fun p => ⟨(g₂ (p, u0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), hjm p⟩, by
        exact (continuous_subtype_val.comp (hg₂e.continuous.comp
          (continuous_id.prodMk continuous_const))).subtype_mk _⟩
    have hkF : ∀ t, k 0 t ∈ F := hF.apply_mem 0
    let γ : Path (⟨k 0 0, hkF 0⟩ : F) ⟨k 0 0, hkF 0⟩ :=
      { toFun := fun s => ⟨k 0 (2 * Real.pi * s), hkF _⟩
        continuous_toFun := ((k.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by
          simpa using (k.periodic 0 0)) }
    refine SliceBand.abelianization_eq_one_of_eq_comp j γ (T.parallelLoop 0) (fun s => ?_)
      ((IsSeifertSurface.of_isOfType hg hF.2.1 hF.2.2.1).abelianization_eq_one γ
        fun s => mem_iUnion.2 ⟨0, _, rfl⟩)
    refine Subtype.ext ?_
    obtain ⟨z, -, hz, he⟩ := hdisc (2 * Real.pi * s) 1
    show T 0 (2 * Real.pi * s, 1) = stereoInv (D.bandPush (k 0 (2 * Real.pi * s), (0 : ℝ)))
    rw [he, (hknot ⟨_, hkF _⟩ _ 0 rfl).1, hz (by simp)]
    simp
  · rw [disjoint_left]
    rintro x hx ⟨q, hq, rfl⟩
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨z, hz, -, hz'⟩ := hdisc t w
    rw [hz'] at he
    exact hdQ t z ((hnorm (norm_nonneg w) hz).1.2 (by simpa using hw))
      (stereoInv_injective he ▸ hq)
  · intro p t s hp
    obtain ⟨z, -, hz, he⟩ := hdisc t (Complex.exp (Real.arctan s * Complex.I))
    show stereoInv (D.bandPush ((p : EuclideanSpace ℝ (Fin 3)), SliceBand.tilt (D.level p) s)) = _
    obtain ⟨h1, h2⟩ := hknot p t (SliceBand.tilt (D.level p) s) hp
    rw [h1, h2, he, hz (Complex.norm_exp_ofReal_mul_I _),
      SliceBand.sqrt_one_sub_tilt_zero_sq, SliceBand.tilt_zero]
    simp [-Complex.ofReal_arctan, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · intro p s hmem
    exact (hoff p (SliceBand.abs_tilt_lt_one (D.level_nonneg p.2) s).le).2
      (SliceBand.abs_tilt_lt_one (D.level_nonneg p.2) s) hmem
  · intro p s hp
    have hmoved := fun u => D.moved_eq_self (p := (p : EuclideanSpace ℝ (Fin 3))) (hDQ p hp p.2) u
    have hlev : D.level p = 1 := by
      by_cases h : (p : EuclideanSpace ℝ (Fin 3)) ∈ D.dom
      · rw [SliceBand.Coords.level, if_pos h, SliceBand.fade_of_le D.width_pos (hDQ p hp p.2 h),
          sub_zero]
      · exact if_neg h
    show stereoInv (D.bandPush ((p : EuclideanSpace ℝ (Fin 3)), SliceBand.tilt (D.level p) s)) = _
    unfold SliceBand.Coords.bandPush
    rw [hmoved, hlev, SliceBand.tilt_one]
    rfl

/-- **A band about a surface in the exterior of its boundary.**  Let `F` be a surface of `ℝ³` with
positive normal `ν` and boundary the knot `k`, and `Q` a compact set off the knot.  There
are a zero-framed tube `T` of the knot in the 3-sphere, off `Q`, and an open embedding `β` of
`F × ℝ` in its exterior which over the knot runs through the half of the boundary torus on the
side of the surface, meets the torus there only, and over `Q` is the push along `ν` by
`δ s / (1 + |s|)`. -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_band {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        (hF : IsSeifertMatrix.IsOrientedSurface k F ν) {Q : Set (EuclideanSpace ℝ (Fin 3))}
        (hQ : IsCompact Q)
    (hQk : Disjoint Q k.carrier) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (T : Tube k.toSphere) (δ : ℝ) (β : C(F × ℝ, T.exterior)),
      T.IsZeroFramed ∧ 0 < δ ∧ δ ≤ δ₀ ∧ IsOpenEmbedding β ∧
      Disjoint T.closedTube (stereoInv '' Q) ∧
      (∀ (p : F) (t s : ℝ), (p : EuclideanSpace ℝ (Fin 3)) = k 0 t →
        (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0
            (t, Complex.exp (Real.arctan s * Complex.I))) ∧
      (∀ (p : F) (s : ℝ), (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus
          0 → (p : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier) ∧
      ∀ (p : F) (s : ℝ), (p : EuclideanSpace ℝ (Fin 3)) ∈ Q →
        (β (p, s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv
            ((p : EuclideanSpace ℝ (Fin 3)) + (δ * (s / (1 + |s|))) • ν p) := by
  obtain ⟨T₀, δ, β, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := hF.exists_band_toSphere hQ hQk hδ₀
  exact ⟨T₀.toSphere, δ, β, h₁, h₂, h₃, h₄, h₅, h₆⟩

end Knot
