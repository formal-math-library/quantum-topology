/-
The resolution of the crossing of two straight curves of the torus.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Topology.CircleDegree
import Canon.Surface.Multicurve
import Canon.Surface.PuncturedTorus

/-!
# The crossing of two straight curves of the torus

Over the curves of a surface `F` stand framed links of `F × ℝ`: their bands are vertical.  In the
thickened torus, one straight curve above another which it crosses once is, up to isotopy, the first
link of a skein triple whose smoothings stand over straight curves again.

## Main results

* `FurtherTheorems.TorusSkein.isotopicB_standing_of_family`: isotopic curves and the links over them.
* `FurtherTheorems.TorusSkein.exists_isSkeinTriple_torusCurve`: the skein triple.
* `FurtherTheorems.TorusSkein.not_isotopicB_torusCurve`: straight curves of different slopes.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.TorusSkein

section Standing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

variable (I) in
/-- The framed link of the thickened surface whose bands stand vertically over the curves `C`, at
the heights between `-1` and `1`. -/
abbrev standing (C : Set F) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
  FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C ×ˢ Icc (-1 : ℝ) 1)

variable [BoundarylessManifold I F] {n : ℕ}

/-- Over a link of a surface without boundary stands a framed link. -/
theorem coe_standing (K : Knot.Link I F n) :
    (standing I K.carrier : Set (F × ℝ)) = K.carrier ×ˢ Icc (-1 : ℝ) 1 :=
  FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc K
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num))

/-- A smooth family of diffeomorphisms of the surface which starts at the identity gives an isotopy
of the framed links standing over a link and over its image. -/
theorem isotopicB_standing_of_family (K : Knot.Link I F n) (ψ : ℝ → F ≃ₘ^∞⟮I, I⟯ F)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ψ p.1 p.2) (h0 : ∀ x, ψ 0 x = x) :
    (standing I K.carrier).IsotopicB (standing I (ψ 1 '' K.carrier)) := by
  have hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      fun p : ℝ × ℝ => (K.mapDiffeo (ψ p.1)) i p.2 := fun i =>
    hψ.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))
  have h := (FramedLink.bandIsotopic_of_link_family (Φ := fun u => K.mapDiffeo (ψ u)) hΦ
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num : (-1 : ℝ) < 1)
    (coe_standing _) (coe_standing _)).isotopic
  have hc : (K.mapDiffeo (ψ 0)).carrier = K.carrier := by
    rw [Knot.Link.carrier_mapDiffeo, image_congr fun x _ => h0 x, image_id']
  rwa [hc, Knot.Link.carrier_mapDiffeo] at h

end Standing

/-- The inclusion of the thickened once-punctured torus into the thickened torus preserves the
orientations. -/
theorem preserves_prodMap_val : (thickenedOrientation (Surface.torusOrientation.restrictOpens
    Surface.puncturedTorus)).Preserves (thickenedOrientation Surface.torusOrientation)
    (Prod.map Subtype.val id) := by
  have hv : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (Subtype.val : Surface.puncturedTorus → Circle × Circle) := contMDiff_subtype_val
  exact Manifold.Orientation.Preserves.prodMap
    (Surface.torusOrientation.restrictOpens_preserves Surface.puncturedTorus)
    (Manifold.Orientation.Preserves.id _) (hv.mdifferentiable (by simp)) mdifferentiable_id

/-- **The crossing of two straight curves.**  For `p s - q r = 1` the curve of slope `(p, q)` above
the curve of slope `(r, s)` is, up to isotopy, the first link of a skein triple whose smoothings are
the curves of slopes `(p + r, q + s)` and `(p - r, q - s)`. -/
theorem exists_isSkeinTriple_torusCurve {p q r s : ℤ} (h : p * s - q * r = 1) :
    ∃ L L₀ Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      IsSkeinTriple (thickenedOrientation Surface.torusOrientation) L L₀ Li ∧
      L.IsotopicB ((standing ((𝓡 1).prod (𝓡 1)) (torusCurve p q)).stack
        (standing ((𝓡 1).prod (𝓡 1)) (torusCurve r s))) ∧
      L₀.IsotopicB (standing ((𝓡 1).prod (𝓡 1)) (torusCurve (p + r) (q + s))) ∧
      Li.IsotopicB (standing ((𝓡 1).prod (𝓡 1)) (torusCurve (p - r) (q - s))) := by
  have hπ := isLatticeCover_frameCover_int h
  have hl4 : (0 : ℝ) < 1 / 8 / 4 := by norm_num
  have hw : |(1 / 8 : ℝ) / 4| < 1 / 2 := by
    rw [abs_of_pos hl4]
    norm_num
  have hbp : IsBandFamilyMod gridLattice
      ![overBand (1 / 8) (1 / 8 / 4) 0 0 1, underBand (1 / 8) (1 / 8 / 4) 0 0 1] := by
    refine isBandFamilyMod_crossBands (by norm_num) (by norm_num) hw hw (Or.inl hl4.ne')
      (Or.inl hl4.ne') zero_le_one zero_le_one (by simp) (Or.inr (Or.inl ⟨one_pos, ?_⟩))
    rw [abs_of_pos hl4]
    norm_num
  have hb0 : IsBandFamilyMod gridLattice ![stairBand 1 (1 / 8) 1 (1 / 8 / 2) 0 0] :=
    isBandFamilyMod_stairBand (Or.inl rfl) (by norm_num) (by norm_num) (by simp)
      (by rw [abs_of_pos (by norm_num)]) (Or.inl (by norm_num))
  have hbi : IsBandFamilyMod gridLattice ![stairBand (-1) (1 / 8) 1 (1 / 8 / 2) 0 0] :=
    isBandFamilyMod_stairBand (Or.inr rfl) (by norm_num) (by norm_num) (by simp)
      (by rw [abs_of_pos (by norm_num)]) (Or.inl (by norm_num))
  have hI : (-1 : ℝ) < 1 := by norm_num
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linarith⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨s, -r, by linarith⟩
  refine ⟨hπ.link hbp, hπ.link hb0, hπ.link hbi, hπ.isSkeinTriple_crossBands
    (preserves_frameCover_int h) (by norm_num) (by norm_num) rfl rfl rfl, ?_, ?_, ?_⟩
  · refine (FramedLink.BandIsotopic.isotopic (hπ.bandIsotopic_crossBands (by norm_num)
      (by norm_num) (a := Real.exp (-1)) (b := Real.exp 1) (c := -Real.exp (- -1))
      (d := -Real.exp (-1)) (Real.exp_lt_exp.2 hI)
      (neg_lt_neg (Real.exp_lt_exp.2 (by norm_num))) ?_ ?_ rfl)).symm
    · linarith [Real.exp_pos (-1 : ℝ)]
    · rw [image_union, frameCover_image_fst_axis, frameCover_image_snd_axis, FramedLink.coe_stack,
        coe_ofSet_torusCurve_prod_Icc h1 hI, coe_ofSet_torusCurve_prod_Icc h2 hI,
        prodMap_image_prod, prodMap_image_prod, image_id, image_id, Height.image_up_Icc,
        Height.image_down_Icc]
  · refine (hπ.bandIsotopic_stairBand (Or.inl rfl) (by norm_num) (by norm_num) hI rfl ?_).isotopic
    rw [coe_ofSet_torusCurve_prod_Icc h3 hI, ← frameCover_image_diagonal]
    simp
  · refine (hπ.bandIsotopic_stairBand (Or.inr rfl) (by norm_num) (by norm_num) hI rfl ?_).isotopic
    rw [coe_ofSet_torusCurve_prod_Icc h4 hI, ← frameCover_image_antidiagonal]
    simp

/-- Straight curves of the torus of different slopes are not isotopic: a character of the torus has
different degrees on them. -/
theorem not_isotopicB_torusCurve {p q r s : ℤ} (h : p * s - q * r ≠ 0) :
    ¬ Surface.IsotopicB (torusCurve p q) (torusCurve r s) := by
  rintro ⟨F, hF, -, hF0, hF1⟩
  let γ : Circle → torusCurve p q := fun z => ⟨(z ^ p, z ^ q), z, rfl⟩
  have hγ : Continuous γ := by fun_prop
  let χ : Circle × Circle → Circle := fun x => x.1 ^ s * x.2 ^ (-r)
  have hχ : Continuous χ := by fun_prop
  have h1 : (⟨fun z => z ^ (p * s - q * r), continuous_zpow _⟩ : C(Circle, Circle)).Homotopic
      (ContinuousMap.const Circle 1) := by
    refine ⟨⟨⟨fun x => χ (F (x.1, γ x.2)),
      hχ.comp (hF.comp (continuous_fst.prodMk (hγ.comp continuous_snd)))⟩, fun z => ?_,
      fun z => ?_⟩⟩
    · show χ (F (0, γ z)) = z ^ (p * s - q * r)
      rw [hF0]
      show (z ^ p) ^ s * (z ^ q) ^ (-r) = _
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, sub_eq_add_neg, mul_neg]
    · obtain ⟨w, hw⟩ : F (1, γ z) ∈ torusCurve r s := hF1 ▸ mem_range_self (γ z)
      show χ (F (1, γ z)) = 1
      rw [← hw]
      show (w ^ r) ^ s * (w ^ s) ^ (-r) = 1
      rw [← zpow_mul, ← zpow_mul, ← zpow_add]
      simp [mul_comm]
  have h2 := Circle.degree_eq_of_homotopic h1
  rw [Circle.degree_zpow, Circle.degree_const] at h2
  exact h h2

end FurtherTheorems.TorusSkein
