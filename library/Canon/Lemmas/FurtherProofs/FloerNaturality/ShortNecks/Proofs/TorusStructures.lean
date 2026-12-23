/-
The structures of the torus along the cone of a marked neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckMarking

/-!
# The structures of the torus along the cone

Along the cone of a marked surface of a neck the structure of the torus is scaled to the standard
one.

## Main definitions

* `FurtherProofs.FloerNaturality.scaledStructure`: the scaled structures.

## Main results

* `FurtherProofs.FloerNaturality.continuous_scaledStructure`: they form a continuous curve.
* `FurtherProofs.FloerNaturality.IsNeckMarking.cone`: they are the structures along the cone.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer FloerAnalysis.Scaling FloerAnalysis.Beltrami
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The structure `P` of the torus scaled towards the standard one. -/
def scaledStructure (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) (t : ℝ) :
    EndomorphismField 𝓘(ℝ, ℂ) AngleTorus :=
  fun y => scaleToI (E := ℂ) (Real.smoothTransition t) (modelMap (P y))

variable {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}

/-- The units and inequalities that scaling such a structure needs. -/
theorem IsTorusStructure.properties (hP : IsTorusStructure P) (y : AngleTorus) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : modelMap (P y) * modelMap (P y) = -1 ∧
      IsUnit (modelMap (P y) + mulI ℂ) ∧ IsUnit (1 + t • deviation (modelMap (P y))) ∧
      ∀ u : ℂ, u ≠ 0 → 0 < (conj u * scaleToI t (modelMap (P y)) u).im := by
  have hsymm : ∀ v w : ℂ, innerSL ℝ v w = innerSL ℝ w v := fun v w => real_inner_comm w v
  have hI : ∀ v w : ℂ, innerSL ℝ (Complex.I • v) (Complex.I • w) = innerSL ℝ v w := fun v w => by
    simp [innerSL_apply_apply, Complex.inner]
  have hpos : ∀ v : ℂ, v ≠ 0 → 0 < innerSL ℝ v v := fun v hv => real_inner_self_pos.2 hv
  have hJ : ∀ v w : ℂ, innerSL ℝ (Complex.I • v) w = (conj v * w).im := fun v w => by
    simp [innerSL_apply_apply, Complex.inner]
    ring
  have hP' : ∀ v : ℂ, v ≠ 0 → 0 < innerSL ℝ (Complex.I • v) (modelMap (P y) v) := fun v hv =>
    (hJ v _).symm ▸ hP.pos y v hv
  have hsq : modelMap (P y) * modelMap (P y) = -1 := ContinuousLinearMap.ext fun v =>
    hP.isAlmostComplexPath.1 0 ⟨le_rfl, zero_le_one⟩ y v
  exact ⟨hsq, isUnit_add_mulI_of_pos _ hpos hP',
    isUnit_one_add_smul_deviation _ hsymm hI hpos hsq hP' ht, fun u hu =>
      hJ u _ ▸ scaleToI_pos _ hsymm hI hpos hsq hP' ht hu⟩

/-- The scaled structures are structures of the torus. -/
theorem isTorusStructure_scaledStructure (hP : IsTorusStructure P) (t : ℝ) :
    IsTorusStructure (scaledStructure P t) where
  isAlmostComplexPath := isAlmostComplexPath_scaledPath hP.isAlmostComplexPath
    (ρ := fun _ _ => Real.smoothTransition t) contMDiffOn_const fun s _ y =>
      have h := hP.properties y ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
      ⟨h.2.1, h.2.2.1⟩
  pos y u hu := (hP.properties y
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩).2.2.2 u hu
  eq_I y hy u := by
    have h : modelMap (P y) = mulI ℂ := ContinuousLinearMap.ext (hP.eq_I y hy)
    show scaleToI _ (modelMap (P y)) u = _
    rw [h, scaleToI_mulI]
    rfl

/-- **They form a continuous curve.** -/
theorem continuous_scaledStructure (hP : IsTorusStructure P) : Continuous (scaledStructure P) := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℂ).tangent) ∞
      fun a : ℝ × TangentBundle 𝓘(ℝ, ℂ) AngleTorus => (((0 : ℝ), Real.smoothTransition a.1), a.2) :=
    (contMDiff_const.prodMk_space (Real.smoothTransition.contDiff.contMDiff.comp
      contMDiff_fst)).prodMk contMDiff_snd
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, ℂ) AngleTorus =>
        (⟨a.2.1, scaledStructure P a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus))
      (univ ×ˢ univ) :=
    (contMDiffOn_scaleToI (E := ℂ) (X := AngleTorus) hP.isAlmostComplexPath
      fun s _ t ht y => ⟨(hP.properties y ht).2.1, (hP.properties y ht).2.2.1⟩).comp
        hm.contMDiffOn fun a _ => ⟨⟨⟨le_rfl, zero_le_one⟩,
          Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, mem_univ _⟩
  have h2 := contDiffOn_coefficients_family h1
  have h3 : @ContinuousOn ℝ (EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus) _ _
      (fun t _ => scaledStructure P t) univ := continuousOn_smoothFamily isOpen_univ fun y₀ =>
    (h2 y₀).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun a ha => ⟨mem_univ _, ha.2.2⟩
  exact continuous_induced_rng.2
    ((@continuousOn_univ ℝ (EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus) _ _ _).1 h3)

/-- **Scaled structures and Beltrami coefficients.**  Let `L` turn the structure `A` into `i`, and
let the Beltrami coefficient of `L'` be `k` times that of `L`.  Then `L'` turns `A`, scaled by `k`
towards `i`, into `i`. -/
theorem map_scaleToI {L L' A : ℂ →L[ℝ] ℂ} {k : ℝ} (hsq : A * A = -1) (hu : IsUnit (A + mulI ℂ))
    (hk : IsUnit (1 + k • deviation A)) (hL : ∀ u, L (A u) = Complex.I * L u) (hL0 : dzMap L ≠ 0)
    (hL' : dbarMap L' = k * (dbarMap L / dzMap L) * dzMap L') (u : ℂ) :
    L' (scaleToI k A u) = Complex.I * L' u := by
  set d := deviation A 1 with hd
  have hδI : deviation A Complex.I = -(Complex.I * d) := by
    have h : Complex.I * deviation A 1 = -deviation A (Complex.I * 1) :=
      DFunLike.congr_fun (mulI_mul_deviation hsq hu) 1
    rw [mul_one] at h
    rw [hd, h, neg_neg]
  have hδ : ∀ ζ, deviation A ζ = d * conj ζ := fun ζ => by
    rw [map_eq_dz_add_dbar, dzMap, dbarMap, hδI, ← hd]
    linear_combination (d * (ζ - conj ζ) / 2) * Complex.I_mul_I
  have h1 : ∀ ζ, L ((1 + deviation A) (Complex.I * ζ)) = Complex.I * L ((1 + deviation A) ζ) :=
    fun ζ => by
      rw [← hL]
      exact congrArg L (DFunLike.congr_fun (mul_one_add_deviation hsq hu) ζ).symm
  have h2 : dzMap L * d + dbarMap L = 0 := by
    have h3 := h1 1
    rw [map_eq_dz_add_dbar L, map_eq_dz_add_dbar L ((1 + deviation A) 1)] at h3
    simp only [add_apply, one_apply_eq_self, hδ, map_mul, map_add, map_neg, map_one, Complex.conj_I,
      neg_neg] at h3
    linear_combination (Complex.I / 2) * h3 + (dzMap L * d + dbarMap L) * Complex.I_mul_I
  have h4 : ∀ ζ, L' ((1 + k • deviation A) ζ) = (dzMap L' + dbarMap L' * k * conj d) * ζ :=
    fun ζ => by
      have h : dbarMap L / dzMap L = -d := by
        rw [div_eq_iff hL0]
        linear_combination h2
      rw [map_eq_dz_add_dbar L', show (1 + k • deviation A) ζ = ζ + k * (d * conj ζ) from
        congrArg (ζ + ·) ((congrArg (k • ·) (hδ ζ)).trans Complex.real_smul)]
      simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal]
      rw [h] at hL'
      linear_combination conj ζ * hL'
  have h5 : u = (1 + k • deviation A) (Ring.inverse (1 + k • deviation A) u) :=
    (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hk) u).symm
  show L' ((1 + k • deviation A) (Complex.I * Ring.inverse (1 + k • deviation A) u)) = _
  rw [h4]
  conv_rhs => rw [h5, h4]
  ring

/-- The Beltrami coefficient along the cone, read in a holomorphic piece of the surface. -/
theorem dbarMap_mfderiv_cone_comp {R S : Type} [TopologicalSpace R] [ChartedSpace ℂ R]
    [RiemannSurface R] [Nonempty R] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (X : MarkedSurface S) {f : OpenPartialHomeomorph R S}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
    {z : R} (hz : z ∈ f.source) (t : ℝ) :
    dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ f) z) ≠ 0 ∧
      dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X.cone t).map ∘ f) z) = Real.smoothTransition t *
        (dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ f) z) /
          dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ f) z)) *
            dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X.cone t).map ∘ f) z) := by
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    ((contMDiffOn_real hf).contMDiffAt (f.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z with hLdef
  set n : ℂ := L 1 with hn
  have hLI : L Complex.I = Complex.I * n := by
    have h := mfderiv_mul_I f hf hz 1
    rw [mul_one] at h
    exact h
  have hn' : ∀ v, L v = n * v := fun v => by
    rw [map_eq_dz_add_dbar, dzMap, dbarMap, hLI, ← hn]
    linear_combination (n * (conj v - v) / 2) * Complex.I_mul_I
  have hn0 : n ≠ 0 := fun h => one_ne_zero (α := ℂ) ((bijective_mfderiv f hf hf' hz).1
    (show L 1 = L 0 from h.trans (map_zero L).symm))
  have hcomp : ∀ Y : MarkedSurface S,
      dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Y.map ∘ f) z) =
          dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map (f z)) * n ∧
        dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Y.map ∘ f) z) =
          dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map (f z)) * conj n := fun Y =>
    dz_dbar_of_comp_right fun v => by
      rw [← hn']
      exact ContinuousLinearMap.ext_iff.1
        (mfderiv_comp z ((Y.map.contMDiff _).mdifferentiableAt (by simp)) hfd) v
  have hX := X.deformation.dzMap_ne_zero (f z)
  rw [(hcomp X).1, (hcomp X).2, (hcomp (X.cone t)).1, (hcomp (X.cone t)).2]
  refine ⟨mul_ne_zero hX hn0, ?_⟩
  rw [X.dbarMap_mfderiv_cone_map t (f z)]
  field_simp

/-- **The structures along the cone** of a marked neck. -/
theorem IsNeckMarking.cone {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
    {X : MarkedSurface (ModelSurface c)} (h : IsNeckMarking c P X) (hP : IsTorusStructure P)
    (t : ℝ) : IsNeckMarking c (scaledStructure P t) (X.cone t) where
  old x hx u := by
    obtain ⟨h0, h1⟩ := dbarMap_mfderiv_cone_comp X (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2
      hx t
    have h2 : ∀ L : ℂ →L[ℝ] ℂ, L (Complex.I * 1) = Complex.I * L 1 → dbarMap L = 0 := fun L hL => by
      rw [mul_one] at hL
      rw [dbarMap, hL, ← mul_assoc, Complex.I_mul_I]
      ring
    rw [h2 _ (h.old x hx 1), zero_div, mul_zero, zero_mul] at h1
    have h3 : ∀ L : ℂ →L[ℝ] ℂ, dbarMap L = 0 → L (Complex.I * u) = Complex.I * L u := fun L hL => by
      rw [map_eq_dz_add_dbar L, map_eq_dz_add_dbar L u, hL]
      ring
    exact h3 _ h1
  new y hy u := by
    obtain ⟨h0, h1⟩ := dbarMap_mfderiv_cone_comp X (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2
      hy t
    have h2 := hP.properties y ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    exact map_scaleToI h2.1 h2.2.1 h2.2.2.1 (h.new y hy) h0 h1 u

end FurtherProofs.FloerNaturality

end
