/-
A complete and an incomplete hyperbolic structure on the sphere with three punctures.
-/
import Canon.Lemmas.Agreement.Mostow.CuspVolume
import Canon.Lemmas.Agreement.Mostow.CuspedExample
import Canon.Lemmas.Hyperbolic.CompletenessCriteria
import Canon.Lemmas.Hyperbolic.ThricePuncturedSphereCovering

/-!
# Hyperbolic structures on the sphere with three punctures

The fundamental quadrilateral of the level two group consists of two ideal triangles. Each of them
is covered by the part of a vertical strip above a positive height and by its images under half
turns, so it has finite area. The sphere with three punctures, with the structure of the level two
covering, is therefore a complete hyperbolic surface of finite area; it is not compact. The same
surface, as the hyperbolic plane without two points, has an incomplete structure.

## Main results

* `Hyperbolic.ThricePuncturedSphere.isCompleteOfFiniteVolume`: it is complete of finite volume.
* `Hyperbolic.ThricePuncturedSphere.not_compactSpace_twicePuncturedPlane`: it is not compact.
* `Hyperbolic.ThricePuncturedSphere.exists_not_completeSpace`: an incomplete structure.
-/

open Set Topology MeasureTheory
open scoped ENNReal UpperHalfPlane

noncomputable section

namespace Hyperbolic.ThricePuncturedSphere

open Pleated Surface.PointPush FareySet.Modular

/-- The part of a vertical strip of the hyperbolic plane above height one quarter. -/
def strip : Set (Space (1 + 1)) :=
  {p : HalfSpaceModel 1 | |p.1 0| ≤ 1 ∧ 1 / 4 < p.1 1}

/-- The horizontal translation by `c` of the hyperbolic plane. -/
def slide (c : ℝ) : Space (1 + 1) ≃ᵢ Space (1 + 1) :=
  HalfSpaceModel.translation (n := 1) !₂[c, 0] rfl

/-- A point of the upper half-plane as a point of hyperbolic space of dimension two. -/
def toSpace (z : ℍ) : Space (1 + 1) :=
  upperHalfPlaneIsometryEquiv z

/-- The covering at a point of the upper half-plane. -/
theorem proj_toSpace (z : ℍ) : proj (toSpace z) = planeProj z :=
  congrArg planeProj (upperHalfPlaneIsometryEquiv.symm_apply_apply z)

/-- The inversion of the hyperbolic plane in the unit circle. -/
def turn : Space (1 + 1) ≃ᵢ Space (1 + 1) :=
  HalfSpaceModel.inversion

/-- The images of the strip under isometries have finite area. -/
theorem volume_strip_lt_top (g : Space (1 + 1) ≃ᵢ Space (1 + 1)) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (1 + 1)) =>
      ENNReal.ofReal ((z (Fin.last 1)) ^ (1 + 1))⁻¹)
        (Space.coord (n := 1) '' (g '' strip)) < ⊤ := by
  have hA : MeasurableSet (univ.pi fun _ : Fin 1 => Icc (-4 : ℝ) 4) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set E : Set (EuclideanSpace ℝ (Fin (1 + 1))) :=
    {z | (fun i => z (Fin.castSucc i)) ∈ univ.pi (fun _ : Fin 1 => Icc (-4 : ℝ) 4) ∧
      1 < z (Fin.last 1)} with hE
  have hEm : MeasurableSet E :=
    (hA.preimage
      (continuous_pi fun i => (EuclideanSpace.proj (Fin.castSucc i)).continuous).measurable).inter
      (measurableSet_Ioi.preimage (EuclideanSpace.proj (Fin.last 1)).continuous.measurable)
  have hEr : Space.coord (n := 1) '' (Space.coord ⁻¹' E) = E :=
    image_preimage_eq_of_subset fun z hz =>
      ⟨show Space (1 + 1) from (⟨z, one_pos.trans hz.2⟩ : HalfSpaceModel 1), rfl⟩
  let δ : Space (1 + 1) ≃ᵢ Space (1 + 1) := HalfSpaceModel.dilation (n := 1) 4 (by norm_num)
  have hsub : g '' strip ⊆ (δ.symm.trans g) '' (Space.coord ⁻¹' E) := by
    rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
    refine ⟨δ p, ⟨fun i _ => ?_, ?_⟩, congrArg g (δ.symm_apply_apply p)⟩
    · rw [abs_le] at hp0
      fin_cases i
      change 4 * p.1 0 ∈ Icc (-4 : ℝ) 4
      constructor <;> linarith
    · change 1 < 4 * p.1 1
      linarith
  refine (measure_mono (image_mono hsub)).trans_lt ?_
  rw [RefAgreement.Mostow.volume_coord_image_isometryEquiv _ (hEr.symm ▸ hEm), hEr, hE,
    RefAgreement.Mostow.volume_cusp one_pos hA]
  exact ENNReal.div_lt_top (isCompact_univ_pi fun _ => isCompact_Icc).measure_ne_top (by simp)

/-- A point at height at most one quarter that lies outside the discs of radius one half about
`c ± 1 / 2` and no farther than one half from the vertical line over `c` is carried into the strip
by the inversion about `c`. -/
theorem mem_image_turn_slide {z : ℍ} {c : ℝ} (hx : |z.re - c| ≤ 1 / 2) (hy : z.im ≤ 1 / 4)
    (ho : |z.re - c| * (1 - |z.re - c|) ≤ z.im * z.im) :
    toSpace z ∈ (turn.trans (slide c)) '' strip := by
  have hpos := z.im_pos
  have hsq : |z.re - c| * |z.re - c| = (z.re - c) * (z.re - c) := abs_mul_abs_self _
  have hn : 0 < (z.re - c) * (z.re - c) + z.im * z.im := by nlinarith [mul_self_nonneg (z.re - c)]
  refine ⟨(turn.trans (slide c)).symm (toSpace z), ?_,
    (turn.trans (slide c)).apply_symm_apply _⟩
  have h0 : ‖(!₂[z.re, z.im] - !₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (z.re - c) * (z.re - c) + z.im * z.im := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq]
  change |(‖(!₂[z.re, z.im] - !₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2)⁻¹ * (z.re - c)| ≤ 1 ∧
    1 / 4 < (‖(!₂[z.re, z.im] - !₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2)⁻¹ * (z.im - 0)
  rw [h0, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn, sub_zero, lt_inv_mul_iff₀ hn]
  constructor <;> nlinarith [abs_nonneg (z.re - c)]

/-- A tile of the level two group is covered by a translate of the strip and two translates of
its image under the inversion. -/
theorem image_sphereTile_subset (i : Fin 2) :
    toSpace '' sphereTile i ⊆ strip ∪
      ((turn.trans (slide (-(i : ℕ)))) '' strip ∪ (turn.trans (slide (1 - (i : ℕ)))) '' strip) := by
  rintro _ ⟨z, ⟨h0, h1, h2⟩, rfl⟩
  have hi : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases lt_or_ge (1 / 4) z.im with hbig | hsmall
  · refine Or.inl ⟨?_, hbig⟩
    change |z.re| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  rcases le_or_gt (z.re + (i : ℕ)) (1 / 2) with hl | hr
  · refine Or.inr (Or.inl (mem_image_turn_slide ?_ hsmall ?_)) <;>
      rw [sub_neg_eq_add, abs_of_nonneg h0]
    exacts [hl, h2]
  · have h3 : z.re - (1 - (i : ℕ)) = z.re + (i : ℕ) - 1 := by ring
    refine Or.inr (Or.inr (mem_image_turn_slide ?_ hsmall ?_)) <;>
      rw [h3, abs_of_nonpos (by linarith)]
    · linarith
    · linarith [h2]

/-- The sphere with three punctures, with the structure of the level two covering, is of finite
area. -/
theorem hasFiniteVolume :
    (ManifoldStructure.ofCovering isIsometricCovering_proj).HasFiniteVolume (n := 1) := by
  refine RefAgreement.Mostow.hasFiniteTotalVolume_ofCovering (n := 1) isIsometricCovering_proj
    (C := toSpace '' (sphereTile 0 ∪ sphereTile 1)) (fun a => ?_) ?_
  · obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective a
    obtain ⟨γ, i, h⟩ := exists_smul_mem_sphereTile z
    refine ⟨toSpace (γ • z), mem_image_of_mem _ ?_, ?_⟩
    · fin_cases i
      exacts [Or.inl h, Or.inr h]
    · refine (proj_toSpace _).trans (Eq.trans ?_ (proj_toSpace z).symm)
      exact congrArg spherePlaneHomeo (sphereProj_eq_iff.2 ⟨γ, rfl⟩)
  · have hS := volume_strip_lt_top (IsometryEquiv.refl (Space (1 + 1)))
    rw [show IsometryEquiv.refl (Space (1 + 1)) '' strip = strip from image_id _] at hS
    have hT := fun c => volume_strip_lt_top (turn.trans (slide c))
    generalize (volume.withDensity fun z : EuclideanSpace ℝ (Fin (1 + 1)) =>
      ENNReal.ofReal ((z (Fin.last 1)) ^ (1 + 1))⁻¹) = μ at hS hT ⊢
    have key : ∀ i : Fin 2, μ (Space.coord (n := 1) '' (toSpace '' sphereTile i)) < ⊤ := fun i => by
      refine (measure_mono (image_mono (image_sphereTile_subset i))).trans_lt ?_
      rw [image_union, image_union]
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hS,
        (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hT _, hT _⟩)⟩)
    rw [image_union, image_union]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨key 0, key 1⟩)

/-- The sphere with three punctures, with the structure of the level two covering, is complete of
finite volume. -/
theorem isCompleteOfFiniteVolume :
    (ManifoldStructure.ofCovering isIsometricCovering_proj).IsCompleteOfFiniteVolume (n := 1) :=
  ⟨ManifoldStructure.completeSpace_ofCovering _, hasFiniteVolume⟩

/-- The sphere with three punctures is not compact. -/
theorem not_compactSpace_twicePuncturedPlane : ¬ CompactSpace twicePuncturedPlane := by
  intro h
  have h1 : IsClosed (twicePuncturedPlane : Set ℂ) := (isCompact_iff_compactSpace.2 h).isClosed
  have h2 : Dense (twicePuncturedPlane : Set ℂ) :=
    ((toFinite {(0 : ℂ), 1}).countable.dense_compl ℝ).mono fun w hw => by
      simpa [mem_twicePuncturedPlane, not_or] using hw
  have h3 : (0 : ℂ) ∈ (twicePuncturedPlane : Set ℂ) := by
    rw [h1.closure_eq.symm.trans h2.closure_eq]
    exact mem_univ _
  exact (mem_twicePuncturedPlane.1 h3).1 rfl

/-- A homeomorphism of the plane onto the hyperbolic plane. -/
def planeHomeo : ℂ ≃ₜ Space (1 + 1) where
  toFun w := (⟨!₂[w.re, Real.exp w.im], Real.exp_pos _⟩ : HalfSpaceModel 1)
  invFun := fun p : HalfSpaceModel 1 => ⟨p.1 0, Real.log (p.1 1)⟩
  left_inv w := Complex.ext rfl (Real.log_exp _)
  right_inv := fun p : HalfSpaceModel 1 => Subtype.ext (by
    ext i
    fin_cases i
    exacts [rfl, Real.exp_log p.2])
  continuous_toFun := by
    have h : Continuous fun w : ℂ => !₂[w.re, Real.exp w.im] := by fun_prop
    exact HalfSpaceModel.isOpenEmbedding_val.isEmbedding.continuous_iff.2 h
  continuous_invFun := by
    have h0 : Continuous fun p : HalfSpaceModel 1 => p.1 0 := by
      exact (EuclideanSpace.proj 0).continuous.comp HalfSpaceModel.isOpenEmbedding_val.continuous
    have h1 : Continuous fun p : HalfSpaceModel 1 => p.1 1 := by
      exact (EuclideanSpace.proj 1).continuous.comp HalfSpaceModel.isOpenEmbedding_val.continuous
    exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk (h1.log fun p => p.2.ne'))

/-- The sphere with three punctures has an incomplete hyperbolic structure: it is homeomorphic to
the hyperbolic plane without two points. -/
theorem exists_not_completeSpace :
    ∃ S : ManifoldStructure (1 + 1) twicePuncturedPlane, ¬ CompleteSpace S.Metrized := by
  have hf : IsLocalHomeomorph fun w : twicePuncturedPlane => planeHomeo w :=
    planeHomeo.isLocalHomeomorph.comp
      twicePuncturedPlane.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  refine ⟨.ofStructure (GX.Structure.ofLocalHomeomorph _ hf), fun h => ?_⟩
  obtain ⟨w, hw⟩ := (ManifoldStructure.bijective_of_completeSpace_ofLocalHomeomorph hf h).2
    (planeHomeo 0)
  exact (mem_twicePuncturedPlane.1 w.2).1 (planeHomeo.injective hw)

end Hyperbolic.ThricePuncturedSphere

end
