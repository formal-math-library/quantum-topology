/-
The second variation of the slice term of the ends.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsEstimate
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SecondVariation

/-!
# The second variation of the slice term of the ends

The loops of the slices of the ends lie over the upper torus of a double torus.  Over it the
covering of the product of the plane without two points and the double torus has the roots of `z`
and `1 - z` only, so the loops may be moved there, and the second variation of the slice term at the
trivial connection is bounded by the exterior derivative.

## Main definitions

* `FurtherProofs.PropertyP.toPants`: the points of the plane without two points.
* `FurtherProofs.PropertyP.loopPlane k`, `FurtherProofs.PropertyP.loopCorePlane k`: the points
  of the upper torus on the loops of a family.

## Main results

* `FurtherProofs.PropertyP.exists_hasVariationBound_pantsTerm`: the bound.
-/

open scoped ContDiff Manifold NNReal Quaternion Topology
open Set Function Real MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points of the plane without `0` and `1`. -/
def toPants (z : ℂ) : pants := by
  classical
  exact if h : z ∈ pants then ⟨z, h⟩ else ⟨-1, mem_pants.2 (by norm_num)⟩

theorem toPants_eq {z : ℂ} (hz : z ∈ pants) : toPants z = ⟨z, hz⟩ := dif_pos hz

theorem isLocalDiffeomorphAt_toPants {z : ℂ} (hz : z ∈ pants) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ toPants z := by
  have h1 := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞) pants ⟨z, hz⟩
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1.localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [h1.localInverse_eventuallyEq_right, pants.isOpen.mem_nhds hz] with w hw hw'
  exact Subtype.ext (hw.trans (congrArg Subtype.val (toPants_eq hw')).symm)

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] {up low : ℂ → R}
  {α : Fin 2 → C(R, Circle)}

/-- The points of the upper torus on the loops of a family. -/
def loopPlane (k : Fin 2) : Set ℂ := {ζ | ((0 : ℝ), ζ) ∈ loopPart k}

/-- Coordinates of the product over those of the surface. -/
def pantsPlane (up : ℂ → R) (w : ℂ × ℂ) : PantsProduct R := (toPants w.1, up w.2)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

/-- The loops of the upper torus over the plane without two points. -/
theorem IsTorusLabel.isPlaneCoordinates (h : IsHoledTorus 𝓘(ℝ, ℂ) up)
    (hα : IsTorusLabel 𝓘(ℝ, ℂ) up low fun i => α i) (k : Fin 2) :
    IsPlaneCoordinates (𝓡 4) (pantsRoots α) (pantsPlane up) (loopPlane k)
      (sheetBasis (loopDirection k)).2 where
  isOpen := (isOpen_loopPart k).preimage (Continuous.prodMk_right 0)
  isLocalDiffeomorphAt z ζ hz hζ := by
    have h1 := (isLocalDiffeomorphAt_toPants hz).prodMap
      (h.isLocalDiffeomorphAt ζ (widePlane_subset (loopPart_subset hζ)))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1.comp _ _ ((PantsProduct.toProd R).symm.isLocalDiffeomorph _)
  toFun_eq z ζ i hz hζ := by
    show ![(toPants z : ℂ), 1 - toPants z] i * α i (up ζ) = _
    rw [hα.apply_up i ζ (loopPart_subset hζ), Circle.coe_one, mul_one, toPants_eq hz]
  add_mem ζ s hζ := by
    have h1 := add_mem_loopPart hζ s
    have h2 : ((0 : ℝ), ζ) + s • sheetBasis (loopDirection k) =
        (0, ζ + s • (sheetBasis (loopDirection k)).2) := by
      fin_cases k <;> simp [loopDirection, sheetBasis]
    rwa [h2] at h1
  add_period z ζ hz hζ := by
    refine Prod.ext rfl ?_
    have h1 := widePlane_subset (loopPart_subset hζ)
    fin_cases k
    · refine (congrArg up ?_).trans (h.add_eq h1 0 1)
      simp [loopDirection, sheetBasis, Complex.ext_iff]
    · refine (congrArg up ?_).trans (h.add_eq h1 1 0)
      simp [loopDirection, sheetBasis, Complex.ext_iff]

/-- The points of the upper torus on the loops with a weight. -/
def loopCorePlane (k : Fin 2) : Set ℂ :=
  Icc 0 1 ×ℂ Icc 0 1 ∩ loopPosition k ⁻¹' Icc (1 / 4) (3 / 4)

theorem nonempty_loopCorePlane (k : Fin 2) : (loopCorePlane k).Nonempty := by
  refine ⟨⟨1 / 2, 1 / 2⟩, ⟨?_, ?_⟩, ?_⟩
  · show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  · show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  · fin_cases k
    · show (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4)
      norm_num
    · show (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4)
      norm_num

/-- The basis of the coordinates of a sheet. -/
theorem exists_equiv_sheetBasis :
    ∃ ψ : (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℂ, ∀ i, ψ (Pi.single i 1) = sheetBasis i := by
  let b := basisOfLinearIndependentOfCardEqFinrank linearIndependent_sheetBasis (by simp)
  refine ⟨b.equivFun.symm.toContinuousLinearEquiv, fun i => ?_⟩
  refine (b.equivFun_symm_apply _).trans ?_
  simp [b, Pi.single_apply]

section Estimate

variable [T2Space R] [CompactSpace R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {d d' : Fin 3 → Fin 3 → Fin 2 → ℤˣ}
  {p q : (l : Fin 3) → ℝ × ℂ → (circleProductRoots α l).Cover} {κ : Fin 2 → ℝ → ℝ → ℝ}
  {hN : ∀ l, IsFramedNeck (𝓡 3) ((circleProductRoots α l).liftFrame (circleProductFrame n u))
    pairTwist (d l) (d' l) (p l) (q l)}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((endRoots α).liftFrame (endSlicesFrame n u)) univ} {hκ : IsLoopProfile κ}
  [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]
  [MeasurableSpace (pantsRoots α).Cover] [BorelSpace (pantsRoots α).Cover]
  {Q : (endRoots α).Cover → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) (pantsRoots α).Cover}

/-- The second variation of one layer. -/
theorem exists_hasVariationBound_pantsLayer (hR : IsFramedDoubleTorus up low α n u)
    (hp : ∀ l, ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
      (circleProductRoots α l).proj (p l x) = (Circle.exp (2 * π * x.1), up x.2))
    (hE : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ)
    (h : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
      ((pantsRoots α).liftFrame (pantsProductFrame n u))
      (fun x => pantsTime ((pantsRoots α).proj x).proj.1) Q j)
    (hj : ⇑j = RootData.liftTube (pantsRoots_pantsTube α)) (l : Fin 3) (k : Fin 2) :
    ∃ C : ℝ≥0, ((pantsLayer hN he hκ l k).sliceTerm (RootData.isTwist _ _)).HasVariationBound hE
      (fun x => pantsTime ((pantsRoots α).proj x).proj.1) Q j C := by
  obtain ⟨ψ, hψ⟩ := exists_equiv_sheetBasis
  have hτ : IsCompact {w : PantsProduct R | pantsTime w.proj.1 ≤ 1} :=
    ((isCompact_pantsTime_le 1).prod isCompact_univ).of_isClosed_subset
      (isClosed_le (contMDiff_pantsTime.continuous.comp continuous_fst) continuous_const)
        fun w hw => ⟨hw, mem_univ _⟩
  have hW : IsLoopWeight (Fin 2 → ℤˣ) (endInclusion α l ∘ p l) (loopPart k)
      (sheetBasis (loopDirection k)) (Icc 0 1 ×ˢ loopCorePlane k) (profileWeight κ k) :=
    (isLoopWeight (hN l).isSheet_up hκ k).comp (isFrameEmbedding_endInclusion (n := n) (u := u) α l)
  refine (hR.isTorusLabel.isPlaneCoordinates hR.isDoubleTorus.isHoledTorus_up
    k).exists_hasVariationBound (τ := fun w => pantsTime w.proj.1) (L := loopCorePlane k)
      (f := (endRoots α).liftFrame (endSlicesFrame n u))
      (e := (pantsRoots α).liftFrame (pantsProductFrame n u)) h hE he (RootData.isTwist _ _)
      (RootData.isTwist _ _) hτ (fun z hz hz1 ζ _ => ?_)
      (((hN l).isLoopCoordinates k).comp (isFrameEmbedding_endInclusion α l)) ?_ hW
      (nonempty_loopCorePlane k) (fun ζ hζ => ?_) ψ hψ l fun t ht θ _ ζ hζ => ?_
  · show pantsTime (toPants z) ≤ 1
    rwa [toPants_eq hz]
  · fin_cases k <;> simp [loopDirection, sheetBasis]
  · exact hW.subset (show ((0 : ℝ), ζ) ∈ _ from ⟨⟨le_rfl, zero_le_one⟩, hζ⟩)
  · have h1 : (endRoots α).proj (endInclusion α l (p l (θ, ζ))) =
        EndSlices.copy l (Circle.exp (2 * π * θ), up ζ) :=
      congrArg (EndSlices.copy l) (hp l (θ, ζ) (loopPart_subset hζ))
    rw [hj]
    refine (RootData.proj_liftTube _ ht.1).trans
      ((congrArg (fun y => pantsTube (t, y)) h1).trans ?_)
    refine Prod.ext (Subtype.ext ?_) rfl
    exact (coe_pantsEnd l (p := (t, Circle.exp (2 * π * θ))) ht.1).trans (congrArg Subtype.val
      (toPants_eq (pantsMap_mem (endPoint_mem (by linarith [ht.1]) _) l))).symm

/-- **The second variation of the slice term of the ends** is bounded by the exterior derivative.
-/
theorem exists_hasVariationBound_pantsTerm (hR : IsFramedDoubleTorus up low α n u)
    (hp : ∀ l, ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
      (circleProductRoots α l).proj (p l x) = (Circle.exp (2 * π * x.1), up x.2))
    (hE : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ)
    (h : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
      ((pantsRoots α).liftFrame (pantsProductFrame n u))
      (fun x => pantsTime ((pantsRoots α).proj x).proj.1) Q j)
    (hj : ⇑j = RootData.liftTube (pantsRoots_pantsTube α)) :
    ∃ C : ℝ≥0, (pantsTerm hN he hκ).HasVariationBound hE
      (fun x => pantsTime ((pantsRoots α).proj x).proj.1) Q j C := by
  choose C hC using
    exists_hasVariationBound_pantsLayer (hN := hN) (he := he) (hκ := hκ) hR hp hE h hj
  exact ⟨_, h.hasVariationBound_sum (RootData.isTwist _ _) (RootData.isTwist _ _)
    fun z _ => hC z.1 z.2⟩

end Estimate

end FurtherProofs.PropertyP
