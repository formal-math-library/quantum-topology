/-
Complexes with dots of a core.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CoreSigns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.OpenParts

/-!
# Dots in a core

The core of two subsets has their complex with dots, for the systems of orientations that come from
the product of the manifold with `ℂ^2`.

## Main results

* `SeidelSmith.IsCoreFor.dotSign_eq`: the signs of discs with a condition.
* `SeidelSmith.IsCoreFor.exists_sameComplex`: the complexes are isomorphic.
-/

open Set Metric TopologicalSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs Function MeasureTheory
open EmbeddedKahler (rigidStrips)
open FarFloer.Sutured (restrictPath inclMap)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.IsCoreFor

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {m d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V Tα Tβ : Set X}
  {deg : X → ℤ} {deg' : Z → ℤ} (h : IsCoreFor J' J j π a V Tα Tβ)
include h

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [T2Space X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The part of the core near the two subsets is a smooth submanifold. -/
theorem contMDiff_comp_inclMap (W : Opens Z) :
    ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (j.comp (inclMap W)) :=
  h.isSmoothEmbedding.contMDiff.comp contMDiff_subtype_val

variable (hdeg : HasIndices J Tα Tβ deg) (hdeg' : HasIndices J' (j ⁻¹' Tα) (j ⁻¹' Tβ) deg')
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hT' : IsStraightPair (d := m) (j ⁻¹' Tα) (j ⁻¹' Tβ)) (hJ' : IsTamedPath (j ⁻¹' Tα) (j ⁻¹' Tβ) J')
include hdeg hdeg' hI hT hJ hT' hJ'

/-- **The signs of discs with a condition agree** in the core and in the manifold, for the
restrictions of one system of orientations of the product with `ℂ^2`. -/
theorem dotSign_eq {W : Opens Z}
    {e : FibreSplitting m 4 (d + 2)}
    {N : W → (Fin 4 → ℂ) →L[ℝ] (Fin (d + 2) → ℂ)}
    {hs : IsCrossedSection e (fun _ => -(Real.pi / 2))
      ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W))) N (restrictPath W J')
      (flatProduct 2 J) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))
      (Tα ×ˢ imaginaryVectors 2) (Tβ ×ˢ realVectors 2)}
    {B : ((ℂ × ℂ) × (Fin 2 → ℂ)) →L[ℂ] ((ℂ × ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ}
    (hB : ∀ ζ : W, ∃ (f : X × (Fin 2 → ℂ) → (ℂ × ℂ) × (Fin 2 → ℂ)) (O : Set (X × (Fin 2 → ℂ))),
      (j ζ, 0) ∈ O ∧ IsOrthonormalFor (flatProduct 2 J)
        ((fibreInclusion (0 : Fin 2 → ℂ)).comp (j.comp (inclMap W))) N B f O)
    {o₀ : CoherentOrientation
      ({flatProduct 2 J} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 2) → ℂ) (X × (Fin 2 → ℂ))))
      (Tα ×ˢ imaginaryVectors 2) (Tβ ×ˢ realVectors 2)}
    {o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ}
    (ho : (isCrossedSection_prod (J := J) (Tα := Tα) (Tβ := Tβ) 2).IsRestriction o₀ o)
    {o' : CoherentOrientation ({restrictPath W J'} : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) W))
      (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))} (ho' : hs.IsRestriction o₀ o')
    (H : PointCondition d X)
    {x y : ↥(((↑) : W → Z) ⁻¹' (j ⁻¹' Tα) ∩ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))}
    {φ : WhitneyClass (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ)) (x : W) y}
    {w : C(closedBall (0 : ℂ) 1, W)} (hw : w ∈ moduliSpace 𝓘(ℝ, Fin m → ℂ) (restrictPath W J')
      (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ)) (x : W) y φ)
    (hwH : j (stripForm w PointCondition.centre : W) ∈ H.source) :
    (H.comap (h.contMDiff_comp_inclMap W)).dotSign o' (restrictPath W J') φ w =
      H.dotSign (x := ⟨j x, x.2⟩) (y := ⟨j y, y.2⟩) o J
        (crossedClass (j := j.comp (inclMap W)) (fun _ h => h) (fun _ h => h) φ)
        ((j.comp (inclMap W)).comp w) := by
  have : T2Space Z := h.isSmoothEmbedding.isEmbedding.t2Space
  have hJP := isTamedPath_flatProduct hJ 2
  have hIP : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 2) → ℂ)
      (complexStructurePath (d := d + 2) (X × (Fin 2 → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath hI ComplexStructurePath.isAlmostComplexPath_smul_I
  have hJW := isAlmostComplexPath_restrictPath W hJ'.1
  obtain ⟨⟨n, hn⟩, -⟩ := hdeg'.opens hT' hJ' W x x.2 y y.2 _ w hw
  have hu := h.comp_mem_moduliSpace hJ.1 hJ'.1 hw
  obtain ⟨⟨k, hk⟩, -⟩ := hdeg _ x.2 _ y.2 _ _ hu
  obtain ⟨hd, rfl⟩ := (mem_moduliSpace_iff hJW x.2 y.2).1 hw
  have hfst : ContMDiff 𝓘(ℝ, Fin (d + 2) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (Prod.fst : X × (Fin 2 → ℂ) → X) := contMDiff_fst.comp contMDiff_ofJoined
  have hwH' : stripForm ((j.comp (inclMap W)).comp w) PointCondition.centre ∈ H.source := by
    rw [show stripForm ((j.comp (inclMap W)).comp w) PointCondition.centre =
      j.comp (inclMap W) (stripForm w PointCondition.centre) from
        MaslovTransport.diskExtension_comp _ w _]
    exact hwH
  exact (ho'.dotSign_eq_of_isLift (H := H.comap hfst) (mem_singleton _) hJP.1 hJW hn hwH
    fun r hr hmap hl => hs.exists_isLift_of_isOrthonormalFor o₀ (mem_singleton _)
      (hT.prod isStraightPair_vectors) hJP hIP hB hw hr hmap hl).trans
    (ho.dotSign_eq (x := ⟨j x, x.2⟩) (y := ⟨j y, y.2⟩) (H := H.comap hfst) (mem_singleton _) hJP.1
      hJ.1 hk hwH' fun r hr _ hl => isLinearization_crossedRep_prod hJ.1 hr hl 2).symm

/-- **The core has the complex with dots of the manifold**, for the systems of orientations that
come from the product with `ℂ^2`. -/
theorem exists_sameComplex (hV : ContainsDiscs J Tα Tβ V) {c : ℤ}
    (hc : ∀ ζ, j ζ ∈ Tα ∩ Tβ → deg (j ζ) = deg' ζ + c) (hC : IsCore m d j π a V Tα Tβ)
    {ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)} (hν : IsCoreFrame m d j π a V Tα Tβ ν)
    (hπ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ),
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x v : Fin m → ℂ) = 0 → J s x v = Complex.I • v)
    (hfin : ∀ ζ ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ ζ' ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      (rigidStrips J' (j ⁻¹' Tα) (j ⁻¹' Tβ) ζ ζ').Finite) {W : Opens Z}
    (hW : (W : Set Z) = j ⁻¹' V) (e : FibreSplitting m 4 (d + 2)) (o₀ : CoherentOrientation
      ({flatProduct 2 J} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 2) → ℂ) (X × (Fin 2 → ℂ))))
      (Tα ×ˢ imaginaryVectors 2) (Tβ ×ˢ realVectors 2)) {l : ℕ} (H : Fin l → PointCondition d X)
    (hH : ∀ k, ∀ᵐ z : ℂ, ∀ x ∈ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tα) ∩ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ),
      ∀ y ∈ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tα) ∩ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ),
        (((H k).comap (h.contMDiff_comp_inclMap W)).rigidMembers (restrictPath W J')
          (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ)) z x y).Finite)
    (F : Type) [Field F] :
    ∃ (o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ)
      (o' : CoherentOrientation ({restrictPath W J'} : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) W))
        (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))),
      SameComplex F o J deg H o' (restrictPath W J') (fun ζ => deg' ζ)
        (fun k => (H k).comap (h.contMDiff_comp_inclMap W)) c := by
  have hJP := isTamedPath_flatProduct hJ 2
  obtain ⟨N, hs, B, hB⟩ := h.exists_isCrossedSection hC hν hT hπ W hW e
  obtain ⟨o, ho⟩ := (isCrossedSection_prod 2).exists_isRestriction (mem_singleton _) hJP.1 o₀
  obtain ⟨o', ho'⟩ := hs.exists_isRestriction (mem_singleton _) hJP.1 o₀
  have key := (SameComplex.of_equiv (F := F) (s := -c) (J := restrictPath W J') (J' := J)
    (deg := fun ζ => deg' ζ) (deg' := deg) (h := fun k => (H k).comap (h.contMDiff_comp_inclMap W))
    (h' := H) (Equiv.ofBijective _ (h.bijective_point hW)) (h.signedCount_eq hV hdeg hdeg' hc hI hT
      hJ hT' hJ' hW hB ho ho' hfin) (fun x => ?_) fun k => ?_).symm
  · rw [neg_neg] at key
    exact ⟨o, o', key⟩
  · rw [Equiv.ofBijective_apply, hc _ x.2, add_neg_cancel_right]
  · filter_upwards [hH k] with z hz x y
    refine PointCondition.dotCount_eq_of_dotSign_eq (x' := ⟨j x, x.2⟩) (y' := ⟨j y, y.2⟩)
      (h.injective_comp_inclMap W) (.inl (hz x x.2 y y.2))
      (Φ := crossedClass (j := j.comp (inclMap W)) (fun _ h => h) fun _ h => h) (fun φ w hw =>
        ⟨h.comp_mem_moduliSpace hJ.1 hJ'.1 hw.1, ((H k).comp_mem_fibre_iff _).2 hw.2⟩)
      (fun ψ u hu => ?_) fun φ w hw => h.dotSign_eq hdeg hdeg' hI hT hJ hT' hJ' hB ho ho' (H k) hw.1
        hw.2.1
    obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJ.1 x.2 y.2).1 hu.1
    obtain ⟨w, hw, rfl⟩ := h.exists_disc_comp_eq hV hW hu'
    exact ⟨_, w, ⟨(mem_moduliSpace_iff (isAlmostComplexPath_restrictPath W hJ'.1) x.2 y.2).2
      ⟨hw, rfl⟩, ((H k).comp_mem_fibre_iff _).1 hu.2⟩, rfl, rfl⟩

end SeidelSmith.IsCoreFor
