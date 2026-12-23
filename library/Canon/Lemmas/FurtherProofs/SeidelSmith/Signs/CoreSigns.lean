/-
The signs of the holomorphic discs of a core.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CoreCrossedSection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenIndices
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrthonormalSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.ProductOrientation

/-!
# Signs in a core

A system of orientations for the product of a manifold with `ℂ^2` restricts to the manifold and to
the core of two subsets of it.  For these restrictions the rigid discs of the core have the signs
that they have in the manifold.  So the cohomologies with signs are the same.

## Main results

* `SeidelSmith.IsCoreFor.finite_rigidStrips`: rigid strips are finite in number.
* `SeidelSmith.IsCoreFor.exists_signedCohomology_equiv`: systems with the same cohomology.
-/

open Set Metric TopologicalSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs Function
open EmbeddedKahler (rigidStrips)
open FarFloer.Sutured (restrictPath inclMap isHolomorphicDisk_inclDisk)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.IsCoreFor

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {m d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V Tα Tβ : Set X}
  {deg : X → ℤ} {deg' : Z → ℤ} {c : ℤ} (h : IsCoreFor J' J j π a V Tα Tβ)
  (hV : ContainsDiscs J Tα Tβ V) (hdeg : HasIndices J Tα Tβ deg)
  (hdeg' : HasIndices J' (j ⁻¹' Tα) (j ⁻¹' Tβ) deg')
  (hc : ∀ ζ, j ζ ∈ Tα ∩ Tβ → deg (j ζ) = deg' ζ + c)
include h hV hdeg hdeg' hc

/-- **Rigid strips are finite in number**, if those of the core are. -/
theorem finite_rigidStrips (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J')
    (hfin : ∀ ζ ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ ζ' ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      (rigidStrips J' (j ⁻¹' Tα) (j ⁻¹' Tβ) ζ ζ').Finite) {x y : X} (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) : (rigidStrips J Tα Tβ x y).Finite := by
  obtain ⟨ζ, rfl⟩ := (h.mem_range x hx.1 x hx.2 rfl).1
  obtain ⟨ζ', rfl⟩ := (h.mem_range y hy.1 y hy.2 rfl).1
  refine ((hfin ζ hx ζ' hy).image fun O => (fun v => j.comp v) '' O).subset fun O hO => ?_
  obtain ⟨hxy, u, hu, rfl⟩ := (hdeg.rigidStrips_eq hJ hx hy).subset hO
  obtain ⟨v, rfl⟩ := exists_comp_eq h.isSmoothEmbedding.isEmbedding (h.mem_range_of_disc hx
    hu.isWhitneyDisk hu.isHolomorphicDisk (hV _ hx _ hy _ hu.isWhitneyDisk hu.isHolomorphicDisk))
  rw [hc ζ hx, hc ζ' hy, add_sub_add_right_eq_sub] at hxy
  exact ⟨{w | IsTranslate v w}, (hdeg'.rigidStrips_eq hJ' hx hy).superset ⟨hxy, v, ⟨hx, hy,
    (isWhitneyDisk_comp_iff h.isSmoothEmbedding.isEmbedding.injective).1 hu.isWhitneyDisk,
    (isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).1 hu.isHolomorphicDisk⟩,
    rfl⟩, (setOf_isTranslate_comp j).symm⟩

omit hdeg hdeg' hc hV [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [T2Space X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem injective_comp_inclMap (W : Opens Z) : Injective (j.comp (inclMap W)) :=
  h.isSmoothEmbedding.isEmbedding.injective.comp Subtype.val_injective

omit hdeg hdeg' hc hV [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [T2Space X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The common points in the part of the core near the two subsets. -/
theorem bijective_point {W : Opens Z} (hW : (W : Set Z) = j ⁻¹' V) :
    Bijective fun x : ↥(((↑) : W → Z) ⁻¹' (j ⁻¹' Tα) ∩ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ)) =>
      (⟨j x, x.2⟩ : ↥(Tα ∩ Tβ)) := by
  refine ⟨fun x y hxy => Subtype.ext (h.injective_comp_inclMap W (congrArg Subtype.val hxy)),
    fun x => ?_⟩
  obtain ⟨ζ, hζ⟩ := (h.mem_range x x.2.1 x x.2.2 rfl).1
  have hx : j ζ ∈ Tα ∩ Tβ := hζ ▸ x.2
  exact ⟨⟨⟨ζ, hW.superset (h.subset_fst hx.1)⟩, hx⟩, Subtype.ext hζ⟩

omit hdeg hdeg' hc in
/-- The discs in the part of the core near the two subsets. -/
theorem exists_disc_comp_eq {W : Opens Z} (hW : (W : Set Z) = j ⁻¹' V)
    {x y : ↥(((↑) : W → Z) ⁻¹' (j ⁻¹' Tα) ∩ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J (j x) (j y) u) :
    ∃ w, IsDiscBetween (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))
      (restrictPath W J') (x : W) y w ∧ (j.comp (inclMap W)).comp w = u := by
  have huV := hV _ x.2 _ y.2 u hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨v, rfl⟩ := exists_comp_eq h.isSmoothEmbedding.isEmbedding
    (h.mem_range_of_disc x.2 hu.isWhitneyDisk hu.isHolomorphicDisk huV)
  refine ⟨⟨fun z => ⟨v z, hW.superset (huV z)⟩, v.continuous.subtype_mk _⟩, ⟨x.2, y.2,
    (isWhitneyDisk_comp_iff (h.injective_comp_inclMap W)).1 hu.isWhitneyDisk, ?_⟩, rfl⟩
  exact (isHolomorphicDisk_inclDisk _).1
    ((isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).1 hu.isHolomorphicDisk)

omit hdeg hdeg' hc hV [T2Space X] in
/-- They are discs of the manifold. -/
theorem comp_mem_moduliSpace (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J') {W : Opens Z}
    {x y : ↥(((↑) : W → Z) ⁻¹' (j ⁻¹' Tα) ∩ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))}
    {φ : WhitneyClass (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ)) (x : W) y}
    {w : C(closedBall (0 : ℂ) 1, W)} (hw : w ∈ moduliSpace 𝓘(ℝ, Fin m → ℂ) (restrictPath W J')
      (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ)) (x : W) y φ) :
    (j.comp (inclMap W)).comp w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (j x) (j y)
      (crossedClass (j := j.comp (inclMap W)) (fun _ h => h) (fun _ h => h) φ) := by
  obtain ⟨hd, rfl⟩ := (mem_moduliSpace_iff (isAlmostComplexPath_restrictPath W hJ') x.2 y.2).1 hw
  exact (mem_moduliSpace_iff hJ x.2 y.2).2 ⟨⟨x.2, y.2, (isWhitneyDisk_comp_iff
    (h.injective_comp_inclMap W)).2 hd.isWhitneyDisk,
      (isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).2
        ((isHolomorphicDisk_inclDisk w).2 hd.isHolomorphicDisk)⟩, rfl⟩

section Restrictions

variable (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hT' : IsStraightPair (d := m) (j ⁻¹' Tα) (j ⁻¹' Tβ)) (hJ' : IsTamedPath (j ⁻¹' Tα) (j ⁻¹' Tβ) J')
  {W : Opens Z} (hW : (W : Set Z) = j ⁻¹' V) {e : FibreSplitting m 4 (d + 2)}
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
include hI hT hJ hT' hJ' hW hB ho ho'

/-- **The signed numbers of rigid strips agree** in the core and in the manifold, for the
restrictions of one system of orientations of the product with `ℂ^2`. -/
theorem signedCount_eq (hfin : ∀ ζ ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ ζ' ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      (rigidStrips J' (j ⁻¹' Tα) (j ⁻¹' Tβ) ζ ζ').Finite)
    (x y : ↥(((↑) : W → Z) ⁻¹' (j ⁻¹' Tα) ∩ ((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))) :
    o'.signedCount (restrictPath W J') x y (fun _ => True) =
      o.signedCount J ⟨j x, x.2⟩ ⟨j y, y.2⟩ (fun _ => True) := by
  have : T2Space Z := h.isSmoothEmbedding.isEmbedding.t2Space
  have hJP := isTamedPath_flatProduct hJ 2
  have hIP : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 2) → ℂ)
      (complexStructurePath (d := d + 2) (X × (Fin 2 → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath hI ComplexStructurePath.isAlmostComplexPath_smul_I
  have hJW := isAlmostComplexPath_restrictPath W hJ'.1
  refine signedCount_eq_of_diskSign_eq (x' := ⟨j x, x.2⟩) (y' := ⟨j y, y.2⟩) hJ.1 hJW
    (h.injective_comp_inclMap W) (h.finite_rigidStrips hV hdeg hdeg' hc hJ.1 hJ'.1 hfin x.2 y.2)
    (Φ := crossedClass (j := j.comp (inclMap W)) (fun _ h => h) fun _ h => h) (fun u hu => ?_)
    fun φ w hw => ?_
  · obtain ⟨w, hw, rfl⟩ := h.exists_disc_comp_eq hV hW hu
    exact ⟨w, hw, rfl, rfl⟩
  · have hdW := hdeg'.opens hT' hJ' W
    have hu := h.comp_mem_moduliSpace hJ.1 hJ'.1 hw
    obtain ⟨hd, rfl⟩ := (mem_moduliSpace_iff hJW x.2 y.2).1 hw
    have hd' : deg (j x) - deg (j y) = deg' x - deg' y := by
      rw [hc _ x.2, hc _ y.2, add_sub_add_right_eq_sub]
    by_cases hxy : deg' x - deg' y = 1
    · -- both signs are the sign in the product
      obtain ⟨⟨n, hn⟩, hn'⟩ := hdW x x.2 y y.2 _ w hw
      obtain rfl : n = 1 := Nat.cast_injective ((hn' n hn).trans hxy)
      obtain ⟨⟨k, hk⟩, hk'⟩ := hdeg _ x.2 _ y.2 _ _ hu
      obtain rfl : k = 1 := Nat.cast_injective ((hk' k hk).trans (hd'.trans hxy))
      exact (ho'.diskSign_eq_of_isOrthonormalFor (mem_singleton _) (hT.prod isStraightPair_vectors)
        hJP hIP hB hw hn).trans (ho.diskSign_eq (x := ⟨j x, x.2⟩) (y := ⟨j y, y.2⟩)
          (mem_singleton _) hJP.1 hu hk fun r hr _ hl =>
            isLinearization_crossedRep_prod hJ.1 hr hl 2).symm
    · have h0 : o'.diskSign (restrictPath W J') (Quot.mk _ ⟨w, hd.isWhitneyDisk⟩)
          {w' | IsTranslate w w'} = 0 := of_not_not fun h0 => hxy
        ((hdW.rigidStrips_eq hJW x.2 y.2).subset (mem_rigidStrips_of_diskSign_ne_zero h0)).1
      exact h0.trans (of_not_not fun h1 => hxy (hd'.symm.trans
        ((hdeg.rigidStrips_eq hJ.1 x.2 y.2).subset
          (mem_rigidStrips_of_diskSign_ne_zero (Ne.symm h1))).1))

end Restrictions

/-- **The core has the cohomology with signs of the manifold**, for the systems of orientations that
come from the product with `ℂ^2`. -/
theorem exists_signedCohomology_equiv (hC : IsCore m d j π a V Tα Tβ)
    {ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)} (hν : IsCoreFrame m d j π a V Tα Tβ ν)
    (hπ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ),
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x v : Fin m → ℂ) = 0 → J s x v = Complex.I • v)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hT' : IsStraightPair (d := m) (j ⁻¹' Tα) (j ⁻¹' Tβ))
    (hJ' : IsTamedPath (j ⁻¹' Tα) (j ⁻¹' Tβ) J')
    (hfin : ∀ ζ ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ, ∀ ζ' ∈ j ⁻¹' Tα ∩ j ⁻¹' Tβ,
      (rigidStrips J' (j ⁻¹' Tα) (j ⁻¹' Tβ) ζ ζ').Finite) {W : Opens Z}
    (hW : (W : Set Z) = j ⁻¹' V) (e : FibreSplitting m 4 (d + 2)) (o₀ : CoherentOrientation
      ({flatProduct 2 J} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 2) → ℂ) (X × (Fin 2 → ℂ))))
      (Tα ×ˢ imaginaryVectors 2) (Tβ ×ˢ realVectors 2)) :
    ∃ (o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ)
      (o' : CoherentOrientation ({restrictPath W J'} : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) W))
        (((↑) : W → Z) ⁻¹' (j ⁻¹' Tα)) (((↑) : W → Z) ⁻¹' (j ⁻¹' Tβ))),
      ∀ (R : Type*) [CommRing R],
        (signedDifferential R o' (restrictPath W J') ∘ₗ signedDifferential R o' (restrictPath W J')
            = 0 ↔ signedDifferential R o J ∘ₗ signedDifferential R o J = 0) ∧
        ∀ k, Nonempty (SignedCohomology R o J deg (k + c) ≃ₗ[R]
          SignedCohomology R o' (restrictPath W J') (fun ζ => deg' ζ) k) := by
  have hJP := isTamedPath_flatProduct hJ 2
  obtain ⟨N, hs, B, hB⟩ := h.exists_isCrossedSection hC hν hT hπ W hW e
  obtain ⟨o, ho⟩ := (isCrossedSection_prod 2).exists_isRestriction (mem_singleton _) hJP.1 o₀
  obtain ⟨o', ho'⟩ := hs.exists_isRestriction (mem_singleton _) hJP.1 o₀
  refine ⟨o, o', fun R _ => (signedCohomology_equiv_of_signedCount_eq
    (Equiv.ofBijective _ (h.bijective_point hW)) (h.signedCount_eq hV hdeg hdeg' hc hI hT hJ hT' hJ'
      hW hB ho ho' hfin) R).imp_right fun he k => ?_⟩
  obtain ⟨e₁⟩ := he (fun x => deg x - c) (fun ζ => deg' ζ) (fun x => by
    rw [Equiv.ofBijective_apply, hc _ x.2, add_sub_cancel_right]) k
  obtain ⟨e₂⟩ := nonempty_gradedCohomology_shift (D := signedDifferential R o J)
    (C := fun i => Finsupp.supported R R {x : ↥(Tα ∩ Tβ) | deg x = i})
    (C' := fun i => Finsupp.supported R R {x : ↥(Tα ∩ Tβ) | deg x - c = i}) (c := c)
    (fun i => by simp only [sub_eq_iff_eq_add]) k
  exact ⟨e₂.trans e₁⟩

end SeidelSmith.IsCoreFor
