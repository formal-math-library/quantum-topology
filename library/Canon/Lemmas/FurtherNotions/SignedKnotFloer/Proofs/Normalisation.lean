/-
Lemmas only: signed knot Floer homology with normalised gradings over every ring.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.KnotComplexLaws
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries
import Canon.Lemmas.FurtherNotions.KnotFloer.ModTwo
import Canon.Lemmas.FurtherNotions.KnotFloer.Proofs.HatSquare
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.CountedClass
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.HomogeneousMap
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.GridModTwo
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.RingsFromModTwo

/-!
# Normalised gradings and signed counts

For a generic path on a doubly pointed diagram of a knot the signed count of the rigid discs that
avoid both basepoints reduces modulo two to the part of the hat differential that keeps the
Alexander grading.  So when the homology of the signed count is that of a grid of the knot up to a
shift of the bidegrees, it is that of the grid for the normalised gradings, over every ring.

## Main results

* `FurtherNotions.SignedKnotFloer.holdsForGenericPath_normalised`.
-/

open Set Function Finsupp HeegaardFloer GridConcordance FloerAnalysis
open AnalyticDiagram.integralHomology (IsCounted)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M A : ↥(torus a ∩ torus b) → ℤ}

/-- The entries of `δ` are the signed numbers of the rigid discs that avoid both basepoints. -/
def IsSignedCount {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b)) (w z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) {R : Type*} [CommRing R]
    (δ : (↥(torus a ∩ torus b) →₀ R) →ₗ[R] (↥(torus a ∩ torus b) →₀ R)) : Prop :=
  ∀ x y, δ (single x 1) y = ((o.signedCount J x y fun φ =>
    IsCounted SymmetricProductSpace.mk a b w φ 0 ∧
      IsCounted SymmetricProductSpace.mk a b z φ 0 : ℤ) : R)

/-- **Keeping the Alexander grading.**  The discs of a knot-filtered complex that avoid both
basepoints are those of the hat differential between generators of one Alexander grading. -/
theorem diskCount_eq_ite
    {δ : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {P : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {F : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    [Finite ↥(torus a ∩ torus b)] (h : IsKnotFilteredComplex a b w z J K M A δ P F)
    (x y : ↥(torus a ∩ torus b)) :
    diskCount SymmetricProductSpace.mk a b J x.1 y.1 (fun φ =>
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0) =
      if A x = A y then MvPolynomial.constantCoeff (δ (single x 1) y) else 0 := by
  obtain ⟨hza, hzb⟩ := FurtherTheory.SurgeryCone.notMem_of_isDiagramOf h.diagram
  split_ifs with hA
  · rw [h.differential_eq, Link.constantCoeff_minusDifferential_apply (M := M)
      fun x y φ μ nw hμ hn => by
        rw [h.relative.1 x y φ μ (nw 0) hμ (hn 0), maslovDifference]
        simp]
    refine HatDifferential.diskCount_congr fun φ h₁ => ⟨fun h' => ?_, fun h' => ?_⟩
    · have hc := (isCounted_and_iff h.relative φ).2 ⟨h₁, h'⟩
      exact ⟨fun μ hμ => (hc.1.1 μ).1 hμ, fun _ n => hc.1.2 n⟩
    · have hw := (h'.2 0 0).2 rfl
      obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
      have := h.relative.2 x y φ 0 n hw hn
      obtain rfl : n = 0 := by omega
      exact ⟨hw, hn⟩
  · by_contra hne
    obtain ⟨φ, h₁, ⟨hw, hz⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    have := h.relative.2 x y φ 0 0 hw hz
    omega

/-- The signed count of a knot-filtered complex with at most one generator vanishes. -/
theorem eq_zero_of_subsingleton [Subsingleton ↥(torus a ∩ torus b)]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {o : CoherentOrientation 𝒥 (torus a) (torus b)}
    {δ : (↥(torus a ∩ torus b) →₀ ℤ) →ₗ[ℤ] (↥(torus a ∩ torus b) →₀ ℤ)}
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A)
    (hδ : IsSignedCount o w z J δ) : δ = 0 :=
  lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => (hδ x y).trans
    (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h' => by
      have := h.1 x y φ 1 0 ((h'.1.1 1).2 rfl) ((h'.1.2 0).2 rfl)
      rw [Subsingleton.elim x y] at this
      omega))

variable {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **Signed counts at a generic path.**  The hat complex is one of the knot, and for every system
of orientations the signed count of the discs that avoid both basepoints squares to zero and reduces
modulo two to the count of the discs. -/
theorem holdsForGenericPath_signedCount
    (hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K) (hB : MeetsEveryRegion a b B)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) :
    HoldsForGenericPath hT fun J =>
      (∃ C, IsHolomorphicHatComplex a b w z J K C ∧ IsHatKnotComplex K C) ∧
      ∀ (o : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V η J}
          (torus a) (torus b)) (δ : (↥(torus a ∩ torus b) →₀ ℤ) →ₗ[ℤ] (↥(torus a ∩ torus b) →₀ ℤ)),
        IsSignedCount o w z J δ → δ ∘ₗ δ = 0 ∧ ∀ x y, ((δ (single x 1) y : ℤ) : ZMod 2) =
          diskCount SymmetricProductSpace.mk a b J x.1 y.1 fun φ =>
            HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
              HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0 := by
  have hC := holdsForGenericPath_isHatKnotComplex hdiag hB hV hT
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨U, hU, hUd, h⟩ := hC
    refine ⟨U, hU, hUd, fun J hJ => ⟨h J hJ, fun o δ hδ => ?_⟩⟩
    obtain ⟨C, ⟨M, A, δ', P, F, hC, -⟩, -⟩ := h J hJ
    have hsub := Grid.subsingleton_torus_inter_zero a b
    obtain rfl := eq_zero_of_subsingleton hC.relative hδ
    refine ⟨LinearMap.zero_comp _, fun x y => ?_⟩
    rw [LinearMap.zero_apply, Finsupp.zero_apply, Int.cast_zero, eq_comm]
    by_contra hne
    obtain ⟨φ, h₁, ⟨h₂, -⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    have := hC.relative.1 x y φ 1 0 h₁ h₂
    rw [Subsingleton.elim x y] at this
    omega
  · have : CompactSpace S := by
      obtain ⟨H₁, H₂, α, β, ι, -, hc, -, -⟩ := hdiag
      exact INV.compactSpace_surface hc
    obtain ⟨U, hU, hUd, h⟩ := hC.and_of_compactSpace
      (KnotFloer.nonempty_orientation_and_holdsForGenericPath hd hdiag hB hV hT).2
    refine ⟨U, hU, hUd, fun J hJ => ⟨(h J hJ).1, fun o δ hδ => ?_⟩⟩
    obtain ⟨⟨C, ⟨M, A, δ', P, F, hC, e, -⟩, -⟩, ho, hfin⟩ := h J hJ
    have := C.finite_generator
    have : Finite ↥(torus a ∩ torus b) := Finite.of_equiv _ e
    refine ⟨(ho o).1 δ (lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)),
      fun x y => ?_⟩
    · have := Fintype.ofFinite ↥(torus a ∩ torus b)
      classical
      simp [hδ x y, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, single_apply]
    · rw [hδ x y, Int.cast_id]
      refine KnotFloer.intCast_signedCount o J (isCounted_and_iff hC.relative)
        (fun φ hφ => (ho o).2 x y φ ((hφ.1.1 1).2 rfl)) ((hfin x y).subset fun φ hφ => ?_)
      exact ⟨(hφ.1.1.1 1).2 rfl, (hφ.1.1.2 0).2 rfl, hφ.2⟩

/-- The signed count of a knot-filtered complex lowers the Maslov grading by one and keeps the
Alexander grading. -/
theorem isComplex_signedCount
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {o : CoherentOrientation 𝒥 (torus a) (torus b)}
    {δ : (↥(torus a ∩ torus b) →₀ ℤ) →ₗ[ℤ] (↥(torus a ∩ torus b) →₀ ℤ)}
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A)
    (hδ : IsSignedCount o w z J δ) (hsq : δ ∘ₗ δ = 0) :
    IsComplex δ (fun b' => supported ℤ ℤ {x | (M x, A x) = b'}) (1, 0) where
  map_mem := by
    rintro _ b' rfl v hv
    have hdeg : ∀ x, δ (single x 1) ∈ supported ℤ ℤ {y | (M y, A y) = (M x, A x) + -(1, 0)} := by
      intro x y hy
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hδ x y] at hy
      obtain ⟨φ, hφ⟩ := not_forall.1 fun hall => hy (finsum_eq_zero_of_forall_eq_zero hall)
      have hc := not_imp_comm.1 (fun hn => if_neg hn) hφ
      have h₁ := h.1 x y φ 1 0 ((hc.1.1 1).2 rfl) ((hc.1.2 0).2 rfl)
      have h₂ := h.2 x y φ 0 0 ((hc.1.2 0).2 rfl) ((hc.2.2 0).2 rfl)
      refine Prod.ext ?_ ?_ <;> simp <;> omega
    have h' := apply_mem_supported_of_homogeneous (N' := fun x => (M x, A x)) hdeg hv
    rwa [add_neg_cancel_right] at h'
  sq _ v _ := LinearMap.congr_fun hsq v

/-- **Normalised gradings and every ring.**  For a generic path on a doubly pointed diagram of a
knot there are normalised gradings.  Every system of orientations whose integral groups are the hat
groups of a grid of the knot up to a shift has over every ring those of the grid without a shift. -/
theorem holdsForGenericPath_normalised
    (hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K) (hB : MeetsEveryRegion a b B)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) :
    HoldsForGenericPath hT fun J => ∃ M A δ' P F, IsKnotFilteredComplex a b w z J K M A δ' P F ∧
      ∀ (o : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V η J}
          (torus a) (torus b)) {n : ℕ} {E : _root_.Grid.Diagram n}, E.Presents K →
        ∀ (Sg : _root_.Grid.SignAssignment n) (i : Fin n),
        (∀ δ : (↥(torus a ∩ torus b) →₀ ℤ) →ₗ[ℤ] (↥(torus a ∩ torus b) →₀ ℤ),
          IsSignedCount o w z J δ → ∃ c : ℤ × ℤ, ∀ b' : ℤ × ℤ,
            Nonempty (supportedHomology δ {x | (M x, A x) = b' + c}
              {x | (M x, A x) = b' + c + (1, 0)} ≃+
                E.gridHomology ℤ Sg.sign {i} b'.1 fun _ => (b'.2 : ℚ))) →
        ∀ {R : Type*} [CommRing R] {δ : (↥(torus a ∩ torus b) →₀ R) →ₗ[R]
          (↥(torus a ∩ torus b) →₀ R)}, IsSignedCount o w z J δ → ∀ m s : ℤ,
            Nonempty (supportedHomology δ {x | M x = m ∧ A x = s} {x | M x = m + 1 ∧ A x = s} ≃ₗ[R]
              E.gridHomology R Sg.sign {i} m fun _ => (s : ℚ)) := by
  obtain ⟨U, hU, hUd, h⟩ := holdsForGenericPath_signedCount hdiag hB hV hT
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨⟨C, ⟨M, A, δ', P, F, hC, e, hM, hA, hd⟩, hCK⟩, ho⟩ := h J hJ
  have := C.finite_generator
  have : Finite ↥(torus a ∩ torus b) := Finite.of_equiv _ e
  refine ⟨M, A, δ', P, F, hC, fun o n E hE Sg i hint R _ δR hR m s => ?_⟩
  let δ : (↥(torus a ∩ torus b) →₀ ℤ) →ₗ[ℤ] (↥(torus a ∩ torus b) →₀ ℤ) :=
    linearCombination ℤ fun x => equivFunOnFinite.symm fun y => o.signedCount J x y fun φ =>
      IsCounted SymmetricProductSpace.mk a b w φ 0 ∧ IsCounted SymmetricProductSpace.mk a b z φ 0
  have hδ : IsSignedCount o w z J δ := fun x y => by simp [δ]
  obtain ⟨c, hc⟩ := hint δ hδ
  obtain ⟨hsq, hcast⟩ := ho o δ hδ
  let D : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) :=
    linearCombination (ZMod 2) fun x => equivFunOnFinite.symm fun y =>
      ((δ (single x 1) y : ℤ) : ZMod 2)
  have hD : ∀ x y, D (single x 1) y = ((δ (single x 1) y : ℤ) : ZMod 2) := fun x y => by simp [D]
  have hset : ∀ m s : ℤ, {x | (M x, A x) = (m, s)} = {x | M x = m ∧ A x = s} := fun m s =>
    Set.ext fun x => Prod.ext_iff
  have hadd : ∀ m s : ℤ, ((m, s) : ℤ × ℤ) + (1, 0) = (m + 1, s) := fun m s => by simp
  have key := nonempty_supportedHomology_linearEquiv_gridHomology_of_modTwo
    (N := fun x => (M x, A x)) hE Sg i (isComplex_signedCount hC.relative hδ hsq) hD
    (fun (m, s) => by
      rw [hadd, hset, hset]
      exact nonempty_supportedHomology_linearEquiv_gridHomology hCK e hM hA D
        (fun x y => by rw [hD, hcast, diskCount_eq_ite hC, hd, hA, hA]) hE i m s) hc
    (fun x y => by rw [hR x y, hδ x y, Int.cast_id]) (m, s)
  rwa [hadd, hset, hset] at key

end FurtherNotions.SignedKnotFloer

end
