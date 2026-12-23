/-
The knot complex of a diagram of a knot: existence, uniqueness and invariance.
-/
import Canon.Lemmas.FloerAnalysis.ALG.TopClass
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.KnotFloer.SurgeryFormula.KnotComplexColumn
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.FiniteModuli
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.TransverseModuli
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.ColumnModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.EulerCharacteristic.Model
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.KnotComplexRow

/-!
# The knot complex of a diagram and its invariance

For a generic path of a doubly pointed diagram of a knot in the three-sphere the minus complex,
with the Maslov grading that puts the class of the hat complex in degree zero and the symmetric
Alexander grading, is a knot complex: the comparison with a grid diagram makes the Alexander
grading integral and makes the column a model of the hat complex of the knot, so that both
normalisations are those of `HeegaardFloer.IsKnotFilteredComplex`.  The complex of a path is
unique, its column and row carry sphere classes, and by the invariance of the minus complex the
complexes of diagrams of isotopic knots are filtered homotopy equivalent.

## Main results

* `KnotFloer.SurgeryFormula.eq_of_isKnotComplex`: the knot complex of a path is unique.
* `KnotFloer.SurgeryFormula.exists_isKnotComplex_of_tildeComplex`: it exists, and its column is a
  model of the hat complex of the knot.
* `KnotFloer.SurgeryFormula.exists_knotComplex_invariant`: for generic paths, and its filtered
  homotopy type, the sphere classes of column and row.
-/

open Set HeegaardFloer FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
open GridConcordance (tildeComplex wPower shiftComplex IsHatKnotComplex)
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface} {J : D.StructurePath}

/-- A knot diagram with one pair of basepoints, its basepoints written as constant families. -/
theorem isKnotDiagram_of_isSecondBasepoint (h : IsSecondBasepoint K D z) :
    Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K := by
  have e : ∀ a : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (fun _ : Fin 1 => a) = ![a] := fun a =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [e, e]
  exact h

/-- **Uniqueness.**  The knot complex of a diagram and a path is unique: its differential is the
count of discs, and the two normalisations fix the constants of the gradings. -/
theorem eq_of_isKnotComplex (hd : 0 < D.genus + 1 - 1) (hK : IsSecondBasepoint K D z)
    {C C' : KnotComplex D.Generator} (h : IsKnotComplex K D z J C)
    (h' : IsKnotComplex K D z J C') : C = C' := by
  classical
  have hdiag : (AnalyticBridge.pointed D hd).IsDiagramOf (Manifold.sphereOrientation 3) := by
    obtain ⟨H₁, H₂, ι, hc, -⟩ :=
      AnalyticBridge.isKnotDiagramOf_pointed D hd (isKnotDiagram_of_isSecondBasepoint hK)
    exact ⟨H₁, H₂, ι, hc⟩
  have hcp := constantPart_differential_of_isKnotComplex h
  have hcp' := constantPart_differential_of_isKnotComplex h'
  obtain ⟨P, F, hF⟩ := h
  obtain ⟨P', F', hF'⟩ := h'
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  have hδ : C'.differential = C.differential := hF'.differential_eq.trans hF.differential_eq.symm
  have := C.finite_generator
  -- the gradings differ by constants along the classes joining the generators
  have hrel : ∀ x y : D.Generator, C'.maslov x - C'.maslov y = C.maslov x - C.maslov y ∧
      C'.alexander x - C'.alexander y = C.alexander x - C.alexander y := by
    intro x y
    obtain ⟨φ, c, hc⟩ := Grid.exists_class_multiplicity_of_isDiagramOf hdiag x y
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
    obtain ⟨hzl, hzu⟩ : (∀ j, z ∉ range (D.lower j)) ∧ ∀ j, z ∉ range (D.upper j) := by
      refine forall_and.1 fun j => ?_
      exact DiagramClasses.basepoint_notMem
        ({ D.isDiagram with isPointed := (isKnotDiagram_of_isSecondBasepoint hK).isPointed.2 } :
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) D.genus 1 D.lowerBody
            D.upperBody (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
            (fun _ => D.inclusion z) D.inclusion)
        (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => z) (fun _ => rfl) 0 j
    obtain ⟨nz, hnz⟩ := CLS.exists_hasClassMultiplicity hzl hzu φ
    exact ⟨(hF'.relative.1 x y φ μ c hμ (hc 0)).trans (hF.relative.1 x y φ μ c hμ (hc 0)).symm,
      (hF'.relative.2 x y φ c nz (hc 0) hnz).trans (hF.relative.2 x y φ c nz (hc 0) hnz).symm⟩
  rcases isEmpty_or_nonempty D.Generator with he | ⟨⟨x₀⟩⟩
  · cases C; cases C'; simp_all [funext_iff]
  -- the class of the hat complex fixes the Maslov grading
  have hM : ∀ x, C'.maslov x = C.maslov x := by
    set k := C.maslov x₀ - C'.maslov x₀ with hk
    have hMk : ∀ x, C'.maslov x = C.maslov x - k := fun x => by
      have := (hrel x x₀).1
      omega
    suffices hk0 : k = 0 by intro x; rw [hMk, hk0, sub_zero]
    by_contra hne
    obtain ⟨c, hc, hdc, hnc, -⟩ := hF'.hat_homology
    rw [← hcp] at hdc hnc
    have hlow : ∀ e, ∀ v ∈ maslovPiece C.maslov e, C.differential v ∈
        maslovPiece C.maslov (e - 1) := by
      intro e v hv
      have : Fintype D.Generator := Fintype.ofFinite _
      exact MinusCriterion.map_mem_maslovPiece (a := -1) (fun x y m hm => by
        simpa [sub_eq_add_neg] using C.maslov_differential x y m hm) hv
    obtain ⟨u, -, hu⟩ := exists_constantPart_eq_of_isSphereHomology hlow
      (hcp ▸ hF.hat_homology) (w := c) hne
      (fun x hx => show C.maslov x = k by
        have h0 : C'.maslov x = 0 := hc hx
        have := hMk x
        omega) hdc
    exact hnc ⟨u, hu⟩
  -- the symmetry of the Euler characteristic fixes the Alexander grading
  have hA : ∀ x, C'.alexander x = C.alexander x := by
    set k := C'.alexander x₀ - C.alexander x₀ with hk
    have hAk : ∀ x, C'.alexander x = C.alexander x + k := fun x => by
      have := (hrel x x₀).2
      omega
    suffices hk0 : k = 0 by intro x; rw [hAk, hk0, add_zero]
    obtain ⟨-, hinv, heval⟩ := hF.euler
    set Δ := IsKnotFilteredComplex.eulerSum C.maslov C.alexander with hΔ
    have hΔ' : IsKnotFilteredComplex.eulerSum C'.maslov C'.alexander =
        LaurentPolynomial.T k * Δ := by
      have : Fintype D.Generator := Fintype.ofFinite _
      simp only [hΔ, IsKnotFilteredComplex.eulerSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hM, hAk, mul_smul_comm, ← LaurentPolynomial.T_add, add_comm k]
    obtain ⟨-, hinv', -⟩ := hF'.euler
    rw [hΔ', map_mul, LaurentPolynomial.invert_T, hinv] at hinv'
    have hne : Δ ≠ 0 := fun h0 => by simp [h0] at heval
    have hT := mul_right_cancel₀ hne hinv'
    have := congrArg LaurentPolynomial.degree hT
    rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T, WithBot.coe_inj] at this
    omega
  obtain ⟨δ, M, A, f, s₁, s₂, s₃⟩ := C
  obtain ⟨δ', M', A', f', t₁, t₂, t₃⟩ := C'
  obtain rfl := hδ
  obtain rfl : M' = M := funext hM
  obtain rfl : A' = A := funext hA
  rfl

/-- A knot complex of a path with one copy of the hat complex compared with a grid diagram and
with a filtered minus complex: it exists, and its column is a model. -/
theorem exists_isKnotComplex_of_tildeComplex (hd : 0 < D.genus + 1 - 1)
    (hK : IsSecondBasepoint K D z)
    (hfin : IsKnotFilteredComplex.HasFiniteModuli SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J)
    (htr : IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J)
    (hsq : minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) J ∘ₗ
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) J = 0)
    {M : D.Generator → ℤ} {A : D.Generator → Fin 1 → ℚ}
    (hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
      (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A)
    (hf : _root_.Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ))
      (maslovPiece M) (alexanderLevel id A)
      (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) J))
    {m : ℕ} {G : _root_.Grid.Diagram (m + 1)} (hG : G.Presents K)
    {C₁ : GridConcordance.FilteredComplex}
    (hC₁ : IsHatComplex (AnalyticBridge.pointed D hd) J {z} C₁)
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C₁.grading d, C₁.d c = 0 → c ∈ LinearMap.range C₁.d)
    {μ κ : ℤ}
    (hequiv : (tildeComplex G.transpose).Equivalent (shiftComplex (C₁.tensor (wPower m)) μ κ)) :
    ∃ C : KnotComplex D.Generator, IsKnotComplex K D z J C ∧
      IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
        (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) C.maslov (fun x _ => (C.alexander x : ℚ)) ∧
      IsHatKnotComplex K (knotColumn C) := by
  classical
  let P := AnalyticBridge.pointed D hd
  have hKD := isKnotDiagram_of_isSecondBasepoint hK
  have hPK : P.IsKnotDiagramOf (Manifold.sphereOrientation 3) (fun _ => z) K :=
    AnalyticBridge.isKnotDiagramOf_pointed D hd hKD
  have : Subsingleton (Fin P.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hoff : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    have h := FloerAnalysis.Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere (D := P) rfl hPK
    rw [FloerAnalysis.Grid.finite_range_toFinset_eq (D := P) (0 : Fin 1) fun _ : Fin P.k => z] at h
    exact h.mem_offCurves (Finset.mem_singleton_self _)
  obtain ⟨H₁, H₂, ι, hι, -⟩ := id hPK
  have hconn := FloerAnalysis.Grid.exists_class_multiplicity_of_isDiagramOf (D := P)
    ⟨H₁, H₂, ι, hι⟩
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨e, hm, hl, hd₁⟩ := id hC₁
  obtain ⟨-, hA⟩ := Surgery.exists_maslov_shift_and_alexander_eq (D := P) (0 : Fin 1)
    (GridConcordance.presents_transpose hG) e hm hl (fun x y => (hd₁ x y).symm) hoff hconn hequiv
    hMA
  obtain rfl : A = fun x _ => ((C₁.level (e.symm x) + κ : ℤ) : ℚ) :=
    funext fun x => funext fun j => by rw [Subsingleton.elim j 0, ← hA, e.apply_symm_apply]
  let C : KnotComplex D.Generator :=
    { differential := minusDifferential (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) J
      maslov := M
      alexander := fun x => C₁.level (e.symm x) + κ
      finite_generator := inferInstance
      differential_sq := hsq
      maslov_differential := fun x y k hk => by
        simpa using MinusLaws.mem_maslovPiece_iff.1
          (hf.d_mem_grade _ _ (single_mem_maslovPiece x)) y k hk
      alexander_differential := fun x y k hk => by
        have h := MinusLaws.mem_alexanderLevel_iff.1
          (hf.d_mem_level _ _ (single_mem_alexanderLevel x)) y k hk 0
        simp only [Finset.filter_true_of_mem, Finset.mem_univ,
          Subsingleton.elim _ (0 : Fin 1), implies_true, Fin.sum_univ_one] at h
        exact_mod_cast h }
  have hcol : IsHatKnotComplex K (knotColumn C) :=
    Surgery.isHatKnotComplex_columnComplex_of_tildeComplex (D := P) (0 : Fin 1) hG hC₁ hoff hdeg
      hequiv hconn C rfl hMA
  refine ⟨C, ⟨_, _, ⟨⟨D.lowerBody, D.upperBody, fun i => D.inclusion ∘ D.lower i,
    fun i => D.inclusion ∘ D.upper i, D.inclusion, hK, ?_, fun i => ?_, fun i => ?_⟩,
    rfl, hfin, htr, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩⟩, hMA, hcol⟩
  · have e : ![D.inclusion D.basepoint] = fun _ : Fin 1 => D.inclusion D.basepoint :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    exact e ▸ D.isDiagram
  · exact (by
      rw [Function.comp_apply, range_comp, preimage_image_eq _
        D.isDiagram.complexStructure.isEmbedding.injective])
  · exact (by
      rw [Function.comp_apply, range_comp, preimage_image_eq _
        D.isDiagram.complexStructure.isEmbedding.injective])
  · refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩
    · simpa [maslovDifference] using hMA.1 x y φ μ (fun _ => n) hμ fun _ => hn
    · have := hMA.2.1 x y φ 0 (fun _ => nw) (fun _ => nz) (fun _ _ => hw) (fun _ _ => hz)
      simp [alexanderDifference, Finset.filter_true_of_mem, Fin.eq_zero] at this
      change C₁.level (e.symm x) + κ - (C₁.level (e.symm y) + κ) = nz - nw
      have h' : C₁.level (e.symm x) - C₁.level (e.symm y) = nz - nw := by exact_mod_cast this
      omega
  · have h := isSphereHomology_of_isHatKnotComplex hcol
    rw [knotColumn_d, show C.differential = minusDifferential (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) J from rfl,
      FloerAnalysis.Grid.constantPart_minusDifferential_eq hMA.1] at h
    exact (FloerAnalysis.Grid.knotHatDifferential_eq (D := P) (J := J) (0 : Fin 1)).symm ▸ h
  · exact hcol.isNormalizedAlexanderPolynomial

variable
  (hBP : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface),
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
    ∀ z' : Fin D'.k → D'.Surface,
    D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
    ∀ data' : AnalyticData D',
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ μ a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e))
  (hinv : ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      _root_.Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K' →
        D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
          (∀ (x y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
            (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
            IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
              (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
          (∀ x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
            {p : Σ y : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
                WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
              IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
                (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 p.1.1
                  p.2).Nonempty}.Finite) ∧
          minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∘ₗ
            minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J = 0 ∧
          (∃ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) ∧
          ∀ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A →
            _root_.Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J) ∧
            FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J)
              (maslovPiece M₀) (alexanderLevel id A₀) δ₀)

include hBP hinv in
/-- **The knot complex exists and is filtered equivalent to one complex for all diagrams of
isotopic knots.**  Given the effect of extra pairs of basepoints and the invariance of the minus
complex, for every knot there is one complex over `F₂[U]` such that, for every diagram
of an isotopic knot, a generic path has a knot complex, and every knot complex of the path is
filtered homotopy equivalent to it, has a model of the hat complex of the knot as its column and
sphere classes in its column and in its row. -/
theorem exists_knotComplex_invariant
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        0 < D.genus → IsSecondBasepoint K' D z →
        SurgeryFormula.HoldsForKnotComplex K' D z fun C =>
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
              (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
              C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
            IsHatKnotComplex K' (knotColumn C) ∧ HasSphereColumn C ∧ HasSphereRow C := by
  obtain ⟨n, M₀, A₀, δ₀, -, hall⟩ := hinv K
  refine ⟨n, M₀, A₀, δ₀, fun K' hiso D z hg hK => ?_⟩
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hKD := isKnotDiagram_of_isSecondBasepoint hK
  let P := AnalyticBridge.pointed D hd
  have hPK : P.IsKnotDiagramOf (Manifold.sphereOrientation 3) (fun _ => z) K' :=
    AnalyticBridge.isKnotDiagramOf_pointed D hd hKD
  have : Subsingleton (Fin P.k) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨N, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K'
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨-, hcmp⟩ := FloerAnalysis.Grid.exists_gridComparison hG
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    counts_in_nice_diagrams_polygonDomain
    (hBP K')
  let A := AnalyticBridge.data D hd
  have hgen := A.holdsForGenericPath_forall (ι := Fin 4)
    (P := ![fun J => ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex P J (Set.finite_range fun _ : Fin P.k => z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G.transpose).Equivalent (shiftComplex (C.tensor (wPower (m + 1))) μ κ),
      IsKnotFilteredComplex.HasFiniteModuli SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper),
      IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper),
      fun J => ∀ C : KnotComplex D.Generator,
        C.differential = minusDifferential (range ∘ D.lower) (range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) J →
        IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint z C.maslov C.alexander →
        IsHatKnotComplex K' (knotColumn C) → HasSphereRow C]) fun i => by
    fin_cases i
    exacts [hcmp P (fun _ => z) rfl hPK
        (FloerAnalysis.Grid.isAdmissible_of_isKnotDiagramOf_sphere rfl hPK) A,
      FloerAnalysis.Grid.holdsForGenericPath_hasFiniteModuli rfl hPK A.toNearlySymmetricData
        A.disjoint_closure,
      FloerAnalysis.Grid.holdsForGenericPath_hasTransverseModuli A.toNearlySymmetricData
        A.disjoint_closure,
      holdsForGenericPath_hasSphereRow hBP rfl hPK A (0 : Fin 1)]
  obtain ⟨U, hUo, hU0, S, hS, hSd, hSP⟩ :=
    AnalyticBridge.holdsForGenericPath_and_data hd (hall K' hiso D z hKD) hgen
  refine ⟨U, hUo, hU0, S, hS, hSd, fun J hJ => ?_⟩
  obtain ⟨⟨-, -, hsq, ⟨M, B, hMA⟩, hf⟩, hQ⟩ := hSP J hJ
  obtain ⟨C₁, μ, κ, hC₁, hdeg, he⟩ := hQ 0
  rw [FloerAnalysis.Grid.finite_range_toFinset_eq (D := P) (0 : Fin 1) fun _ : Fin P.k => z] at hC₁
  obtain ⟨C, hC, hgr, hcol⟩ := exists_isKnotComplex_of_tildeComplex hd hK (hQ 1) (hQ 2) hsq hMA
    (hf M B hMA).1 hG hC₁ hdeg he
  refine ⟨⟨C, hC⟩, fun C' hC' => ?_⟩
  obtain rfl := eq_of_isKnotComplex hd hK hC hC'
  obtain ⟨_, _, hF⟩ := id hC
  refine ⟨?_, hcol, hasSphereColumn_of_isKnotComplex hC,
    hQ 3 C hF.differential_eq hF.relative hcol⟩
  rw [hF.differential_eq]
  exact (hf _ _ hgr).2

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
