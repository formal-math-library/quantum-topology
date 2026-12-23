/-
The representation rings of the orthogonal and symplectic groups have categorifications at every
classical value.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalFamily
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelFamilies
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Tower
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.RegularFamily
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Layers
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleSymplectic

/-!
# Existence for the classical rings

The models at the good parameters have the multiplicities of the polynomial representations at
`q = 1`, so they categorify the representation ring, with the marks at the diagrams of one and of
two boxes.

* `TubaWenzl.exists_marked_orthogonal`, `TubaWenzl.exists_marked_symplectic`: at every classical
  value `q` a categorification of the representation ring with the eigenvalues of the family.
-/

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

namespace TubaWenzl

universe v u

/-- A classical value as a good parameter. -/
theorem exists_goodParameter {q : ℂˣ} (hq : IsClassicalValue (q : ℂ)) :
    ∃ t : GoodParameter, t.unit = q :=
  ⟨⟨q, q.ne_zero, hq⟩, Units.ext rfl⟩

/-- The good parameter `1` is the unit `1`. -/
theorem GoodParameter.unit_one : GoodParameter.one.unit = 1 :=
  Units.ext rfl

/-- A regular label set at every point of a family with power categories gives realisations. -/
theorem exists_realisation_of_isRegular {G : Type} [TopologicalSpace G] {F : ParamFamily ℂ G}
    {S : Set YoungDiagram} (hreg : ∀ t, (F.par t).IsRegular S) (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S) (hbot : ⊥ ∈ S) (t : G) (hC : HasPowerCategory.{v, u} (F.par t)) :
    ∃ R : (F.regularFamily hbot hreg two_ne_zero).Realisation.{0, 0, v, u} t, R.γ = 1 :=
  exists_realisation (hreg t).lower t
    (hasModel_of_isRegular (hreg t) h₂ h₁₁ hC)

/-- The marks and eigenvalues of a categorification of the ring of the polynomial
representations of `ι` labelled by `S`. -/
def IsMarkedAt {H : Type} [Group H] {n : Type} [Fintype n] [DecidableEq n]
    (ι : H →* Matrix n n ℂ) (S : Set YoungDiagram)
    (x₂ x₁₁ : GrothendieckRing (FDRep.IsPolynomial ι).FullSubcategory) (a b c : ℂ) : Prop :=
  ∃ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ
      (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory))
    (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling S X ∧
    (𝒞.iso.1 (GrothendieckRing.mk (polyVector ι)) = GrothendieckRing.mk (X oneBox) ∧
      𝒞.iso.1 x₂ = GrothendieckRing.mk (X twoRow) ∧
      𝒞.iso.1 x₁₁ = GrothendieckRing.mk (X twoCol)) ∧
    HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c

/-- If a family with a regular label set has power categories everywhere and a classical tower
at a point, it has marked categorifications everywhere. -/
theorem exists_marked_of_family {H : Type} [Group H] {n : Type} [Fintype n] [DecidableEq n]
    {ι : H →* Matrix n n ℂ} [IsTensor ℂ (FDRep.IsPolynomial ι).FullSubcategory]
    [IsSemisimple (FDRep.IsPolynomial ι).FullSubcategory]
    (hss : ∀ i, Representation.IsSemisimpleRepresentation (PolynomialRep.vectorPow ι i).ρ)
    (hneg : ∃ g₀, ι g₀ = -1) {G : Type} [TopologicalSpace G] [PreconnectedSpace G]
    {F : ParamFamily ℂ G} {S : Set YoungDiagram} (hreg : ∀ t, (F.par t).IsRegular S)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) (hC : ∀ t, HasPowerCategory.{v, u} (F.par t))
    {t₀ : G} {c : ℂ} (hq : ((F.par t₀).q : ℂ) = 1) (hr : ((F.par t₀).r : ℂ)⁻¹ = c)
    {p : ExactPairing (polyVector ι) (polyVector ι)}
    {T : Tower (F.par t₀) fun m => End (lpow (polyVector ι) m)} (hT : T.IsPowerTower p 1)
    (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) (t : G) :
    let V := polyVector ι
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    (c = 1 → IsMarkedAt.{v, u} ι S
      (GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1)
      (GrothendieckRing.mk E) (F.par t).q (-((F.par t).q : ℂ)⁻¹) ((F.par t).r : ℂ)⁻¹) ∧
    (c = -1 → IsMarkedAt.{v, u} ι S
      (GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E)
      (GrothendieckRing.mk E - 1) (F.par t).q (-((F.par t).q : ℂ)⁻¹) ((F.par t).r : ℂ)⁻¹) := by
  have hbot : ⊥ ∈ S := (hreg t₀).lower _ h₂ ⊥ bot_le
  have hfin : ∀ A B : (FDRep.IsPolynomial ι).FullSubcategory, FiniteDimensional ℂ (A ⟶ B) :=
    IsLocallyFinite.finite_hom
  obtain ⟨K⟩ := Tower.exists_cornerRule hgen hnd
    ((F.regularFamily hbot hreg two_ne_zero).rule t₀)
  exact exists_marked_classical_family hss hneg (f := Subtype.val)
    (W := F.regularFamily hbot hreg two_ne_zero)
    (fun t => (hreg t).isMarkedBoxRule h₂ h₁₁)
    (fun t => exists_realisation_of_isRegular hreg h₂ h₁₁ hbot t (hC t)) hq hr hT hnd
    (T.genHom_surjective_of_isGenerated hgen hnd.1.2) K t

/-- At a classical value the representation ring of the orthogonal group has a categorification
labelled by the permissible diagrams, with the marks and the eigenvalues of the family. -/
theorem exists_marked_orthogonal {N : ℕ} (hN : 3 ≤ N)
    (hreg : ∀ t, ((ParamFamily.orth N hN).par t).IsRegular (permissibleOrthogonal N))
    (q : ℂˣ) (hq : IsClassicalValue (q : ℂ)) :
    let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
    let V := polyVector ι
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    IsMarkedAt.{v, u} ι (permissibleOrthogonal N)
      (GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1)
      (GrothendieckRing.mk E) q (-(q : ℂ)⁻¹) (1 * (q : ℂ) ^ (N - 1))⁻¹ := by
  intro ι V E
  have h2 := two_mem_permissibleOrthogonal (N := N) (by omega)
  have := isTensor_polynomial (isSemisimpleRepresentation_orthogonal N)
    (exists_inv_polynomial_orthogonal N)
  have := isSemisimple_polynomial (isSemisimpleRepresentation_orthogonal N)
  have key : ∀ (u : ℂˣ) (h : 1 + qInt u (N - 1) ≠ 0), u = 1 → ∃ (p : ExactPairing V V)
      (T : Tower (Param.orth N u h) fun m => End (lpow V m)),
      T.IsPowerTower p 1 ∧ T.IsGenerated ∧ T.IsNondegenerate := by
    rintro u h rfl
    exact exists_orthogonal_tower hN
  obtain ⟨t, rfl⟩ := exists_goodParameter hq
  obtain ⟨p, T, hT, hgen, hnd⟩ := key GoodParameter.one.unit
    (one_add_qInt_ne_zero hN (ParamFamily.goodParameter_cases _)) GoodParameter.unit_one
  have hmk := (exists_marked_of_family.{v, u} (ι := ι)
    (isSemisimpleRepresentation_orthogonal N) (exists_neg_one_orthogonal N) hreg h2.1 h2.2
    (fun t => (BraidDatum.orth (by omega) t.unit
      (one_add_qInt_ne_zero hN (ParamFamily.goodParameter_cases t))).exists_model)
    (t₀ := GoodParameter.one) (c := 1) rfl
    (by simp [ParamFamily.orth, Param.orth, GoodParameter.unit_one]) hT hgen hnd t).1 rfl
  simpa [ParamFamily.orth, Param.orth] using hmk

/-- At a classical value the representation ring of the symplectic group has a categorification
labelled by the permissible diagrams, with the marks and the eigenvalues of the family. -/
theorem exists_marked_symplectic {N : ℕ} (hN : 2 ≤ N) (q : ℂˣ)
    (hq : IsClassicalValue (q : ℂ)) :
    let ι := (Matrix.symplecticGroup (Fin N) ℂ).subtype
    let V := polyVector ι
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    IsMarkedAt.{v, u} ι (permissibleSymplectic N)
      (GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E)
      (GrothendieckRing.mk E - 1) q (-(q : ℂ)⁻¹) (-1 * (q : ℂ) ^ (2 * N + 1))⁻¹ := by
  intro ι V E
  have hN1 : 1 ≤ N := by omega
  have h2 := two_mem_permissibleSymplectic hN
  have := isTensor_polynomial (isSemisimpleRepresentation_symplectic N)
    (exists_inv_polynomial_symplectic N)
  have := isSemisimple_polynomial (isSemisimpleRepresentation_symplectic N)
  have key : ∀ (u : ℂˣ) (h : 1 - qInt u (2 * N + 1) ≠ 0), u = 1 → ∃ (p : ExactPairing V V)
      (T : Tower (Param.symp N u h) fun m => End (lpow V m)),
      T.IsPowerTower p 1 ∧ T.IsGenerated ∧ T.IsNondegenerate := by
    rintro u h rfl
    exact exists_symplectic_tower hN1
  obtain ⟨t, rfl⟩ := exists_goodParameter hq
  obtain ⟨p, T, hT, hgen, hnd⟩ := key GoodParameter.one.unit
    (one_sub_qInt_ne_zero hN1 (ParamFamily.goodParameter_cases _)) GoodParameter.unit_one
  have hmk := (exists_marked_of_family.{v, u} (ι := ι) (F := ParamFamily.symp N hN1)
    (isSemisimpleRepresentation_symplectic N) (exists_neg_one_symplectic N)
    (fun t => isRegular_permissibleSymplectic _ (ParamFamily.goodParameter_cases t)) h2.1 h2.2
    (fun t => (BraidDatum.symp N t.unit
      (one_sub_qInt_ne_zero hN1 (ParamFamily.goodParameter_cases t))).exists_model)
    (t₀ := GoodParameter.one) (c := -1) rfl
    (by simp [ParamFamily.symp, Param.symp, GoodParameter.unit_one]) hT hgen hnd t).2 rfl
  simpa [ParamFamily.symp, Param.symp] using hmk

end TubaWenzl
