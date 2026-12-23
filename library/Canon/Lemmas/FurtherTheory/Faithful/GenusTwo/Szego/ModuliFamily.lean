/-
Families of flat bundles over marked surfaces, parametrised by the matrix entries.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryFunction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Family
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Moduli

/-!
# The family of all flat bundles over marked surfaces

All flat bundles of rank two over the surfaces of a smooth family of markings form one family, whose
parameters are those of the marking and the matrix entries of the representation.

## Main definition

* `FurtherTheory.Faithful.varietyEntries`: the matrix entries of all representations.

## Main results

* `FurtherTheory.Faithful.isSpinorFamily_surfaceHom`: the family.
* `FurtherTheory.Faithful.isEntrySmoothAt_of_isSmoothWithin`: smooth functions on the family are
  smooth functions of the matrix entries.
-/

open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {g : ℕ}

/-- The matrix entries of the points of the representation variety. -/
def varietyEntries (g n : ℕ) (d : ZMod n) : Set (Fin g × Fin 2 → Fin n → Fin n → ℂ) :=
  range (entries : centralHolonomyVariety g _ (specialUnitaryCentre n d) → _)

/-- The values of a representation are smooth functions of its matrix entries. -/
theorem exists_contDiff_surfaceHom (γ : RelatorGroup g) (i k : Fin 2) :
    ∃ F : (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → ℂ, ContDiff ℝ ∞ F ∧
      ∀ ρ, (surfaceHom ρ γ).1 i k = F (entries ρ) := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  induction w using FreeGroup.induction_on generalizing i k with
  | C1 => exact ⟨fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i k, contDiff_const, fun ρ => by simp⟩
  | of x =>
    refine ⟨fun e => e x i k, by fun_prop, fun ρ => ?_⟩
    rw [show PresentedGroup.mk _ (FreeGroup.of x) = PresentedGroup.of x from rfl, surfaceHom_of]
    rfl
  | inv_of x hx =>
    obtain ⟨F, hF, h⟩ := hx k i
    refine ⟨fun e => star (F e), ?_, fun ρ => ?_⟩
    · exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hF
    · rw [map_inv, map_inv]
      exact congrArg star (h ρ)
  | mul v w hv hw =>
    choose F hF hFv using hv
    choose G hG hGw using hw
    refine ⟨fun e => ∑ j, F i j e * G j k e, ContDiff.sum fun j _ => (hF i j).mul (hG j k),
      fun ρ => ?_⟩
    rw [map_mul, map_mul, Submonoid.coe_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hFv, hGw]

/-- The matrices of a smooth family of markings are smooth. -/
theorem contDiffAt_markingHom {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : ∀ z, IsTeichmullerPoint (h z)) {z : T}
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
    (γ : RelatorGroup g) (i k : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => (markingHom (h z) γ).1 i k) z := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  simp only [markingHom_mk hg (hh _)]
  induction w using FreeGroup.induction_on generalizing i k with
  | C1 => simpa using contDiffAt_const
  | of x => simpa using hs x i k
  | inv_of x hx =>
    simp only [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases k
    exacts [hx 1 1, (hx 0 1).neg, (hx 1 0).neg, hx 0 0]
  | mul v w hv hw =>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hv _ _).mul (hw _ _)

/-- **The family of all flat bundles** over the surfaces of a smooth family of markings. -/
theorem isSpinorFamily_surfaceHom {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : ∀ z, IsTeichmullerPoint (h z)) {z : T}
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
    {r : (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) →
      centralHolonomyVariety g _ (specialUnitaryCentre 2 0)} (hr : LeftInverse r entries)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) :
    IsSpinorFamily (univ ×ˢ varietyEntries g 2 0) (z, entries ρ) (fun y => markingHom (h y.1))
      fun y => surfaceHom (r y.2) where
  mem := ⟨mem_univ _, mem_range_self ρ⟩
  isProperCocompact := isProperCocompact_markingHom hg (hh z)
  exists_matrix γ i k := ⟨fun y => (markingHom (h y.1) γ).1 i k,
    (contDiffAt_markingHom hg hh hs γ i k).comp (z, entries ρ) contDiffAt_fst, fun _ _ => rfl⟩
  exists_rep γ i k := by
    obtain ⟨F, hF, h⟩ := exists_contDiff_surfaceHom γ i k
    refine ⟨fun y => F y.2, by fun_prop, ?_⟩
    rintro ⟨z, _⟩ ⟨-, ρ, rfl⟩
    rw [hr ρ, h]

/-- Smooth functions on the family are smooth functions of the matrix entries. -/
theorem isEntrySmoothAt_of_isSmoothWithin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {d : ZMod n} {f : T × (Fin g × Fin 2 → Fin n → Fin n → ℂ) → V} {z : T}
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (hf : IsSmoothWithin f (univ ×ˢ varietyEntries g n d) (z, entries ρ)) :
    IsEntrySmoothAt (fun z ρ => f (z, entries ρ)) z ρ := by
  obtain ⟨F, hF, hfF⟩ := hf
  refine ⟨F, hF, ?_⟩
  have h1 : Tendsto (fun y : T × centralHolonomyVariety g _ (specialUnitaryCentre n d) =>
      (y.1, entries y.2)) (𝓝 (z, ρ)) (𝓝 (z, entries ρ)) :=
    (continuous_fst.prodMk (continuous_entries.comp continuous_snd)).tendsto (z, ρ)
  have h2 : ∀ᶠ y : T × centralHolonomyVariety g _ (specialUnitaryCentre n d) in 𝓝 (z, ρ),
      (y.1, entries y.2) ∈ (univ : Set T) ×ˢ varietyEntries g n d :=
    .of_forall fun y => ⟨mem_univ _, mem_range_self _⟩
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 h2).eventually hfF

end FurtherTheory.Faithful

end
