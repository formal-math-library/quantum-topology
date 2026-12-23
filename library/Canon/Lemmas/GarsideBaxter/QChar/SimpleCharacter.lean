/-
The q-characters of the simple objects of category O.
-/
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.QChar.LWeight
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The q-characters of the simple objects

The q-character of `L(Ψ)` takes the value `1` at `Ψ`, and the other ℓ-weights in its support have
weights below that of `Ψ` and different from it: the matrix of these q-characters is
unitriangular.

## Main statements

* `GarsideBaxter.QChar.qCharacter_congr`
* `GarsideBaxter.QChar.simpleCharacter_eq`, `GarsideBaxter.QChar.simpleCharacter_self`
* `GarsideBaxter.QChar.simpleCharacter_ne_zero`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine.Borel
open QuantumGroup.QuantumAffine (borel toLoop phi)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The weight of `Ψ` is `≥ ω`. -/
def AboveAt (C : CartanDatum I) (q : ℂˣ) (ω : I → ℂˣ) (Ψ : I → PowerSeries ℂ) : Prop :=
  ∃ ν, Below C q ω ν ∧ ∀ i, PowerSeries.constantCoeff (Ψ i) = (ν i : ℂ)

open scoped Classical in
/-- The q-character of an `L(Ψ)` of category `O`, zero when there is none. -/
noncomputable def simpleCharacter (C : CartanDatum I) (q : ℂˣ) (Ψ : I → PowerSeries ℂ) :
    (I → PowerSeries ℂ) → ℤ :=
  if h : ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ then
    GarsideBaxter.Borel.qCharacter C q h.choose
  else 0

variable {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
  [IsScalarTower ℂ (borel C q) W]

omit [Fintype I] [DecidableEq I] in
/-- An ℓ-weight has only one weight. -/
theorem weight_unique {Ψ : I → PowerSeries ℂ} {ν μ : I → ℂˣ}
    (hν : ∀ i, PowerSeries.constantCoeff (Ψ i) = (ν i : ℂ))
    (hμ : ∀ i, PowerSeries.constantCoeff (Ψ i) = (μ i : ℂ)) : ν = μ :=
  funext fun i => Units.ext ((hν i).symm.trans (hμ i))

/-- A zero module has zero q-character. -/
theorem qCharacter_of_subsingleton [Subsingleton V] :
    GarsideBaxter.Borel.qCharacter C q V = 0 :=
  funext fun Ψ => by
    simp [GarsideBaxter.Borel.qCharacter, Subsingleton.elim (lWeightSpace C q V Ψ) ⊥]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **Isomorphic objects have the same q-character.** -/
theorem qCharacter_congr (hW : IsCategoryO C q W) (e : V ≃ₗ[borel C q] W) :
    GarsideBaxter.Borel.qCharacter C q V = GarsideBaxter.Borel.qCharacter C q W := by
  rw [qCharacter_add_of_exact (fun i m => phi_mem_borel hC hind hq i m) hW e.toLinearMap
    (⊤ : Submodule (borel C q) W).mkQ e.injective (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, LinearEquiv.range]))]
  have : Subsingleton (W ⧸ (⊤ : Submodule (borel C q) W)) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  rw [qCharacter_of_subsingleton (V := W ⧸ (⊤ : Submodule (borel C q) W)), add_zero]

/-- The support of the q-character of a highest ℓ-weight object of category `O`: weights below the
top, only `Ψ` at the top. -/
theorem eq_or_below_of_qCharacter_ne_zero (hV : IsCategoryO C q V) {Ψ Φ : I → PowerSeries ℂ}
    (hΨ : IsHighestLWeight C q V Ψ) (hΦ : GarsideBaxter.Borel.qCharacter C q V Φ ≠ 0) :
    ∃ ω ν : I → ℂˣ, (∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) ∧
      (∀ i, PowerSeries.constantCoeff (Φ i) = (ν i : ℂ)) ∧ Below C q ν ω ∧ (ν = ω → Φ = Ψ) := by
  have hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => phi_mem_borel hC hind hq i m
  have hne : lWeightSpace C q V Φ ≠ ⊥ := fun h =>
    hΦ (by rw [GarsideBaxter.Borel.qCharacter, h, finrank_bot, Nat.cast_zero])
  obtain ⟨x, -, hx⟩ := (Submodule.ne_bot_iff _).1 hne
  have := nontrivial_of_ne x 0 hx
  obtain ⟨ω, v, hv0, -, hω, hv, -, hvφ, htop⟩ := exists_highestVector hC hind hq hΨ
  obtain ⟨ν, hν, hle⟩ := exists_weight_of_lWeightSpace_ne_bot hφ hV hne
  refine ⟨ω, ν, fun i => (hω i).symm, hν,
    below_of_weightSpace_ne_bot hv htop fun h => hne (eq_bot_iff.2 (hle.trans h.le)), ?_⟩
  rintro rfl
  by_contra hΦΨ
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
    ((weightSpace_top_eq_span hC hq hv htop).le (hle hw))
  rw [lWeightSpace_eq_phiSpace hφ hV] at hw
  refine hw0 (Submodule.disjoint_def.1 ((iSupIndep_phiSpace hφ).pairwiseDisjoint hΦΨ) _ hw ?_)
  exact Submodule.smul_mem _ c ((Submodule.mem_iInf _).2 fun x =>
    End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hvφ x.1 x.2)))

/-- **The highest ℓ-weight has multiplicity one.** -/
theorem qCharacter_self [Nontrivial V] (hV : IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
    (hΨ : IsHighestLWeight C q V Ψ) : GarsideBaxter.Borel.qCharacter C q V Ψ = 1 := by
  have hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => phi_mem_borel hC hind hq i m
  obtain ⟨ω, v, hv0, -, hω, hv, -, hvφ, htop⟩ := exists_highestVector hC hind hq hΨ
  have hvΨ : v ∈ lWeightSpace C q V Ψ := by
    rw [lWeightSpace_eq_phiSpace hφ hV]
    exact (Submodule.mem_iInf _).2 fun x =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hvφ x.1 x.2))
  have h : lWeightSpace C q V Ψ = ℂ ∙ v := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 hvΨ)
    rw [lWeightSpace_eq_phiSpace hφ hV, ← weightSpace_top_eq_span hC hq hv htop]
    exact phiSpace_le_weightSpace hφ hV.1 fun i => (hω i).symm
  rw [GarsideBaxter.Borel.qCharacter, h, finrank_span_singleton hv0, Nat.cast_one]

/-- **The q-character of `L(Ψ)` is that of any simple object of highest ℓ-weight `Ψ`.** -/
theorem simpleCharacter_eq (hV : IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
    (hΨ : IsSimpleOfLWeight C q V Ψ)
    (hex : ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) :
    simpleCharacter C q Ψ = GarsideBaxter.Borel.qCharacter C q V := by
  rw [simpleCharacter, dif_pos hex]
  obtain ⟨e⟩ := IsSimpleOfLWeight.nonempty_equiv hC hind hq hex.choose_spec.2 hΨ
  exact qCharacter_congr hC hind hq hV e

/-- The diagonal is `1`. -/
theorem simpleCharacter_self {Ψ : I → PowerSeries ℂ}
    (hex : ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) :
    simpleCharacter C q Ψ Ψ = 1 := by
  rw [simpleCharacter, dif_pos hex]
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hex.choose_spec.2
  exact qCharacter_self hC hind hq hex.choose_spec.1 hex.choose_spec.2.2

/-- **Unitriangularity.** -/
theorem simpleCharacter_ne_zero {Ψ Φ : I → PowerSeries ℂ} (h : simpleCharacter C q Ψ Φ ≠ 0) :
    ∃ ω ν : I → ℂˣ, (∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) ∧
      (∀ i, PowerSeries.constantCoeff (Φ i) = (ν i : ℂ)) ∧ Below C q ν ω ∧ (ν = ω → Φ = Ψ) := by
  rw [simpleCharacter] at h
  split_ifs at h with hex
  · exact eq_or_below_of_qCharacter_ne_zero hC hind hq hex.choose_spec.1 hex.choose_spec.2.2 h
  · exact absurd rfl h

end GarsideBaxter.QChar
