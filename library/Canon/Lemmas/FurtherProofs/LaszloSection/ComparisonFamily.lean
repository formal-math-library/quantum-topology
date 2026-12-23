/-
Comparisons of vacua with sections over smooth families of markings.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.ConnectionFrame
import Canon.Lemmas.FurtherProofs.LaszloSection.GlobalComparison
import Canon.Lemmas.FurtherProofs.LaszloSection.LocalComparison
import Canon.Lemmas.FurtherProofs.LaszloSection.Nonvanishing
import Canon.Lemmas.FurtherProofs.LaszloSection.SmoothWords

/-!
# Comparisons of vacua with sections

Near every class of the moduli space two vacua of consecutive levels have no zeros, and with a frame
of the difference of their connection forms they turn the values of all vacua into holomorphic
sections.  These local comparisons make up one comparison over the whole moduli space, for all
markings near a given one.

## Main results

* `FurtherProofs.LaszloSection.exists_comparisonOn_univ`: the connection forms of the sections are
  those of the vacua.
* `FurtherProofs.LaszloSection.exists_comparisonFamily`
-/

open FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn
open Filter Set Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **Comparisons of vacua with sections** exist near every parameter of a smooth family of
markings, with the connection forms of the vacua. -/
theorem exists_comparisonOn_univ [FiniteDimensional ℝ T] (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (h t) x).1 i j) (t₀ : T) :
    ∃ W κ, IsOpen W ∧ t₀ ∈ W ∧ IsComparisonOn Q hN h hh W univ κ := by
  have : NeZero N := ⟨by omega⟩
  have hg := Q.two_le_genus
  obtain ⟨K, hK⟩ := exists_forall_vacuum_ne_zero hg hN (hh t₀)
  refine exists_isComparisonOn_univ Q hN hh (fun t => exists_glues hg (hh t)) fun x => ?_
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Rep g N, ρ.toModuli = x := isOpenQuotientMap_mk.surjective x
  obtain ⟨w, hw⟩ := exists_glues hg (hh t₀) ρ
  have hsm (t) (x i j) : ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t :=
    (hs x i j).contDiffAt
  have key (m : ℕ) (hm : K < m) : ∃ (U : Set T) (O : Set (SpecialUnitaryModuli g N 0))
      (Ψ : T → Module.Dual ℂ (vacuumModule hN m)), IsOpen U ∧ t₀ ∈ U ∧ IsOpen O ∧ ρ.toModuli ∈ O ∧
        IsVacuaFamily hN m h U Ψ ∧ ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
          Ψ t (loopOrbitVector hN m w) ≠ 0 := by
    obtain ⟨φ, hφ, h0⟩ := hK m hm ρ w hw
    exact exists_isVacuaFamily_ne_zero hg hN (.of_forall hh) (.of_forall hsm) hφ hw h0
  obtain ⟨U, O, Ψ, hU, htU, hO, hρO, hΨ, h0⟩ := key (K + 1) K.lt_succ_self
  obtain ⟨U', O', Ψ', hU', htU', hO', hρO', hΨ', h0'⟩ := key (K + 1 + 1) (by omega)
  have h1 : ∀ t ∈ U ∩ U', ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O ∩ O' →
      Ψ t (loopOrbitVector hN (K + 1) w) ≠ 0 ∧ Ψ' t (loopOrbitVector hN (K + 1 + 1) w) ≠ 0 :=
    fun t ht ρ w hw hρ => ⟨h0 t ht.1 ρ w hw hρ.1, h0' t ht.2 ρ w hw hρ.2⟩
  have hΨ₁ := hΨ.mono (inter_subset_left : U ∩ U' ⊆ U)
  have hΨ₂ := hΨ'.mono (inter_subset_right : U ∩ U' ⊆ U')
  obtain ⟨O₁, hO₁, hρO₁, hO₁O, s, hs₀, hs₁, hs₂, hs₃⟩ := exists_connectionFrame Q hN (hU.inter hU')
    (fun t _ => hh t) (fun t _ => hsm t) hΨ₁ hΨ₂ (hO.inter hO') h1 ⟨hρO, hρO'⟩
  have h2 : ∀ t ∈ U ∩ U', ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O₁ →
      Ψ t (loopOrbitVector hN (K + 1) w) ≠ 0 ∧ Ψ' t (loopOrbitVector hN (K + 1 + 1) w) ≠ 0 :=
    fun t ht ρ w hw hρ => h1 t ht ρ w hw (hO₁O hρ)
  have h3 := hasSmoothWords (N := N) hg (hU.inter hU') (fun t _ => hh t) fun t _ => hsm t
  exact ⟨U ∩ U', O₁, _, hU.inter hU', ⟨htU, htU'⟩, hO₁, hρO₁, isComparisonOn Q hN hh (hU.inter hU')
    h3 hΨ₁ hΨ₂ hO₁ h2 hs₀ hs₁ hs₂ hs₃, ⟨K + 1, K.succ_pos⟩, Ψ, Ψ', hΨ₁, hΨ₂, h2⟩

/-- **Comparisons of vacua with sections** exist near every parameter of a smooth family of
markings. -/
theorem exists_comparisonFamily [FiniteDimensional ℝ T] (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (h t) x).1 i j) (t₀ : T) :
    ∃ W κ, t₀ ∈ W ∧ IsComparisonFamily Q hN h hh W κ := by
  obtain ⟨W, κ, hW, ht₀, hκ⟩ := exists_comparisonOn_univ Q hN hh hs t₀
  exact ⟨W, κ, ht₀, hκ.isComparisonFamily hW⟩

end FurtherProofs.LaszloSection
