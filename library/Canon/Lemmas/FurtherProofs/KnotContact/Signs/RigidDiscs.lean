/-
Rigid discs of links and of cobordisms as signed marked discs.
-/
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.IndependentSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# Rigid discs are signed marked discs

A regular disc is marked by equations that frame its linearised equation.  If it is rigid there are
as many as symmetries, whose velocities orient this equation.  So the marked disc has the sign of
the disc, for the operators at its ends that cap its chords.

## Main results

* `KnotContact.LinkDisc.exists_isSigned`: discs of a link.
* `KnotContact.Cobordism.Disc.exists_isSigned`: discs of a cobordism.
-/

open Set

noncomputable section

namespace KnotContact

open Compactness (Target punctured)
open Gluing (MarkedDisc)

namespace Gluing.MarkedDisc.IsSpread

variable {k n : ℕ} {M : MarkedDisc k n}

/-- The equations read values off the punctures. -/
theorem mem_puncturedHalf (h : M.IsSpread) {j : Fin n} {z : ℂ} (hz : z ∈ (M.form j).support) :
    z ∈ puncturedHalf M.point :=
  ⟨(h.form_mem j z hz).1.le, fun i h0 => (h.form_mem j z hz).1.ne' (by simp [h0])⟩

/-- The values that the equations read depend on the structure along the disc only. -/
theorem read_eq (h : M.IsSpread) (F : FramedTarget) {J : Phase → Phase →L[ℝ] Phase}
    (hJ : EqOn M.target.acs J punctured) (h0 : ∀ z ∈ puncturedHalf M.point, (M.map z).2 ≠ 0) :
    M.read F = fun j ξ => (M.form j).sum fun z ℓ =>
      ℓ ((complexFrame J (M.map z)).inverse (F.frame (M.map z) (ξ z))) :=
  funext₂ fun j ξ => Finsupp.sum_congr fun z hz => by
    rw [complexFrame, hJ (h0 z (h.mem_puncturedHalf hz)), ← complexFrame]

end Gluing.MarkedDisc.IsSpread

/-- **Rigid discs of a link are signed marked discs.** -/
theorem LinkDisc.exists_isSigned {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) (hJ : IsAdmissible J) (h : HasMorseLinkChords K p)
    (hreg : D.IsRegular) (hdim : D.dimension = 1) {top : EndOperator}
    {E : Fin D.arity → EndOperator} (htop : IsCapping J D.top top)
    (hE : ∀ i, bif D.isPositive i then IsCocapping J (D.chord i) (E i)
      else IsCapping J (D.chord i) (E i)) {σ : ℤˣ}
    (hσ : (linkTarget K p J).HasSign D.puncture D.toFun (D.top.radial J)
      ((linkTarget K p J).symmetryFields D.puncture D.toFun) top E σ)
    {N : Phase → Phase} (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) {𝒯 : Set Target}
    {T : Target} (hT : T ∈ 𝒯) (hTJ : EqOn T.acs J punctured) :
    ∃ M : MarkedDisc D.arity 3, M.target = T ∧ M.point = D.puncture ∧ M.map = D.toFun ∧
      M.IsRegular 𝒯 (conormalCone K ∪ fibreCone p) N ∧
        M.IsSigned (linkTarget K p J) (D.top.radial J) top E σ := by
  obtain ⟨n, ρ, f, hn, hf, hframed, hspread, hfr⟩ := D.exists_markedDisc h hreg hN hT hTJ
  obtain rfl : n = 3 := by omega
  have hsym : (linkTarget K p J).symmetries D.puncture D.toFun 3 =
      (linkTarget K p J).symmetryFields D.puncture D.toFun := by
    funext i
    fin_cases i <;> rfl
  have h0 := D.fibre_ne_zero
  refine ⟨⟨T, D.puncture, D.toFun, ρ, f⟩, rfl, rfl, rfl, ⟨hspread, hfr⟩, hTJ, hf, ?_,
    D.isDisc.hasEnds rfl Subset.rfl (fun _ _ => rfl) h htop hE, ?_,
    fun i => hsym ▸ D.isSolution_symmetryFields h.notMem i, hsym ▸ hσ⟩
  · simpa [hdim] using D.hasIndex h
  · rw [hspread.read_eq _ hTJ h0]
    convert hframed using 1
    exact funext₂ fun j ξ => Finsupp.sum_congr fun z hz => congrArg _
      (((isComplex_linkTarget (K := K) (p := p) hJ.1).isInvertible
        (h0 z (hspread.mem_puncturedHalf hz))).inverse_apply_self _)

/-- **Rigid discs of a cobordism are signed marked discs.** -/
theorem Cobordism.Disc.exists_isSigned {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)
    (hC : C.IsShort) (hJ₀ : IsAdmissible J₀)
    (hJ₁ : IsAdmissible J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) (hreg : D.problem.IsRegular)
    (hdim : (D.top.degree : ℤ) +
      ∑ i, (D.chord i).elim (fun c => -(c.degree : ℤ)) (fun c => (c.degree : ℤ)) = 0)
    {top : EndOperator} {E : Fin D.arity → EndOperator} (htop : IsCapping J₁ D.top top)
    (hE : ∀ i, (D.chord i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i))
    {σ : ℤˣ} (hσ : D.HasSign top E σ) {N : Phase → Phase}
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) {𝒯 : Set Target} {T : Target}
    (hT : T ∈ 𝒯) (hTJ : EqOn T.acs C.acs punctured) :
    ∃ M : MarkedDisc D.arity 2, M.target = T ∧ M.point = D.puncture ∧ M.map = D.toFun ∧
      M.IsRegular 𝒯 (conormalCone K₀ ∪ fibreCone p₀) N ∧
        M.IsSigned C.target (D.top.radial J₁) top E σ := by
  obtain ⟨n, ρ, f, hf, hframed, hspread, hfr⟩ :=
    D.exists_markedDisc hC hJ₀.1 hJ₁.1 h₀ h₁ hreg hN hT hTJ
  have hind : D.problem.HasIndex 2 := by
    convert D.hasIndex hC hJ₀.1 hJ₁.1 h₀ h₁ using 1
    linarith
  obtain rfl : n = 2 := by exact_mod_cast hind.eq_of_isFramedBy hframed
  have hsym : C.target.symmetries D.puncture D.toFun 2 =
      ![C.target.scalingField D.puncture D.toFun,
        C.target.translationField D.puncture D.toFun] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨⟨T, D.puncture, D.toFun, ρ, f⟩, rfl, rfl, rfl, ⟨hspread, hfr⟩, hTJ, hf, hind,
    C.hasEnds hC h₀ h₁ D.isDisc htop hE,
    (hspread.read_eq _ hTJ D.isDisc.fibre_ne_zero).symm ▸ hframed,
    fun i => hsym ▸ (D.isSolution_symmetryFields hC hJ₀.1 hJ₁.1 h₀.notMem).1 i, hsym ▸ hσ⟩

end KnotContact

end
