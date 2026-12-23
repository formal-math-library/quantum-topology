/-
The signs of strips without added unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.IndependentSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CylinderSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.DroppedSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialEnds

/-!
# Signs of strips

The linearised equation of a disc has added unknowns, which move its punctures, and the symmetries
of the disc are solutions.  A strip has one puncture.  Scaling and translation move it in all
directions, so that these unknowns and these solutions cancel: the strip has the sign of the
equation without added unknowns, which has no solutions.

## Main definitions

* `KnotContact.DiscProblem.bare`: a linear problem without its added unknowns.

## Main results

* `KnotContact.Cobordism.Disc.IsStrip.hasSign_bare`: the sign of a strip of a cobordism.
-/

noncomputable section

namespace KnotContact

/-- The problem without its added unknowns. -/
abbrev DiscProblem.bare (P : DiscProblem) : DiscProblem :=
  { P with
    unknowns := 0
    image := Fin.elim0 }

/-- **The sign of a strip** of a cobordism is that of its linearised equation without added
unknowns, which has no solutions. -/
theorem Cobordism.Disc.IsStrip.hasSign_bare {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {D : C.Disc}
    {a : LinkChord K₁ p₁} {b : LinkChord K₀ p₀} (hD : D.IsStrip a b) (hC : C.IsShort)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    {top E : EndOperator} (htop : IsCapping J₁ a top) (hE : IsCapping J₀ b E) {σ : ℤˣ}
    (hσ : D.HasSign top (fun _ => E) σ) :
    D.problem.bare.HasIndex 0 ∧ D.problem.bare.HasEnds top (fun _ => E) ∧
      D.problem.bare.IsRegular ∧
        ∀ Q : Fin 0 → (ℂ → Vec) → ℝ, D.problem.bare.HasSign top (fun _ => E) Q σ := by
  have hJ₀ : IsCylindrical J₀ := hE.2.1.1
  have hJ₁ : IsCylindrical J₁ := htop.2.1.1
  have h1 := D.hasIndex hC hJ₀ hJ₁ h₀ h₁
  have h2 := (D.isSolution_symmetryFields hC hJ₀ hJ₁ h₀.notMem).1
  have h3 := D.hasEndSpeeds hC hJ₀ hJ₁ h₀.notMem
  obtain ⟨k, x, u, a', ch, hu⟩ := D
  obtain ⟨rfl, rfl, hch⟩ := hD
  obtain rfl : ch = fun _ => .inl b := funext hch
  have hsym : ![C.target.scalingField x u, C.target.translationField x u] =
      C.target.symmetries x u 2 := by
    funext i
    fin_cases i <;> rfl
  change C.target.HasSign x u _ ![C.target.scalingField x u, C.target.translationField x u] _ _ _
    at hσ
  rw [hsym] at hσ
  have h4 (φ : Fin 0 → ℂ → Vec) (h : let P : DiscProblem :=
        { C.target.problem x u (a'.radial J₁) with
          unknowns := 0
          image := φ }
      P.HasEnds top (fun _ => E) ∧ P.IsFramedBy (Fin.elim0 : Fin 0 → (ℂ → Vec) → ℝ) ∧
        P.HasSign top (fun _ => E) (Fin.elim0 : Fin 0 → (ℂ → Vec) → ℝ) (1 * σ)) :
      (C.target.problem x u (a'.radial J₁)).bare.HasEnds top (fun _ => E) ∧
        (C.target.problem x u (a'.radial J₁)).bare.IsFramedBy
          (Fin.elim0 : Fin 0 → (ℂ → Vec) → ℝ) ∧
        (C.target.problem x u (a'.radial J₁)).bare.HasSign top (fun _ => E)
          (Fin.elim0 : Fin 0 → (ℂ → Vec) → ℝ) σ := by
    rwa [Subsingleton.elim φ Fin.elim0, one_mul] at h
  obtain ⟨h5, h6, h7⟩ := h4 _ (hσ.dropEnd_two (k := 0) (d := 0) (e := Fin.elim0) (M := 1) (τ := 1)
    hu (C.isComplex_target hC) h3 (hsym ▸ h2) h1 (htop.isCap h₁) (fun i => hE.isCap h₀)
    (C.hasEnds hC h₀ h₁ hu htop fun i => hE) ⟨1, one_pos, fun j => j.elim0⟩ (fun j => j.elim0)
    (fun j => j.elim0) (by simp) (fun j => j.elim0)
    (by simpa [LinkChord.growth] using div_pos b.length_pos Real.pi_pos))
  obtain ⟨i, hi⟩ := h1.exists_of_image (ψ := Fin.elim0) fun j => j.elim0
  obtain rfl : i = 0 := (hi.eq_of_isFramedBy h6).symm
  exact ⟨hi, h5, h6.isRegular, fun Q => Subsingleton.elim Fin.elim0 Q ▸ h7⟩

end KnotContact

end
