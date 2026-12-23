/-
Discs with two positive ends for a scaled target.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ScaledDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Affine

/-!
# Discs with two positive ends for scaled targets

The discs of a limit are discs for limits of scaled targets.  Where such a limit is a scaling of the
target of a kind of discs they are, after a scaling, discs of this kind.

## Main results

* `KnotContact.DiscKind.IsRealisedDouble.exists_disc_of_isSame`: discs for a scaled target are discs
  of the kind.
* `KnotContact.DiscKind.IsRealisedDouble.exists_disc_hasArcs`: with their words.
-/

open Set UpperHalfPlane
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T' : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ} {b : Fin k → ℝ} {b' : ℝ}
  {w : ℂ → Phase}

namespace Compactness

section

variable {c c' : ι} {e : Fin k → ι}

/-- Discs with two positive ends may be scaled. -/
theorem IsDoubleDisc.scaleFibre (hw : IsDoubleDisc K p T L R V b b' c e c' w)
    (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {r : ℝ} (hr : 0 < r) :
    IsDoubleDisc K p (T.scale r⁻¹) L R V b b' c e c' fun z => scaleFibre r (w z) := by
  obtain ⟨h1, h2, h3⟩ := hw
  have h4 := h2.comp_affine h hT one_pos 0 hr
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_add, sub_zero, div_one] at h4
  exact ⟨h1, h4, h3.action_neg, h3.action_pos,
    fun s hs hs' => (isLagrangianCone_fibreCone p).scale_mem _ (h3.right s hs hs') r hr,
    fun s hs hs' => (isLagrangianCone_conormalCone K).scale_mem _ (h3.left s hs hs') r hr⟩

/-- Targets that agree have the same discs with two positive ends. -/
theorem Target.IsSame.isDoubleDisc (h : T.IsSame T')
    (hw : IsDoubleDisc K p T L R V b b' c e c' w) : IsDoubleDisc K p T' L R V b b' c e c' w :=
  ⟨hw.1, h.isEndDisc hw.2.1, hw.2.2⟩

end

end Compactness

namespace DiscKind.IsRealisedDouble

variable {F : ι → S.FramedChord} {flip : ι → ι} {X Y : Type} {𝒟 : DiscKind (X × X) Y}
  {second : 𝒟.Disc → ℝ} {back : HalfMap → HalfMap} {x : X → ι} {y : Y → ι} {a : X × X}
  {c : Fin k → Y}

/-- **Discs for a scaled target** are discs of the kind after a scaling. -/
theorem exists_disc_of_isSame (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y)
    (h : IsSetting 𝒯 L R V) (hT' : T' ∈ 𝒯) {r : ℝ} (hr : 0 < r) (hT : T'.IsSame (T.scale r))
    (hw : IsDoubleDisc K p T' L R V b b' (x a.1) (fun i => y (c i)) (flip (x a.2)) w) :
    ∃ D, 𝒟.top D = a ∧
      (⟨𝒟.arity D, 𝒟.puncture D, 𝒟.chord D⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ ∧
        second D = b' ∧ ∀ z : ℍ, back (𝒟.map D) z = scaleFibre r (w z) := by
  refine h𝒟.exists_disc (Target.IsSame.isDoubleDisc ?_ (hw.scaleFibre h hT' hr))
  simpa [Target.scale_scale, hr.ne', Target.scale_one] using hT.scale (inv_ne_zero hr.ne')

/-- **Discs for a scaled target** are discs of the kind after a scaling, with the same word. -/
theorem exists_disc_hasArcs (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y)
    (h : IsSetting 𝒯 L R V) (hT' : T' ∈ 𝒯) {r : ℝ} (hr : 0 < r) (hT : T'.IsSame (T.scale r))
    (hw : IsDoubleDisc K p T' L R V b b' (x a.1) (fun i => y (c i)) (flip (x a.2)) w)
    {A : Fin (k + 1 + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses w (Fin.snoc b b' : Fin (k + 1) → ℝ)
      (fun i => F ((Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k + 1) → ι) i)) (F (x a.1))
      A) :
    ∃ D, 𝒟.top D = a ∧
      (⟨𝒟.arity D, 𝒟.puncture D, 𝒟.chord D⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ ∧
        second D = b' ∧ (∀ z : ℍ, back (𝒟.map D) z = scaleFibre r (w z)) ∧
          ∃ β, 𝒟.HasArcs D β 0 ∧ alternatingWord β (𝒟.chord D) =
            alternatingWord (fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) c := by
  obtain ⟨D, rfl, hD, rfl, hDw⟩ := h𝒟.exists_disc_of_isSame h hT' hr hT hw
  refine ⟨D, rfl, hD, rfl, hDw, ?_⟩
  obtain ⟨rfl, hD⟩ := Sigma.mk.inj hD.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hD)
  obtain ⟨u, hu, hu', harcs⟩ := h𝒟.exists_isDoubleDisc D
  refine ⟨_, (harcs _ _).2 ⟨A, ?_, rfl, rfl⟩, rfl⟩
  have h1 := (LinkCoordinates.hasClasses_affine (s := 0) one_pos hr).2 hA
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_add, sub_zero, div_one] at h1
  exact h1.congr fun z hz hz' => (hw.scaleFibre h hT' hr).2.1.eq_of_eq hu'.2.1
    (fun z => (hDw z).symm.trans (hu z)) hz hz'

end DiscKind.IsRealisedDouble

end KnotContact
