/-
The value of a Kirby tangle is invariant under pushes.
-/
import Canon.Lemmas.Kirby.DiskValue.RowValue
import Canon.Lemmas.Kirby.DiskValue.Shift
import Canon.Lemmas.Kirby.EmbeddedTangle.PushPosition

/-!
# The value of a Kirby tangle

Every Kirby tangle has a value, and an arc that is pushed through a disk does not change it.

## Main results

* `Kirby.CubeTangle.exists_hasArrow`: every Kirby tangle has a value.
* `Kirby.CubeTangle.IsPush.exists_hasArrow`: pushes do not change the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyValue

universe w

noncomputable section

namespace Kirby

open DiskValue

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {X Y : Finset ℝ} {K K' : CubeTangle X Y}

/-- The value of a tangle that is a ribbon diagram. -/
theorem DiskValue.IsRinged.hasArrow {a c : ℕ} {T : FramedTangleB a c} {𝒟 : Set (Set (ℝ × ℝ × ℝ))}
    {A B : Boundary E.Obj} {D R : Diagram A B} (hR : IsRinged D R ((toCube '' ·) '' 𝒟))
    (hD : framedPoints D.figure = pushPair toCube '' halfPlanes T) (hA : A.IsCentred)
    (hB : B.IsCentred) : HasArrow E T 𝒟
      (Arrow.mk (R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB)) :=
  ⟨fun _ p => p, A, B, hA, hB, D, R, .refl _, hD, hR, rfl⟩

namespace CubeTangle

/-- **Every Kirby tangle has a value.** -/
theorem exists_hasArrow (K : CubeTangle X Y) (E : Enlargement.{w} kirbyRings) :
    ∃ f, HasArrow E K.toKirbyTangle.toFramedTangleB K.disks f := by
  obtain ⟨a, c, m, T, H, x, r, h, -, -, Φ, hΦ, -, hp, hd⟩ := K.exists_isInLevels
  rw [K.width_eq, K.height_eq] at hΦ
  obtain ⟨A, B, D, R, hA, hB, hD, hR⟩ := h.exists_isRinged E
  refine ⟨_, .of_image hΦ hp (IsRinged.hasArrow (R := R) ?_ hD hA hB)⟩
  rwa [hd, ← range_comp]

/-- **A push** does not change the value. -/
theorem IsPush.exists_hasArrow (h : K.IsPush K') (E : Enlargement.{w} kirbyRings) :
    ∃ f, HasArrow E K.toKirbyTangle.toFramedTangleB K.disks f ∧
      HasArrow E K'.toKirbyTangle.toFramedTangleB K'.disks f := by
  obtain ⟨a, c, m, T, H, x, r, i, Θ, Θ', hT, ⟨hx, hr⟩, hk, hw, ⟨hΘ, hp, hd⟩, hΘ', hp', hd'⟩ :=
    h.exists_isInLevels
  obtain ⟨A, B, hA, hB, D, R, R', hD, hR, hR', e⟩ := hT.exists_isRinged_shift E
    (Option.some_ne_none i) hx.symm hr.symm (by
      rintro (_ | k) h1 h2
      exacts [absurd rfl h2, hk k fun h3 => h1 (congrArg some h3)]) hw
  refine ⟨_, .of_image hΘ hp (IsRinged.hasArrow (R := R) ?_ hD hA hB), e ▸ .of_image hΘ' hp'
    (IsRinged.hasArrow (R := R') ?_ hD hA hB)⟩
  · rwa [hd, image_image]
  · rwa [hd', image_image]

end CubeTangle

end Kirby

end
