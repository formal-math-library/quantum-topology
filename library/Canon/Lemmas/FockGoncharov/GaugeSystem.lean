/-
Framed local systems with transport given by a gauge, and dual systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.FockGoncharov.DualFlag

/-!
# Gauge systems and dual systems

## Main definitions and statements

* `FockGoncharov.gaugeSystem η Φ`: the transport from `x` to `y` is `η y (η x)⁻¹`, the flag of
  the marked point `p` at `z` is `η z • Φ p`.
* `FockGoncharov.dualSystem L`, `FockGoncharov.isDualSystem_dualSystem`.
-/

open CategoryTheory Filter Topology
open scoped MatrixGroups

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- The constant flags `Φ` seen through the change of trivialisation `η`. -/
def gaugeSystem (η : ↥((P : Set M)ᶜ) → PGL(m, K)) (Φ : P → Flag K m) :
    FramedLocalSystem K m P where
  localSystem :=
    { obj := fun _ => SingleObj.star _
      map := fun {x y} _ => η y.as * (η x.as)⁻¹
      map_id := fun x => by rw [mul_inv_cancel, SingleObj.id_as_one]
      map_comp := fun {x y z} _ _ => by
        show (η z.as * (η x.as)⁻¹ : PGL(m, K)) = η z.as * (η y.as)⁻¹ * (η y.as * (η x.as)⁻¹)
        group }
  flag p z := η z • Φ p
  flag_flat p := ⟨Set.univ, univ_mem, fun x y γ _ => by
    show η y • Φ p = (η y * (η x)⁻¹) • (η x • Φ p)
    rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one]⟩

theorem transport_gaugeSystem (η : ↥((P : Set M)ᶜ) → PGL(m, K)) (Φ : P → Flag K m)
    {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport (gaugeSystem η Φ).localSystem γ = η y * (η x)⁻¹ :=
  rfl

/-- The dual of a framed local system. -/
noncomputable def dualSystem (L : FramedLocalSystem K m P) : FramedLocalSystem K m P where
  localSystem := L.localSystem ⋙
    { obj := fun _ => SingleObj.star _
      map := fun g => contragredient g
      map_id := fun _ => map_one contragredient
      map_comp := fun {X Y Z} f g =>
        map_mul contragredient (show PGL(m, K) from g) (show PGL(m, K) from f) }
  flag p z := (existsUnique_isDualFlag (L.flag p z)).exists.choose
  flag_flat p := by
    obtain ⟨U, hU, hflat⟩ := L.flag_flat p
    refine ⟨U, hU, fun x y γ hγ => IsDualFlag.unique
      (existsUnique_isDualFlag (L.flag p y)).exists.choose_spec ?_⟩
    conv in L.flag p y => rw [hflat x y γ hγ]
    exact (existsUnique_isDualFlag (L.flag p x)).exists.choose_spec.smul _

/-- Every framed local system has a dual. -/
theorem isDualSystem_dualSystem (L : FramedLocalSystem K m P) : IsDualSystem L (dualSystem L) :=
  ⟨fun _ _ _ => rfl, fun _ => Eventually.of_forall fun _ =>
    (existsUnique_isDualFlag _).exists.choose_spec⟩

end FockGoncharov
