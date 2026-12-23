/-
Cocycles and homomorphisms of fundamental groups.
-/
import Canon.Lemmas.FundamentalGroup.CocycleOfLoops

/-!
# Cocycles and homomorphisms

A homomorphism of the fundamental group of a path connected set gives a cocycle on the paths of
the set, which takes on a loop at the base point the inverse of the value on its class; a
multiplicative homotopy invariant function on all paths gives a homomorphism of the fundamental
group of the space in the same way.

## Main results

* `VanKampen.exists_isCocycleOn_of_hom`
* `VanKampen.exists_monoidHom_of_mul`
-/

open Set
open Path.Homotopic.Quotient renaming mk → qmk

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- **The cocycle of a homomorphism.** -/
theorem exists_isCocycleOn_of_hom {U : Set X} (hU : IsPathConnected U) {x : X} (hx : x ∈ U)
    (φ : FundamentalGroup U ⟨x, hx⟩ →* H) :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn U Φ ∧ ∀ (l : Path x x) (hl : ∀ t, l t ∈ U),
      Φ _ _ l = (φ (FundamentalGroup.fromPath (qmk (l.subtypeMk hl))))⁻¹ := by
  classical
  let F : Path x x → H := fun l => if hl : ∀ t, l t ∈ U then
    (φ (FundamentalGroup.fromPath (qmk (l.subtypeMk hl))))⁻¹ else 1
  obtain ⟨Φ, hΦ, hF⟩ := exists_isCocycleOn_of_loops hx (hU.joinedIn x hx) F
    (fun q r hq hr => by
      simp only [F, dif_pos hq, dif_pos hr, dif_pos (Path.trans_mem hq hr), ← mul_inv_rev,
        ← map_mul]
      rw [Path.subtypeMk_trans q r hq hr, Path.Homotopic.Quotient.mk_trans]
      rfl)
    fun q r hq hr h => by
      simp only [F, dif_pos hq, dif_pos hr]
      exact congrArg (fun c => (φ (FundamentalGroup.fromPath c))⁻¹)
        (Path.Homotopic.Quotient.eq.2 h)
  exact ⟨Φ, hΦ, fun l hl => (hF l hl).trans (dif_pos hl)⟩

/-- **The homomorphism of a function on all paths.** -/
theorem exists_monoidHom_of_mul (Ψ : ∀ a b : X, Path a b → H)
    (hm : ∀ {a b c : X} (p : Path a b) (q : Path b c), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hh : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q) (x : X) :
    ∃ F : FundamentalGroup X x →* H,
      ∀ l : Path x x, F (FundamentalGroup.fromPath (qmk l)) = (Ψ _ _ l)⁻¹ := by
  let f : FundamentalGroup X x → H := fun γ => Quotient.liftOn γ
    (fun l : Path x x => (Ψ _ _ l)⁻¹) fun l l' hl => congrArg Inv.inv (hh l l' hl)
  refine ⟨MonoidHom.mk' f fun γ γ' => ?_, fun l => rfl⟩
  induction γ using Quotient.inductionOn with | _ l =>
  induction γ' using Quotient.inductionOn with | _ l' =>
  change (Ψ _ _ (l'.trans l))⁻¹ = (Ψ _ _ l)⁻¹ * (Ψ _ _ l')⁻¹
  rw [hm l' l, mul_inv_rev]

end VanKampen
