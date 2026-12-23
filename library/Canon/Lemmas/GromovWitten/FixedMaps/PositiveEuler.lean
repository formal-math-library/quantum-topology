/-
The Euler class of a torus bundle in the orientation that the circle gives.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.RealEuler

/-!
# The Euler class in the positive orientation

A real vector bundle on which the circle acts without fixed vectors has an orientation in which the
circle turns every plane in the positive sense.  So it has an Euler class that needs no choice.

## Main definition

* `GromovWitten.FixedMaps.TorusBundle.positiveEulerClass`

## Main results

* `GromovWitten.FixedMaps.TorusBundle.HasRealFibres.positiveEulerClass_eq`: the real fibres
  determine this class.
* `GromovWitten.FixedMaps.TorusBundle.HasRealFibres.moving_prod`: the moving part of a direct sum.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps.TorusBundle

section

variable {V : Type} {g n : V → ℕ} (B B' : TorusBundle g n) (hg : ∀ v, 2 < 2 * g v + n v)

/-- The Euler class of the **real bundle with an action of the circle** that underlies the torus
bundle `B`, in the orientation in which the circle turns every plane in the positive sense. -/
def positiveEulerClass : evenRing (∀ v, StableNodalCurve.Moduli (g v) (n v)) :=
  (-1 : ℂ) ^ B.negativeRank • B.eulerClass hg

theorem positiveEulerClass_mul_inverse : B.positiveEulerClass hg *
    Ring.inverse (B'.positiveEulerClass hg) = (-1 : ℂ) ^ (B.negativeRank + B'.negativeRank) •
      (B.eulerClass hg * Ring.inverse (B'.eulerClass hg)) := by
  have h (k : ℕ) (x : evenRing (∀ v, StableNodalCurve.Moduli (g v) (n v))) :
      Ring.inverse ((-1 : ℂ) ^ k • x) = (-1 : ℂ) ^ k • Ring.inverse x := by
    obtain hk | hk := Nat.even_or_odd k
    · rw [hk.neg_one_pow, one_smul, one_smul]
    · rw [hk.neg_one_pow, neg_one_smul, neg_one_smul]
      by_cases hx : IsUnit x
      · obtain ⟨u, rfl⟩ := hx
        rw [← Units.val_neg, Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]
      · rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ (mt (IsUnit.neg_iff _).1 hx),
          neg_zero]
  rw [positiveEulerClass, positiveEulerClass, h, smul_mul_smul_comm, pow_add]

end

namespace HasRealFibres

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {E F : NaturalRealRepresentation Γ m}
  {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}

/-- The moving part of a direct sum. -/
theorem moving_prod (hB : B.HasRealFibres E.moving)
    (hB' : B'.HasRealFibres F.moving) : (B.sum B').HasRealFibres (E.prod F).moving :=
  (hB.sum hB').congr (fun _ =>
    { toFun := fun x => (⟨x.1.1, x.2.imp' Prod.fst fun _ => congrArg Prod.fst⟩,
        ⟨x.1.2, x.2.imp' Prod.snd fun _ => congrArg Prod.snd⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(x.1.1, x.2.1), (x.1.2.choose, x.2.2.choose),
        Prod.ext x.1.2.choose_spec x.2.2.choose_spec⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => .rfl

/-- The circle fixes no vector but `0` if no weight is `0`. -/
theorem injective_generator (hB : B.HasRealFibres E) (hw : ∀ i, B.weight i ≠ 0)
    (A : AssembledMap Γ m) : Function.Injective (E.generator A) := by
  obtain ⟨-, ε, h1, -, -⟩ := hB
  refine (injective_iff_map_eq_zero _).2 fun x hx => (ε A).map_eq_zero_iff.1 (funext fun i => ?_)
  have h2 := congrFun (h1 A x) i
  rw [hx, map_zero] at h2
  exact (smul_eq_zero.1 ((smul_eq_zero.1 h2.symm).resolve_left Complex.I_ne_zero)).resolve_left
    (hw i)

/-- **The Euler class in the positive orientation** is determined by the real fibres. -/
theorem positiveEulerClass_eq [Nonempty (AssembledMap Γ m)] (hB : B.HasRealFibres E)
    (hB' : B'.HasRealFibres E) (hw : ∀ i, B'.weight i ≠ 0)
    (hg : ∀ v, 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ m v) :
    B.positiveEulerClass hg = B'.positiveEulerClass hg :=
  eulerClass_eq (hB'.injective_generator hw) hg hB hB'

end HasRealFibres

end GromovWitten.FixedMaps.TorusBundle
