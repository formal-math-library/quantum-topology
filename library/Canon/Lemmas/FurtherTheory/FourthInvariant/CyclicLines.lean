/-
A lift with a fourth obstruction of order three.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.LineEntry
import Canon.Lemmas.FurtherTheory.FourthInvariant.TwistedLift
import Canon.Lemmas.ModularExtension.SpinModular
import Canon.Lemmas.TensorCat.Picard.InversionExample

/-!
# A fourth obstruction for the lines of `ℤ/3`

The lines of `ℤ/3` are braided by `ζ^(a b)`.  For the two projections `p`, `q` of `(ℤ/3)²` the lines
of degree `carry (p g) (p h) + p g * q h` are a cocycle `z`.  The lift that they twist has the
fourth obstruction `ζ^(-z(g, h) z(l, n))`, which is not its own inverse.

* `FurtherTheory.FourthInvariant.CyclicLines.isFourthObstruction_lift`: the obstruction.
* `FurtherTheory.FourthInvariant.CyclicLines.π_ne_neg`: it is not its own inverse.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant.CyclicLines

open CategoryTheory MonoidalCategory IsCategoricalGroup groupCohomology TensorCat VecG
  InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple subsingleton_single
  subsingleton_tensor

/-- The group `(ℤ/3)²`. -/
abbrev Plane : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- The carry of the sum of two residues. -/
def carry (a b : ZMod 3) : ZMod 3 := if a.val + b.val < 3 then 0 else 1

theorem carry_assoc : ∀ a b c : ZMod 3,
    carry (a + b) c + carry a b = carry a (b + c) + carry b c := by
  decide

/-- The degrees of the lines. -/
def degree (g h : Plane) : ZMod 3 := carry g.toAdd.1 h.toAdd.1 + g.toAdd.1 * h.toAdd.2

theorem degree_assoc {g h l gh hl : Plane} (p : g * h = gh) (q : h * l = hl) :
    degree gh l + degree g h = degree g hl + degree h l := by
  subst p q
  have e := carry_assoc g.toAdd.1 h.toAdd.1 l.toAdd.1
  simp only [degree, toAdd_mul, Prod.fst_add, Prod.snd_add]
  linear_combination e

theorem ofAdd_degree {g h l gh hl : Plane} (p : g * h = gh) (q : h * l = hl) :
    Multiplicative.ofAdd (degree gh l) * Multiplicative.ofAdd (degree g h) =
      Multiplicative.ofAdd (degree g hl) * Multiplicative.ofAdd (degree h l) :=
  congrArg Multiplicative.ofAdd (degree_assoc p q)

/-- The cocycle of lines. -/
def lineCocycle : LineCocycle lines Plane where
  line g h := single ℂ _ (Multiplicative.ofAdd (degree g h))
  isInvertible _ _ := isInvertible_single _ _
  iso p q := lineIso ℂ _ (ofAdd_degree p q)

/-- The phases of the lift. -/
def phase (g h l n : Plane) : ℂˣ := character (-(degree g h * degree l n))

/-- They are a cocycle. -/
theorem exists_unitsOfCocycle₄_eq_phase :
    ∃ z : cocycles (trivialUnitsModule.{0, 0} ℂ Plane) 4, unitsOfCocycle₄ z = phase := by
  have hf (a b c d e : Plane) : phase b c d e / phase (a * b) c d e * phase a (b * c) d e /
      phase a b (c * d) e * phase a b c (d * e) / phase a b c d = 1 := by
    simp only [phase, ← AddChar.map_sub_eq_div, ← AddChar.map_add_eq_mul]
    refine (congrArg character ?_).trans (AddChar.map_zero_eq_one _)
    linear_combination degree d e * degree_assoc (g := a) (h := b) (l := c) rfl rfl +
      degree a b * degree_assoc (g := c) (h := d) (l := e) rfl rfl
  have hd : inhomogeneousCochains.d (trivialUnitsModule.{0, 0} ℂ Plane) 4
      (trivialUnitsCochain₄ phase) = 0 := funext fun v => by
    rw [d_trivialUnitsCochain₄, hf]
    rfl
  refine ⟨cocyclesMk (trivialUnitsCochain₄ phase) hd, funext fun g => funext fun h =>
    funext fun l => funext fun n => ?_⟩
  rw [unitsOfCocycle₄, iCocycles_mk]
  rfl

variable {z : cocycles (trivialUnitsModule.{0, 0} ℂ Plane) 4}

/-- **The fourth obstruction of the lift** is the class of its phases. -/
theorem isFourthObstruction_lift (hz : unitsOfCocycle₄ z = phase) :
    IsFourthObstruction.{0, 0, 1, 0} lineCocycle.lift (π _ 4 z) := by
  refine lineCocycle.isFourthObstruction_lift ⟨lines_isFusion, lines_hasTrivialMugerCenter⟩ z ?_
  intro g h l n gh hl ln ghl hln p₁ p₂ p₃ p₄ p₅ p₆ p₇
  refine lineIso_pentagon (fun _ _ _ => rfl) (ofAdd_degree p₄ p₃) (ofAdd_degree p₁ p₇)
    (ofAdd_degree p₁ p₂) (ofAdd_degree p₅ p₆) (ofAdd_degree p₂ p₃) fun i j => ?_
  have hz' := congrFun (congrFun (congrFun (congrFun hz g) h) l) n
  refine Eq.trans ?_ (congrArg Units.val hz').symm
  exact hasEntry_mono (r := (phase g h l n : ℂ))
    (he := (degPreserving_prodComm (single ℂ _ (Multiplicative.ofAdd (degree g h)))
      (single ℂ _ (Multiplicative.ofAdd (degree l n)))).symm)
    (fun _ => congrArg Units.val (AddChar.map_neg_eq_inv _ _).symm) i j

/-- **The obstruction is not its own inverse**: the values of its double along a cycle have a
product that is not trivial. -/
theorem π_ne_neg (hz : unitsOfCocycle₄ z = phase) :
    π (trivialUnitsModule.{0, 0} ℂ Plane) 4 z ≠ -π _ 4 z := fun h₀ => by
  have h₁ : π (trivialUnitsModule.{0, 0} ℂ Plane) 4 (z + z) = 0 := by
    rw [map_add]
    exact add_eq_zero_iff_eq_neg.2 h₀
  obtain ⟨γ, hγ⟩ := (π_eq_zero_iff_exists_units _).1 h₁
  let v (g h l n : Plane) : ZMod 3 := degree g h * degree l n
  have hv (g h l n : Plane) : unitsOfCocycle₄ (z + z) g h l n = character (v g h l n) := by
    have h₂ : unitsOfCocycle₄ (z + z) g h l n =
        unitsOfCocycle₄ z g h l n * unitsOfCocycle₄ z g h l n := by
      simp only [unitsOfCocycle₄, map_add]
      rfl
    rw [h₂, hz, phase, ← AddChar.map_add_eq_mul]
    refine congrArg character ?_
    have h₃ : ∀ x : ZMod 3, -x + -x = x := by decide
    exact h₃ _
  let o : Plane := 1
  let b : Plane := Multiplicative.ofAdd (1, 0)
  let c : Plane := Multiplicative.ofAdd (2, 0)
  let a : Plane := Multiplicative.ofAdd (0, 1)
  let ab : Plane := Multiplicative.ofAdd (1, 1)
  let ac : Plane := Multiplicative.ofAdd (2, 1)
  have e₁ : b * b = c := by decide
  have e₂ : b * c = o := by decide
  have e₃ : c * b = o := by decide
  have e₄ : a * b = ab := by decide
  have e₅ : b * a = ab := by decide
  have e₆ : a * c = ac := by decide
  have e₇ : c * a = ac := by decide
  have e₈ : o * b = b := by decide
  have e₉ : b * o = b := by decide
  have e₁₀ : o * a = a := by decide
  have e₁₁ : a * o = a := by decide
  have key (g h l n : Plane) : Additive.ofMul (character (v g h l n)) =
      Additive.ofMul (γ h l n * γ g (h * l) n * γ g h l) -
        Additive.ofMul (γ g h (l * n) * γ (g * h) l n) := by
    rw [← hγ, ← hv, ofMul_mul (unitsOfCocycle₄ (z + z) g h l n), add_sub_cancel_right]
  let s (x : Plane) : Additive ℂˣ :=
    Additive.ofMul (character (v a b x b)) - Additive.ofMul (character (v b a x b)) +
      Additive.ofMul (character (v b x a b)) - Additive.ofMul (character (v b x b a))
  have sum : s o + s b + s c = 0 := by
    simp only [s, key, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, ofMul_mul]
    abel
  have hs (x : Plane) :
      s x = Additive.ofMul (character (v a b x b - v b a x b + v b x a b - v b x b a)) := by
    simp only [s, AddChar.map_sub_eq_div, AddChar.map_add_eq_mul, ofMul_div, ofMul_mul]
  rw [hs, hs, hs, ← ofMul_mul, ← ofMul_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    at sum
  have h₂ : character 1 = 1 := Additive.ofMul.injective sum
  rw [character, AddChar.zmodChar_apply] at h₂
  exact isPrimitiveRoot_root.ne_one (by decide) ((pow_one _).symm.trans h₂)

end FurtherTheory.FourthInvariant.CyclicLines

end
