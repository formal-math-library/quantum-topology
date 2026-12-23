/-
The parity of the number of reflections in an element of an extended Coxeter group.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Colouring

/-!
# The reflection sign

The character of an extended right-angled Coxeter group which is trivial on the acting group and
`-1` on every reflection. For a colouring with finitely many colours it is the product of the
parities of the colours.

## Main definitions and results

* `CoxeterExtension.reflectionSign`: the character.
* `CoxeterExtension.reflectionSign_eq_one_of_colour`: it is trivial on the colour kernel.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace CoxeterExtension

variable {G F : Type*} [Group G] [MulAction G F] {D : SimpleGraph F} (hD : IsInvariant G D)

/-- `1` on the acting group and `-1` on every reflection. -/
def reflectionSign : Ext hD →* ℤˣ :=
  lift hD 1 (fun _ => -1) (fun _ => Int.units_mul_self _) (fun _ _ _ => Commute.all _ _)
    fun _ _ => by simp

/-- The value on a reflection. -/
@[simp] theorem reflectionSign_gen (x : F) : reflectionSign hD (gen hD x) = -1 :=
  lift_gen hD _ _ _ _ _ x

/-- The value on the acting group. -/
@[simp] theorem reflectionSign_incl (g : G) : reflectionSign hD (incl hD g) = 1 :=
  lift_incl hD _ _ _ _ _ g

/-- An element in which every colour occurs an even number of times has an even number of
reflections. -/
theorem reflectionSign_eq_one_of_colour {K : Type*} [Finite K] (c : F → K)
    (hc : ∀ (g : G) (x : F), c (g • x) = c x) {z : Ext hD} (hz : z ∈ (colourHom hD c hc).ker) :
    reflectionSign hD z = 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let p : (K → ℤˣ) →* ℤˣ :=
    { toFun := fun v => ∏ k, v k
      map_one' := Finset.prod_const_one
      map_mul' := fun v w => Finset.prod_mul_distrib }
  have h : p.comp (colourHom hD c hc) = reflectionSign hD := hom_ext hD
    (fun x => by simp [p, colourHom]) fun g => by simp [p, colourHom]
  rw [← h, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hz, map_one]

end CoxeterExtension

end
