/-
Representations of the multiplicative group on which it acts by a power of the scalars.
-/
import Canon.Lemmas.Links2.GroupFunctor.Weight
import Canon.Published2.GroupFunctor.Rep

/-!
# Actions of the multiplicative group by scalars

A representation of the multiplicative group has at most one weight `m` such that every point `t`
acts as the scalar `t ^ m`.

* `Published2.GroupFunctor.power k n`: the `n`-th power, an endomorphism of the multiplicative
  group.
* `Published2.GroupFunctor.weight_eq_of_iso`: if the line of weight `n` is isomorphic to a
  representation on which `t` acts as `t ^ m`, then `m = n`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor

variable (k : Type u) [CommRing k]

/-- The endomorphism `t ↦ t ^ n` of the multiplicative group. -/
def power (n : ℤ) : unitsFunctor k ⟶ unitsFunctor k where
  app R := GrpCat.ofHom (zpowGroupHom (α := Rˣ) n)
  naturality R _ φ := GrpCat.hom_ext (MonoidHom.ext fun (t : Rˣ) =>
    (map_zpow (Units.map φ.hom.toRingHom.toMonoidHom) t n).symm)

variable {k}

/-- A point `t` acts on the line of weight `n` as the scalar `t ^ n`. -/
theorem act_weight (n : ℤ) (R : CommAlgCat.{u} k) (t : Rˣ) (x : R ⊗[k] k) :
    (⟨k, weight k n⟩ : Rep (unitsFunctor k)).act R t x = ((t ^ n : Rˣ) : R) • x := rfl

/-- If a representation on which every point `t` acts as the scalar `t ^ m` is isomorphic to the
line of weight `n`, then `m = n`. -/
theorem weight_eq_of_iso [Nontrivial k] {m n : ℤ} (V : Rep (unitsFunctor k))
    (h : ∀ (R : CommAlgCat.{u} k) (t : Rˣ) (x : R ⊗[k] V), V.act R t x = ((t ^ m : Rˣ) : R) • x)
    (e : V ≅ ⟨k, weight k n⟩) : m = n := by
  by_contra hmn
  have hf : ∀ f : k →ₗ[k] V, Rep.Hom.toLinearMap e.hom ∘ₗ f = 0 := fun f =>
    eq_zero_of_weightHom_comp k hmn _ fun R t => LinearMap.ext fun x => by
      have h' := LinearMap.congr_fun (e.hom.2 R t) (f.baseChange R x)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h, map_smul] at h'
      rw [LinearMap.comp_apply, LinearMap.comp_apply, weightHom_apply, weightHom_apply, map_smul,
        LinearMap.baseChange_comp, LinearMap.comp_apply]
      exact h'
  have h1 := LinearMap.congr_fun (hf (Rep.Hom.toLinearMap e.inv)) 1
  exact one_ne_zero ((LinearMap.congr_fun (congrArg Rep.Hom.toLinearMap e.inv_hom_id)
    (1 : k)).symm.trans h1)

end Published2.GroupFunctor
