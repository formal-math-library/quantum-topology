/-
Crossings of an algebra with itself are distributive laws.
-/
import Canon.Other.Proofs.Lemmas.Category.Pattern.CrossingProduct
import Canon.Published3.Category.DistributiveLaw

/-!
# Crossings of an algebra are distributive laws

A proof in the library takes crossings of an algebra with itself (`Canon.IsMonCrossing`). They are
the official distributive laws (`Published3.IsDistributiveLaw`) of the algebra over itself, and the
families of crossings with the braid relation are the compatible families of such laws.

## Main results

* `Published3.Links.DistributiveLaws.isDistributiveLaw_iff`: the crossings.
* `Published3.Links.DistributiveLaws.isDistributiveFamily_iff`: the families of crossings.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.DistributiveLaws

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : Mon C)

/-- **A crossing of an algebra with itself** is a distributive law of the algebra over itself. -/
theorem isDistributiveLaw_iff (c : F.X ⊗ F.X ⟶ F.X ⊗ F.X) :
    IsDistributiveLaw F.X F.X c ↔ Canon.IsMonCrossing F c :=
  ⟨fun h => ⟨h.one_right, h.one_left, h.mul_right, h.mul_left⟩,
    fun h => ⟨h.one_right, h.one_left, h.mul_right, h.mul_left⟩⟩

/-- **A family of crossings** is a compatible family of distributive laws between copies of the
algebra. -/
theorem isDistributiveFamily_iff {n : ℕ} (c : Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)) :
    IsDistributiveFamily (fun _ : Fin n => F.X) (fun i j _ => c i j) ↔
      Canon.CrossingProduct.IsCrossingFamily F c :=
  ⟨fun h => ⟨fun i j hij => (isDistributiveLaw_iff F _).1 (h.isDistributiveLaw i j hij),
      fun i j k hij hjk => (h.braid i j k hij hjk).symm⟩,
    fun h => ⟨fun i j hij => (isDistributiveLaw_iff F _).2 (h.isMonCrossing i j hij),
      fun i j k hij hjk => (h.braid i j k hij hjk).symm⟩⟩

end Published3.Links.DistributiveLaws
