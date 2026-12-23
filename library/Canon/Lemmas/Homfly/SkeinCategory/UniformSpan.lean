/-
Braids span the tangles uniformly in a family of specialisations of the parameters.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Mathlib.Algebra.Module.Pi
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Spanning, uniformly in a family of specialisations

Let `φ i : R → K` be specialisations of the parameters and, for each `i`, `F i` a braided functor
on framed tangles to a `K`-linear braided category with the three skein relations at `φ i`.  Then
one combination of braids with coefficients in `R` has, for all `i`, the same image as a given
tangle between upward points: this is the spanning theorem in the product of the categories, made
`R`-linear by the specialisations.

## Main results

* `Homfly.exists_uniform_combination`: the common combination.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB

universe w w' v u t

noncomputable section

namespace Homfly

/-- **One combination of braids for all the specialisations.** -/
theorem exists_uniform_combination {R : Type w} [CommRing R] {K : Type w'} [CommRing K]
    {ι : Type t} (φ : ι → R →+* K) {C : ι → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear K (C i)] [∀ i, MonoidalCategory (C i)]
    [∀ i, BraidedCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
    [∀ i, MonoidalLinear K (C i)] (F : ∀ i, FT ⥤ C i) [∀ i, (F i).Braided] {x v : Rˣ} {z δ : R}
    (hcross : ∀ i, φ i (↑x⁻¹ : R) • (F i).map (β_ (FT.of [false]) (FT.of [false])).hom -
      φ i (x : R) • (F i).map (β_ (FT.of [false]) (FT.of [false])).inv =
        φ i z • 𝟙 ((F i).obj (FT.of [false] ⊗ FT.of [false])))
    (hkink : ∀ i, (F i).map (FT.twist.hom.app (FT.of [false])) =
      φ i ((x : R) * (↑v⁻¹ : R)) • 𝟙 ((F i).obj (FT.of [false])))
    (hcirc : ∀ i, (F i).map Homfly.circle = φ i δ • 𝟙 ((F i).obj (FT.of [])))
    (n : ℕ) (T : tensorPow (FT.of [false]) n ⟶ tensorPow (FT.of [false]) n) :
    ∃ c : Braid.BraidGroup n →₀ R, ∀ i,
      (F i).map T = c.sum fun b r => φ i r • (F i).map (rep (FT.of [false]) n b).hom := by
  let _ : ∀ i, Linear R (C i) := fun i =>
    { homModule := fun X Y => Module.compHom (X ⟶ Y) (φ i)
      smul_comp := fun X Y Z r f g => Linear.smul_comp X Y Z (φ i r) f g
      comp_smul := fun X Y Z f r g => Linear.comp_smul X Y Z f (φ i r) g }
  let _ : Preadditive (∀ i, C i) :=
    { homGroup := fun X Y => inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
      add_comp := fun _ _ _ _ _ _ => funext fun _ => Preadditive.add_comp _ _ _ _ _ _
      comp_add := fun _ _ _ _ _ _ => funext fun _ => Preadditive.comp_add _ _ _ _ _ _ }
  let _ : Linear R (∀ i, C i) :=
    { homModule := fun X Y => inferInstanceAs (Module R (∀ i, X i ⟶ Y i))
      smul_comp := fun _ _ _ _ _ _ => funext fun _ => Linear.smul_comp _ _ _ _ _ _
      comp_smul := fun _ _ _ _ _ _ => funext fun _ => Linear.comp_smul _ _ _ _ _ _ }
  have : MonoidalPreadditive (∀ i, C i) :=
    { whiskerLeft_zero := funext fun _ => MonoidalPreadditive.whiskerLeft_zero
      zero_whiskerRight := funext fun _ => MonoidalPreadditive.zero_whiskerRight
      whiskerLeft_add := fun _ _ => funext fun _ => MonoidalPreadditive.whiskerLeft_add _ _
      add_whiskerRight := fun _ _ => funext fun _ => MonoidalPreadditive.add_whiskerRight _ _ }
  have : MonoidalLinear R (∀ i, C i) :=
    { whiskerLeft_smul := fun _ _ _ _ _ => funext fun i =>
        MonoidalLinear.whiskerLeft_smul (R := K) _ _ _
      smul_whiskerRight := fun _ _ _ _ _ => funext fun i =>
        MonoidalLinear.smul_whiskerRight (R := K) _ _ _ }
  have h := map_mem_span_braid (Functor.pi' F) (x := x) (v := v) (z := z) (d := δ)
    (funext fun i => hcross i) (funext fun i => hkink i) (funext fun i => hcirc i) n T
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  refine ⟨c, fun i => ?_⟩
  have h' := congrFun hc.symm i
  rw [Finsupp.sum, Finset.sum_apply] at h'
  exact h'

end Homfly

end
