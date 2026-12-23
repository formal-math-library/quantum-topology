/-
Composites of products of divided powers in the target of a 2-functor.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Lemmas.FoamCategories.PresentedFunctor.IdempotentLift
import Canon.Lemmas.KacMoody.CanonicalObjects
import Canon.Lemmas.KacMoody.DividedPowerClasses

/-!
# Composites in the completed target

* `FoamCat.completedFunctorCompIso`: the extension of a 2-functor to images of idempotents
  respects horizontal composition.
* `FoamCat.nonempty_glDividedPower_comp`: the composite of two products of divided powers is the
  product of the concatenated word.
* `FoamCat.nonempty_completedFunctor_glDividedPower_comp`: the same in the target.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory KacMoody Idempotents

namespace FoamCat

/-- The 2-morphisms between the image of a horizontal composite of idempotents and the composite
of their images. -/
theorem mapComp_hcomp₂_idem {B C : Type*} [Bicategory B] [Bicategory C] (F : Pseudofunctor B C)
    {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (p : f ⟶ f) (q : g ⟶ g) (hp : p ≫ p = p)
    (hq : q ≫ q = q) :
    let P := F.map₂ (hcomp₂ p q)
    let Q := hcomp₂ (F.map₂ p) (F.map₂ q)
    P ≫ ((F.mapComp f g).hom ≫ Q) ≫ Q = (F.mapComp f g).hom ≫ Q ∧
      Q ≫ (Q ≫ (F.mapComp f g).inv) ≫ P = Q ≫ (F.mapComp f g).inv ∧
      ((F.mapComp f g).hom ≫ Q) ≫ Q ≫ (F.mapComp f g).inv = P ∧
      (Q ≫ (F.mapComp f g).inv) ≫ (F.mapComp f g).hom ≫ Q = Q := by
  have hp' := (F.map₂_comp p p).symm.trans (congrArg F.map₂ hp)
  have hq' := (F.map₂_comp q q).symm.trans (congrArg F.map₂ hq)
  simp [map₂_hcomp₂, hcomp₂_comp_hcomp₂, hcomp₂_comp_hcomp₂_assoc, hp', hq']

section Target

variable {k : Type w} [CommRing k] {m : ℕ} {C : Type u} [Bicategory.{w, v} C]
  (Φ : Pseudofunctor (CategorifiedGl k m) C)

/-- The extension of a 2-functor to images of idempotents respects horizontal composition. -/
def completedFunctorCompIso {lam mu nu : Fin m → ℤ} (P : GlCompletedHom (k := k) lam mu)
    (Q : GlCompletedHom (k := k) mu nu) :
    (completedFunctor Φ lam nu).obj (karoubiHComp P Q) ≅
      ((completedFunctor Φ lam mu).obj P ≫ (completedFunctor Φ mu nu).obj Q :
        completedObj Φ lam ⟶ completedObj Φ nu) :=
  have h := mapComp_hcomp₂_idem Φ P.p Q.p P.idem Q.idem
  { hom := ⟨(Φ.mapComp P.X Q.X).hom ≫ hcomp₂ (Φ.map₂ P.p) (Φ.map₂ Q.p), h.1⟩
    inv := ⟨hcomp₂ (Φ.map₂ P.p) (Φ.map₂ Q.p) ≫ (Φ.mapComp P.X Q.X).inv, h.2.1⟩
    hom_inv_id := Karoubi.hom_ext _ _ h.2.2.1
    inv_hom_id := Karoubi.hom_ext _ _ h.2.2.2 }

end Target

variable {k : Type w} [CommRing k] {m : ℕ}

/-- The grading shift of a product of divided powers, with the halves written out. -/
theorem divShift_eq_sum {I : Type*} (C : QuantumGroup.CartanDatum I) (w : List (ℤˣ × I × ℕ)) :
    (w.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum =
      divShift C w := by
  unfold divShift
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rcases ht : t.2.2 with _ | a
  · simp
  · have h2 : ((a + 1).choose 2 : ℤ) * 2 = ((a : ℤ) + 1) * a := by
      exact_mod_cast (by rw [Nat.choose_two_right, Nat.add_sub_cancel,
        Nat.div_mul_cancel (Nat.even_mul_succ_self a |>.two_dvd |> fun h => by rwa [mul_comm])] :
        (a + 1).choose 2 * 2 = (a + 1) * a)
    have h3 : ((a + 1 : ℕ) : ℤ) * (1 - ((a + 1 : ℕ) : ℤ)) = -(((a + 1).choose 2 : ℤ) * 2) := by
      rw [h2]; push_cast; ring
    rw [h3, Int.neg_ediv_of_dvd ⟨((a + 1).choose 2 : ℤ), mul_comm _ _⟩,
      Int.mul_ediv_cancel _ (by norm_num : (2 : ℤ) ≠ 0), mul_neg]

/-- In formal sums horizontal composition of 2-morphisms is that of matrices. -/
theorem hcomp₂_eq_matCompMap {lam mu nu : Fin m → ℤ}
    {F F' : glWeight k lam ⟶ glWeight k mu} {G G' : glWeight k mu ⟶ glWeight k nu}
    (η : F ⟶ F') (θ : G ⟶ G') : hcomp₂ η θ = matCompMap η θ := by
  change matCompMap η (𝟙 G) ≫ matCompMap (𝟙 F') θ = _
  erw [← matCompMap_comp]
  rw [Category.comp_id, Category.id_comp]

/-- The composite of two products of divided powers is the product of the concatenated word. -/
theorem nonempty_glDividedPower_comp (w w' : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w' = mu)
    (hw : mu + QuantumGroup.Udot.wtDiv (glRoot m) w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv (glRoot m) (w ++ w') = nu) :
    Nonempty (karoubiHComp (glDividedPower (k := k) w' lam mu hw')
        (glDividedPower (k := k) w mu nu hw) ≅
      glDividedPower (k := k) (w ++ w') lam nu hww') := by
  have e : karoubiHComp (glDividedPower (k := k) w' lam mu hw')
      (glDividedPower (k := k) w mu nu hw) =
      karComp (glDividedPower (k := k) w' lam mu hw') (glDividedPower (k := k) w mu nu hw) :=
    Karoubi.ext rfl ((Category.comp_id _).trans ((hcomp₂_eq_matCompMap _ _).trans
      (Category.id_comp _).symm))
  rw [e]
  let _ := U.grading k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k)
  exact Shifted.nonempty_karComp_idem_iso (B := U k (glRoot m)
      (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m))
    (divHom_append w w' lam mu nu hw' hw hww')
    (by rw [divShift_eq_sum, divShift_eq_sum, divShift_eq_sum]; simp [divShift, add_comm])
    (divIdem_append w w' lam mu nu hw' hw hww')
    (U.divIdem_comp_self k _ _ _ _ (fun i => by simp [glQ]) w' lam mu hw')
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k)
        w' lam mu hw')
    (U.divIdem_comp_self k _ _ _ _ (fun i => by simp [glQ]) w mu nu hw)
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => by simp [glQ])
        (glQ_isWeightedHomogeneous k) w mu nu hw)
    (U.divIdem_comp_self k _ _ _ _ (fun i => by simp [glQ]) (w ++ w') lam nu hww')
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k)
        (w ++ w') lam nu hww')

variable {C : Type u} [Bicategory.{w, v} C] (Φ : Pseudofunctor (CategorifiedGl k m) C)

/-- In the target the composite of two products of divided powers is the product of the
concatenated word. -/
theorem nonempty_completedFunctor_glDividedPower_comp (w w' : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w' = mu)
    (hw : mu + QuantumGroup.Udot.wtDiv (glRoot m) w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv (glRoot m) (w ++ w') = nu) :
    Nonempty (((completedFunctor Φ lam mu).obj (glDividedPower w' lam mu hw') ≫
        (completedFunctor Φ mu nu).obj (glDividedPower w mu nu hw) :
          completedObj Φ lam ⟶ completedObj Φ nu) ≅
      (completedFunctor Φ lam nu).obj (glDividedPower (w ++ w') lam nu hww')) :=
  (nonempty_glDividedPower_comp (k := k) w w' hw' hw hww').map fun e =>
    (completedFunctorCompIso Φ _ _).symm ≪≫ (completedFunctor Φ lam nu).mapIso e

end FoamCat

end
