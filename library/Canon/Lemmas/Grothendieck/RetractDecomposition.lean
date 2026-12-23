import Canon.Lemmas.Grothendieck.ClassIso

/-!
# Classes of retracts cut out by a factorised idempotent

Let `W` be an object of a preadditive monoidal category with finite direct sums, and let a ring
`A` act on `W` by a ring homomorphism `h : A →+* End W`. Let `Y` be the image of an idempotent
`h P` (given as a retract of `W`), and `L s` the images of idempotents `h (e s)`. If `P` is a sum
of products `v s j * u s j`, `j < r s`, where the products `u s j * v s' j'` are `e s` on the
diagonal and zero off it, then `Y` is the direct sum of `r s` copies of each `L s`; in particular
the class of `Y` in the Grothendieck ring is the sum of the classes of the `L s` with the
multiplicities `r s`.

* `TensorCat.GrothendieckRing.mk_eq_sum_of_orthogonal_total`: the class of an object that is
  the direct sum of a finite family, given by inclusions and projections.
* `TensorCat.GrothendieckRing.mk_eq_sum_nsmul_of_factorisation`: the statement above.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasFiniteBiproducts C]

/-- The class of an object `Y` that is the direct sum of a finite family `Z`: given
projections `π j : Y ⟶ Z j` and inclusions `ι j : Z j ⟶ Y` with `ι j ≫ π j = 𝟙`,
`ι j ≫ π j' = 0` for `j ≠ j'` and `∑ j, π j ≫ ι j = 𝟙`, the class of `Y` is the sum of the
classes of the `Z j`. -/
theorem mk_eq_sum_of_orthogonal_total {J : Type*} [Fintype J] (Z : J → C) {Y : C}
    (π : ∀ j, Y ⟶ Z j) (ι : ∀ j, Z j ⟶ Y) (hself : ∀ j, ι j ≫ π j = 𝟙 (Z j))
    (hne : ∀ j j', j ≠ j' → ι j ≫ π j' = 0) (htotal : ∑ j, π j ≫ ι j = 𝟙 Y) :
    (mk Y : GrothendieckRing C) = ∑ j, mk (Z j) := by
  classical
  let e := Fintype.equivFin J
  let b : Bicone fun x : Fin (Fintype.card J) => Z (e.symm x) :=
    { pt := Y
      π := fun x => π (e.symm x)
      ι := fun x => ι (e.symm x)
      ι_π := fun x x' => by
        by_cases h : x = x'
        · subst h
          rw [dif_pos rfl, eqToHom_refl]
          exact hself _
        · rw [dif_neg h]
          exact hne _ _ fun h' => h (e.symm.injective h') }
  have hb : b.IsBilimit := isBilimitOfTotal b (by
    change ∑ x, π (e.symm x) ≫ ι (e.symm x) = 𝟙 Y
    rw [Equiv.sum_comp e.symm fun j => π j ≫ ι j]
    exact htotal)
  have h := mk_eq_sum_of_bicone b hb
  change (mk Y : GrothendieckRing C) = _ at h
  rw [h, Equiv.sum_comp e.symm fun j => (mk (Z j) : GrothendieckRing C)]

/-- **The class of the image of a factorised idempotent.** Let a ring `A` act on an object `W`
by `h : A →+* End W`, let `Y` be a retract of `W` with idempotent `h P`, and `L s` retracts of
`W` with idempotents `h (e s)`. If `P = ∑ s, ∑ j < r s, v s j * u s j` with
`e s * u s j = u s j`, `v s j * e s = v s j` and `u s j * v s' j' = e s` for `(s, j) = (s', j')`
and `0` otherwise, then the class of `Y` in the Grothendieck ring is the sum of the classes of
the `L s` with the multiplicities `r s`. -/
theorem mk_eq_sum_nsmul_of_factorisation {A : Type*} [Ring A] {W Y : C} (h : A →+* End W)
    {P : A} (i : Y ⟶ W) (p : W ⟶ Y) (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = h P) {σ : Type*}
    [Fintype σ] [DecidableEq σ] (e : σ → A) (L : σ → C) (iL : ∀ s, L s ⟶ W) (pL : ∀ s, W ⟶ L s)
    (hL : ∀ s, iL s ≫ pL s = 𝟙 (L s)) (hLe : ∀ s, pL s ≫ iL s = h (e s)) (r : σ → ℕ)
    (u v : (s : σ) → Fin (r s) → A) (hEu : ∀ s j, e s * u s j = u s j)
    (hvE : ∀ s j, v s j * e s = v s j)
    (huv : ∀ s j s' j', u s j * v s' j' =
      if (⟨s, j⟩ : Σ s, Fin (r s)) = ⟨s', j'⟩ then e s else 0)
    (hsum : ∑ s, ∑ j, v s j * u s j = P) :
    (mk Y : GrothendieckRing C) = ∑ s, r s • mk (L s) := by
  classical
  have hee : ∀ (s : σ) (_ : Fin (r s)), e s * e s = e s := fun s j => by
    have h1 := huv s j s j
    rw [if_pos rfl] at h1
    calc e s * e s = e s * u s j * v s j := by rw [mul_assoc, h1]
      _ = e s := by rw [hEu, h1]
  have key : ∀ x y : Σ s, Fin (r s), u y.1 y.2 * P * v x.1 x.2 = if x = y then e x.1 else 0 := by
    rintro ⟨s, j⟩ ⟨s', j'⟩
    change u s' j' * P * v s j = if (⟨s, j⟩ : Σ s, Fin (r s)) = ⟨s', j'⟩ then e s else 0
    rw [← hsum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single s']
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j']
      · rw [← mul_assoc, huv, if_pos rfl, mul_assoc, huv]
        by_cases hx : (⟨s', j'⟩ : Σ s, Fin (r s)) = ⟨s, j⟩
        · rw [if_pos hx, if_pos hx.symm]
          obtain rfl : s' = s := congrArg Sigma.fst hx
          exact hee s' j'
        · rw [if_neg hx, if_neg fun h' => hx h'.symm, mul_zero]
      · intro j'' _ hj''
        have hne : ¬ ((⟨s', j'⟩ : Σ s, Fin (r s)) = ⟨s', j''⟩) := fun h' =>
          hj'' (eq_of_heq (Sigma.mk.inj h').2).symm
        rw [← mul_assoc, huv, if_neg hne, zero_mul, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · intro s'' _ hs''
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j'' _ => ?_
      have hne : ¬ ((⟨s', j'⟩ : Σ s, Fin (r s)) = ⟨s'', j''⟩) := fun h' =>
        hs'' (Sigma.mk.inj h').1.symm
      rw [← mul_assoc, huv, if_neg hne, zero_mul, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have hmk := mk_eq_sum_of_orthogonal_total (C := C) (J := Σ s, Fin (r s)) (fun x => L x.1)
    (fun x => i ≫ h (u x.1 x.2) ≫ pL x.1) (fun x => iL x.1 ≫ h (v x.1 x.2) ≫ p) ?_ ?_ ?_
  · rw [hmk, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    change ∑ _y : Fin (r s), (mk (L s) : GrothendieckRing C) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · intro x
    have h1 : h (v x.1 x.2) ≫ (p ≫ i) ≫ h (u x.1 x.2) = h (e x.1) := by
      rw [hpi]
      change h (u x.1 x.2) * h P * h (v x.1 x.2) = _
      rw [← map_mul, ← map_mul, key x x, if_pos rfl]
    calc (iL x.1 ≫ h (v x.1 x.2) ≫ p) ≫ i ≫ h (u x.1 x.2) ≫ pL x.1
        = iL x.1 ≫ (h (v x.1 x.2) ≫ (p ≫ i) ≫ h (u x.1 x.2)) ≫ pL x.1 := by
          simp only [Category.assoc]
      _ = 𝟙 (L x.1) := by
          rw [h1, ← hLe, Category.assoc, hL, Category.comp_id, hL]
  · intro x y hxy
    have h1 : h (v x.1 x.2) ≫ (p ≫ i) ≫ h (u y.1 y.2) = 0 := by
      rw [hpi]
      change h (u y.1 y.2) * h P * h (v x.1 x.2) = _
      rw [← map_mul, ← map_mul, key x y, if_neg hxy, map_zero]
    calc (iL x.1 ≫ h (v x.1 x.2) ≫ p) ≫ i ≫ h (u y.1 y.2) ≫ pL y.1
        = iL x.1 ≫ (h (v x.1 x.2) ≫ (p ≫ i) ≫ h (u y.1 y.2)) ≫ pL y.1 := by
          simp only [Category.assoc]
      _ = 0 := by rw [h1, zero_comp, comp_zero]
  · have h1 : ∀ x : Σ s, Fin (r s),
        (i ≫ h (u x.1 x.2) ≫ pL x.1) ≫ iL x.1 ≫ h (v x.1 x.2) ≫ p =
          i ≫ h (v x.1 x.2 * u x.1 x.2) ≫ p := by
      intro x
      have h2 : h (u x.1 x.2) ≫ (pL x.1 ≫ iL x.1) ≫ h (v x.1 x.2) =
          h (v x.1 x.2 * u x.1 x.2) := by
        rw [hLe]
        change h (v x.1 x.2) * h (e x.1) * h (u x.1 x.2) = _
        rw [← map_mul, ← map_mul, hvE]
      calc (i ≫ h (u x.1 x.2) ≫ pL x.1) ≫ iL x.1 ≫ h (v x.1 x.2) ≫ p
          = i ≫ (h (u x.1 x.2) ≫ (pL x.1 ≫ iL x.1) ≫ h (v x.1 x.2)) ≫ p := by
            simp only [Category.assoc]
        _ = i ≫ h (v x.1 x.2 * u x.1 x.2) ≫ p := by rw [h2]
    rw [Finset.sum_congr rfl fun x _ => h1 x, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← map_sum, Fintype.sum_sigma (fun x : Σ s, Fin (r s) => v x.1 x.2 * u x.1 x.2), hsum,
      ← hpi, Category.assoc, hip, Category.comp_id, hip]

end GrothendieckRing

end TensorCat
