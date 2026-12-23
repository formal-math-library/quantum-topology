/-
The modules `V_n` of quantum `sl₂` as colours of a tetrahedron.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.SelfDual
import Canon.Lemmas.QuantumSl2.RibbonGeneric
import Canon.Lemmas.TensorCat.EndScalar

/-!
# The modules `V_n` as colours

In the ribbon category of the summands of tensor powers of the vector representation of quantum
`sl₂` the colours are the modules `V_n = QuantumSl2.vermaQuotient q n`.  As these are self-dual, a
leg of either direction may be read as the module `V_n` of its colour, and the pairing of vectors
and the 6j-symbol are values of graphs of modules `V_n`.

## Main definitions

* `FurtherTheory.QuantumSixJ.colour`: the modules `V_n` as colours.
* `FurtherTheory.QuantumSixJ.hat`: a vector with legs as a vector of a product of modules `V_n`.
* `FurtherTheory.QuantumSixJ.legCap`: the cap of a leg between modules `V_n`.

## Main results

* `FurtherTheory.QuantumSixJ.multiplicityPairing_eq`, `FurtherTheory.QuantumSixJ.normalisedSixJ_eq`
* `FurtherTheory.QuantumSixJ.capTab_legCap_false`, `FurtherTheory.QuantumSixJ.capTab_legCap_true`:
  the extreme entries of the caps.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB TensorCat

open scoped Kronecker

noncomputable section

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {s : kˣ}
  (h : ∀ n, IsFundamentalSummand (s ^ 2) (vermaQuotient (s ^ 2) n))

/-- The modules `V_n` as colours. -/
def colour (n : ℕ) : FundamentalCat (s ^ 2) :=
  ⟨vermaQuotient (s ^ 2) n, h n⟩

/-- The module `V_n` of a colour and the object of a leg. -/
def legIso : ∀ x : ℕ × Bool, colour h x.1 ≅ legObj (colour h) x
  | (_, true) => Iso.refl _
  | (n, false) =>
    { hom := ObjectProperty.homMk (dualIso (s ^ 2) n).hom
      inv := ObjectProperty.homMk (dualIso (s ^ 2) n).inv
      hom_inv_id := ObjectProperty.hom_ext _ (dualIso (s ^ 2) n).hom_inv_id
      inv_hom_id := ObjectProperty.hom_ext _ (dualIso (s ^ 2) n).inv_hom_id }

/-- The cap of a leg between modules `V_n`. -/
def legCap (x : ℕ × Bool) : colour h x.1 ⊗ colour h x.1 ⟶ 𝟙_ (FundamentalCat (s ^ 2)) :=
  ((legIso h x).hom ⊗ₘ (legIso h (negLeg x)).hom) ≫ legPairing (FundamentalCat.twist s) (colour h) x

/-- The entries of a vector with legs. -/
def hat {x y z : ℕ × Bool} (f : multiplicitySpace (colour h) x y z) :
    𝟙_ (FundamentalCat (s ^ 2)) ⟶ colour h x.1 ⊗ (colour h y.1 ⊗ colour h z.1) :=
  f ≫ ((legIso h x).inv ⊗ₘ ((legIso h y).inv ⊗ₘ (legIso h z).inv))

/-- A vector from its entries. -/
theorem hat_comp {x y z : ℕ × Bool} (f : multiplicitySpace (colour h) x y z) :
    hat h f ≫ ((legIso h x).hom ⊗ₘ ((legIso h y).hom ⊗ₘ (legIso h z).hom)) = f := by
  rw [hat, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, id_tensorHom_id, Category.comp_id]

/-- The scalar of an endomorphism of the unit is its entry. -/
theorem endScalar_eq (e : 𝟙_ (FundamentalCat (s ^ 2)) ⟶ 𝟙_ (FundamentalCat (s ^ 2))) :
    endScalar k e = e.hom.1 () () := by
  have h1 : e = e.hom.1 () () • 𝟙 (𝟙_ (FundamentalCat (s ^ 2))) := by
    apply ObjectProperty.hom_ext
    apply hom_ext
    ext ⟨⟩ ⟨⟩
    exact (mul_one _).symm
  conv_lhs => rw [h1]
  refine endScalar_smul_id k (fun h0 => ?_) _
  have := congrFun (congrFun (congrArg (fun m => m.hom.1) h0) ()) ()
  exact one_ne_zero this

/-- Bending a leg, between modules `V_n`. -/
theorem legIso_comp_bend {x y z : ℕ × Bool} (g : multiplicitySpace (colour h) (negLeg x) y z) :
    (legIso h x).hom ≫ bend (legPairing (FundamentalCat.twist s) (colour h) x) g =
      bend (legCap h x) (hat h (x := negLeg x) g) ≫ ((legIso h y).hom ⊗ₘ (legIso h z).hom) := by
  have h1 := bend_natural (legPairing (FundamentalCat.twist s) (colour h) x) (legIso h x).hom
    (legIso h (negLeg x)).hom ((legIso h y).hom ⊗ₘ (legIso h z).hom) (hat h (x := negLeg x) g)
  rw [hat_comp h (x := negLeg x) g] at h1
  exact h1

/-- The 6j-symbol between modules `V_n`. -/
theorem normalisedSixJ_eq {a b c d e f : ℕ × Bool}
    (f₀ : multiplicitySpace (colour h) a b c) (f₁ : multiplicitySpace (colour h) (negLeg c) d e)
    (f₂ : multiplicitySpace (colour h) (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace (colour h) (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k (FundamentalCat.twist s) (colour h) f₀ f₁ f₂ f₃ =
      (closeUp (legCap h a) (legCap h b) (hat h f₀) (triangle (legCap h d)
        (bend (legCap h c) (hat h (x := negLeg c) f₁))
        (bend (legCap h e) (hat h (x := negLeg e) (z := negLeg a) f₂))
        (bend (legCap h f) (hat h (x := negLeg f) (y := negLeg d) (z := negLeg b) f₃)))).hom.1
          () () := by
  rw [normalisedSixJ_eq_closeUp, endScalar_eq]
  have h1 := closeUp_natural (legPairing (FundamentalCat.twist s) (colour h) a)
    (legPairing (FundamentalCat.twist s) (colour h) b)
    (triangle_natural (legPairing (FundamentalCat.twist s) (colour h) d) (legIso_comp_bend h f₁)
      (legIso_comp_bend h f₂) (legIso_comp_bend h f₃)) (hat h f₀)
    (a := (legIso h a).hom) (b := (legIso h b).hom)
  rw [hat_comp h f₀] at h1
  rw [h1]
  rfl

/-- The pairing between modules `V_n`. -/
theorem multiplicityPairing_eq {x y z : ℕ × Bool} (f : multiplicitySpace (colour h) x y z)
    (g : multiplicitySpace (colour h) (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k (FundamentalCat.twist s) (colour h) f g =
      (closeUp (legCap h x) (legCap h y) (hat h f) (bend (legCap h z)
        (hat h (x := negLeg z) (y := negLeg y) (z := negLeg x) g))).hom.1 () () := by
  rw [multiplicityPairing_eq_closeUp, endScalar_eq]
  have h1 := closeUp_natural (legPairing (FundamentalCat.twist s) (colour h) x)
    (legPairing (FundamentalCat.twist s) (colour h) y) (legIso_comp_bend h g) (hat h f)
    (a := (legIso h x).hom) (b := (legIso h y).hom)
  rw [hat_comp h f] at h1
  rw [h1]
  rfl

/-- The extreme entry of a backward cap. -/
theorem capTab_legCap_false (n : ℕ) :
    capTab (q := s ^ 2) (n := n) (legCap h (n, false)).hom 0 n = 1 := by
  have h1 := ext₂_val (fun i' j' => (legCap h (n, false)).hom.1 () (i', j')) (0 : Fin (n + 1))
    (Fin.last n)
  have h2 := pairingMatrix_transpose_mul_kronecker (dualMatrix (s ^ 2) n)
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) 0 (Fin.last n) ()
  refine h1.trans (h2.trans ?_)
  rw [Matrix.mul_one, Matrix.transpose_apply, dualMatrix, Matrix.of_apply, dualEntry]
  simp

/-- The extreme entry of a forward cap. -/
theorem capTab_legCap_true (n : ℕ) :
    capTab (q := s ^ 2) (n := n) (legCap h (n, true)).hom 0 n = (-1) ^ n := by
  have h2 : legPairing (FundamentalCat.twist s) (colour h) (n, true) =
      (PivotalCategoryB.pivotalIso (colour h n)).hom ▷ ((colour h n)ᘁ : FundamentalCat (s ^ 2)) ≫
        ε_ ((colour h n)ᘁ : FundamentalCat (s ^ 2))
          (((colour h n)ᘁ : FundamentalCat (s ^ 2))ᘁ : FundamentalCat (s ^ 2)) := by
    rw [← FundamentalCat.twist_hom_app_comp_drinfeldMorphism, comp_whiskerRight, Category.assoc]
    exact congrArg ((FundamentalCat.twist s).hom.app (colour h n) ▷ _ ≫ ·)
      (drinfeldMorphism_whiskerRight_comp_evaluation (colour h n)).symm
  have h1 := ext₂_val (fun i' j' => (legCap h (n, true)).hom.1 () (i', j')) (0 : Fin (n + 1))
    (Fin.last n)
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) k := (vermaQuotient (s ^ 2) n).K
  have h3 : (legCap h (n, true)).hom.1 = ((pairingMatrix k (Fin (n + 1))).transpose *
      (K ⊗ₖ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k))) *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⊗ₖ dualMatrix (s ^ 2) n) := by
    rw [legCap, h2]
    rfl
  have h6 : ((pairingMatrix k (Fin (n + 1))).transpose *
      (K ⊗ₖ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k))) *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⊗ₖ dualMatrix (s ^ 2) n) =
      (pairingMatrix k (Fin (n + 1))).transpose * (K ⊗ₖ dualMatrix (s ^ 2) n) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h4 := pairingMatrix_transpose_mul_kronecker K (dualMatrix (s ^ 2) n) 0 (Fin.last n) ()
  refine h1.trans ((congrFun (congrFun (h3.trans h6) ()) _).trans (h4.trans ?_))
  have h5 : K = Matrix.diagonal fun i : Fin (n + 1) =>
    (((s ^ 2) ^ ((n : ℤ) - 2 * (i : ℕ)) : kˣ) : k) := rfl
  rw [h5, Matrix.diagonal_transpose, Matrix.diagonal_mul, dualMatrix, Matrix.of_apply, dualEntry,
    if_pos (by simp), Fin.val_last, Int.toNat_natCast, mul_left_comm, ← val_zpow_add,
    Fin.val_zero, show (n : ℤ) - 2 * ((0 : ℕ) : ℤ) + (n * (n - 1) - n * n) = 0 by push_cast; ring,
    zpow_zero, Units.val_one, mul_one]

end FurtherTheory.QuantumSixJ
