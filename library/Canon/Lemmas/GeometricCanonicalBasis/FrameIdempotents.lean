import Canon.Lemmas.GeometricCanonicalBasis.SplitPieces
import Canon.Lemmas.GradedModule.PositiveFrame

/-!
# Decompositions of graded projective modules by elements of the algebra
-/

open CategoryTheory CategoryTheory.Limits IdemModule

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]

/-- A decomposition of the graded module `A e` into shifts of the modules `A ε (b j)` is given by
elements of `A`. -/
theorem isGradedDecomposition_of_iso {β : Type*} {ε : β → A} (hε : ∀ b, ε b * ε b = ε b)
    (hε0 : ∀ b, ε b ∈ 𝒜 0) {a : β → ℤ} {e : A} (he : e * e = e) (he0 : e ∈ 𝒜 0) {n : ℕ}
    {b : Fin n → β} {s : Fin n → ℤ} (Φ : (Datum.single e he he0 0).module ≅ ⨁ fun j =>
      (Datum.single (ε (b j)) (hε (b j)) (hε0 (b j)) (a (b j) + s j)).module) :
    IsGradedDecomposition 𝒜 e ε a b s := by
  classical
  let S (j) := Datum.single (ε (b j)) (hε (b j)) (hε0 (b j)) (a (b j) + s j)
  choose x hx hx' hxw using fun j => Datum.exists_entry_single e (ε (b j)) he (hε (b j)) he0
    (hε0 (b j)) 0 (a (b j) + s j) (Φ.hom ≫ biproduct.π (fun j => (S j).module) j)
  choose y hy hy' hyw using fun j => Datum.exists_entry_single (ε (b j)) e (hε (b j)) he
    (hε0 (b j)) he0 (a (b j) + s j) 0 (biproduct.ι (fun j => (S j).module) j ≫ Φ.inv)
  have hmul {e u f : A} (he : e * e = e) (hf : f * f = f) (h : e * u * f = u) :
      e * u = u ∧ u * f = u := by
    rw [← h]
    exact ⟨by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, hf]⟩
  have hval (j k) : y j * x k = (((biproduct.ι (fun j => (S j).module) j ≫
      biproduct.π (fun j => (S j).module) k).1 (row (S j).idem ()) :
        carrier (S k).matrix).1 () : A) := by
    have h1 : biproduct.ι (fun j => (S j).module) j ≫ biproduct.π (fun j => (S j).module) k =
        (biproduct.ι (fun j => (S j).module) j ≫ Φ.inv) ≫
          Φ.hom ≫ biproduct.π (fun j => (S j).module) k := by simp
    rw [h1]
    refine ((hxw k _).trans ((congrArg (· * x k) (hyw j _)).trans ?_)).symm
    rw [show (row (S j).idem ()).1 () = ε (b j) from coe_row _ _ _, (hmul (hε _) he (hy' j)).1]
  refine ⟨x, y, fun j => ⟨?_, ?_⟩,
    fun j => ⟨(hmul he (hε _) (hx' j)).2, (hmul (hε _) he (hy' j)).2⟩, ?_, fun j => ?_,
    fun j k hjk => ?_⟩
  · rw [← zero_sub]
    exact hx j
  · rw [← sub_zero (a (b j) + s j)]
    exact hy j
  · let w := row (Datum.single e he he0 0).idem ()
    let val : ((Datum.single e he he0 0).module ⟶ (Datum.single e he he0 0).module) →+ A :=
      AddMonoidHom.mk' (fun h => (h.1 w : carrier (Datum.single e he he0 0).matrix).1 ())
        fun _ _ => rfl
    have hw : w.1 () = e := coe_row _ _ _
    have h1 (j) : val ((Φ.hom ≫ biproduct.π (fun j => (S j).module) j) ≫
        biproduct.ι (fun j => (S j).module) j ≫ Φ.inv) = x j * y j := by
      refine (hyw j _).trans ((congrArg (· * y j) (hxw j w)).trans ?_)
      rw [hw, (hmul he (hε _) (hx' j)).1]
    have h2 : ∑ j, (Φ.hom ≫ biproduct.π (fun j => (S j).module) j) ≫
        biproduct.ι (fun j => (S j).module) j ≫ Φ.inv = 𝟙 _ := by
      have h3 : Φ.hom ≫ (∑ j, biproduct.π (fun j => (S j).module) j ≫
          biproduct.ι (fun j => (S j).module) j) ≫ Φ.inv = 𝟙 _ := by
        rw [biproduct.total, Category.id_comp, Φ.hom_inv_id]
      simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc] using h3
    rw [← Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, h2]
    exact hw
  · rw [hval, biproduct.ι_π_self]
    exact coe_row (S j).idem _ _
  · rw [hval, biproduct.ι_π_ne _ hjk]
    rfl

end ComparisonTheorems.GeometricCanonicalBasis
