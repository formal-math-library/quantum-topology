import Canon.Lemmas.FurtherTheory.PointDefects.Fill

/-!
# The value of a filled bordism

## Main results

* `FurtherTheory.map_fill_apply`: filling a part of the incoming end puts its state there.
-/

open CategoryTheory MonoidalCategory DefectTQFT Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe u w

namespace FurtherTheory

variable {n : ℕ} {E : DefectData.{u} (n + 1)} {k : Type w} [Field k]

/-- The value of a bordism one part of whose incoming end is filled: the state of the filling is put
at that part. -/
theorem map_fill_apply (Z : DefectObj E ⥤ ModuleCat.{w} k) [Z.LaxMonoidal] {M N S : DefectObj E}
    (β : 𝟙_ (DefectObj E) ⟶ S) (V : M ⊗ S ⟶ N) (v : Z.obj M) :
    (Z.map (fill β V)).hom v = (μ Z M S ≫ Z.map V).hom (v ⊗ₜ (ε Z ≫ Z.map β).hom (1 : k)) := by
  have h : Z.map (fill β V) =
      (ρ_ (Z.obj M)).inv ≫ Z.obj M ◁ (ε Z ≫ Z.map β) ≫ μ Z M S ≫ Z.map V := by
    rw [fill, Z.map_comp, ← right_unitality_inv, Z.map_comp]
    simp only [Category.assoc, whiskerLeft_comp, μ_natural_right_assoc]
  rw [h]
  rfl

end FurtherTheory
