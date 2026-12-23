import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.UnitWalk
import Canon.Lemmas.StringNet.Decoration
import Canon.StringNet.SphereEvaluation
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# Labellings by the unit

When every link carries the unit every vertex space is a line, and a loop of another colour next
to a link with the loop on one of its sides alone cannot keep the label of that link.

## Main results

* `FurtherTheory.StringNet.finrank_unit_boundaryWord`: the vertex spaces are lines.
* `FurtherTheory.StringNet.finrank_loopColour_unit_eq_zero`: the label changes.
-/

universe v u t

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat _root_.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Finite D] in
/-- A word of strands coloured by the representative of the unit class is the unit object. -/
theorem nonempty_listObj_unit_iso (s : D → Bool) : ∀ l : List D,
    Nonempty (listObj (fun d => signed (s d) (SimpleClass.unit ℂ C).out) l ≅ 𝟙_ C)
  | [] => ⟨Iso.refl _⟩
  | d :: l => by
    obtain ⟨w⟩ := nonempty_listObj_unit_iso s l
    obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    exact ⟨((signedIso (s d) u ≪≫ signedUnitIso (s d)) ⊗ᵢ w) ≪≫ λ_ _⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] in
/-- With all labels the unit the space at every face is a line. -/
theorem finrank_unit_boundaryWord (o : Orientation M) (base : F → D) (f : F) :
    Module.finrank ℂ
      (𝟙_ C ⟶ boundaryWord M o base (fun _ => (SimpleClass.unit ℂ C).out) f) = 1 := by
  have := IsFusion.simple_unit ℂ C
  obtain ⟨w⟩ := nonempty_listObj_unit_iso (C := C) (fun d => o.1 d) (walk M (base f))
  rw [(Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (show boundaryWord M o base
      (fun _ => (SimpleClass.unit ℂ C).out) f ≅ 𝟙_ C from w)).finrank_eq,
    finrank_eq_one_iff_of_nonzero' (𝟙 _) (id_nonzero _)]
  intro x
  obtain ⟨c, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (𝟙_ C) inferInstance x
  exact ⟨c, rfl⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] in
/-- A loop of a colour other than the unit on one side of a link labelled by the unit changes
the label. -/
theorem finrank_loopColour_unit_eq_zero {o : Orientation M} {p : V} {e : E} {i : SimpleClass C}
    (hi : i ≠ SimpleClass.unit ℂ C) (h₁ : M.vert (posDart M o e) = p)
    (h₂ : M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)) ≠ p) :
    Module.finrank ℂ (loopColour o (loopAt p i.out)
      (fun _ => (SimpleClass.unit ℂ C).out) e ⟶ (SimpleClass.unit ℂ C).out) = 0 := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have hne : SimpleClass.dual ℂ i ≠ SimpleClass.unit ℂ C := fun h => hi <| by
    rw [← SimpleClass.dual_dual ℂ i, h, SimpleClass.dual_unit ℂ]
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  obtain ⟨e'⟩ := SimpleClass.nonempty_dual_out_iso ℂ i (i.outᘁ : C)
  have : Subsingleton ((SimpleClass.dual ℂ i).out ⟶ (SimpleClass.unit ℂ C).out) :=
    SimpleClass.homOrthogonal_out hne
  rw [loopColour, h₁, loopAt_of_eq rfl, loopAt_of_ne h₂,
    (Linear.homCongr ℂ (ρ_ _ ≪≫ ((Iso.refl _ ⊗ᵢ u) ≪≫ ρ_ _) ≪≫ e'.symm)
      (Iso.refl _)).finrank_eq,
    Module.finrank_zero_of_subsingleton]

end FurtherTheory.StringNet
