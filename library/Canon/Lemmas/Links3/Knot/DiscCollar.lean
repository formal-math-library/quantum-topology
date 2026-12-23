import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Topology.ThreeManifold.TwoSided

/-!
# The open bicollar of the flat disc

The vertical translates of the open flat disc in the plane `z = 0` fill an open solid cylinder.
This is an open bicollar of the disc in the complement of the round unknot.
-/

namespace Published3.DiscCollar

open Knot

/-- The points of the flat disc off the unknot. -/
theorem mem_planeDisc_diff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ planeDisc \ unknot.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 < 1 := by
  rw [carrier_unknot]
  constructor
  · rintro ⟨⟨h2, h1⟩, h⟩
    exact ⟨h2, h1.lt_of_ne fun he => h ⟨he, h2⟩⟩
  · rintro ⟨h2, h1⟩
    exact ⟨⟨h2, h1.le⟩, fun h => h1.ne h.1⟩

/-- The vertical translates of the open flat disc fill the open cylinder. -/
noncomputable def cylinderHomeomorph :
    ↥(planeDisc \ unknot.carrier) × ℝ ≃ₜ
      ↥{x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1} where
  toFun p := ⟨p.1.1 + p.2 • EuclideanSpace.single 2 1, by
    simpa using (mem_planeDisc_diff.1 p.1.2).2⟩
  invFun y := (⟨!₂[y.1 0, y.1 1, 0], mem_planeDisc_diff.2 ⟨rfl, y.2⟩⟩, y.1 2)
  left_inv p := by
    have h := (mem_planeDisc_diff.1 p.1.2).1
    refine Prod.ext (Subtype.ext ?_) (by simp [h])
    ext i
    fin_cases i <;> simp [h]
  right_inv y := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_ <;> fun_prop

/-- The open bicollar of the open flat disc. -/
noncomputable def bicollar : ContinuousMap.Bicollar
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(planeDisc \ unknot.carrier), EuclideanSpace ℝ (Fin 3))) where
  toFun := ⟨fun p => cylinderHomeomorph p, by fun_prop⟩
  isOpenEmbedding := (isOpen_lt (by fun_prop) continuous_const).isOpenEmbedding_subtypeVal.comp
    cylinderHomeomorph.isOpenEmbedding
  zero x := by simp [cylinderHomeomorph]

/-- The points of the bicollar whose height satisfies a condition. -/
theorem bicollar_image (q : ℝ → Prop) :
    bicollar.toFun '' {p | q p.2} = {x | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ q (x 2)} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(cylinderHomeomorph p).2, ?_⟩
    have h : (cylinderHomeomorph p).1 2 = p.2 := by
      simp [cylinderHomeomorph, (mem_planeDisc_diff.1 p.1.2).1]
    exact h ▸ hp
  · rintro ⟨hx, hq⟩
    refine ⟨cylinderHomeomorph.symm ⟨x, hx⟩, hq, ?_⟩
    exact congrArg Subtype.val (cylinderHomeomorph.apply_symm_apply ⟨x, hx⟩)

/-- The bicollar is the open solid cylinder. -/
theorem range_bicollar :
    Set.range bicollar.toFun = {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1} := by
  rw [← Set.image_univ]
  simpa using bicollar_image fun _ => True

end Published3.DiscCollar
