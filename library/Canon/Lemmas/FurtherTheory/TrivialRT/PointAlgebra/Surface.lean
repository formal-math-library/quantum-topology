import Canon.Lemmas.FurtherTheory.PointDefects.TwicePunctured
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Joined
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.SurfaceStates

/-!
# Point insertions on a surface

In the trivial Reshetikhin–Turaev theory the algebra of point insertions on a surface is the centre
of the algebra of this surface.

## Main results

* `FurtherTheory.EulerRT.isPointAlgebra_surface`: this.
-/

universe u

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

/-- The sphere around a point of a surface meets this surface. -/
theorem exists_surfaceCell_of_isStratumBall {S : DefectObj (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty _) S} {τ : SurfaceLabel k}
    (hB : IsStratumBall B ⟨2, τ⟩) : ∃ s : SurfaceCell S.complex, s.label = τ := by
  obtain ⟨a, -, ha, hl, hS⟩ := hB
  have hf := fixesStrata_higherLabel (k := k)
  obtain ⟨t, hat, ht⟩ := ((TrivialRT.toPointed k).bordism B).isDecorated.exists_anchor
    ⟨(a, τ), (label_two hf).2 hl⟩
  obtain ⟨t, rfl⟩ := (surfaceCell hf B.complex).surjective t
  replace hat : a ∈ t.cell := hat
  replace ht : t.label = τ := ht
  have hcard : (t.cell.erase a).card = 2 := by
    rw [card_erase_of_mem hat]
    exact congrArg (· - 1) t.card_eq
  have hf' : t.cell.erase a ∈ B.complex.faces :=
    B.complex.isSome_of_subset (Option.isSome_of_eq_some t.label_eq) (erase_subset _ _)
      (card_pos.1 (by omega))
  obtain ⟨s, hs, hst⟩ := hS _ hf' (notMem_erase _ _)
  refine ⟨.mk s τ ?_ ?_, rfl⟩
  · rw [← B.label_out s hs, hst, ← ha.label_insert _ hf' fun h => by simp [h] at hcard,
      insert_erase hat]
    exact ht ▸ t.label_eq
  · rw [← card_image_of_injOn (B.injOn_out.mono fun v hv => mem_vertices_of_mem hs hv), hst, hcard]

/-- **Point insertions on a surface**: their algebra is the centre of the algebra of the surface,
a central element acting at an edge on the state of the ball. -/
theorem isPointAlgebra_surface {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z.obj X →ₗ[k] (EndColouring X.complex → k)} (hZ : IsEulerRTTheory Z ι)
    {S : PointSphere (eulerRTData k)} {B : DefectBordism (DefectObj.empty _) S.1}
    {τ : SurfaceLabel k} (hB : IsStratumBall B ⟨2, τ⟩) :
    ∃ f : Subalgebra.center k τ.carrier →ₗ[k] Z.obj S.1, IsPointAlgebra Z B f := by
  obtain ⟨s, rfl⟩ := exists_surfaceCell_of_isStratumBall hB
  obtain ⟨W, hW⟩ := exists_fill_eq_id (D := eulerRTData k) (x := ⟨2, s.label⟩) one_le_two hB
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq W
  have h := bijective_pointInsertion hZ hB (surfaceJoined_of_isTwicePunctured hB
    (by rw [IsTwicePunctured, hW, Category.comp_id])) hW rfl
  refine ⟨_, h.1, (LinearMap.range_eq_top.2 h.2).trans (invariantStates_eq_top hZ hB rfl h.2).symm,
    pointInsertion_one hZ s _, fun W hW a b => ?_⟩
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq W
  refine pointInsertion_mul hZ (surfaceJoined_of_isTwicePunctured hB hW) s ?_ a b
  refine (map_fill_apply Z B.toHom W.toHom (stateOf Z B)).symm.trans ?_
  conv_rhs => rw [stateOf, ← hW, Z.map_comp]
  rfl

end FurtherTheory.EulerRT
