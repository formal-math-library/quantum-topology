/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.PageWeight

/-!
# The weight of a coupon with renamed strands

## Main results

* `FurtherTheorems.GraphHQFT.couponWeight_rename`: the weight does not see names of strands.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple DefectTQFT.SurgeryHQFT.OpenBook.Stages

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι ι' : Type} (e : ι' → ι)

/-- **The weight of a coupon does not see the names of strands.** -/
theorem couponWeight_rename [Finite ι] [Finite ι'] {hi lo : ι → R.Label} {hi' lo' : ι' → R.Label}
    (hhi : (fun a => hi (e a)) = hi') (hlo : (fun a => lo (e a)) = lo') {q q' : List (G × ι)}
    {r r' : List (G × ι')} (hq : q = r.map (Prod.map id e)) (hq' : q' = r'.map (Prod.map id e))
    {f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) q ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) q'}
    {f' : rowObj (Crossing.structure' hγ.anchor cr) (slit hi' lo') r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi' lo') r'} (hf : f ≍ f') (v t : R.Label)
    (l l' : List (Cell R.Label ℕ)) :
    couponWeight hγ cr f v t l l' = couponWeight hγ cr f' v t l l' := by
  classical
  subst hhi hlo
  set E := weightDegrees hi lo q v t (l ++ l') with hE
  have hs := slit_mem_weightDegrees hi lo q v t (l := l ++ l')
  have hv := side_mem_weightDegrees hi lo q v t (l := l ++ l')
  have hr : ∀ s ∈ r, s.1⁻¹ ∈ E := fun s h =>
    input_mem_weightDegrees hi lo q v t (s := (s.1, e s.2))
      (hq ▸ List.mem_map_of_mem (f := Prod.map id e) h)
  rw [couponWeight_eq hγ cr f hs (fun s h => input_mem_weightDegrees hi lo q v t h) hv.1 hv.2
      (fun y h j hj => cell_mem_weightDegrees hi lo q v t h hj) (labelIn v hv.1),
    couponWeight_eq hγ cr f' (fun a => hs (e a)) hr hv.1 hv.2
      (fun y h j hj => cell_mem_weightDegrees hi lo q v t h hj) (labelIn v hv.1)]
  have hrows : ∀ {l : List (G × ι)} {l' : List (G × ι')}, l = l'.map (Prod.map id e) →
      dualRow (fun a => labelIn (hi a) (hs a).1) (fun a => labelIn (lo a) (hs a).2)
          (l.map (moveLabel 1)) =
        dualRow (fun a => labelIn (hi (e a)) (hs (e a)).1)
          (fun a => labelIn (lo (e a)) (hs (e a)).2) (l'.map (moveLabel 1)) := by
    rintro l l' rfl
    simp only [dualRow, List.map_map]
    rfl
  exact segPairing_congr R.isRepresentative _ (hrows hq) (hrows hq')
    (rowMate_map_heq hγ R cr E _ _ e rfl rfl hq hq' hf) _ _ _ _

/-- A morphism between renamed rows gives the same one between slits. -/
theorem slitHom_rename {V : ι → γ.GCentre} (m : ∀ a, SlitMap R (V a)) {r r' : List (G × ι')}
    {f : rowObj (Crossing.structure' hγ.anchor cr) V (r.map (Prod.map id e)) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V (r'.map (Prod.map id e))}
    {f' : rowObj (Crossing.structure' hγ.anchor cr) (fun a => V (e a)) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (fun a => V (e a)) r'} (hf : f ≍ f') :
    slitHom hγ cr m f ≍ slitHom hγ cr (fun a => m (e a)) f' :=
  heq_comp (rowObj_map _ _ e r) (rowObj_map _ _ e r) (rowObj_map _ _ e r')
    (rowMap_map_heq _ e r _)
    (heq_comp (rowObj_map _ _ e r) (rowObj_map _ _ e r') (rowObj_map _ _ e r') hf
      (rowMap_map_heq _ e r' _))

/-- **The weight of two labelled pages does not see the names of strands.** -/
theorem pageWeight_rename [Finite ι] [Finite ι'] {V : ι → γ.GCentre} {V' : ι' → γ.GCentre}
    (hV : (fun a => V (e a)) = V') {m : ∀ a, SlitMap R (V a)} {m' : ∀ a, SlitMap R (V' a)}
    (hm : ∀ a, m (e a) ≍ m' a) {q q' : List (G × ι)} {r r' : List (G × ι')}
    (hq : q = r.map (Prod.map id e)) (hq' : q' = r'.map (Prod.map id e))
    {f : rowObj (Crossing.structure' hγ.anchor cr) V q ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V q'}
    {f' : rowObj (Crossing.structure' hγ.anchor cr) V' r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V' r'} (hf : f ≍ f') {n : ℕ} (hn : 0 < n)
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m f hn χ s = pageWeight hγ cr m' f' hn χ s := by
  subst hV hq hq'
  obtain rfl : (fun a => m (e a)) = m' := funext fun a => eq_of_heq (hm a)
  exact congrArg (· * _) (couponWeight_rename hγ cr e rfl rfl rfl rfl (slitHom_rename hγ cr e m hf)
    _ _ _ _)

end FurtherTheorems.GraphHQFT

end
