/-
Cups and caps of sl_n foams are not zero.
-/
import Canon.Lemmas.FoamCategories.Foam.SingleStrand

/-!
# Cups and caps

Over a field of characteristic zero no cup and no cap between webs is zero: by the seam zigzags the
identity of a merge factors through each of them.

* `FurtherTheory.foam_cup_ne_zero`, `FurtherTheory.foam_cap_ne_zero`.
* `FurtherTheory.mem_deg_iff`: a 2-morphism that is not zero has one degree only.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace FurtherTheory

open FoamCat FoamCat.FoamTwoCategory

/-- A 2-morphism that is not zero has one degree only. -/
theorem mem_deg_iff {k : Type u} [CommRing k] {n : ℕ} {a b : NFoamDiagrams k n} {f g : a ⟶ b}
    {η : f ⟶ g} {d : ℤ} (h : η ∈ Grading.deg f g d) (h0 : η ≠ 0) (e : ℤ) :
    η ∈ Grading.deg f g e ↔ e = d := by
  refine ⟨fun he => ?_, fun he => he ▸ h⟩
  by_contra hne
  exact h0 (AddSubgroup.disjoint_def.1
    ((Grading.isInternal f g).addSubgroup_iSupIndep.pairwiseDisjoint hne) he h)

variable {k : Type u} [Field k] [CharZero k] {n a b : ℕ}

/-- A combination of foams that a relation makes the identity of a merge is no relation. -/
theorem notMem_ideal_merge (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ n) {ρ : FoamCell k}
    (hr : ρ - 1 ∈ foamRel k n (some [a, b]) [.merge 0] [.merge 0])
    (hρ : ρ ∈ foamCells k n (some [a, b]) [.merge 0] [.merge 0]) :
    ρ ∉ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (foamRel k n) (some [a, b]) [.merge 0] [.merge 0] := fun h => by
  have hy : eraseObject (n := n) (some [⟨a, by omega⟩, ⟨b, by omega⟩]) = some [a, b] := by
    simp [eraseObject, eraseZeros, ha.ne', hb.ne']
  have hx : eraseObject (n := n) (some [⟨a + b, by omega⟩]) = some [a + b] := by
    simp [eraseObject, eraseZeros, ha.ne']
  have hm : wordAct (webAct n) [.merge 0]
      (eraseObject (n := n) (some [⟨a, by omega⟩, ⟨b, by omega⟩])) = some [a + b] :=
    hy ▸ webAct_merge [] [] ha hb hab
  let m : (obj (some [⟨a, by omega⟩, ⟨b, by omega⟩]) : NFoamDiagrams k n) ⟶
      obj (some [⟨a + b, by omega⟩]) := web [.merge 0] (hm.trans hx.symm)
  have h1 := sub_mem h (mem_ideal_of_mem hr (sub_mem hρ (one_mem_cells _ _)))
  rw [sub_sub_cancel] at h1
  refine NFoamDiagrams.id_ne_zero m (fun e => Option.some_ne_none _ (hm.symm.trans e)) ?_
  rw [← foam_one m, ← foam_zero m m, foam_eq_foam_iff (one_mem_cells _ _) (zero_mem _), sub_zero,
    hy]
  exact h1

variable {x : NFoamDiagrams k n} (ha : 0 < a) (hb : 0 < b)
  (hx : eraseObject (label x) = some [a + b]) (f g : x ⟶ x) (hf : word f = [])
  (hg : word g = [.merge 0, .split 0 a])

include ha hb hx hf hg

/-- **A cup is not zero.** -/
theorem foam_cup_ne_zero : foam f g (pieceCell k [] (.cup a b) []) ≠ 0 := by
  have hab : a + b ≤ n := NFoamDiagrams.le_of_mem_eraseObject hx (by simp)
  have hM : mergeWord [] a b = [.merge 0] := by simp [mergeWord, ha.ne', hb.ne', eraseZeros]
  have hS : splitWord [] a b = [.split 0 a] := by simp [splitWord, ha.ne', hb.ne', eraseZeros]
  have e2 : eraseZeros ([] ++ [a, b] ++ []) = [a, b] := by simp [eraseZeros, ha.ne', hb.ne']
  have e1 : eraseZeros ([] ++ [a + b] ++ []) = [a + b] := by simp [eraseZeros, ha.ne']
  have hw : wordAct (webAct n) [.merge 0] (some [a, b]) = some [a + b] :=
    webAct_merge [] [] ha hb hab
  have hC : pieceCell k [] (.cup a b) [] ∈
      foamCells k n (some [a + b]) [] [.merge 0, .split 0 a] := by
    have h := pieceCell_cup_mem (k := k) (n := n) [] a b [] hab
    rwa [hM, hS, e1] at h
  have hU : pieceCell k [] (.unzip a b) [] ∈
      foamCells k n (some [a, b]) [.split 0 a, .merge 0] [] := by
    have h := pieceCell_unzip_mem (k := k) (n := n) [] a b [] hab
    rwa [hM, hS, e2] at h
  have hCm := Hom₂.whisk_mem_cells_of_eq [] [WebStep.merge 0] (x' := [.merge 0])
    (y' := [.merge 0, .split 0 a, .merge 0]) hw rfl rfl hC
  have hUm := Hom₂.whisk_mem_cells_of_eq [WebStep.merge 0] []
    (x' := [.merge 0, .split 0 a, .merge 0]) (y' := [.merge 0]) rfl rfl rfl hU
  intro h
  rw [← foam_zero f g, foam_eq_foam_iff (by simp only [cellsBetween, hf, hg, hx]; exact hC)
    (zero_mem _), sub_zero, hf, hg, hx, ← hw] at h
  have hr : placed k [] [] (.cup a b) [] (mergeWord [] a b) *
      placed k (mergeWord [] a b) [] (.unzip a b) [] [] - 1 ∈
        foamRel k n (some [a, b]) [.merge 0] [.merge 0] :=
    .inl (.inl (.inl (.inl (.inr (.inl ⟨[], a, b, [], by rw [e2], hM.symm, hM.symm, .inl rfl⟩)))))
  rw [placed, placed, hM] at hr
  have h' : whisk k [] [WebStep.merge 0] (pieceCell k [] (.cup a b) []) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n) (some [a, b])
        [.merge 0] [.merge 0, .split 0 a, .merge 0] := by
    simpa only [variantRel, List.nil_append, List.cons_append] using
      whisk_mem_ideal [] [WebStep.merge 0] h
  exact notMem_ideal_merge ha hb hab hr (mul_mem_cells hCm hUm)
    (mul_mem_ideal_of_mem_cells h' hUm)

/-- **A cap is not zero.** -/
theorem foam_cap_ne_zero : foam g f (pieceCell k [] (.cap a b) []) ≠ 0 := by
  have hab : a + b ≤ n := NFoamDiagrams.le_of_mem_eraseObject hx (by simp)
  have hM : mergeWord [] a b = [.merge 0] := by simp [mergeWord, ha.ne', hb.ne', eraseZeros]
  have hS : splitWord [] a b = [.split 0 a] := by simp [splitWord, ha.ne', hb.ne', eraseZeros]
  have e2 : eraseZeros ([] ++ [a, b] ++ []) = [a, b] := by simp [eraseZeros, ha.ne', hb.ne']
  have e1 : eraseZeros ([] ++ [a + b] ++ []) = [a + b] := by simp [eraseZeros, ha.ne']
  have hw : wordAct (webAct n) [.merge 0] (some [a, b]) = some [a + b] :=
    webAct_merge [] [] ha hb hab
  have hD : pieceCell k [] (.cap a b) [] ∈
      foamCells k n (some [a + b]) [.merge 0, .split 0 a] [] := by
    have h := pieceCell_cap_mem (k := k) (n := n) [] a b [] hab
    rwa [hM, hS, e1] at h
  have hZ : pieceCell k [] (.zip a b) [] ∈
      foamCells k n (some [a, b]) [] [.split 0 a, .merge 0] := by
    have h := pieceCell_zip_mem (k := k) (n := n) [] a b [] hab
    rwa [hM, hS, e2] at h
  have hDm := Hom₂.whisk_mem_cells_of_eq [] [WebStep.merge 0] (y' := [.merge 0])
    (x' := [.merge 0, .split 0 a, .merge 0]) hw rfl rfl hD
  have hZm := Hom₂.whisk_mem_cells_of_eq [WebStep.merge 0] []
    (y' := [.merge 0, .split 0 a, .merge 0]) (x' := [.merge 0]) rfl rfl rfl hZ
  intro h
  rw [← foam_zero g f, foam_eq_foam_iff (by simp only [cellsBetween, hf, hg, hx]; exact hD)
    (zero_mem _), sub_zero, hf, hg, hx, ← hw] at h
  have hr : placed k (mergeWord [] a b) [] (.zip a b) [] [] *
      placed k [] [] (.cap a b) [] (mergeWord [] a b) - 1 ∈
        foamRel k n (some [a, b]) [.merge 0] [.merge 0] :=
    .inl (.inl (.inl (.inl (.inr (.inl ⟨[], a, b, [], by rw [e2], hM.symm, hM.symm, .inr rfl⟩)))))
  rw [placed, placed, hM] at hr
  have h' : whisk k [] [WebStep.merge 0] (pieceCell k [] (.cap a b) []) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n) (some [a, b])
        [.merge 0, .split 0 a, .merge 0] [.merge 0] := by
    simpa only [variantRel, List.nil_append, List.cons_append] using
      whisk_mem_ideal [] [WebStep.merge 0] h
  exact notMem_ideal_merge ha hb hab hr (mul_mem_cells hZm hDm)
    (mul_mem_ideal_of_mem_cells' hZm h')

end FurtherTheory
