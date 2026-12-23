import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.OperatorCategory

/-!
# Maps of tuples on homology

A map of tuples of dg modules takes tuples of cycles to cycles, and changing an input by a
boundary changes the value by a boundary, so it gives a multilinear map on homology.

## Main definitions and results

* `LanglandsTheory.classValue`: the value of a map of tuples on classes, with `classValue_mk`,
  `classValue_update_add`, `classValue_eq_zero` and `classValue_comp`.
-/

noncomputable section

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

variable {k : Type v} [CommRing k] {A B : ModuleTuple.{u} k} (G : A ⟶ B) (j : Fin B.index.card)

/-- A tuple of cycles, with their degrees. -/
abbrev cycleTuple {A : ModuleTuple.{u} k} {e : Fin A.index.card → ℤ}
    (x : ∀ c, (A.obj c).cycles (e c)) : ∀ c, (A.obj c).Homog :=
  fun c => ⟨e c, (x c).1, (x c).2.1⟩

variable {e : Fin A.index.card → ℤ}

/-- The value on a tuple of cycles is a cycle. -/
theorem toFun_mem_cycles (x : ∀ c, (A.obj c).cycles (e c)) :
    (G.maps j).toFun (cycleTuple x) ∈ (B.obj j).cycles (∑ c ∈ fibre G.indexHom j, e c) := by
  refine ⟨(G.maps j).mem' (cycleTuple x), ?_⟩
  refine ((G.maps j).d_apply' (cycleTuple x)).trans (Finset.sum_eq_zero fun c hc => ?_)
  rw [show (cycleTuple x c).boundary = ⟨e c - 1, 0, zero_mem _⟩ from
    DGModule.Homog.ext rfl (x c).2.2]
  exact (congrArg _ ((G.maps j).inSlot hc (cycleTuple x) _).map_zero).trans (smul_zero _)

/-- Changing one input by a boundary changes the value by a boundary. -/
theorem toFun_slot_sub_mem_boundaries {a : Fin A.index.card} (ha : a ∈ fibre G.indexHom j)
    (x : ∀ c, (A.obj c).cycles (e c)) {y : (A.obj a).cycles (e a)}
    (hy : y.1 - (x a).1 ∈ (A.obj a).boundaries (e a)) :
    (G.maps j).toFun (DGModule.slot (cycleTuple x) a ⟨e a, y.1, y.2.1⟩) -
        (G.maps j).toFun (cycleTuple x) ∈
      (B.obj j).boundaries (∑ c ∈ fibre G.indexHom j, e c) := by
  obtain ⟨w, hw, hd⟩ := AddSubgroup.mem_map.1 hy
  let z := DGModule.slot (cycleTuple x) a ⟨e a + 1, w, hw⟩
  let s : ℤ := ((before (fibre G.indexHom j) a fun b => (z b).degree).negOnePow : ℤ)
  have hs : s * s = 1 := by
    simp only [s, ← Units.val_mul, ← Int.negOnePow_add]
    rw [Int.negOnePow_even _ ⟨_, rfl⟩, Units.val_one]
  have hzm : (G.maps j).toFun z ∈ (B.obj j).deg ((∑ c ∈ fibre G.indexHom j, e c) + 1) := by
    have h := (G.maps j).mem' z
    rwa [show ∑ c ∈ fibre G.indexHom j, (z c).degree = (∑ c ∈ fibre G.indexHom j, e c) + 1 by
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ (fun c => e c) ha,
        Finset.sum_congr rfl fun b hb => show (z b).degree = e b by
          simp [z, Finset.ne_of_mem_erase hb], show (z a).degree = e a + 1 by simp [z]]
      ring] at h
  have key : (B.obj j).d ((G.maps j).toFun z) = s •
      ((G.maps j).toFun (DGModule.slot (cycleTuple x) a ⟨e a, y.1, y.2.1⟩) -
        (G.maps j).toFun (cycleTuple x)) := by
    refine ((G.maps j).d_apply' z).trans ?_
    rw [Finset.sum_eq_single a (fun b hb hne => ?_) (fun h => (h ha).elim)]
    · refine congrArg (s • ·) ?_
      have hm : y.1 - (x a).1 ∈ (A.obj a).deg (e a) := sub_mem y.2.1 (x a).2.1
      have e₁ : DGModule.slot z a (z a).boundary =
          DGModule.slot (cycleTuple x) a ⟨e a, y.1 - (x a).1, hm⟩ := by
        refine (Function.update_idem _ _ _).trans (congrArg _ ?_)
        exact DGModule.Homog.ext (by simp [z]) (by simpa [z] using hd)
      rw [e₁]
      refine ((map_sub ((G.maps j).inSlot ha (cycleTuple x) (e a)) ⟨y.1, y.2.1⟩
        ⟨(x a).1, (x a).2.1⟩ :) : _ = _).trans ?_
      exact congrArg (((G.maps j).toFun _) - (G.maps j).toFun ·) (Function.update_eq_self _ _)
    · rw [show (z b).boundary = ⟨e b - 1, 0, zero_mem _⟩ from
        DGModule.Homog.ext (by simp [z, hne]) (by simpa [z, hne] using (x b).2.2)]
      exact (congrArg _ ((G.maps j).inSlot hb z _).map_zero).trans (smul_zero _)
  refine AddSubgroup.mem_map.2 ⟨s • (G.maps j).toFun z, zsmul_mem hzm s, ?_⟩
  rw [map_zsmul, key, smul_smul, hs, one_smul]

/-- Homologous tuples of cycles have homologous values. -/
theorem toFun_sub_mem_boundaries (x y : ∀ c, (A.obj c).cycles (e c))
    (h : ∀ c ∈ fibre G.indexHom j, (y c).1 - (x c).1 ∈ (A.obj c).boundaries (e c)) :
    (G.maps j).toFun (cycleTuple y) - (G.maps j).toFun (cycleTuple x) ∈
      (B.obj j).boundaries (∑ c ∈ fibre G.indexHom j, e c) := by
  classical
  suffices H : ∀ U, U ⊆ fibre G.indexHom j →
      (G.maps j).toFun (cycleTuple fun c => if c ∈ U then y c else x c) -
        (G.maps j).toFun (cycleTuple x) ∈
      (B.obj j).boundaries (∑ c ∈ fibre G.indexHom j, e c) by
    refine (congrArg (· - _ ∈ _) ((G.maps j).congr' fun c hc => ?_)).mp (H _ subset_rfl)
    simp [cycleTuple, hc]
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    intro hU
    rw [Finset.insert_subset_iff] at hU
    let z : ∀ c, (A.obj c).cycles (e c) := fun c => if c ∈ U then y c else x c
    have hz : cycleTuple (fun c => if c ∈ insert a U then y c else x c) =
        DGModule.slot (cycleTuple z) a ⟨e a, (y a).1, (y a).2.1⟩ := by
      funext b
      rcases eq_or_ne b a with rfl | hb
      · simp [cycleTuple]
      · simp [cycleTuple, hb, z]
    have hstep := add_mem (toFun_slot_sub_mem_boundaries G j hU.1 z (y := y a)
      (by simpa [z, ha] using h a hU.1)) (ih hU.2)
    rw [sub_add_sub_cancel] at hstep
    exact hz.symm ▸ hstep

/-- The value of a map of tuples on a tuple of classes. -/
def classValue (ξ : ∀ c, (A.obj c).homology (e c)) :
    (B.obj j).homology (∑ c ∈ fibre G.indexHom j, e c) :=
  QuotientAddGroup.mk ⟨_, toFun_mem_cycles G j fun c => (ξ c).out⟩

/-- On classes of cycles it is the class of the value. -/
theorem classValue_mk (x : ∀ c, (A.obj c).cycles (e c)) :
    classValue G j (fun c => QuotientAddGroup.mk (x c)) =
      QuotientAddGroup.mk ⟨_, toFun_mem_cycles G j x⟩ := by
  rw [classValue, QuotientAddGroup.eq]
  refine AddSubgroup.mem_addSubgroupOf.2 ?_
  refine (congrArg (· ∈ _) (neg_add_eq_sub _ _)).mpr (toFun_sub_mem_boundaries G j _ x fun c _ => ?_)
  have h := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (x c) :
    (A.obj c).homology (e c)))
  exact (congrArg (· ∈ _) (neg_add_eq_sub _ _)).mp (AddSubgroup.mem_addSubgroupOf.1 h)

/-- It only depends on the classes at the inputs of the position. -/
theorem classValue_congr {ξ ξ' : ∀ c, (A.obj c).homology (e c)}
    (h : ∀ c ∈ fibre G.indexHom j, ξ c = ξ' c) : classValue G j ξ = classValue G j ξ' := by
  refine congrArg QuotientAddGroup.mk (Subtype.ext ((G.maps j).congr' fun c hc => ?_))
  simp [cycleTuple, h c hc]

/-- It is additive in each input. -/
theorem classValue_update_add {a : Fin A.index.card} (ha : a ∈ fibre G.indexHom j)
    (ξ : ∀ c, (A.obj c).homology (e c)) (u v : (A.obj a).homology (e a)) :
    classValue G j (Function.update ξ a (u + v)) =
      classValue G j (Function.update ξ a u) + classValue G j (Function.update ξ a v) := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ c, (A.obj c).cycles (e c), (fun c => QuotientAddGroup.mk (x c)) = ξ :=
    ⟨fun c => (ξ c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
  induction u using QuotientAddGroup.induction_on with | H u => ?_
  induction v using QuotientAddGroup.induction_on with | H v => ?_
  have hup : ∀ w : (A.obj a).cycles (e a), Function.update
      (fun c => (QuotientAddGroup.mk (x c) : (A.obj c).homology (e c))) a (QuotientAddGroup.mk w) =
      fun c => QuotientAddGroup.mk (Function.update x a w c) := fun w => funext fun c => by
    rcases eq_or_ne c a with rfl | hc <;> simp [*]
  have htup : ∀ w : (A.obj a).cycles (e a), cycleTuple (Function.update x a w) =
      DGModule.slot (cycleTuple x) a ⟨e a, w.1, w.2.1⟩ := fun w => funext fun c => by
    rcases eq_or_ne c a with rfl | hc <;> simp [cycleTuple, *]
  rw [← QuotientAddGroup.mk_add, hup, hup, hup, classValue_mk, classValue_mk, classValue_mk,
    ← QuotientAddGroup.mk_add]
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  change _ = (G.maps j).toFun _ + (G.maps j).toFun _
  simp only [htup]
  exact (G.maps j).map_add' ha (cycleTuple x) u.1 v.1 u.2.1 v.2.1

/-- It vanishes when one of its inputs does. -/
theorem classValue_eq_zero {a : Fin A.index.card} (ha : a ∈ fibre G.indexHom j)
    {ξ : ∀ c, (A.obj c).homology (e c)} (h : ξ a = 0) : classValue G j ξ = 0 := by
  have h₀ := classValue_update_add G j ha ξ 0 0
  rw [add_zero, ← h, Function.update_eq_self] at h₀
  exact left_eq_add.1 h₀

/-- Along a composite it is the value of the values, with the sign of regrouping the inputs. -/
theorem classValue_comp {C : ModuleTuple.{u} k} (G' : B ⟶ C) (l : Fin C.index.card)
    (x : ∀ c, (A.obj c).cycles (e c)) :
    ((G ≫ G').maps l).toFun (cycleTuple x) =
      ((crossing G.indexHom (fibre (G ≫ G').indexHom l) e).negOnePow : ℤ) •
        (G'.maps l).toFun (cycleTuple (e := fun i => ∑ c ∈ fibre G.indexHom i, e c)
          fun i => ⟨_, toFun_mem_cycles G i x⟩) :=
  rfl

end LanglandsTheory

end
