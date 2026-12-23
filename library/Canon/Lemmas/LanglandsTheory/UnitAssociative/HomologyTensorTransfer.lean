import Canon.Lemmas.LanglandsTheory.UnitAssociative.EdgeSquares
import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensor

/-!
# Changes of maps of tuples that are tensor products on homology

Being a tensor product on homology only depends on the values on tuples of cycles up to
boundaries, and composing with a map that has one input, inverse up to boundaries to another,
keeps it.

## Main definitions and results

* `LanglandsTheory.unaryClass`: the map on homology of a map with one input;
* `LanglandsTheory.IsHomologyTensor.of_homologous`, `LanglandsTheory.IsHomologyTensor.comp_unary`,
  `LanglandsTheory.isHomologyTensor_conj`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A B C : ModuleTuple.{u} k} {G G' : A ⟶ B}

/-- Maps homologous on cycles have the same values on classes. -/
theorem apply_classValue_eq_of_homologous (hG : IsHomologousOnCycles G G')
    (hI : G.indexHom = G'.indexHom) (j : Fin B.index.card) {β : Sort*}
    (F : ∀ n, (B.obj j).homology n → β) {e : Fin A.index.card → ℤ}
    (ξ : ∀ c, (A.obj c).homology (e c)) :
    F _ (classValue G j ξ) = F _ (classValue G' j ξ) := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ c, (A.obj c).cycles (e c), (fun c => QuotientAddGroup.mk (x c)) = ξ :=
    ⟨fun c => (ξ c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
  have hs : ∑ c ∈ fibre G.indexHom j, e c = ∑ c ∈ fibre G'.indexHom j, e c := by rw [hI]
  rw [classValue_mk, classValue_mk]
  have hmem : (G.maps j).toFun (cycleTuple x) ∈
      (B.obj j).cycles (∑ c ∈ fibre G'.indexHom j, e c) :=
    (congrArg (fun m => _ ∈ (B.obj j).cycles m) hs).mp (toFun_mem_cycles G j x)
  refine (apply_mk_congr F hs rfl _ hmem).trans (congrArg (F _) (sub_eq_zero.1 ?_))
  rw [← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (hG j x))

/-- Homologous maps with the same positions are tensor products on homology together. -/
theorem IsHomologyTensor.of_homologous {j : Fin B.index.card} (h : IsHomologyTensor G j)
    (hG : IsHomologousOnCycles G G') (hI : G.indexHom = G'.indexHom) : IsHomologyTensor G' j := by
  refine ⟨fun P hP n => h.span P (fun e ξ => ?_) n, fun φ => ?_⟩
  · exact (apply_classValue_eq_of_homologous hG hI j (fun m z => z ∈ P m) ξ).mpr (hP e ξ)
  · obtain ⟨Φ, hΦ⟩ := h.detect φ
    refine ⟨Φ, fun e ξ => ((apply_classValue_eq_of_homologous hG hI j (fun m z => Φ m z) ξ).symm.trans
      (hΦ e ξ)).trans ?_⟩
    rw [hI]

section Unary

variable (g : B ⟶ C) (l : Fin C.index.card) {i : Fin B.index.card}
  (hi : fibre g.indexHom l = {i})

/-- The cycle at one position, with zero at the others. -/
def singleCycle {n : ℤ} (i : Fin B.index.card) (x : (B.obj i).cycles n) :
    ∀ c, (B.obj c).cycles n :=
  Function.update (fun _ => 0) i x

include hi in
/-- The degree of the values of a map with one input. -/
theorem sum_fibre_const (n : ℤ) : ∑ _c ∈ fibre g.indexHom l, n = n := by
  rw [hi, Finset.sum_singleton]

include hi in
/-- The value of a map with one input is a cycle of the degree of the input. -/
theorem toFun_singleCycle_mem {n : ℤ} (x : (B.obj i).cycles n) :
    (g.maps l).toFun (cycleTuple (singleCycle i x)) ∈ (C.obj l).cycles n := by
  exact (congrArg (fun m => _ ∈ (C.obj l).cycles m) (sum_fibre_const g l hi n)).mp
    (toFun_mem_cycles g l (singleCycle i x))

/-- The map on homology of a map with one input. -/
def unaryClass (n : ℤ) : (B.obj i).homology n →+ (C.obj l).homology n :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun x => QuotientAddGroup.mk
      (⟨_, toFun_singleCycle_mem g l hi x⟩ : (C.obj l).cycles n)) fun x y => by
        rw [← QuotientAddGroup.mk_add]
        refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
        have ht : ∀ z : (B.obj i).cycles n, (g.maps l).toFun (cycleTuple (singleCycle i z)) =
            (g.maps l).toFun (DGModule.slot (cycleTuple (singleCycle i x)) i ⟨n, z.1, z.2.1⟩) :=
          fun z => congrArg _ (funext fun c => by
            rcases eq_or_ne c i with rfl | hc <;> simp [cycleTuple, singleCycle, *])
        exact (ht (x + y)).trans (((g.maps l).map_add' (hi.symm ▸ Finset.mem_singleton_self i) _
          x.1 y.1 x.2.1 y.2.1).trans (congrArg₂ (· + ·) (ht x).symm (ht y).symm)))
    fun x hx => by
      refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
      have h := toFun_sub_mem_boundaries g l (singleCycle i (0 : (B.obj i).cycles n))
        (singleCycle i x) fun c hc => by
          obtain rfl : c = i := Finset.mem_singleton.1 (hi ▸ hc)
          simpa [singleCycle] using AddSubgroup.mem_addSubgroupOf.1 hx
      replace h := (congrArg (fun m => _ ∈ (C.obj l).boundaries m)
        (sum_fibre_const g l hi n)).mp h
      refine (congrArg (· ∈ (C.obj l).boundaries n) ?_).mp h
      rw [show (g.maps l).toFun (cycleTuple (singleCycle i (0 : (B.obj i).cycles n))) = 0 from
        ((g.maps l).congr' (y := DGModule.slot (cycleTuple (singleCycle i (0 : (B.obj i).cycles n))) i
          ⟨n, (0 : (B.obj i).deg n).1, (0 : (B.obj i).deg n).2⟩) fun c hc => by
            obtain rfl : c = i := Finset.mem_singleton.1 (hi ▸ hc)
            simp [singleCycle, cycleTuple]).trans ((g.maps l).inSlot (a := i)
            (hi.symm ▸ Finset.mem_singleton_self i)
            (cycleTuple (singleCycle i (0 : (B.obj i).cycles n))) n).map_zero]
      exact sub_zero _

/-- The map on homology, on representatives. -/
theorem unaryClass_mk {n : ℤ} (x : (B.obj i).cycles n) :
    unaryClass g l hi n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨_, toFun_singleCycle_mem g l hi x⟩ :=
  rfl

include hi in
/-- The inputs of a composite with a map with one input are those over that input. -/
theorem fibre_comp_eq (G : A ⟶ B) : fibre (G ≫ g).indexHom l = fibre G.indexHom i := by
  ext a
  have h := (isPreimage_fibre G.indexHom g.indexHom l).sum fun b => if b = a then (1 : ℤ) else 0
  rw [hi, Finset.sum_singleton] at h
  simp only [Finset.sum_ite_eq'] at h
  change a ∈ fibre (G.indexHom ≫ g.indexHom) l ↔ _
  split_ifs at h with h₁ h₂ h₂ <;> simp_all

/-- Maps with one input that are inverse up to boundaries are inverse on homology. -/
theorem unaryClass_leftInverse (g' : C ⟶ B) (hi' : fibre g'.indexHom i = {l})
    (h : IsHomologousOnCycles (g ≫ g') (𝟙 B)) (n : ℤ) :
    Function.LeftInverse (unaryClass g' i hi' n) (unaryClass g l hi n) := by
  intro u
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [unaryClass_mk, unaryClass_mk]
  refine sub_eq_zero.1 ?_
  rw [← QuotientAddGroup.mk_sub]
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  have hb := h i (singleCycle i x)
  have h1 : ((𝟙 B : B ⟶ B).maps i).toFun (cycleTuple (singleCycle i x)) = x.1 :=
    (show (singleCycle i x i).1 = x.1 by simp [singleCycle])
  have hI : ∑ _c ∈ fibre (𝟙 B : B ⟶ B).indexHom i, n = n := by
    rw [show fibre (𝟙 B : B ⟶ B).indexHom i = {i} from ModuleTuple.fibre_id i,
      Finset.sum_singleton]
  replace hb := (congrArg (fun m => _ ∈ (B.obj i).boundaries m) hI).mp hb
  refine (congrArg (· ∈ (B.obj i).boundaries n) (congrArg₂ (· - ·) ?_ h1)).mp hb
  rw [classValue_comp, crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · refine (g'.maps i).congr' fun c hc => ?_
    obtain rfl : c = l := Finset.mem_singleton.1 (hi' ▸ hc)
    exact DGModule.Homog.ext (sum_fibre_const g c hi n) (by simp [singleCycle])
  · rintro a ha b hb ⟨-, i₁, i₂, h₁, h₂, hlt⟩
    have key : ∀ c ∈ fibre (g ≫ g').indexHom i, ∀ d, g.indexHom c = some d → d = l := by
      intro c hc d hd
      rw [fibre_comp_eq g' i hi' g] at hc
      exact Option.some_injective _ (hd.symm.trans (mem_fibre.1 hc))
    obtain rfl := key a ha i₁ h₁
    obtain rfl := key b hb i₂ h₂
    exact lt_irrefl _ hlt

/-- The value of a composite with a map with one input is the image of the value. -/
theorem apply_classValue_comp (G : A ⟶ B) {β : Sort*} (F : ∀ n, (C.obj l).homology n → β)
    {e : Fin A.index.card → ℤ} (ξ : ∀ c, (A.obj c).homology (e c)) :
    F _ (classValue (G ≫ g) l ξ) = F _ (unaryClass g l hi _ (classValue G i ξ)) := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ c, (A.obj c).cycles (e c), (fun c => QuotientAddGroup.mk (x c)) = ξ :=
    ⟨fun c => (ξ c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
  rw [classValue_mk, classValue_mk, unaryClass_mk]
  have hS := fibre_comp_eq g l hi G
  refine apply_mk_congr F (by rw [hS]) ?_ _ _
  rw [classValue_comp, crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · refine (g.maps l).congr' fun c hc => ?_
    obtain rfl : c = i := Finset.mem_singleton.1 (hi ▸ hc)
    simp [cycleTuple, singleCycle]
  · rintro a ha b hb ⟨-, i₁, i₂, h₁, h₂, hlt⟩
    rw [hS] at ha hb
    obtain rfl := Option.some_injective _ (h₁.symm.trans (mem_fibre.1 ha))
    obtain rfl := Option.some_injective _ (h₂.symm.trans (mem_fibre.1 hb))
    exact lt_irrefl _ hlt

/-- A composite with a map with one input that is bijective on homology keeps tensor products on
homology. -/
theorem IsHomologyTensor.comp_unary {G : A ⟶ B} (h : IsHomologyTensor G i)
    (hb : ∀ n, Function.Bijective (unaryClass g l hi n)) : IsHomologyTensor (G ≫ g) l := by
  refine ⟨fun P hP n => ?_, fun φ => ?_⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨z, rfl⟩ := (hb n).2 y
    have htop := h.span (fun m => (P m).comap (unaryClass g l hi m))
      (fun e ξ => (apply_classValue_comp g l hi G (fun m z => z ∈ P m) ξ).mp (hP e ξ)) n
    exact (SetLike.ext_iff.1 htop z).2 trivial
  · obtain ⟨Φ, hΦ⟩ := h.detect φ
    refine ⟨fun n => (Φ n).comp (AddEquiv.ofBijective _ (hb n)).symm.toAddMonoidHom,
      fun e ξ => ?_⟩
    refine (apply_classValue_comp g l hi G (fun m z => ((Φ m).comp
      (AddEquiv.ofBijective _ (hb m)).symm.toAddMonoidHom) z) ξ).trans
      (((congrArg (Φ _) ((AddEquiv.ofBijective _ (hb _)).symm_apply_apply _)).trans
        (hΦ e ξ)).trans ?_)
    rw [fibre_comp_eq g l hi G]

/-- A map with one input with an inverse up to boundaries is bijective on homology. -/
theorem bijective_unaryClass (g' : C ⟶ B) (hi' : fibre g'.indexHom i = {l})
    (h : IsHomologousOnCycles (g ≫ g') (𝟙 B)) (h' : IsHomologousOnCycles (g' ≫ g) (𝟙 C))
    (n : ℤ) : Function.Bijective (unaryClass g l hi n) :=
  ⟨(unaryClass_leftInverse g l hi g' hi' h n).injective,
    (unaryClass_leftInverse g' i hi' g hi h' n).surjective⟩

end Unary

/-- Renaming both tuples keeps tensor products on homology. -/
theorem isHomologyTensor_conj {A' B' : ModuleTuple.{u} k} (p : A' = A) (q : B = B')
    (h : ∀ j, (fibre G.indexHom j).Nonempty → IsHomologyTensor G j) (j : Fin B'.index.card)
    (hj : (fibre (eqToHom p ≫ G ≫ eqToHom q).indexHom j).Nonempty) :
    IsHomologyTensor (eqToHom p ≫ G ≫ eqToHom q) j := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hj ⊢
  exact h j hj

end LanglandsTheory

end
