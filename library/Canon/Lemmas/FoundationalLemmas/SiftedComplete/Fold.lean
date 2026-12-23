import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# Tensor products of families in several variables

The tensor product of a family of `n + 1` objects of a symmetric monoidal infinity-category is
the tensor product of the first `n` of them with the last one.  Hence a tensor product that
preserves colimits of a shape in each of its two variables does so in each of `n` variables.

## Main results

* `FoundationalLemmas.exists_isTensorProduct`: tensor products exist.
* `FoundationalLemmas.areNaturallyEquivalent_fold_succ`: splitting off the last variable.
* `FoundationalLemmas.preservesColimitsOfShape_fold`: colimits in one of several variables.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas

open InfinityCat

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})} {K : SSet.{u}}

/-- Every symmetric monoidal infinity-category has a tensor product. -/
theorem exists_isTensorProduct (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ T, C.IsTensorProduct T := by
  have := quasicategory_underlying C
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁⟩ :=
    exists_family_of_pair (C := C) (fst _ _) (snd _ _)
  refine ⟨W ≫ F, F, ![G₀, G₁], hF, fun i => by fin_cases i <;> assumption, ?_⟩
  change AreNaturallyEquivalent F (lift G₀ G₁ ≫ W ≫ F)
  have e := C.isSymmetricMonoidal.areNaturallyEquivalent_fold_congr (W := 𝟙 _)
    (W' := lift G₀ G₁ ≫ W) hF hF hG₀ hG₁ hG₀ hG₁
    (by simpa using (h₀.comp_left (lift G₀ G₁)).symm)
    (by simpa using (h₁.comp_left (lift G₀ G₁)).symm)
  simpa using e

/-- The fold of a family is the tensor product of the fold of the family without its last
member and the last member. -/
theorem areNaturallyEquivalent_fold_succ (hT : C.IsTensorProduct T) {n : ℕ} {A : SSet.{u}}
    {W : A ⟶ fibre C.proj (NFin.pt (n + 1))} {W' : A ⟶ fibre C.proj (NFin.pt n)}
    {F : (fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    {G : Fin (n + 1) → ((fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    {F' : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    {G' : Fin n → ((fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hF : IsAssociatedFunctor C.proj (NFin.fold (n + 1)) F)
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho (n + 1) i) (G i))
    (hF' : IsAssociatedFunctor C.proj (NFin.fold n) F')
    (hG' : ∀ i, IsAssociatedFunctor C.proj (NFin.rho n i) (G' i))
    (h : ∀ i : Fin n, AreNaturallyEquivalent (W ≫ G i.castSucc) (W' ≫ G' i)) :
    AreNaturallyEquivalent (W ≫ F) (lift (W' ≫ F') (W ≫ G (Fin.last n)) ≫ T) := by
  have := quasicategory_underlying C
  have hp := C.isSymmetricMonoidal
  have hq := hp.isCoCartesianFibration
  let p' : C.total ⟶ nerve FinPtd.{u} := C.proj
  have : Quasicategory (fibre p' (nerveEquiv.symm (FinPtd.of.{u} 1)) : SSet.{u}) :=
    quasicategory_underlying C
  let s : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of 2 :=
    Fin.lastCases (some (1 : Fin 2)) fun _ => some 0
  let r : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n := Fin.lastCases none some
  let H : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of 1 := Fin.lastCases none fun _ => some (0 : Fin 1)
  obtain ⟨S, hS⟩ : ∃ S : (fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 2),
      IsAssociatedFunctor C.proj (nerve.edgeMk (C := FinPtd.{u}) s) S :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨R, hR⟩ : ∃ R : (fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt n),
      IsAssociatedFunctor C.proj (nerve.edgeMk (C := FinPtd.{u}) r) R :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨J, hJ⟩ : ∃ J : (fibre C.proj (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1),
      IsAssociatedFunctor C.proj (nerve.edgeMk (C := FinPtd.{u}) H) J :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨F₂, hF₂⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NFin.fold.{u} 2)
  choose G₂ hG₂ using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (NFin.rho.{u} 2 i)
  have hW' : AreNaturallyEquivalent (W ≫ R) W' :=
    hp.areNaturallyEquivalent_of_rho hG' fun i =>
      ((hR.areNaturallyEquivalent_comp hq (by
          funext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp [CategoryStruct.comp, r, FinPtd.rho, i.castSucc_lt_last.ne']
          · simp [CategoryStruct.comp, r, FinPtd.rho])
        (hG' i) (hG i.castSucc)).comp_left W).trans (h i)
  have h₀ : AreNaturallyEquivalent ((W ≫ S) ≫ G₂ 0) (W' ≫ F') := by
    refine AreNaturallyEquivalent.trans ?_ (hW'.comp_right F')
    exact ((hS.areNaturallyEquivalent_comp hq (by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [CategoryStruct.comp, s, H, FinPtd.rho]) (hG₂ 0) hJ).trans
      (hR.areNaturallyEquivalent_comp hq (by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [CategoryStruct.comp, r, H, FinPtd.fold]) hF' hJ).symm).comp_left W
  have h₁ : AreNaturallyEquivalent ((W ≫ S) ≫ G₂ 1) (W ≫ G (Fin.last n)) :=
    (hS.areNaturallyEquivalent_comp hq (by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp [CategoryStruct.comp, s, FinPtd.rho, Fin.castSucc_ne_last]) (hG₂ 1)
      (hG (Fin.last n))).comp_left W
  refine (AreNaturallyEquivalent.trans ?_
    (areNaturallyEquivalent_tensor_fold hT hF₂ (hG₂ 0) (hG₂ 1) h₀ h₁).symm)
  exact ((hS.areNaturallyEquivalent_comp hq (by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [CategoryStruct.comp, s, FinPtd.fold]) hF₂ hF).comp_left W).symm

/-- If a tensor product preserves colimits of a shape in each variable, so does every fold of a
family in which at most one member is not constant, when that member preserves them. -/
theorem preservesColimitsOfShape_fold (hT : C.IsTensorProduct T)
    (hl : ∀ y, PreservesColimitsOfShape K
      (lift (𝟙 (underlying C.proj : SSet.{u})) (SSet.const y) ≫ T))
    (hr : ∀ x, PreservesColimitsOfShape K
      (lift (SSet.const x) (𝟙 (underlying C.proj : SSet.{u})) ≫ T)) {n : ℕ} {A : SSet.{u}}
    {W : A ⟶ fibre C.proj (NFin.pt n)}
    {F : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    {G : Fin n → ((fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hF : IsAssociatedFunctor C.proj (NFin.fold n) F)
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho n i) (G i)) (i : Fin n)
    {P : A ⟶ (underlying C.proj : SSet.{u})} (hP : PreservesColimitsOfShape K P)
    (hi : AreNaturallyEquivalent (W ≫ G i) P)
    (hne : ∀ j, j ≠ i → ∃ v, AreNaturallyEquivalent (W ≫ G j) (SSet.const v)) :
    PreservesColimitsOfShape K (W ≫ F) := by
  have := quasicategory_underlying C
  have hp := C.isSymmetricMonoidal
  induction n generalizing P with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
      hp.isCoCartesianFibration (NFin.fold.{u} n)
    choose G' hG' using fun j => IsAssociatedFunctor.exists_of_isCoCartesianFibration
      hp.isCoCartesianFibration (NFin.rho.{u} n j)
    intro h x hh
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · obtain ⟨W', hW'⟩ := hp.exists_family_of_members hG' fun j => W ≫ G j.castSucc
      obtain ⟨v, hv⟩ := hne (Fin.last n) i.castSucc_lt_last.ne'
      have e := areNaturallyEquivalent_fold_succ hT hF hG hF' hG' fun j => (hW' j).symm
      have e' := e.trans (((areNaturallyEquivalent_refl _).prod_lift hv).comp_right T)
      refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e' hh.1).2 ?_
      rw [show lift (W' ≫ F') (SSet.const v) ≫ T =
        (W' ≫ F') ≫ lift (𝟙 _) (SSet.const v) ≫ T by
          rw [comp_lift_assoc, Category.comp_id, comp_const], ← Category.assoc]
      exact hl v _ _ (ih hF' hG' i hP ((hW' i).trans hi) (fun j hj =>
        ⟨_, (hW' j).trans (hne j.castSucc fun e => hj (Fin.castSucc_injective _ e)).choose_spec⟩)
        h x hh)
    · choose v hv using fun j : Fin n => hne j.castSucc j.castSucc_lt_last.ne
      obtain ⟨w, hw⟩ := hp.exists_family_of_members hG' fun j =>
        (SSet.const (v j) : (Δ[0] : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))
      have e := areNaturallyEquivalent_fold_succ hT (W' := stdSimplex.isTerminalObj₀.from A ≫ w)
        hF hG hF' hG' fun j => (hv j).trans (by
          simpa using ((hw j).comp_left (stdSimplex.isTerminalObj₀.from A)).symm)
      obtain ⟨z, hz⟩ : ∃ z, (stdSimplex.isTerminalObj₀.from A ≫ w) ≫ F' = SSet.const z :=
        ⟨SSet.yonedaEquiv (w ≫ F'), by
          rw [Category.assoc]
          conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply (w ≫ F'), SSet.yonedaEquiv_symm_zero]
          exact comp_const _ _⟩
      rw [hz] at e
      have e' := e.trans (((areNaturallyEquivalent_refl _).prod_lift hi).comp_right T)
      refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e' hh.1).2 ?_
      rw [show lift (SSet.const z) P ≫ T = P ≫ lift (SSet.const z) (𝟙 _) ≫ T by
        rw [comp_lift_assoc, Category.comp_id, comp_const], ← Category.assoc]
      exact hr z _ _ (hP h x hh)

end FoundationalLemmas
