/-
Capping the trinion of `SL₂`.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsCap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearIntegral
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Generators
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Identity
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReductiveProduct
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Cap
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Trinion
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Transport

/-!
# Capping the trinion of `SL₂`

The composite of the cap with the trinion is the cotangent bundle.

## Main results

* `FurtherTheorems.MooreTachikawa.isComposite_slTwoCap_slTwoTrinion`: the composite.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open GarsideBaxter.MooreTachikawa GarsideBaxter.MooreTachikawa.SlTwo
open HamiltonianWitness (trivialAction trivialGroup)
open LaurentPolynomial (T)
open SlTwo (Lie mat)

namespace FurtherTheorems.MooreTachikawa

/-- The group `SL_n` is reductive. -/
theorem isReductive_specialLinear (n : ℕ) : IsReductive ℂ (specialLinear n).functions :=
  have ⟨_, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup n
  SatakeCategory.isReductive_of_isActSemisimple (isActSemisimple_of_isNormalizedIntegral hμ)

namespace SlTwoCap

/-- The functions on the trinion times the cap that the middle group fixes. -/
theorem mem_invariants_iff {x : (pantsCap variety).carrier} :
    x ∈ Correspondence.invariants slTwoTrinion.reverse slTwoCap.reverse ↔
      x ∈ pairInvariants (pantsCap variety) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr () := by
  have h : ∀ g, pairAct (pantsCap variety) (fun _ : Unit ↦ .inl 2) (fun _ ↦ .inr ()) () g =
      Algebra.TensorProduct.map ((pants.action 2).act g) (action.act g) := fun g ↦
    (congrArg₂ AlgHom.comp (prod_act_inl 2 g) (prod_act_inr () g)).trans
      (Algebra.TensorProduct.map_comp _ _ _ _).symm
  refine Correspondence.mem_invariants.trans (Iff.trans ?_ mem_pairInvariants.symm)
  exact ⟨fun hx _ g ↦ (DFunLike.congr_fun (h g) x).trans (hx g),
    fun hx g ↦ (DFunLike.congr_fun (h g) x).symm.trans (hx () g)⟩

/-- The functions that vanish where the moment map of the middle group does. -/
theorem zeroLocusIdeal_eq :
    Correspondence.zeroLocusIdeal slTwoTrinion.reverse slTwoCap.reverse =
      (pairIdeal (pantsCap variety) (fun _ : Unit ↦ .inl 2) fun _ ↦ .inr ()).radical := by
  have h : (fun p : Unit × Lie ↦ ((pantsCap variety).action (.inl 2)).comoment p.2 +
      ((pantsCap variety).action (.inr ())).comoment p.2) = (fun ξ ↦
        (pants.action 2).comoment ξ ⊗ₜ[ℂ] (1 : variety.carrier) +
          (1 : pants.carrier) ⊗ₜ[ℂ] action.comoment ξ) ∘ Prod.snd :=
    funext fun p ↦ congrArg₂ (· + ·) (prod_comoment_inl 2 p.2) (prod_comoment_inr () p.2)
  exact congrArg (fun S : Set (pants.carrier ⊗[ℂ] variety.carrier) ↦ (Ideal.span S).radical)
    ((congrArg Set.range h).trans (Prod.snd_surjective.range_comp _)).symm

/-- The lifts of the entries of the group and of the fibre coordinates. -/
def generatorLift : (Fin 2 × Fin 2) ⊕ Lie → (pantsCap variety).carrier :=
  Sum.elim (fun p ↦ groupLift coordinates p.1 p.2) fibreLift

/-- The lifts restrict to generators of the functions on the cotangent bundle. -/
theorem adjoin_sliceMap_generatorLift :
    Algebra.adjoin ℂ (sliceMap coordinates '' Set.range generatorLift) = ⊤ := by
  let A := Algebra.adjoin ℂ (sliceMap coordinates '' Set.range generatorLift)
  have h : Function.Surjective A.val := by
    refine surjective_of_entryFunction (n := 2) (A := A) A.val (fun i j ↦ ?_) fun η ↦ ?_
    exacts [⟨⟨_, Algebra.subset_adjoin ⟨_, ⟨.inl (i, j), rfl⟩, rfl⟩⟩, sliceMap_groupLift i j⟩,
      ⟨⟨_, Algebra.subset_adjoin ⟨_, ⟨.inr η, rfl⟩, rfl⟩⟩, sliceMap_fibreLift η⟩]
  exact A.range_val.symm.trans ((AlgHom.range_eq_top _).2 h)

/-- The first two legs on the trinion times the cap. -/
theorem act_trinion (g : (prodGroup (specialLinear 2) (specialLinear 2)).Point)
    (x : (pantsCap variety).carrier) : Algebra.TensorProduct.map
        ((prodAction _ _ SlTwoTrinion.commutingActions).act g) (AlgHom.id ℂ variety.carrier) x =
      ((pantsCap variety).action (.inl 0)).act (pointFst g)
        (((pantsCap variety).action (.inl 1)).act (pointSnd g) x) := by
  rw [show (prodAction _ _ SlTwoTrinion.commutingActions).act g =
      ((pants.action 0).act (pointFst g)).comp ((pants.action 1).act (pointSnd g)) from
        AlgHom.ext (prodAction_act _ _ _ g), prod_act_inl, prod_act_inl]
  exact DFunLike.congr_fun
    (Algebra.TensorProduct.map_comp _ _ (AlgHom.id ℂ variety.carrier) (AlgHom.id ℂ _)) x

/-- The trivial group on the trinion times the cap. -/
theorem act_cap (k : trivialGroup.Point) (x : (pantsCap variety).carrier) :
    Algebra.TensorProduct.map (AlgHom.id ℂ pants.carrier) (slTwoCap.source.act k) x = x := by
  have h : slTwoCap.source.act k = AlgHom.id ℂ variety.carrier :=
    AlgHom.ext (trivialAction_act variety.poisson k)
  rw [h]
  exact DFunLike.congr_fun Algebra.TensorProduct.map_id x

/-- The scaling of the trinion times the cap. -/
abbrev scale (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    (pantsCap variety).carrier →ₐ[ℂ] (pantsCap variety).carrier :=
  Algebra.TensorProduct.map (slTwoTrinion.scaling.act t) (slTwoCap.scaling.act t)

/-- The scaling on the functions on the trinion. -/
theorem scale_inPants (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (p : pants.carrier) :
    scale t (inPants p) = inPants (slTwoTrinion.scaling.act t p) :=
  (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (_ ⊗ₜ ·) (map_one _))

/-- The scaling on the functions on the cap. -/
theorem scale_inCap (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (c : variety.carrier) :
    scale t (inCap c) = inCap (slTwoCap.scaling.act t c) :=
  (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ _) (map_one _))

/-- The lifts of the entries have weight zero. -/
theorem scale_groupLift (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (i j : Fin 2) :
    scale t (groupLift coordinates i j) = groupLift coordinates i j := by
  have hT : t (T 1) * t (T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    exact map_one t
  have h : ∀ u a, scale t (inPants (pantsVar u) * capColumn coordinates a) =
      inPants (pantsVar u) * capColumn coordinates a := fun u a ↦ by
    rw [map_mul, scale_inPants, capColumn, scale_inCap,
      show slTwoTrinion.scaling.act t (pantsVar u) = t (T 1) • pantsVar u from
        SlTwoTrinion.scaling_act t (SlTwoTrinion.var_mem u),
      show slTwoCap.scaling.act t (coordinates.symm (.C (entryFunction 2 a 1))) =
        t (T (-1)) • coordinates.symm (.C (entryFunction 2 a 1)) from
        scaling_act t (entry_mem a 1), map_smul, map_smul, smul_mul_smul_comm, hT, one_smul]
  have h' : ∀ k, scale t (glueEntry coordinates i k) = glueEntry coordinates i k := fun k ↦ by
    rw [glueEntry, map_sub, h, h]
  revert j
  exact Fin.forall_fin_two.2 ⟨(map_neg _ _).trans (congrArg Neg.neg (h' 1)), h' 0⟩

/-- The lifts of the fibre coordinates have weight two. -/
theorem scale_fibreLift (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (η : Lie) :
    scale t (fibreLift η) = t (T 2) • fibreLift η := by
  rw [fibreLift_eq, map_neg, scale_inPants, smul_neg, ← map_smul]
  exact congrArg (fun p ↦ -inPants p) (SlTwoTrinion.scaling_act t (SlTwoTrinion.comoment_mem 1 η))

end SlTwoCap

open SlTwoCap in
/-- The composite of the cap with the trinion is the cotangent bundle. -/
theorem isComposite_slTwoCap_slTwoTrinion {C : Correspondence (specialLinear 2) (specialLinear 2)}
    (hC : C.IsCotangent) : slTwoCap.IsComposite slTwoTrinion C.toTarget := by
  obtain ⟨e, he⟩ := hC
  let σ : (pantsCap variety).carrier →ₐ[ℂ] C.carrier := e.toAlgHom.comp (sliceMap coordinates)
  have hg : ∀ i j, σ (groupLift coordinates i j) = e (baseFunction (entryFunction 2 i j)) :=
    fun i j ↦ congrArg e (sliceMap_groupLift i j)
  have hf : ∀ η, σ (fibreLift η) = e (fibreFunction η) := fun η ↦ congrArg e (sliceMap_fibreLift η)
  have hbase : ∀ z, baseFunction z = (Algebra.TensorProduct.includeLeft :
      (specialLinear 2).functions →ₐ[ℂ] (specialLinear 2).CotangentFunctions) z := fun _ ↦ rfl
  have hfg : ∀ η i j, σ ((pantsCap variety).poisson.bracket (fibreLift η)
      (groupLift coordinates i j)) = C.poisson.bracket (σ (fibreLift η))
        (σ (groupLift coordinates i j)) := fun η i j ↦ by
    rw [bracket_fibreLift_groupLift, hf, hg, he.bracket_fibre_base, map_neg, map_add, map_smul,
      map_smul, hg, hg]
    refine congrArg Neg.neg (Eq.trans ?_ (congrArg (fun z ↦ e (baseFunction z))
      (leftInvariant_entry η i j)).symm)
    simp only [hbase, Fin.sum_univ_two, map_add, map_smul]
    rfl
  have hgen : Algebra.adjoin ℂ (σ '' Set.range generatorLift) = ⊤ := by
    rw [AlgHom.coe_comp, Set.image_comp, ← AlgHom.map_adjoin, adjoin_sliceMap_generatorLift,
      Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 e.surjective
  suffices slTwoTrinion.reverse.IsComposite slTwoCap.reverse C.toTarget.reverse from this.reverse
  refine Correspondence.isComposite_of_generators (isReductive_specialLinear 2) σ
    (s := Set.range generatorLift) ?_ ?_ (fun x hx ↦ ?_) ?_ (fun g ↦ ?_) (fun k ↦ ?_) fun t ↦ ?_
  · rintro _ ⟨⟨i, j⟩ | η, rfl⟩
    exacts [mem_invariants_iff.2 (groupLift_mem isCapCoordinates i j),
      mem_invariants_iff.2 (fibreLift_mem η)]
  · exact hgen
  · rw [zeroLocusIdeal_eq]
    exact (map_eq_zero_iff e e.injective).trans
      (mem_radical_iff_sliceMap_eq_zero isCapCoordinates (mem_invariants_iff.1 hx)).symm
  · rintro _ ⟨⟨i, j⟩ | η, rfl⟩ _ ⟨⟨i', j'⟩ | η', rfl⟩
    · show σ ((pantsCap variety).poisson.bracket (groupLift coordinates i j)
        (groupLift coordinates i' j')) = C.poisson.bracket (σ (groupLift coordinates i j))
          (σ (groupLift coordinates i' j'))
      rw [bracket_groupLift isCapCoordinates, map_zero, hg, hg, he.bracket_base]
    · show σ ((pantsCap variety).poisson.bracket (groupLift coordinates i j) (fibreLift η')) =
        C.poisson.bracket (σ (groupLift coordinates i j)) (σ (fibreLift η'))
      rw [(pantsCap variety).poisson.bracket_swap, map_neg, hfg, C.poisson.bracket_swap, neg_neg]
    · exact hfg η i' j'
    · show σ ((pantsCap variety).poisson.bracket (fibreLift η) (fibreLift η')) =
        C.poisson.bracket (σ (fibreLift η)) (σ (fibreLift η'))
      rw [hf, hf, he.bracket_fibre, ← hf]
      simp only [fibreLift, map_neg, LinearMap.neg_apply, neg_neg, HamiltonianAction.comoment_lie]
  · have h1 : ∀ k i j, σ (((pantsCap variety).action (.inl 1)).act k (groupLift coordinates i j)) =
        C.target.act k (σ (groupLift coordinates i j)) := fun k i j ↦ by
      rw [act_one_groupLift, hg, he.target_base, rightShift_entryFunction, map_add, map_smul,
        map_smul, hg, hg]
      simp only [hbase, Fin.sum_univ_two, map_add, map_smul]
    have h0 : ∀ k i j, σ (((pantsCap variety).action (.inl 0)).act k (groupLift coordinates i j)) =
        C.source.act k (σ (groupLift coordinates i j)) := fun k i j ↦ by
      rw [act_zero_groupLift, hg, he.source_base, leftShift_entryFunction, pointMatrix_pointInv,
        map_add, map_smul, map_smul, hg, hg]
      simp only [hbase, Fin.sum_univ_two, map_add, map_smul]
    rintro _ ⟨u, rfl⟩
    refine (congrArg σ (act_trinion g (generatorLift u))).trans (Eq.trans ?_
      (prodAction_act C.source C.target C.commutingActions g (σ (generatorLift u))).symm)
    rcases u with ⟨i, j⟩ | η
    · show σ (((pantsCap variety).action (.inl 0)).act (pointFst g)
        (((pantsCap variety).action (.inl 1)).act (pointSnd g) (groupLift coordinates i j))) =
          C.source.act (pointFst g) (C.target.act (pointSnd g) (σ (groupLift coordinates i j)))
      rw [← h1, act_one_groupLift]
      simp only [map_add, map_smul, h0]
    · show σ (((pantsCap variety).action (.inl 0)).act (pointFst g)
        (((pantsCap variety).action (.inl 1)).act (pointSnd g) (fibreLift η))) =
          C.source.act (pointFst g) (C.target.act (pointSnd g) (σ (fibreLift η)))
      rw [hf, he.target_fibre, he.source_fibre, ← hf]
      simp only [fibreLift, map_neg, HamiltonianAction.act_comoment_adjoint]
      rw [(pantsCap variety).act_comoment _ _ (by simp)]
  · rintro _ ⟨u, rfl⟩
    exact (congrArg σ (act_cap k (generatorLift u))).trans
      (trivialAction_act C.poisson k (σ (generatorLift u))).symm
  · rintro _ ⟨⟨i, j⟩ | η, rfl⟩
    · refine (congrArg σ (scale_groupLift t i j)).trans ?_
      exact (hg i j).trans ((congrArg (C.scaling.act t) (hg i j)).trans (he.scaling_base t _)).symm
    · refine (congrArg σ (scale_fibreLift t η)).trans ((map_smul σ _ _).trans ?_)
      exact (congrArg _ (hf η)).trans
        ((congrArg (C.scaling.act t) (hf η)).trans (he.scaling_fibre t _)).symm

end FurtherTheorems.MooreTachikawa
