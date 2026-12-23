import Canon.Lemmas.FurtherTheory.Webster.EmptyRow
import Canon.Lemmas.FloerLinks.Webster.CapQuotient
import Canon.Lemmas.FloerLinks.Webster.PairClass

/-!
# The bimodule of a coevaluation over the empty row

When a cap is placed over no other strands, its bimodule is the module `L_λ` of its two ends: the
algebra above is the ground field, there is only one place of the maximum, and the relations of
the cap are what is killed in `L_λ`.

## Main definitions

* `FurtherTheory.WebsterCups.pairEquiv`: the bimodule is `L_λ`.

## Main statements

* `FurtherTheory.WebsterCups.mem_emptyRowRelations_iff`: the relations of the cap are what is
  killed in `L_λ`.
-/

universe u v

open scoped TensorProduct

namespace FurtherTheory.WebsterCups

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open FloerLinks.Webster.InsertDescent
open KLR.StendhalAlgebra (Gen)

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

section Relations

variable [DecidableEq I] (C : CartanDatum I) (D : ℕ) (w : List I) (lam mu : I → ℕ)
  [Fact (IsParameterPolynomials C Q)]

/-- The left ideal of the relations of the cap. -/
noncomputable abbrev emptyRowRelations :
    Submodule (EmptyRowAlgebra Q C w lam mu) (EmptyRowAlgebra Q C w lam mu) :=
  Submodule.span _ (capKilled C Q D w ![lam, mu] (0 : Fin 1) (0 : Multiset I) :
    Set (EmptyRowAlgebra Q C w lam mu))

/-- A relation of the cap lies in the left ideal. -/
theorem mem_emptyRowRelations_of_isCapRelation {z : EmptyRowAlgebra Q C w lam mu}
    (hz : IsCapRelation C Q D w (lamPlus := ![lam, mu]) (j := (0 : Fin 1)) (ν := 0) z) :
    z ∈ emptyRowRelations Q C D w lam mu := by
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component
    (GradedModuleCatB.regular (capGrading C Q D w ![lam, mu] (0 : Fin 1) 0)).isInternal z
  rw [← hs]
  exact sum_mem fun n _ => Submodule.subset_span
    (M := (GradedModuleCatB.regular (capGrading C Q D w ![lam, mu] (0 : Fin 1) 0)).carrier)
    (R := EmptyRowAlgebra Q C w lam mu) ⟨z, hz, n, rfl⟩

omit [DecidableEq I] in
/-- The algebra of the bimodule and the block have the same degrees. -/
theorem emptyRowEquiv_mem_iff {n : ℤ} {t : EmptyRowAlgebra Q C w lam mu} :
    emptyRowEquiv Q C w lam mu t ∈ grading C Q D ![lam, mu] (content C w lam) n ↔
      t ∈ capGrading C Q D w ![lam, mu] (0 : Fin 1) (0 : Multiset I) n := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · let b : BelowBlock Q C w lam mu :=
      (belowEquiv Q C w lam mu).symm (emptyRowEquiv Q C w lam mu t)
    have hb : belowEquiv Q C w lam mu b = emptyRowEquiv Q C w lam mu t :=
      AlgEquiv.apply_symm_apply _ _
    have h : (1 ⊗ₜ b : EmptyRowAlgebra Q C w lam mu) ∈
        capGrading C Q D w ![lam, mu] (0 : Fin 1) (0 : Multiset I) (0 + n) :=
      FloerLinks.Webster.pureTensor_mem
        (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D))
        ((blockEquiv_mem_grading Q ![lam, mu] C D _).1 (hb.symm ▸ ht))
    have e : (1 ⊗ₜ b : EmptyRowAlgebra Q C w lam mu) = t :=
      (emptyRowEquiv Q C w lam mu).injective ((emptyRowEquiv_one_tmul Q C w lam mu b).trans hb)
    exact zero_add n ▸ e ▸ h
  · induction ht using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
    | smul c t _ ht => rw [map_smul]; exact Submodule.smul_mem _ c ht
    | mem t ht =>
      obtain ⟨a, b, hab, v, hv, b', hb, rfl⟩ := ht
      obtain ⟨r, rfl⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q _).2 v
      suffices h : r • belowEquiv Q C w lam mu b' ∈
          grading C Q D ![lam, mu] (content C w lam) n from
        (congrArg (· ∈ grading C Q D ![lam, mu] (content C w lam) n)
          (emptyRowEquiv_algebraMap_tmul Q C w lam mu r b')).mpr h
      by_cases ha : a = 0
      · subst ha
        rw [zero_add] at hab
        subst hab
        exact Submodule.smul_mem _ r ((blockEquiv_mem_grading Q ![lam, mu] C D _).2 hb)
      · have h0 := (AddSubgroup.eq_bot_iff_forall _).1
          (TensorProductAlgebra.regularZero_deg_of_ne (form C D) (symmetrizer C D) Q _ ha) _ hv
        rw [(TensorProductAlgebra.algebraMap_zero_bijective Q _).1 (h0.trans (map_zero _).symm),
          zero_smul]
        exact zero_mem _

/-- An additive map that keeps degrees commutes with taking components. -/
theorem component_map {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {𝒳 : ℤ → AddSubgroup X}
    {𝒴 : ℤ → AddSubgroup Y} (hX : DirectSum.IsInternal 𝒳) (hY : DirectSum.IsInternal 𝒴)
    (f : X →+ Y) (hf : ∀ n, ∀ x ∈ 𝒳 n, f x ∈ 𝒴 n) (n : ℤ) (x : X) :
    GradedModule.component hY n (f x) = f (GradedModule.component hX n x) := by
  induction x using GradedModule.induction_of_isInternal hX with
  | zero => simp only [map_zero]
  | homogeneous l x hx =>
    by_cases h : l = n
    · subst h
      rw [GradedModule.component_of_mem hY (hf _ _ hx), GradedModule.component_of_mem hX hx]
    · rw [GradedModule.component_of_mem_ne hY (hf _ _ hx) h,
        GradedModule.component_of_mem_ne hX hx h, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The relations of the cap are what is killed in `L_λ`. -/
theorem mem_emptyRowRelations_iff (y : EmptyRowAlgebra Q C w lam mu) :
    y ∈ emptyRowRelations Q C D w lam mu ↔
      emptyRowEquiv Q C w lam mu y ∈ pairRelations Q C D w lam mu := by
  let S := pairRelations Q C D w lam mu
  let R := emptyRowRelations Q C D w lam mu
  let ε := emptyRowEquiv Q C w lam mu
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
    | smul c t _ ht => rw [smul_eq_mul, map_mul]; exact S.smul_mem _ ht
    | mem t ht =>
      obtain ⟨z, hz, n, rfl⟩ := ht
      have hn := (GradedModuleCatB.isHomogeneous_iff_component_mem _).1
        (GradedModuleCatB.isHomogeneous_span (exists_deg_of_mem_killed C Q D w lam mu)) n _
          (emptyRowEquiv_mem_pairRelations Q C D w lam mu hz)
      have hc := component_map
        (GradedModuleCatB.regular (capGrading C Q D w ![lam, mu] (0 : Fin 1) 0)).isInternal
        (GradedModuleCatB.regular (grading C Q D ![lam, mu] (content C w lam))).isInternal
        ε.toLinearMap.toAddMonoidHom (fun n x hx => (emptyRowEquiv_mem_iff Q C D w lam mu).2 hx) n z
      exact hc ▸ hn
  · obtain ⟨x⟩ := nonempty_capPlace lam mu
    obtain ⟨v, hv⟩ : ∃ v : FreeAlgebra k (Gen ![lam, mu] (content C w lam)),
        TensorProductAlgebra.flip Q ![lam, mu]
          (TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.mk Q ![lam, mu] v)) = ε y := by
      obtain ⟨z, hz⟩ :=
        TensorProductAlgebra.mk_surjective Q _ (TensorProductAlgebra.flip Q ![lam, mu] (ε y))
      obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ z
      exact ⟨v, by rw [hz, TensorProductAlgebra.flip_flip]⟩
    have h2 := mem_emptyRowRelations_of_isCapRelation Q C D w lam mu
      (IsCapRelation.box x v (show _ ∈ S from hv ▸ hy))
    have h3 := mem_emptyRowRelations_of_isCapRelation Q C D w lam mu IsCapRelation.unit
    have h4 := add_mem h2 (R.smul_mem y h3)
    refine (congrArg (· ∈ R) (ε.injective ?_)).mp h4
    rw [map_add, smul_eq_mul, map_mul]
    refine (congrArg₂ (· + ε y * ·) (emptyRowEquiv_capTensor_insertDiagram Q C w lam mu x v)
      (emptyRowEquiv_unit Q C w lam mu)).trans ?_
    refine (congrArg (· * middleIdem Q C w lam mu + _) hv).trans ?_
    rw [mul_sub, mul_one, add_sub_cancel]

section Quotient

variable {A B : Type*} [Ring A] [Ring B] (ε : A ≃+* B) {R : Submodule A A} {S : Submodule B B}

/-- Isomorphic rings have isomorphic quotients by corresponding left ideals. -/
def quotientEquiv (h : ∀ y, y ∈ R ↔ ε y ∈ S) : (B ⧸ S) ≃+ (A ⧸ R) :=
  QuotientAddGroup.congr S.toAddSubgroup R.toAddSubgroup ε.symm.toAddEquiv (by
    ext y
    refine ⟨?_, fun hy => ⟨ε y, (h y).1 hy, ε.symm_apply_apply y⟩⟩
    rintro ⟨z, hz, rfl⟩
    refine (h _).2 ?_
    show ε (ε.symm z) ∈ S
    rwa [ε.apply_symm_apply])

/-- The isomorphism respects the actions. -/
theorem quotientEquiv_smul (h : ∀ y, y ∈ R ↔ ε y ∈ S) (y : A) (x : B ⧸ S) :
    quotientEquiv ε h (ε y • x) = y • quotientEquiv ε h x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective S x
  refine congrArg Submodule.Quotient.mk ((map_mul ε.symm (ε y) z).trans ?_)
  rw [ε.symm_apply_apply]
  rfl

end Quotient

/-- **The bimodule of a cap over the empty row is `L_λ`.** -/
noncomputable def pairEquiv : (pairModule C Q D w lam mu).carrier ≃+
    (coevaluationBimodule C Q D w ![lam, mu] (0 : Fin 1) (0 : Multiset I)).carrier :=
  quotientEquiv (emptyRowEquiv Q C w lam mu).toRingEquiv
    (R := emptyRowRelations Q C D w lam mu) (S := pairRelations Q C D w lam mu)
    (mem_emptyRowRelations_iff Q C D w lam mu)

/-- It respects the actions. -/
theorem pairEquiv_smul (y : EmptyRowAlgebra Q C w lam mu)
    (x : (pairModule C Q D w lam mu).carrier) :
    pairEquiv Q C D w lam mu (emptyRowEquiv Q C w lam mu y • x) =
      y • pairEquiv Q C D w lam mu x :=
  quotientEquiv_smul (emptyRowEquiv Q C w lam mu).toRingEquiv
    (R := emptyRowRelations Q C D w lam mu) (S := pairRelations Q C D w lam mu)
    (mem_emptyRowRelations_iff Q C D w lam mu) y x

/-- The class of a diagram. -/
theorem pairEquiv_pairClass (z : Block C Q w lam mu) :
    pairEquiv Q C D w lam mu (FloerLinks.Webster.pairClass C D Q w lam mu z) =
      FloerLinks.Webster.capClassOf (D := D) ((emptyRowEquiv Q C w lam mu).symm z) :=
  rfl

/-- It keeps degrees. -/
theorem pairEquiv_mem_deg {n : ℤ} {x : (pairModule C Q D w lam mu).carrier}
    (hx : x ∈ (pairModule C Q D w lam mu).deg n) :
    pairEquiv Q C D w lam mu x ∈
      (coevaluationBimodule C Q D w ![lam, mu] (0 : Fin 1) (0 : Multiset I)).deg n := by
  obtain ⟨z, hz, rfl⟩ := (FloerLinks.Webster.mem_pairObj_deg C D Q w lam mu).1 hx
  have h := FloerLinks.Webster.capClassOf_mem_deg (D := D)
    ((emptyRowEquiv_mem_iff Q C D w lam mu (t := (emptyRowEquiv Q C w lam mu).symm z)).1
      (by rwa [AlgEquiv.apply_symm_apply]))
  have hn : n + D * boxShift C w lam - D * boxShift C w (![lam, mu] (Fin.castSucc (0 : Fin 1))) =
      n := add_sub_cancel_right _ _
  rw [hn, ← pairEquiv_pairClass] at h
  exact h

end Relations

end FurtherTheory.WebsterCups
