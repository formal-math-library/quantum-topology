import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Torsion

/-!
# Direct summands after an extension of scalars

Let `C` be a category that is linear over the ring of integers of a finite extension of the field of
`ℓ`-adic numbers. Over the algebraic closure, let an object of `C` be a direct summand of another one
that an additive functor takes to zero. Then a power of `ℓ` kills its image under this functor.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_pow_smul_id_obj_eq_zero`
-/

open CategoryTheory Limits Idempotents TensorProduct

namespace WebsterWilliamson.ScalarExtension

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {C D : Type*} [Category* C] [Preadditive C]
  [Linear (IntegerRing E) C] [Category* D] [Preadditive D] (Φ : C ⥤ D) [Φ.Additive] {X Y : C}

/-- If an additive functor takes an object to zero, then a power of `ℓ` kills its values at the
objects that are direct summands over the algebraic closure. -/
theorem exists_pow_smul_id_obj_eq_zero
    (r : Retract ((of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C ⋙ toKaroubi _).obj X)
      ((of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C ⋙ toKaroubi _).obj Y))
    (h : IsZero (Φ.obj Y)) : ∃ m : ℕ, ℓ ^ m • 𝟙 (Φ.obj X) = 0 := by
  let N : Submodule (IntegerRing E) (X ⟶ X) :=
    { carrier := {f | Φ.map f = 0}
      zero_mem' := Φ.map_zero _ _
      add_mem' {f g} hf hg := by simp_all
      smul_mem' a f hf := by
        have : a • f = (a • 𝟙 X) ≫ f := by simp
        rw [Set.mem_ofPred_eq, this, Φ.map_comp, hf, comp_zero] }
  let T : ((of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C).obj X ⟶ (of _ _ C).obj X) →+
      AlgebraicClosure ℚ_[ℓ] ⊗[IntegerRing E] ((X ⟶ X) ⧸ N) :=
    (N.mkQ.lTensor (AlgebraicClosure ℚ_[ℓ])).toAddMonoidHom
  have key (u : (of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C).obj X ⟶ (of _ _ C).obj Y)
      (v : (of _ _ C).obj Y ⟶ (of _ _ C).obj X) : T (u ≫ v) = 0 := by
    induction u using hom_induction with
    | add u u' hu hu' =>
      exact (congrArg T (Preadditive.add_comp _ _ _ u u' v)).trans
        ((T.map_add _ _).trans ((congrArg₂ _ hu hu').trans (add_zero 0)))
    | homMk a f =>
      induction v using hom_induction with
      | add v v' hv hv' =>
        exact (congrArg T (Preadditive.comp_add _ _ _ (homMk a f) v v')).trans
          ((T.map_add _ _).trans ((congrArg₂ _ hv hv').trans (add_zero 0)))
      | homMk b g =>
        have hN : f ≫ g ∈ N := (Φ.map_comp f g).trans
          ((congrArg (· ≫ _) (h.eq_of_tgt (Φ.map f) 0)).trans zero_comp)
        exact (congrArg T (homMk_comp_homMk a b f g)).trans ((LinearMap.lTensor_tmul ..).trans
          ((congrArg _ ((Submodule.Quotient.mk_eq_zero N).2 hN)).trans (tmul_zero _ _)))
  have h₁ : (1 : AlgebraicClosure ℚ_[ℓ]) ⊗ₜ[IntegerRing E] N.mkQ (𝟙 X) = 0 := by
    exact (congrArg T congr(Karoubi.Hom.f $r.retract)).symm.trans (key r.i.f r.r.f)
  obtain ⟨m, hm⟩ := exists_smul_eq_zero_iff.1 (one_tmul_eq_zero_iff_of_faithfulSMul.1 h₁)
  rw [← map_nsmul] at hm
  have h₄ : Φ.map (ℓ ^ m • 𝟙 X) = 0 := (Submodule.Quotient.mk_eq_zero N).1 hm
  exact ⟨m, by rw [← Φ.map_id, ← Φ.map_nsmul, h₄]⟩

end WebsterWilliamson.ScalarExtension
