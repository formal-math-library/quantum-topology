/-
Examples of composites of powers of the torus: points of levels and the line with a square as
moment map.
-/
import Canon.Lemmas.Hamiltonian.Powers
import Canon.Lemmas.Hamiltonian.Square
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Div

/-!
# Values of composites along one torus

Points whose levels at the middle torus cancel compose to the point of the remaining levels.  The
line with zero bracket and moment map `x²`, composed with the point, gives the dual numbers.

## Main results

* `HamiltonianWitness.isCompositeAt_levels`: the composite of two points of levels.
* `HamiltonianWitness.isComposite_square`: the composite of the line with the point.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianAlgebra

namespace HamiltonianWitness

variable {ι κ α β γ : Type}

/-- Two points compose to the point of the outer levels at every ideal without nonzero element. -/
theorem isCompositeAt_levels (c : α → ℂ) (d : β → ℂ) (w : γ → ℂ) (f : ι ⊕ Unit ≃ α)
    (g : Unit ⊕ κ ≃ β) (e : ι ⊕ κ ≃ γ)
    (hl : ∀ a, w (e (.inl a)) = c (f (.inl a))) (hr : ∀ b, w (e (.inr b)) = d (g (.inr b)))
    (I : Ideal (ℂ ⊗[ℂ] ℂ)) (hI : ∀ x ∈ I, x = 0) :
    IsCompositeAt ((levels c).reindex f).split ((levels d).reindex g).split ((levels w).reindex e).split I := by
  let ρ : ℂ ⊗[ℂ] ℂ ≃ₐ[ℂ] ℂ := Algebra.TensorProduct.rid ℂ ℂ ℂ
  have hfixed : ∀ (f : ℂ →ₐ[ℂ] ℂ) (x : ℂ), f x = x := fun f x ↦
    DFunLike.congr_fun (Subsingleton.elim f (AlgHom.id ℂ ℂ)) x
  have hmap : ∀ (f f' : ℂ →ₐ[ℂ] ℂ) (p : ℂ ⊗[ℂ] ℂ), Algebra.TensorProduct.map f f' p = p :=
    fun f f' p ↦ by
      rw [Subsingleton.elim f (AlgHom.id ℂ ℂ), Subsingleton.elim f' (AlgHom.id ℂ ℂ),
        Algebra.TensorProduct.map_id]
      rfl
  have hfix : ∀ p : ℂ ⊗[ℂ] ℂ, p ∈ invariantsModulo ((levels c).reindex f).split ((levels d).reindex g).split I :=
    fun p k u ↦ by
      have hd : diagonalAct ((levels c).reindex f).split ((levels d).reindex g).split k u p = p := hmap _ _ p
      exact (sub_eq_zero.2 hd).symm ▸ Ideal.zero_mem _
  refine ⟨ρ.toAlgHom.comp (invariantsModulo ((levels c).reindex f).split ((levels d).reindex g).split I).val,
    fun x ↦ ⟨⟨ρ.symm x, hfix _⟩, ρ.apply_symm_apply x⟩,
    fun z ↦ ⟨fun h0 ↦ (ρ.injective (h0.trans (map_zero ρ).symm) : z.1 = 0) ▸ Ideal.zero_mem _,
      fun h0 ↦ (congrArg ρ (hI z.1 h0)).trans (map_zero ρ)⟩,
    fun z v ↦ ⟨⟨_, hfix _⟩, rfl, rid_bracket _ z.1 v.1⟩,
    fun a u z ↦ ⟨⟨_, hfix _⟩, rfl,
      (congrArg ρ (hmap _ (AlgHom.id ℂ ℂ) z.1)).trans (hfixed _ (ρ z.1)).symm⟩,
    fun b u z ↦ ⟨⟨_, hfix _⟩, rfl,
      (congrArg ρ (hmap (AlgHom.id ℂ ℂ) _ z.1)).trans (hfixed _ (ρ z.1)).symm⟩,
    fun a ξ ↦ ⟨⟨_, hfix _⟩, rfl, ?_⟩, fun b ξ ↦ ⟨⟨_, hfix _⟩, rfl, ?_⟩⟩
  · change ρ ((c (f (.inl a)) * PointDerivation.toForm ℂ _ ξ (character 1)) ⊗ₜ[ℂ] (1 : ℂ)) =
      w (e (.inl a)) * PointDerivation.toForm ℂ _ ξ (character 1)
    simp [ρ, hl]
  · change ρ ((1 : ℂ) ⊗ₜ[ℂ] (d (g (.inr b)) * PointDerivation.toForm ℂ _ ξ (character 1))) =
      w (e (.inr b)) * PointDerivation.toForm ℂ _ ξ (character 1)
    simp [ρ, hr]

/-- The moment ideal of two points whose middle levels cancel has no nonzero element. -/
theorem momentIdeal_levels (c : α → ℂ) (d : β → ℂ) (f : ι ⊕ Unit ≃ α) (g : Unit ⊕ κ ≃ β)
    (h : c (f (.inr ())) + d (g (.inl ())) = 0) :
    ∀ x : ℂ ⊗[ℂ] ℂ, x ∈ momentIdeal ((levels c).reindex f).split ((levels d).reindex g).split → x = 0 := fun x hx ↦ by
  refine Ideal.mem_bot.1 ((Ideal.span_le.2 ?_) hx)
  rintro _ ⟨⟨u, ξ⟩, rfl⟩
  refine Ideal.mem_bot.2 ((Algebra.TensorProduct.rid ℂ ℂ ℂ).injective ?_)
  change Algebra.TensorProduct.rid ℂ ℂ ℂ
    ((c (f (.inr ())) * PointDerivation.toForm ℂ _ ξ (character 1)) ⊗ₜ[ℂ] (1 : ℂ) +
      (1 : ℂ) ⊗ₜ[ℂ] (d (g (.inl ())) * PointDerivation.toForm ℂ _ ξ (character 1))) =
    Algebra.TensorProduct.rid ℂ ℂ ℂ 0
  simp [map_add, ← add_mul, h]

/-- The functions on the double point are those on the line modulo `x²`. -/
theorem aeval_eps_eq_zero_iff (p : Polynomial ℂ) :
    Polynomial.aeval (DualNumber.eps : DualNumber ℂ) p = 0 ↔ Polynomial.X ^ 2 ∣ p := by
  have h : Polynomial.aeval (DualNumber.eps : DualNumber ℂ) p =
      p.coeff 0 • 1 + p.coeff 1 • DualNumber.eps := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Polynomial.coeff_add, add_smul]; abel
    | monomial n r =>
      rcases n with _ | _ | n
      · simp [Algebra.algebraMap_eq_smul_one]
      · simp [Algebra.smul_def, Polynomial.coeff_monomial]
      · simp [pow_succ, mul_assoc, DualNumber.eps_mul_eps, Polynomial.coeff_monomial]
  rw [h, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h0 d hd
    have h1 := congrArg TrivSqZeroExt.fst h0
    have h2 := congrArg TrivSqZeroExt.snd h0
    simp at h1 h2
    interval_cases d <;> assumption
  · intro h0
    rw [h0 0 (by norm_num), h0 1 (by norm_num), zero_smul, zero_smul, add_zero]

/-- The line with moment map `x²` composed with the point gives the dual numbers. -/
theorem isComposite_square [IsEmpty ι] [IsEmpty κ] (f : ι ⊕ Unit ≃ α) (g : Unit ⊕ κ ≃ β)
    (e : ι ⊕ κ ≃ γ) :
    IsComposite ((central fun _ : α ↦ (Polynomial.X ^ 2 : Polynomial ℂ)).reindex f).split
      ((levels fun _ : β ↦ (0 : ℂ)).reindex g).split
      ((central fun _ : γ ↦ (0 : DualNumber ℂ)).reindex e).split := by
  set X := ((central fun _ : α ↦ (Polynomial.X ^ 2 : Polynomial ℂ)).reindex f).split
  set Y := ((levels fun _ : β ↦ (0 : ℂ)).reindex g).split
  let ρ : Polynomial ℂ ⊗[ℂ] ℂ ≃ₐ[ℂ] Polynomial ℂ := Algebra.TensorProduct.rid ℂ ℂ (Polynomial ℂ)
  let q : Polynomial ℂ ⊗[ℂ] ℂ →ₐ[ℂ] DualNumber ℂ :=
    (Polynomial.aeval DualNumber.eps).comp ρ.toAlgHom
  have hgen : ∀ (u : Unit) (ξ : multiplicativeGroup.LieAlg),
      ρ ((X.action (.inr u)).comoment ξ ⊗ₜ[ℂ] (1 : Y.carrier) +
        (1 : X.carrier) ⊗ₜ[ℂ] (Y.action (.inl u)).comoment ξ) =
        (levelComoment 1 ξ : ℂ) • Polynomial.X ^ 2 := fun u ξ ↦ by
    change ρ ((levelComoment 1 ξ • Polynomial.X ^ 2) ⊗ₜ[ℂ] (1 : ℂ) +
      (1 : Polynomial ℂ) ⊗ₜ[ℂ] ((0 : ℂ) * PointDerivation.toForm ℂ _ ξ (character 1))) = _
    simp [ρ]
  have hI : ∀ z, q z = 0 ↔ z ∈ momentIdeal X Y := fun z ↦ by
    change Polynomial.aeval DualNumber.eps (ρ z) = 0 ↔ _
    rw [aeval_eps_eq_zero_iff]
    constructor
    · rintro ⟨r, hr⟩
      have hsq : ρ.symm (Polynomial.X ^ 2) ∈ momentIdeal X Y := by
        refine Ideal.subset_span ⟨⟨(), tangent 1⟩, ρ.injective ((hgen () (tangent 1)).trans ?_)⟩
        simp [levelComoment_apply, toForm_tangent]
      have key : (ρ.symm r : X.carrier ⊗[ℂ] Y.carrier) * ρ.symm (Polynomial.X ^ 2) ∈
          momentIdeal X Y := Ideal.mul_mem_left _ _ hsq
      have hz : ρ.symm r * ρ.symm (Polynomial.X ^ 2) = z := by
        rw [← map_mul, mul_comm r, ← hr, ρ.symm_apply_apply]
      exact hz ▸ key
    · intro hz
      have : momentIdeal X Y ≤ (Ideal.span {Polynomial.X ^ 2}).comap ρ := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨⟨u, ξ⟩, rfl⟩
        refine Ideal.mem_comap.2 ((hgen u ξ).symm ▸ Ideal.mem_span_singleton.2 ?_)
        exact ⟨Polynomial.C _, by rw [Polynomial.smul_eq_C_mul, mul_comm]⟩
      exact Ideal.mem_span_singleton.1 (this hz)
  have hmap : ∀ g (p : Polynomial ℂ ⊗[ℂ] ℂ), diagonalAct X Y () g p = p := fun g p ↦ by
    induction p using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add u v hu hv => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hu hv)
    | tmul u v =>
      refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ ?_)
      · exact act_centralAction (Polynomial.X ^ 2) g u
      · exact act_levelAction 0 g v
  have hfix : ∀ p : Polynomial ℂ ⊗[ℂ] ℂ, p ∈ invariantsModulo X Y (momentIdeal X Y) :=
    fun p k g ↦ (sub_eq_zero.2 (hmap g p)).symm ▸ Ideal.zero_mem _
  refine ⟨q.comp (invariantsModulo X Y (momentIdeal X Y)).val,
    fun (x : DualNumber ℂ) ↦ ⟨⟨ρ.symm (Polynomial.C x.fst + Polynomial.C x.snd * Polynomial.X),
      hfix _⟩, ?_⟩,
    fun z ↦ hI z.1, fun z w ↦ ⟨⟨_, hfix _⟩, rfl, ?_⟩,
    isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  · change Polynomial.aeval DualNumber.eps (ρ (ρ.symm _)) = x
    rw [ρ.apply_symm_apply]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Algebra.algebraMap_eq_smul_one]
  · refine (congrArg (Polynomial.aeval (DualNumber.eps : DualNumber ℂ))
      (rid_bracket (PoissonPlane.zeroBracket ℂ (Polynomial ℂ)) z.1 w.1)).trans ?_
    rw [PoissonPlane.zeroBracket_apply, map_zero]
    exact (PoissonPlane.zeroBracket_apply (k := ℂ) (Z := DualNumber ℂ) _ _).symm

/-- Nothing is left when two single factors are glued. -/
def noFactorLeft : {a : Unit // a ≠ ()} ⊕ {b : Unit // b ≠ ()} ≃ Empty where
  toFun := Sum.elim (fun a ↦ absurd rfl a.2) fun b ↦ absurd rfl b.2
  invFun x := x.elim
  left_inv := by rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩) <;> exact absurd rfl h
  right_inv x := x.elim

/-- The factors left when the second end of one square is glued to the first end of another. -/
def squareEnds :
    {a : Unit ⊕ Unit // a ≠ .inr ()} ⊕ {b : Unit ⊕ Unit // b ≠ .inl ()} ≃ Unit ⊕ Unit where
  toFun := Sum.map (fun _ ↦ ()) fun _ ↦ ()
  invFun := Sum.map (fun _ ↦ ⟨.inl (), by simp⟩) fun _ ↦ ⟨.inr (), by simp⟩
  left_inv := by
    rintro (⟨⟨⟩ | ⟨⟩, h⟩ | ⟨⟨⟩ | ⟨⟩, h⟩)
    · rfl
    · exact absurd rfl h
    · exact absurd rfl h
    · rfl
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl

end HamiltonianWitness

end
