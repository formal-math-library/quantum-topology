/-
Two scalings of the cotangent bundle of the multiplicative group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.Hamiltonian.MultiplicativeGroup
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling

/-!
# Scalings of the cotangent bundle of the torus

On `T*ℂ^×` a point of `ℂ^×` may translate the group beside scaling the fibres.  This action scales
the symplectic form in the same way and is compatible with the translations and their moment maps,
but it is not conjugate to the action on the fibres alone.

## Main results

* `HamiltonianWitness.exists_twistedCylinder`: the two symplectic varieties.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra
open FurtherTheorems.MooreTachikawa (Scaling)
open LaurentPolynomial (T)

namespace HamiltonianWitness

section

variable {A : Type} [CommRing A] [Algebra ℂ A] (e : multiplicativeGroup.CotangentFunctions ≃ₐ[ℂ] A)
  (k : ℤ)

/-- The coaction on the functions on the group that gives the character of degree `n` the weight
`k n`. -/
def characterWeights : multiplicativeGroup.functions →ₐ[ℂ] A ⊗[ℂ] LaurentPolynomial ℂ :=
  AddMonoidAlgebra.lift ℂ (A ⊗[ℂ] LaurentPolynomial ℂ) ℤ
    { toFun := fun n ↦ e (baseFunction (character n.toAdd)) ⊗ₜ T (k * n.toAdd)
      map_one' := by
        rw [toAdd_one, character_zero, mul_zero, LaurentPolynomial.T_zero]
        exact congrArg (· ⊗ₜ[ℂ] (1 : LaurentPolynomial ℂ)) (map_one e)
      map_mul' := fun m n ↦ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← LaurentPolynomial.T_add, toAdd_mul,
          mul_add, ← character_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] }

/-- The coaction that gives the character of degree `n` the weight `k n` and the fibre coordinates
the weight two. -/
def twistedScaling : A →ₐ[ℂ] A ⊗[ℂ] LaurentPolynomial ℂ :=
  (Algebra.TensorProduct.productMap (characterWeights e k)
    (SymmetricAlgebra.lift ((TensorProduct.mk ℂ A (LaurentPolynomial ℂ)).flip (T 2) ∘ₗ
      e.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1 ∘ₗ
        SymmetricAlgebra.ι ℂ multiplicativeGroup.LieAlg))).comp e.symm.toAlgHom

/-- The weight of a character. -/
theorem twistedScaling_base (n : ℤ) : twistedScaling e k (e (baseFunction (character n))) =
    e (baseFunction (character n)) ⊗ₜ T (k * n) := by
  have h : characterWeights e k (character n) = e (baseFunction (character n)) ⊗ₜ T (k * n) :=
    (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  simp [twistedScaling, h]

/-- The fibre coordinates have weight two. -/
theorem twistedScaling_fibre (η : multiplicativeGroup.LieAlg) :
    twistedScaling e k (e (fibreFunction η)) = e (fibreFunction η) ⊗ₜ T 2 := by
  simp [twistedScaling]

/-- The characters and the fibre coordinates generate the functions on `T*ℂ^×`. -/
theorem adjoin_characters : Algebra.adjoin ℂ (Set.range (Sum.elim
    (fun n ↦ e (baseFunction (character n))) fun η ↦ e (fibreFunction η))) = ⊤ := by
  set S := Algebra.adjoin ℂ (Set.range (Sum.elim
    (fun n ↦ e (baseFunction (character n))) fun η ↦ e (fibreFunction η)))
  have hb : ∀ f : AddMonoidAlgebra ℂ ℤ, e (baseFunction (G := multiplicativeGroup) f) ∈ S :=
      fun f ↦ by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact (congrArg e (zero_tmul _ _)).trans (map_zero e) ▸ zero_mem S
    | add a b ha hb => exact (congrArg e (add_tmul _ _ _)).trans (map_add e _ _) ▸ add_mem ha hb
    | single n r =>
      rw [show AddMonoidAlgebra.single n r = r • (AddMonoidAlgebra.single n 1 :
        AddMonoidAlgebra ℂ ℤ) by rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
      exact (congrArg e (smul_tmul' _ _ _).symm).trans (map_smul e _ _) ▸
        S.smul_mem (Algebra.subset_adjoin ⟨.inl n, rfl⟩) r
  have h : (⊤ : Subalgebra ℂ multiplicativeGroup.CotangentFunctions) ≤ S.comap e.toAlgHom := by
    rw [← adjoin_cotangentFunctions]
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · exact hb f
    · exact Algebra.subset_adjoin ⟨.inr η, rfl⟩
  exact eq_top_iff.2 fun x _ ↦ e.apply_symm_apply x ▸ h (x := e.symm x) trivial

end

/-- The cotangent bundle of the multiplicative group with a scaling under which the character of
degree `n` has the weight `k n`. -/
theorem exists_twistedCylinder (k : ℤ) :
    ∃ (C : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ multiplicativeGroup)
        fun _ : Unit ↦ multiplicativeGroup) True) (e : _ ≃ₐ[ℂ] C.carrier),
      C.underlying.IsCotangentTrivialization e ∧ ∀ t n, (C.scaling ⟨⟩).act t
        (e (baseFunction (character n))) = t (T (k * n)) • e (baseFunction (character n)) := by
  have := HopfAlgebra.smooth_of_charZero (k := ℂ) (H := multiplicativeGroup.functions)
  obtain ⟨X, ⟨e, he⟩, hfin⟩ := exists_isCotangent_of_smooth multiplicativeGroup
  have : IsReduced X.carrier :=
    have := FurtherTheorems.MooreTachikawa.isReduced_cotangentFunctions multiplicativeGroup
    isReduced_of_injective e.symm e.symm.injective
  have hx := adjoin_characters e
  let w : ℤ ⊕ multiplicativeGroup.LieAlg → ℤ := Sum.elim (k * ·) fun _ ↦ 2
  let x : ℤ ⊕ multiplicativeGroup.LieAlg → X.carrier :=
    Sum.elim (fun n ↦ e (baseFunction (character n))) fun η ↦ e (fibreFunction η)
  have hb : ∀ n, e (baseFunction (character n)) ∈
      Scaling.weightSpace (twistedScaling e k) (k * n) := twistedScaling_base e k
  have hf : ∀ η, e (fibreFunction η) ∈ Scaling.weightSpace (twistedScaling e k) 2 :=
    twistedScaling_fibre e k
  have hc : ∀ i, x i ∈ Scaling.weightSpace (twistedScaling e k) (w i) := Sum.rec hb hf
  have hfb : ∀ η n, X.poisson.bracket (e (fibreFunction η)) (e (baseFunction (character n))) ∈
      Scaling.weightSpace (twistedScaling e k) (k * n) := fun η n ↦ by
    rw [he.bracket_fibre_base, comul_character, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      baseFunction, ← smul_tmul', map_smul]
    exact neg_mem (Submodule.smul_mem _ _ (hb n))
  have hP : ∀ i j, X.poisson.bracket (x i) (x j) ∈
      Scaling.weightSpace (twistedScaling e k) (w i + w j - 2) := by
    rintro (m | η) (n | η')
    · exact (he.bracket_base _ _).symm ▸ zero_mem _
    · rw [X.poisson.bracket_swap, show w (.inl m) + w (.inr η') - 2 = k * m from
        add_sub_cancel_right _ _]
      exact neg_mem (hfb η' m)
    · rw [show w (.inr η) + w (.inl n) - 2 = k * n from add_sub_cancel_left _ _]
      exact hfb η n
    · exact (he.bracket_fibre η η').symm ▸ neg_mem (hf _)
  let s : Scaling X.poisson := .ofWeights hx hc hP
  have hsb : ∀ t n, s.act t (e (baseFunction (character n))) =
      t (T (k * n)) • e (baseFunction (character n)) := fun t n ↦
    Scaling.ofWeights_act hx hc hP t (hb n)
  have hsf : ∀ t η, s.act t (e (fibreFunction η)) = t (T 2) • e (fibreFunction η) := fun t η ↦
    Scaling.ofWeights_act hx hc hP t (hf η)
  have hcomm : ∀ (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (f : X.carrier →ₐ[ℂ] X.carrier) (c : ℤ → ℂ),
      (∀ n, f (e (baseFunction (character n))) = c n • e (baseFunction (character n))) →
      (∀ η, f (e (fibreFunction η)) = e (fibreFunction η)) → ∀ y, s.act t (f y) = f (s.act t y) :=
    fun t f c hfb hff y ↦ by
      refine DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top (φ₁ := (s.act t).comp f)
        (φ₂ := f.comp (s.act t)) hx ?_) y
      rintro _ ⟨n | η, rfl⟩
      · simp only [Sum.elim_inl, AlgHom.comp_apply, hsb, hfb, map_smul]
        exact smul_comm _ _ _
      · simp only [Sum.elim_inr, AlgHom.comp_apply, hsf, hff, map_smul]
  let l : HamiltonianAction X.poisson multiplicativeGroup := X.action (.inl ())
  let r : HamiltonianAction X.poisson multiplicativeGroup := X.action (.inr ())
  have hl : ∀ t g y, s.act t (l.act g y) = l.act g (s.act t y) := fun t g ↦
    hcomm t (l.act g) (fun n ↦ pointInv g (character n)) (fun n ↦ (he.act_left_base g _).trans (by
      simp [leftShift, comul_character, ← smul_tmul'])) (he.act_left_fibre g)
  have hr : ∀ t g y, s.act t (r.act g y) = r.act g (s.act t y) := fun t g ↦
    hcomm t (r.act g) (fun n ↦ g (character n)) (fun n ↦ (he.act_right_base g _).trans (by
      simp [rightShift, comul_character, ← smul_tmul'])) fun η ↦ (he.act_right_fibre g η).trans
        (by rw [adjoint_eq])
  have hlm : ∀ t ξ, s.act t (l.comoment ξ) = t (T 2) • l.comoment ξ := fun t ξ ↦ by
    rw [show l.comoment ξ = e (fibreFunction ξ) from e.symm.injective (restrictFibre_ext fun g ↦
      (he.comoment_left g ξ).trans (by rw [adjoint_eq, e.symm_apply_apply]; simp [restrictFibre]))]
    exact hsf t ξ
  have hrm : ∀ t η, s.act t (r.comoment η) = t (T 2) • r.comoment η := fun t η ↦ by
    rw [show r.comoment η = -e (fibreFunction η) from he.comoment_right η, map_neg, hsf, smul_neg]
  exact ⟨{ X with
    isSymplectic := fun _ ↦
      (GarsideBaxter.MooreTachikawa.isHolonomic_cotangent he).isHolomorphicSymplecticVariety
    scaling := fun _ ↦ s
    scale_act := fun _ i ↦ Sum.rec (fun _ ↦ hl) (fun _ ↦ hr) i
    scale_comoment := fun _ i ↦ Sum.rec (fun _ ↦ hlm) (fun _ ↦ hrm) i }, e,
    ⟨he.bracket_base, he.bracket_fibre_base, he.bracket_fibre, he.act_left_base, he.act_left_fibre,
      he.act_right_base, he.act_right_fibre, he.comoment_left, he.comoment_right⟩, hsb⟩

/-- The weight of the characters tells scalings of `T*ℂ^×` apart: without a law on the functions on
the group the cotangent bundle is not determined as a symplectic variety with scaling. -/
theorem exists_not_isomorphic_cylinder :
    ∃ C C' : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ multiplicativeGroup)
        fun _ : Unit ↦ multiplicativeGroup) True,
      C.underlying.IsCotangent ∧ C'.underlying.IsCotangent ∧ ¬ C.Isomorphic C' := by
  obtain ⟨C, e, he, hs⟩ := exists_twistedCylinder 0
  obtain ⟨C', e', he', hs'⟩ := exists_twistedCylinder 1
  refine ⟨C, C', ⟨e, he⟩, ⟨e', he'⟩, fun ⟨f, _, _, _, hf⟩ ↦ ?_⟩
  let t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ := point (-1)
  have ht : ∀ n : ℤ, t (T n) = (-1) ^ n := fun n ↦ (point_character _ n).trans (by simp)
  have hid : (C.scaling ⟨⟩).act t = AlgHom.id ℂ C.carrier := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_characters e) ?_
    rintro _ ⟨n | η, rfl⟩
    · exact (hs t n).trans (by simp)
    · have h := C.scale_comoment ⟨⟩ (.inr ()) t η
      have hη : (C.action (.inr ())).comoment η = -e (fibreFunction η) := he.comoment_right η
      rw [hη, map_neg, smul_neg, neg_inj, ht] at h
      exact h.trans (by simp)
  have h := hf ⟨⟩ t (f.symm (e' (baseFunction (character 1))))
  rw [hid, AlgHom.id_apply, f.apply_symm_apply, hs', ht] at h
  have h' : cotangentEval (point 1) 0 (baseFunction (character 1)) =
      -cotangentEval (point 1) 0 (baseFunction (character 1)) := by
    simpa using congrArg (cotangentEval (point 1) 0 ∘ e'.symm) h
  rw [show cotangentEval (point 1) 0 (baseFunction (character 1)) = 1 by
    simp [cotangentEval, restrictFibre, point_character]] at h'
  norm_num at h'

end HamiltonianWitness

end
