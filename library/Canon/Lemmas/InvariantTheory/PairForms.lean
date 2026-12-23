/-
Commutants of groups with the first fundamental theorem are spanned by matrices with a pair at
the last strand.
-/
import Canon.Lemmas.InvariantTheory.PairingInvariants

/-!
# Pair forms in the commutant of the tensor powers

If the invariant tensors of a group are combinations of pairing tensors of `ω`, a matrix on
`n + 1` strands that commutes with the group is a combination of commuting matrices in which the
last upper end is joined to another end by a strand or by a cup
(`InvariantTheory.mem_span_pairForm`).
-/

namespace InvariantTheory

open Matrix Function

variable {d : Type} [Fintype d] [DecidableEq d]

omit [Fintype d] [DecidableEq d] in
/-- An invariant pairing tensor has a pair at any given place. -/
theorem exists_pairTensor_eq_mul {ω : Matrix d d ℂ} {ε : ℂ} (hω : ωᵀ = ε • ω) (hε : ε * ε = 1)
    {ι : Type} [DecidableEq ι] {h : ℕ} (e : Fin h ⊕ Fin h ≃ ι) (L : ι) :
    ∃ (p : ι) (F : (ι → d) → ℂ), p ≠ L ∧
      (∀ i, pairTensor ω e i = ω (i L) (i p) * F i) ∧
      (∀ i a, F (update i L a) = F i) ∧ ∀ i a, F (update i p a) = F i := by
  have hsym : ∀ a b, ω b a = ε * ω a b := fun a b => by
    simpa using congrFun (congrFun hω a) b
  have hindep : ∀ (a : Fin h) (x : Fin h ⊕ Fin h), x = .inl a ∨ x = .inr a → ∀ (i : ι → d) c,
      ∏ b ∈ Finset.univ.erase a, ω (update i (e x) c (e (.inl b))) (update i (e x) c (e (.inr b))) =
        ∏ b ∈ Finset.univ.erase a, ω (i (e (.inl b))) (i (e (.inr b))) := fun a x hx i c =>
    Finset.prod_congr rfl fun b hb => by
      have hb' := Finset.ne_of_mem_erase hb
      rw [update_of_ne, update_of_ne] <;> intro h' <;> have := e.injective h' <;>
        rcases hx with rfl | rfl <;> simp [hb'] at this
  obtain ⟨x, rfl⟩ := e.surjective L
  rcases x with a | a
  · exact ⟨e (.inr a), fun i => ∏ b ∈ Finset.univ.erase a, ω (i (e (.inl b))) (i (e (.inr b))),
      e.injective.ne Sum.inr_ne_inl, fun i =>
        (Finset.mul_prod_erase _ (fun b => ω (i (e (.inl b))) (i (e (.inr b))))
          (Finset.mem_univ a)).symm,
      hindep a (.inl a) (Or.inl rfl), hindep a (.inr a) (Or.inr rfl)⟩
  · refine ⟨e (.inl a), fun i => ε * ∏ b ∈ Finset.univ.erase a,
      ω (i (e (.inl b))) (i (e (.inr b))), e.injective.ne Sum.inl_ne_inr, fun i => ?_,
      fun i c => congrArg (ε * ·) (hindep a (.inr a) (Or.inr rfl) i c),
      fun i c => congrArg (ε * ·) (hindep a (.inl a) (Or.inl rfl) i c)⟩
    rw [hsym (i (e (.inl a))) (i (e (.inr a))), pairTensor,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    linear_combination
      -(ω (i (e (.inl a))) (i (e (.inr a))) *
        ∏ b ∈ Finset.univ.erase a, ω (i (e (.inl b))) (i (e (.inr b)))) * hε

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A tensor on two copies of the factors from a matrix and the form. -/
def matTensor (ω : Matrix d d ℂ) (M : Matrix (κ → d) (κ → d) ℂ) : (κ ⊕ κ → d) → ℂ :=
  fun i => (M * piPower κ ω) (fun x => i (.inl x)) (fun x => i (.inr x))

/-- A matrix from a tensor on two copies of the factors and a form. -/
def tensorMat (B : Matrix d d ℂ) :
    ((κ ⊕ κ → d) → ℂ) →ₗ[ℂ] Matrix (κ → d) (κ → d) ℂ where
  toFun T := of (fun i k => T (Sum.elim i k)) * piPower κ B
  map_add' T S := by rw [← Matrix.add_mul]; rfl
  map_smul' c T := by rw [RingHom.id_apply, ← Matrix.smul_mul]; rfl

omit [Fintype d] [DecidableEq κ] in
/-- The tensor power of the identity matrix. -/
theorem piPower_one : piPower κ (1 : Matrix d d ℂ) = 1 := by
  ext i j
  simp [piPower, piProd, one_apply, Fintype.prod_boole, funext_iff]

omit [Fintype d] [DecidableEq d] [DecidableEq κ] in
/-- The tensor power of the transpose. -/
theorem piPower_transpose (g : Matrix d d ℂ) : piPower κ gᵀ = (piPower κ g)ᵀ := rfl

/-- The matrix of the tensor of a matrix is the matrix. -/
theorem tensorMat_matTensor {ω B : Matrix d d ℂ} (h : ω * B = 1)
    (M : Matrix (κ → d) (κ → d) ℂ) : tensorMat B (matTensor ω M) = M := by
  change M * piPower κ ω * piPower κ B = M
  rw [Matrix.mul_assoc, ← piPower_mul, h, piPower_one, Matrix.mul_one]

omit [DecidableEq d] in
/-- The action on a tensor on two copies of the factors. -/
theorem piPower_sum_mulVec (g : Matrix d d ℂ) (T : (κ ⊕ κ → d) → ℂ) :
    piPower (κ ⊕ κ) g *ᵥ T = fun i =>
      (piPower κ g * of (fun a b => T (Sum.elim a b)) * (piPower κ g)ᵀ)
        (fun x => i (.inl x)) (fun x => i (.inr x)) := by
  funext i
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow κ κ d) _ _ fun j => ?_
  simp only [piPower, piProd, of_apply, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow,
    Equiv.coe_fn_mk, comp_def]
  rw [show Sum.elim (fun x => j (.inl x)) (fun x => j (.inr x)) = j from
    Sum.elim_comp_inl_inr j]
  ring

omit [DecidableEq d] in
/-- The tensor of a matrix that commutes with the group is invariant. -/
theorem piPower_mulVec_matTensor {ω g : Matrix d d ℂ} (hg : g * ω * gᵀ = ω)
    {M : Matrix (κ → d) (κ → d) ℂ} (hM : M * piPower κ g = piPower κ g * M) :
    piPower (κ ⊕ κ) g *ᵥ matTensor ω M = matTensor ω M := by
  rw [piPower_sum_mulVec]
  funext i
  have : piPower κ g * (M * piPower κ ω) * (piPower κ g)ᵀ = M * piPower κ ω := by
    conv_rhs => rw [← hg, piPower_mul, piPower_mul, piPower_transpose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hM]
    rw [← Matrix.mul_assoc]
  exact congrFun (congrFun this _) _

omit [DecidableEq d] in
/-- The matrix of an invariant tensor commutes with the group. -/
theorem tensorMat_mul_piPower {B g : Matrix d d ℂ} (hg : gᵀ * B * g = B)
    {T : (κ ⊕ κ → d) → ℂ} (hT : piPower (κ ⊕ κ) g *ᵥ T = T) :
    tensorMat B T * piPower κ g = piPower κ g * tensorMat B T := by
  let A : Matrix (κ → d) (κ → d) ℂ := of fun a b => T (Sum.elim a b)
  have hA : piPower κ g * A * (piPower κ g)ᵀ = A := by
    ext a b
    have h := congrFun hT (Sum.elim a b)
    rw [piPower_sum_mulVec] at h
    exact h
  change A * piPower κ B * piPower κ g = piPower κ g * (A * piPower κ B)
  conv_lhs => rw [← hA]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← piPower_transpose,
    ← piPower_mul, ← piPower_mul, ← Matrix.mul_assoc gᵀ B g, hg]

variable (ω : Matrix d d ℂ) (ε : ℂ) (L : κ)

/-- A matrix with the upper end `L` joined to another end: by a strand to a lower end, or by a
cup to an upper one. -/
def PairForm (M : Matrix (κ → d) (κ → d) ℂ) : Prop :=
  (∃ (r : κ) (H : (κ → d) → (κ → d) → ℂ), (∀ i j a, H (update i L a) j = H i j) ∧
      (∀ i j a, H i (update j r a) = H i j) ∧
      ∀ i j, M i j = (1 : Matrix d d ℂ) (i L) (j r) * H i j) ∨
    ∃ (p : κ) (H : (κ → d) → (κ → d) → ℂ), p ≠ L ∧ (∀ i j a, H (update i L a) j = H i j) ∧
      (∀ i j a, H (update i p a) j = H i j) ∧ ∀ i j, M i j = ω (i L) (i p) * H i j

variable {ω ε L}

/-- A matrix that commutes with the group is a combination of commuting pair forms. -/
theorem mem_span_pairForm {G : Set (Matrix d d ℂ)} (hl : ∀ g ∈ G, g * ω * gᵀ = ω)
    (hr : ∀ g ∈ G, gᵀ * ω * g = ω) (hω : ω * ω = ε • 1) (hωT : ωᵀ = ε • ω) (hε : ε * ε = 1)
    (hFFT : ∀ T : (κ ⊕ κ → d) → ℂ, (∀ g ∈ G, piPower (κ ⊕ κ) g *ᵥ T = T) →
      T ∈ pairSpan ω (κ ⊕ κ))
    {M : Matrix (κ → d) (κ → d) ℂ} (hM : ∀ g ∈ G, M * piPower κ g = piPower κ g * M) :
    M ∈ Submodule.span ℂ {M' : Matrix (κ → d) (κ → d) ℂ |
      (∀ g ∈ G, M' * piPower κ g = piPower κ g * M') ∧ PairForm ω L M'} := by
  have hB : ω * (ε • ω) = 1 := by rw [Matrix.mul_smul, hω, smul_smul, hε, one_smul]
  rw [← tensorMat_matTensor hB M]
  refine SetLike.le_def.1 ?_ (Submodule.mem_map_of_mem (f := tensorMat (ε • ω))
    (hFFT _ fun g hg => piPower_mulVec_matTensor (hl g hg) (hM g hg)))
  rw [pairSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨h, e, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨fun g hg => tensorMat_mul_piPower
    (by rw [Matrix.mul_smul, Matrix.smul_mul, hr g hg])
    (piPower_mulVec_pairTensor (hl g hg) e), ?_⟩
  obtain ⟨p, F, hp, hF, hFL, hFp⟩ := exists_pairTensor_eq_mul hωT hε e (.inl L)
  have hupl : ∀ (i k : κ → d) x a, Sum.elim (update i x a) k = update (Sum.elim i k) (.inl x) a :=
    fun i k x a => (Sum.update_elim_inl).symm
  have hupr : ∀ (i k : κ → d) x a, Sum.elim i (update k x a) = update (Sum.elim i k) (.inr x) a :=
    fun i k x a => (Sum.update_elim_inr).symm
  rcases p with p | r
  · refine Or.inr ⟨p, fun i j => ∑ k, F (Sum.elim i k) * piPower κ (ε • ω) k j,
      fun hpL => hp (congrArg _ hpL), fun i j a => ?_, fun i j a => ?_, fun i j => ?_⟩
    · simp only [hupl, hFL]
    · simp only [hupl, hFp]
    · change ∑ k, pairTensor ω e (Sum.elim i k) * piPower κ (ε • ω) k j = _
      simp only [hF, Sum.elim_inl, Finset.mul_sum, mul_assoc]
  · refine Or.inl ⟨r, fun i j => ∑ k : {x // x ≠ r} → d,
      (∏ x : {x // x ≠ r}, (ε • ω) (k x) (j x)) *
        F (Sum.elim i fun x => if hx : x = r then i L else k ⟨x, hx⟩),
      fun i j a => ?_, fun i j a => ?_, fun i j => ?_⟩
    · refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
      rw [hupl, hFL, ← hFp (Sum.elim i fun x => if hx : x = r then i L else k ⟨x, hx⟩)
        (update i L a L), ← hupr]
      refine congrArg (fun z => F (Sum.elim i z)) (funext fun x => ?_)
      by_cases hx : x = r
      · subst hx; simp only [update_self, dif_pos]
      · rw [update_of_ne hx, dif_neg hx, dif_neg hx]
    · refine Finset.sum_congr rfl fun k _ => congrArg (· * _) (Finset.prod_congr rfl fun x _ => ?_)
      rw [update_of_ne x.2]
    · change ∑ k, pairTensor ω e (Sum.elim i k) * piPower κ (ε • ω) k j = _
      let S : (κ → d) ≃ d × ({x // x ≠ r} → d) := Equiv.funSplitAt r d
      have hrc : ∀ (c : d) (k : {x // x ≠ r} → d),
          S.symm (c, k) = fun x => if hx : x = r then c else k ⟨x, hx⟩ := fun c k => by
        funext x
        simp only [S, Equiv.funSplitAt, Equiv.piSplitAt_symm_apply]
        split_ifs with hx
        · subst hx; rfl
        · rfl
      rw [← Equiv.sum_comp S.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hF' : ∀ c, F (Sum.elim i (S.symm (c, k))) =
          F (Sum.elim i fun x => if hx : x = r then i L else k ⟨x, hx⟩) := fun c => by
        rw [← hFp (Sum.elim i fun x => if hx : x = r then i L else k ⟨x, hx⟩) c, ← hupr, hrc]
        refine congrArg (fun z => F (Sum.elim i z)) (funext fun x => ?_)
        by_cases hx : x = r <;> simp [update, hx]
      have hprod : ∀ c, piPower κ (ε • ω) (S.symm (c, k)) j =
          (ε • ω) c (j r) * ∏ x : {x // x ≠ r}, (ε • ω) (k x) (j x) := fun c => by
        simp only [piPower, piProd, of_apply, hrc]
        rw [Fintype.prod_eq_mul_prod_compl r, dif_pos rfl,
          Finset.prod_subtype ({r} : Finset κ)ᶜ (p := fun x => x ≠ r) (by simp)]
        exact congrArg _ (Finset.prod_congr rfl fun x _ => by rw [dif_neg x.2])
      simp only [hF, Sum.elim_inl, Sum.elim_inr, hF', hprod]
      simp only [hrc, dif_pos]
      rw [show (1 : Matrix d d ℂ) (i L) (j r) = (ω * (ε • ω)) (i L) (j r) by rw [hB], mul_apply,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring

end InvariantTheory
