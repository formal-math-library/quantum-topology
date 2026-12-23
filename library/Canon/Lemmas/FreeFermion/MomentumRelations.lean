import Canon.Lemmas.FreeFermion.MomentumModel
import Canon.Lemmas.FreeFermion.MomentumRadial
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pairs on momentum space given by matrices

A matrix family on momentum space, constant outside a ball, is a pair of the Hilbert-space model.
Homotopies, isometries and block sums of such families hold in the group of momentum phases.

## Main definitions

* `FreeFermion.IsMomPair`, `FreeFermion.ofMatrix`: pairs given by matrices.
-/

namespace FreeFermion

open Matrix AltlandZirnbauer
open scoped unitInterval

variable {L : CartanLabel} {d : ℕ} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

/-- Momentum space. -/
abbrev MomSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The reversal of momenta. -/
noncomputable def momNeg (d : ℕ) : C(MomSpace d, MomSpace d) := ⟨fun k => -k, continuous_neg⟩

/-- The largest coordinate is at most the length. -/
lemma norm_ofLp_le (k : MomSpace d) : ‖k.ofLp‖ ≤ ‖k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg k)).2 fun i => PiLp.norm_apply_le k i

/-- The length is bounded by a multiple of the largest coordinate. -/
lemma exists_norm_le_ofLp (d : ℕ) : ∃ C : ℝ, ∀ k : MomSpace d, ‖k‖ ≤ C * ‖k.ofLp‖ :=
  ⟨‖((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm :
    (Fin d → ℝ) →L[ℝ] MomSpace d)‖, fun k => ContinuousLinearMap.le_opNorm
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm : (Fin d → ℝ) →L[ℝ] MomSpace d)
      k.ofLp⟩

/-- A matrix family with its limit, giving a momentum pair. -/
structure IsMomPair (R : Rep (labelSymm L) n) (H : (Fin d → ℝ) → Matrix n n ℂ)
    (c : Matrix n n ℂ) : Prop where
  /-- The family is a gapped Hamiltonian. -/
  ham : IsHam R (momAct (labelSymm L) (vecNeg d)) H
  /-- So is the limit. -/
  hamLim : IsHam R (momAct (labelSymm L) (vecNeg d)) fun _ => c
  /-- The family is the limit outside a ball. -/
  radius : ∃ r, ∀ v, r < ‖v‖ → H v = c

/-- A matrix as an operator depends continuously on it. -/
lemma continuous_toEuclideanCLM :
    Continuous fun A : Matrix n n ℂ => Matrix.toEuclideanCLM (𝕜 := ℂ) A :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

/-- The coordinate map is equivariant. -/
lemma momAct_ofLp (i : (labelSymm L).ι) (k : MomSpace d) :
    (⟨fun k => k.ofLp, PiLp.continuous_ofLp 2 _⟩ : C(MomSpace d, Fin d → ℝ))
      (momAct (labelSymm L) (momNeg d) i k) =
      momAct (labelSymm L) (vecNeg d) i
        ((⟨fun k => k.ofLp, PiLp.continuous_ofLp 2 _⟩ : C(MomSpace d, Fin d → ℝ)) k) := by
  rcases i with _ | _ | _ <;> simp [momAct, momNeg, vecNeg]

/-- The momentum pair of a matrix family. -/
noncomputable def ofMatrix {R : Rep (labelSymm L) n} {H : (Fin d → ℝ) → Matrix n n ℂ}
    {c : Matrix n n ℂ} (h : IsMomPair R H c) : MomentumPair L d where
  space := repSpace R
  hamiltonian := ⟨fun k => Matrix.toEuclideanCLM (𝕜 := ℂ) (H k.ofLp),
    continuous_toEuclideanCLM.comp (h.ham.continuous.comp (PiLp.continuous_ofLp 2 _))⟩
  atInfinity := Matrix.toEuclideanCLM (𝕜 := ℂ) c
  isAdmissible := isAdmissible_repSpace (momNeg d) (fun _ => rfl) (h.ham.comp _ momAct_ofLp)
  isAdmissible_atInfinity :=
    isAdmissible_repSpace (momNeg d) (fun _ => rfl) (h.hamLim.comp _ momAct_ofLp)
  eventually_eq := by
    obtain ⟨r, hr⟩ := h.radius
    obtain ⟨C, hC⟩ := exists_norm_le_ofLp d
    refine ⟨max C 0 * max r 0, fun k hk => ?_⟩
    refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (hr _ (not_le.1 fun hle => ?_))
    refine (lt_irrefl (max C 0 * max r 0)) (hk.trans_le ?_)
    exact (hC k).trans (mul_le_mul (le_max_left _ _) (hle.trans (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _))

/-- The relations hold in the group of momentum phases. -/
lemma mk_eq_zero_of_relation {z : FreeAbelianGroup (MomentumPair L d)}
    (h : z ∈ phaseRelations L d) : (QuotientAddGroup.mk z : MomentumPhases L d) = 0 :=
  (QuotientAddGroup.eq_zero_iff z).2 h

/-- Homotopic pairs have one phase. -/
lemma mk_homotopic {P Q : MomentumPair L d} (h : P.Homotopic Q) :
    MomentumPhases.mk P = MomentumPhases.mk Q :=
  by
  rw [← sub_eq_zero]
  exact mk_eq_zero_of_relation (z := .of P - .of Q)
    (AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P, Q, h, rfl⟩)))

/-- A constant pair has phase zero. -/
lemma mk_trivial {P : MomentumPair L d} (h : P.IsTrivial) : MomentumPhases.mk P = 0 :=
  mk_eq_zero_of_relation (z := .of P) (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

/-- The phase of a direct sum. -/
lemma mk_directSum {P Q R : MomentumPair L d} (h : P.IsDirectSum Q R) :
    MomentumPhases.mk P = MomentumPhases.mk Q + MomentumPhases.mk R := by
  have := mk_eq_zero_of_relation (z := .of P - .of Q - .of R)
    (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨P, Q, R, h, rfl⟩)))
  rw [← sub_eq_zero, ← sub_sub]
  exact this

/-- A path of matrix families with a uniform radius keeps the phase. -/
lemma mk_ofMatrix_path {R : Rep (labelSymm L) n} {H : I → (Fin d → ℝ) → Matrix n n ℂ}
    {c : I → Matrix n n ℂ} (hH : Continuous fun p : I × (Fin d → ℝ) => H p.1 p.2)
    (hc : Continuous c)
    (h : ∀ t, IsMomPair R (H t) (c t)) {r : ℝ} (hr : ∀ t v, r < ‖v‖ → H t v = c t) :
    MomentumPhases.mk (ofMatrix (h 0)) = MomentumPhases.mk (ofMatrix (h 1)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_ofLp d
  refine mk_homotopic ⟨repSpace R,
    ⟨fun p => Matrix.toEuclideanCLM (𝕜 := ℂ) (H p.1 p.2.ofLp), continuous_toEuclideanCLM.comp
      (hH.comp (continuous_fst.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))⟩,
    ⟨fun t => Matrix.toEuclideanCLM (𝕜 := ℂ) (c t), continuous_toEuclideanCLM.comp hc⟩,
    fun t => (ofMatrix (h t)).isAdmissible, fun t => (ofMatrix (h t)).isAdmissible_atInfinity,
    max C 0 * max r 0, fun t k hk => ?_, rfl, rfl⟩
  refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (hr t _ (not_le.1 fun hle => ?_))
  exact (lt_irrefl (max C 0 * max r 0)) (hk.trans_le ((hC k).trans
    (mul_le_mul (le_max_left _ _) (hle.trans (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _))))

/-- The representation on the zero space. -/
noncomputable def repZero (L : CartanLabel) : Rep (labelSymm L) (Fin 0) where
  U _ := 0
  unitary _ := Subsingleton.elim _ _
  sq_mul _ := Subsingleton.elim _ _
  comm _ _ := Subsingleton.elim _ _

/-- The pair on the zero space. -/
lemma isMomPair_zero (L : CartanLabel) (d : ℕ) : IsMomPair (d := d) (repZero L) (fun _ => 0) 0 where
  ham := ⟨continuous_const, fun _ => isHermitian_zero,
    fun _ => isUnit_of_injective fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  hamLim := ⟨continuous_const, fun _ => isHermitian_zero,
    fun _ => isUnit_of_injective fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  radius := ⟨0, fun _ _ => rfl⟩

/-- Isometric pairs have one phase. -/
lemma mk_eq_of_isometry {P Q : MomentumPair L d} (f : P.space.carrier ≃ₗᵢ[ℂ] Q.space.carrier)
    (hT : ∀ ε h v, f (P.space.timeReversalOp ε h v) = Q.space.timeReversalOp ε h (f v))
    (hC : ∀ ε h v, f (P.space.particleHoleOp ε h v) = Q.space.particleHoleOp ε h (f v))
    (hS : ∀ h v, f (P.space.chiralOp h v) = Q.space.chiralOp h (f v))
    (hH : ∀ k v, f (P.hamiltonian k v) = Q.hamiltonian k (f v))
    (hI : ∀ v, f (P.atInfinity v) = Q.atInfinity (f v)) :
    MomentumPhases.mk P = MomentumPhases.mk Q := by
  let Z := ofMatrix (isMomPair_zero L d)
  have hz : ∀ z : Z.space.carrier, z = 0 := fun z =>
    WithLp.ofLp_injective 2 (Subsingleton.elim _ _)
  let g : P.space.carrier ≃ₗᵢ[ℂ] WithLp 2 (Q.space.carrier × Z.space.carrier) :=
    { toFun := fun v => WithLp.toLp 2 (f v, 0)
      map_add' := fun v w => WithLp.ofLp_injective 2 (Prod.ext (map_add f v w) (by simp))
      map_smul' := fun r v => WithLp.ofLp_injective 2 (Prod.ext (map_smul f r v) (by simp))
      invFun := fun w => f.symm w.fst
      left_inv := fun v => f.symm_apply_apply v
      right_inv := fun w =>
        WithLp.ofLp_injective 2 (Prod.ext (f.apply_symm_apply w.fst) (hz _).symm)
      norm_map' := fun v => by
        show ‖WithLp.toLp 2 (f v, (0 : Z.space.carrier))‖ = ‖v‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp }
  have := mk_directSum (P := P) (Q := Q) (R := Z)
    ⟨g, fun ε h v => WithLp.ofLp_injective 2 (Prod.ext (hT ε h v) (hz _).symm),
      fun ε h v => WithLp.ofLp_injective 2 (Prod.ext (hC ε h v) (hz _).symm),
      fun h v => WithLp.ofLp_injective 2 (Prod.ext (hS h v) (hz _).symm),
      fun k v => WithLp.ofLp_injective 2 (Prod.ext (hH k v) (hz _).symm),
      fun v => WithLp.ofLp_injective 2 (Prod.ext (hI v) (hz _).symm)⟩
  rwa [mk_trivial (P := Z) fun _ => rfl, add_zero] at this

/-- An intertwining unitary keeps the phase. -/
lemma mk_ofMatrix_iso {R : Rep (labelSymm L) n} {S : Rep (labelSymm L) m}
    {H : (Fin d → ℝ) → Matrix n n ℂ} {K : (Fin d → ℝ) → Matrix m m ℂ} {c : Matrix n n ℂ}
    {c' : Matrix m m ℂ} (h : IsMomPair R H c) (h' : IsMomPair S K c') {W : Matrix n m ℂ}
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (hU : ∀ i, W * S.U i = R.U i * cj ((labelSymm L).anti i) W) (hH : ∀ v, W * K v = H v * W)
    (hc : W * c' = c * W) : MomentumPhases.mk (ofMatrix h') = MomentumPhases.mk (ofMatrix h) := by
  let f : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    { toFun := fun v => WithLp.toLp 2 (W *ᵥ v.ofLp)
      map_add' := fun v w => by simp [mulVec_add]
      map_smul' := fun r v => by simp [mulVec_smul]
      invFun := fun v => WithLp.toLp 2 (Wᴴ *ᵥ v.ofLp)
      left_inv := fun v => by simp [mulVec_mulVec, hW]
      right_inv := fun v => by simp [mulVec_mulVec, hW']
      norm_map' := fun v => by
        have sq : ∀ {k : Type} [Fintype k] (z : k → ℂ), star z ⬝ᵥ z = ((nrm z ^ 2 : ℝ) : ℂ) :=
          fun z => by
            rw [nrm_sq]; push_cast
            exact Finset.sum_congr rfl fun i _ => by simpa [mul_comm] using Complex.conj_mul' (z i)
        show nrm (W *ᵥ v.ofLp) = nrm v.ofLp
        refine (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (Complex.ofReal_injective ?_)
        rw [← sq, ← sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hW, one_mulVec] }
  refine mk_eq_of_isometry f (fun ε hε v => ?_) (fun ε hε v => ?_) (fun hε v => ?_)
    (fun k v => WithLp.ofLp_injective 2 ?_) fun v => WithLp.ofLp_injective 2 ?_
  · refine WithLp.ofLp_injective 2 ?_
    show W *ᵥ (S.U _ *ᵥ star v.ofLp) = R.U _ *ᵥ star (W *ᵥ v.ofLp)
    rw [star_mulVec_eq, mulVec_mulVec, mulVec_mulVec, hU]
    rfl
  · refine WithLp.ofLp_injective 2 ?_
    show W *ᵥ (S.U _ *ᵥ star v.ofLp) = R.U _ *ᵥ star (W *ᵥ v.ofLp)
    rw [star_mulVec_eq, mulVec_mulVec, mulVec_mulVec, hU]
    rfl
  · refine WithLp.ofLp_injective 2 ?_
    show W *ᵥ (S.U _ *ᵥ v.ofLp) = R.U _ *ᵥ (W *ᵥ v.ofLp)
    rw [mulVec_mulVec, mulVec_mulVec, hU]
    rfl
  · show W *ᵥ (K k.ofLp *ᵥ v.ofLp) = H k.ofLp *ᵥ (W *ᵥ v.ofLp)
    rw [mulVec_mulVec, mulVec_mulVec, hH]
  · show W *ᵥ (c' *ᵥ v.ofLp) = c *ᵥ (W *ᵥ v.ofLp)
    rw [mulVec_mulVec, mulVec_mulVec, hc]

/-- Block sums add phases. -/
lemma mk_ofMatrix_sum {R : Rep (labelSymm L) n} {S : Rep (labelSymm L) m}
    {H : (Fin d → ℝ) → Matrix n n ℂ} {K : (Fin d → ℝ) → Matrix m m ℂ} {c : Matrix n n ℂ}
    {c' : Matrix m m ℂ} (h : IsMomPair R H c) (h' : IsMomPair S K c')
    (hs : IsMomPair (R.sum S) (fun v => fromBlocks (H v) 0 0 (K v)) (fromBlocks c 0 0 c')) :
    MomentumPhases.mk (ofMatrix hs) =
      MomentumPhases.mk (ofMatrix h) + MomentumPhases.mk (ofMatrix h') := by
  let g : EuclideanSpace ℂ (n ⊕ m) ≃ₗᵢ[ℂ] WithLp 2 (EuclideanSpace ℂ n × EuclideanSpace ℂ m) :=
    { toFun := fun v =>
        WithLp.toLp 2 (WithLp.toLp 2 (v.ofLp ∘ Sum.inl), WithLp.toLp 2 (v.ofLp ∘ Sum.inr))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => WithLp.toLp 2 (Sum.elim w.fst.ofLp w.snd.ofLp)
      left_inv := fun v => WithLp.ofLp_injective 2 (Sum.elim_comp_inl_inr v.ofLp)
      right_inv := fun w => rfl
      norm_map' := fun v => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]
        show nrm (v.ofLp ∘ Sum.inl) ^ 2 + nrm (v.ofLp ∘ Sum.inr) ^ 2 = nrm v.ofLp ^ 2
        simp [nrm_sq, Fintype.sum_sum_type] }
  have blk : ∀ (A : Matrix n n ℂ) (B : Matrix m m ℂ) (u : n ⊕ m → ℂ),
      (fromBlocks A 0 0 B *ᵥ u) ∘ Sum.inl = A *ᵥ (u ∘ Sum.inl) ∧
        (fromBlocks A 0 0 B *ᵥ u) ∘ Sum.inr = B *ᵥ (u ∘ Sum.inr) := fun A B u => by
    simp [fromBlocks_mulVec]
  refine mk_directSum ⟨g, fun ε hε v => ?_, fun ε hε v => ?_, fun hε v => ?_, fun k v => ?_,
    fun v => ?_⟩ <;>
  refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 ?_)
    (WithLp.ofLp_injective 2 ?_))
  exacts [(blk _ _ _).1, (blk _ _ _).2, (blk _ _ _).1, (blk _ _ _).2, (blk _ _ _).1, (blk _ _ _).2,
    (blk _ _ _).1, (blk _ _ _).2, (blk _ _ _).1, (blk _ _ _).2]

end FreeFermion
