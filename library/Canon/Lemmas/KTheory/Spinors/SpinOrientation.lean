/-
Spinors of the Lie algebra of a simply connected compact form.
-/
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.KTheory.Spinors.ComplexAdjoint
import Canon.Lemmas.KTheory.Spinors.Lift
import Canon.Lie.CompactForm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Canon.Lemmas.JonesRep.LieClosure

/-!
# Spinors orienting the push-forwards on a simply connected compact form

A simply connected compact group of unitary matrices has modules of spinors of its Lie algebra
times `ℝ^d`, `d` the dimension of the group.

## Main results

* `KTheory.Spinors.finrank_adjointSubspace`: the real dimension of the Lie algebra is the complex
  dimension of its complexification.
* `KTheory.Spinors.nonempty_spinOrientation`.
-/

noncomputable section

open Matrix NormedSpace Topology Module
open scoped Matrix.Norms.L2Operator

namespace KTheory.Spinors

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The Lie algebra of a group of unitary matrices consists of skew-Hermitian matrices. -/
theorem conjTranspose_eq_neg {X : Matrix n n ℂ}
    (hX : X ∈ Gauge.lieAlgebra (matrixSubmonoid G)) : Xᴴ = -X :=
  Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => by
    obtain ⟨a, -, ha⟩ := Submonoid.mem_map.1 (hX t)
    exact ha ▸ a.2

/-- The space of the Lie algebra is the Lie algebra, when the group is closed. -/
theorem mem_adjointSubspace_iff (hcl : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ)))
    {A : MatrixConj G} :
    A ∈ adjointSubspace G ↔ A.out ∈ Gauge.lieAlgebra (matrixSubmonoid G) := by
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  refine (h𝔤 A.out).1 ?_
  induction h using Submodule.span_induction with
  | mem x hx => exact (h𝔤 _).2 hx
  | zero => exact 𝔤.zero_mem
  | add x y _ _ hx hy => exact 𝔤.add_mem hx hy
  | smul c x _ hx => exact 𝔤.smul_mem c hx

section Form

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- The real dimension of the Lie algebra of a compact form is the complex dimension of its
complexification. -/
theorem finrank_adjointSubspace
    (hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    finrank ℝ (AdjointSpace G) = finrank ℂ L := by
  have : FiniteDimensional ℝ (MatrixConj G) :=
    inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))
  let B := finBasis ℝ (adjointSubspace G)
  let X : Fin (finrank ℝ (adjointSubspace G)) → Matrix n n ℂ := fun i => (B i).1.out
  have hsk : ∀ i, (X i)ᴴ = -X i := fun i =>
    conjTranspose_eq_neg ((mem_adjointSubspace_iff hG.isCompact.isClosed).1 (B i).2)
  have hlin : LinearIndependent ℂ X := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hre : ∀ a : Fin (finrank ℝ (adjointSubspace G)) → ℝ,
        ∑ i, (a i : ℂ) • X i = 0 → ∀ i, a i = 0 := fun a ha =>
      Fintype.linearIndependent_iff.1 B.linearIndependent a (Subtype.ext (by
        simp only [Complex.coe_smul] at ha
        rw [AddSubmonoidClass.coe_finsetSum]
        exact ha))
    have hstar := congrArg conjTranspose hc
    simp only [conjTranspose_sum, conjTranspose_smul, hsk, smul_neg, conjTranspose_zero,
      Finset.sum_neg_distrib, neg_eq_zero] at hstar
    have hR : ∀ i, (c i).re = 0 := hre _ (by
      have h : (2 : ℂ) • ∑ i, ((c i).re : ℂ) • X i = 0 := by
        rw [Finset.smul_sum]
        simp only [smul_smul, Complex.re_eq_add_conj, mul_div_cancel₀ _ (two_ne_zero (α := ℂ)),
          add_smul, Finset.sum_add_distrib]
        rw [hc, zero_add]
        exact hstar
      exact (smul_eq_zero.1 h).resolve_left two_ne_zero)
    have hI : ∀ i, (c i).im = 0 := hre _ (by
      have hsum : ∑ i, c i • X i = Complex.I • ∑ i, ((c i).im : ℂ) • X i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← Complex.re_add_im (c i), hR i]
        rw [Complex.ofReal_zero, zero_add, smul_smul, mul_comm]
      rw [hc] at hsum
      exact (smul_eq_zero.1 hsum.symm).resolve_left Complex.I_ne_zero)
    exact fun i => Complex.ext (hR i) (hI i)
  have hspan : Submodule.span ℂ (Set.range X) = LinearMap.range φ := by
    rw [hG.range_eq]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 fun A hA => ?_)
    · rintro _ ⟨i, rfl⟩
      exact (mem_adjointSubspace_iff hG.isCompact.isClosed).1 (B i).2
    · have h := B.sum_repr ⟨MatrixConj.mk A, Submodule.subset_span hA⟩
      have h' : ∑ i, (B.repr ⟨MatrixConj.mk A, Submodule.subset_span hA⟩ i : ℂ) • X i = A := by
        simp only [Complex.coe_smul]
        have h2 := congrArg Subtype.val h
        rw [AddSubmonoidClass.coe_finsetSum] at h2
        exact h2
      rw [SetLike.mem_coe, ← h']
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h := finrank_span_eq_card hlin
  rw [hspan, LinearMap.finrank_range_of_inj hG.injective, Fintype.card_fin] at h
  exact h.symm

end Form

/-- The derivative of conjugation along a one-parameter subgroup of unitary matrices. -/
theorem hasDerivAt_conj {X : Matrix n n ℂ} {γ : ℝ → G}
    (hγ : ∀ t : ℝ, toMatrix G (γ t) = exp (t • X)) (A : MatrixConj G) :
    HasDerivAt (fun t => (γ t • A).out) (X * A.out - A.out * X) 0 := by
  have hX : Xᴴ = -X := Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t =>
    hγ t ▸ (γ t : Matrix.unitaryGroup n ℂ).2
  have heq : (fun t => (γ t • A).out) = fun t : ℝ => exp (t • X) * A.out * exp (t • -X) := by
    funext t
    show toMatrix G (γ t) * A.out * star (toMatrix G (γ t)) = _
    rw [hγ, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial,
      hX]
  rw [heq]
  refine (((hasDerivAt_exp_smul_const X (0 : ℝ)).mul_const A.out).mul
    (hasDerivAt_exp_smul_const (-X) (0 : ℝ))).congr_deriv ?_
  simp only [zero_smul, exp_zero, one_mul, mul_one]
  noncomm_ring

/-- The commutator with a matrix, on matrices with conjugation. -/
def bracketOp : Matrix n n ℂ →ₗ[ℝ] MatrixConj G →ₗ[ℝ] MatrixConj G :=
  LinearMap.mk₂ ℝ (fun X A => MatrixConj.mk (X * A.out - A.out * X))
    (fun X Y A => show (X + Y) * A.out - A.out * (X + Y) =
      (X * A.out - A.out * X) + (Y * A.out - A.out * Y) by noncomm_ring)
    (fun r X A => show (r • X) * A.out - A.out * (r • X) = r • (X * A.out - A.out * X) by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun X A B => show X * (A.out + B.out) - (A.out + B.out) * X =
      (X * A.out - A.out * X) + (X * B.out - B.out * X) by noncomm_ring)
    (fun r X A => show X * (r • A.out) - (r • A.out) * X = r • (X * A.out - A.out * X) by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- The value of the commutator. -/
theorem bracketOp_out (X : Matrix n n ℂ) (A : MatrixConj G) :
    (bracketOp X A).out = X * A.out - A.out * X :=
  rfl

/-- The commutator respects brackets. -/
theorem bracketOp_bracket (X Y : Matrix n n ℂ) (A : MatrixConj G) :
    bracketOp (X * Y - Y * X) A = bracketOp X (bracketOp Y A) - bracketOp Y (bracketOp X A) :=
  show (X * Y - Y * X) * A.out - A.out * (X * Y - Y * X) =
    (X * (Y * A.out - A.out * Y) - (Y * A.out - A.out * Y) * X) -
      (Y * (X * A.out - A.out * X) - (X * A.out - A.out * X) * Y) by noncomm_ring

variable [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)]

/-- The Lie algebra times `ℝ^d` has spinors when its dimension is even. -/
theorem nonempty_spinorModule_thom {d : ℕ} (hd : finrank ℝ (AdjointSpace G) = d)
    (hcl : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ))) :
    Nonempty (SpinorModule G (ThomSpace G d) thomForm) := by
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : FiniteDimensional ℝ (MatrixConj G) :=
    inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  have : FiniteDimensional ℝ (AdjointSpace G) :=
    inferInstanceAs (FiniteDimensional ℝ (adjointSubspace G))
  have : IsTopologicalAddGroup (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (IsTopologicalAddGroup (EuclideanSpace ℝ (Fin d)))
  have : ContinuousSMul ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))
  have : FiniteDimensional ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
  let out : AdjointSpace G →ₗ[ℝ] MatrixConj G := (adjointSubspace G).subtype
  let ι : ThomSpace G d →ₗ[ℝ] WithLp 2 (EuclideanSpace ℂ (n × n) × EuclideanSpace ℝ (Fin d)) :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
      ((toEuclidean (G := G)) ∘ₗ out).prodMap
        (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hι : Function.Injective ι := fun v w h => by
    have h1 := congrArg WithLp.ofLp h
    refine Prod.ext (Subtype.ext (toEuclidean_injective ?_)) ?_
    · exact congrArg (fun p : EuclideanSpace ℂ (n × n) × EuclideanSpace ℝ (Fin d) => p.1) h1
    · exact congrArg (fun p : EuclideanSpace ℂ (n × n) × EuclideanSpace ℝ (Fin d) => p.2) h1
  have hnorm : ∀ v, ‖ι v‖ ^ 2 = thomForm v := fun v => by
    rw [WithLp.prod_norm_sq_eq_of_L2, thomForm, ← norm_toEuclidean_sq]
    rfl
  obtain ⟨e, he⟩ := exists_coordinates (V := ThomSpace G d)
    (E := WithLp 2 (EuclideanSpace ℂ (n × n) × EuclideanSpace ℝ (Fin d))) ι hι (p := 2 * d) (by
    rw [Module.finrank_prod, hd, show finrank ℝ (WithTrivialAction G
      (EuclideanSpace ℝ (Fin d))) = d from finrank_euclideanSpace_fin, two_mul])
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective out
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hπ : ∀ a, π₀ a.out = a := LinearMap.congr_fun hπ₀
  let D : Matrix n n ℂ →ₗ[ℝ] ThomSpace G d →ₗ[ℝ] ThomSpace G d :=
    LinearMap.mk₂ ℝ (fun X v => (π₀ (bracketOp X v.1.out), 0))
      (fun X Y v => by simp [map_add]) (fun r X v => by simp [map_smul])
      (fun X v w => by
        rw [show (v + w).1.out = v.1.out + w.1.out from rfl]
        simp [map_add])
      (fun r X v => by
        rw [show (r • v).1.out = r • v.1.out from rfl]
        simp [map_smul])
  have hmem : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid G), ∀ a : AdjointSpace G,
      bracketOp X a.out ∈ adjointSubspace G := fun X hX a =>
    (mem_adjointSubspace_iff hcl).2
      (JonesRep.lieSet_bracket_mem hcl (fun _ ha _ hb => mul_mem ha hb) hX
        ((mem_adjointSubspace_iff hcl).1 a.2))
  have hout : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid G), ∀ a : AdjointSpace G,
      (π₀ (bracketOp X a.out)).out = bracketOp X a.out := fun X hX a =>
    congrArg AdjointSpace.out (hπ ⟨_, hmem X hX a⟩)
  let f : Matrix n n ℂ →ₗ[ℝ] (Fin (2 * d) → ℝ) :=
    e.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ π₀
  refine nonempty_spinorModule e (fun v => ((he v).trans (hnorm v)).symm) (fun g v => ?_) D
    (fun X γ hγ v => ?_) fun X hX Y hY v => ?_
  · show MatrixConj.form (g • v.1.out) + _ = _
    rw [form_smul]
    rfl
  · have hd' := ((LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_conj hγ v.1.out)).add_const (e (0, v.2))
    refine hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show e (γ t • v) = e (π₀ (γ t • v.1.out), 0) + e (0, v.2)
    rw [← map_add]
    congr 1
    refine Prod.ext ?_ ?_
    · show γ t • v.1 = π₀ (γ t • v.1).out + 0
      rw [hπ, add_zero]
    · show γ t • v.2 = 0 + v.2
      rw [zero_add]
      rfl
  · show ((π₀ (bracketOp (X * Y - Y * X) v.1.out), 0) : ThomSpace G d) =
      (π₀ (bracketOp X (π₀ (bracketOp Y v.1.out)).out), 0) -
        (π₀ (bracketOp Y (π₀ (bracketOp X v.1.out)).out), 0)
    rw [hout Y hY, hout X hX, Prod.mk_sub_mk, sub_zero, ← map_sub, bracketOp_bracket]

/-- **Spinors exist.**  A simply connected compact form has spinors orienting the push-forwards
in the degree of its dimension. -/
theorem nonempty_spinOrientation {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    Nonempty (ConjugationTwisting.SpinOrientation G (finrank ℂ L)) := by
  obtain ⟨S⟩ := nonempty_spinorModule_thom (finrank_adjointSubspace hG) hG.isCompact.isClosed
  obtain ⟨T⟩ := nonempty_spinorModule_matrices (G := G)
  exact ⟨⟨S, T⟩⟩

end KTheory.Spinors

end
