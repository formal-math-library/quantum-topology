/-
Complete filtrations that do not fit the linear forms.
-/
import Canon.FieldTheory.WeissDescent.Completed
import Canon.Lemmas.FurtherNotions.CompletedDescent.Examples
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyLift
import Canon.Lemmas.FurtherNotions.ConvenientAllForms
import Canon.Lemmas.FurtherNotions.SequenceAlgebra

/-!
# Complete filtrations that do not fit the linear forms

A convenient vector space can be complete for a filtration by subspaces that are not closed, such
as the finite sequences among all sequences.  With all linear forms every subspace is closed, but a
form need not vanish on a step of the filtration.

* `FurtherNotions.ConvenientAllForms.isConvenientOn_submodule`: subspaces with all linear forms.
* `FurtherNotions.SequenceAlgebra.isCompleteFiltration_finiteSequences`,
  `FurtherNotions.SequenceAlgebra.not_isConvenientOn_finiteSequences`: the finite sequences.
* `FurtherNotions.exists_linearMap_X_pow`: a form on power series that is one on all powers.
-/

open Filter Set TopologicalSpace
open scoped Topology

noncomputable section

namespace FurtherNotions

/-- With all linear forms every subspace is convenient. -/
theorem ConvenientAllForms.isConvenientOn_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) : IsConvenientOn (fun (f : V →ₗ[ℝ] ℝ) v => f v) (W : Set V) := by
  refine ConvenientAllForms.isConvenientOn_univ.of_limits (subset_univ _) W.zero_mem
    (fun x hx y hy => W.add_mem hx hy) (fun c x hx => W.smul_mem c hx) fun x hx a _ h => ?_
  by_contra ha
  obtain ⟨f, hf, hfW⟩ := W.exists_dual_map_eq_bot_of_notMem ha inferInstance
  exact hf (tendsto_nhds_unique (h f) (tendsto_const_nhds.congr fun j =>
    ((Submodule.mem_bot ℝ).1 (hfW ▸ Submodule.mem_map_of_mem (hx j))).symm))

/-- There is a linear form on power series that is one on all powers of the variable. -/
theorem exists_linearMap_X_pow :
    ∃ l : PowerSeries ℝ →ₗ[ℝ] ℝ, ∀ k : ℕ, l (PowerSeries.X ^ k) = 1 := by
  have h : LinearIndependent ℝ fun k : ℕ => (PowerSeries.X ^ k : PowerSeries ℝ) := by
    refine linearIndependent_iff'.2 fun s g hg i hi => ?_
    have h1 := congrArg (PowerSeries.coeff i) hg
    simpa [PowerSeries.coeff_X_pow, hi] using h1
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_eq_one (s := univ) (h.linearIndepOn univ)
  exact ⟨l, fun k => hl k trivial⟩

namespace SequenceAlgebra

variable (X : Type) [TopologicalSpace X]

/-- The finite sequences in the constant algebra of numbers and sequences. -/
def finiteSequences (U : Opens X) (p : ℤ) : Submodule ℝ (((algebra X 0 0).obj U).X p) :=
  show Submodule ℝ (values p) from
  { carrier := {a | a.1.1 = 0 ∧ a.1.2.1.support.Finite ∧ a.1.2.2.support.Finite}
    add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1],
      (ha.2.1.union hb.2.1).subset (Function.support_add _ _),
      (ha.2.2.union hb.2.2).subset (Function.support_add _ _)⟩
    zero_mem' := by simp
    smul_mem' := fun c a ha => ⟨by simp [ha.1],
      ha.2.1.subset (Function.support_const_smul_subset c _),
      ha.2.2.subset (Function.support_const_smul_subset c _)⟩ }

variable {X}

/-- Products of an element with a finite sequence are finite, and products of two of them vanish. -/
theorem pairing_mem_finiteSequences {p q r : ℤ} (hr : p + q = r) {a : values p} {b : values q}
    (ha : a.1.1 = 0 ∧ a.1.2.1.support.Finite ∧ a.1.2.2.support.Finite) :
    ((pairing 0 hr a b).1.1 = 0 ∧ (pairing 0 hr a b).1.2.1.support.Finite ∧
      (pairing 0 hr a b).1.2.2.support.Finite) ∧ (b.1.1 = 0 → pairing 0 hr a b = 0) := by
  have h : (pairing 0 hr a b).1 = (0, b.1.1 • a.1.2.1, b.1.1 • a.1.2.2) := by
    change product 0 a.1 b.1 = _
    simp [product_apply, ha.1]
  refine ⟨?_, fun hb => Subtype.ext (h.trans (by simp [hb]))⟩
  rw [h]
  exact ⟨rfl, ha.2.1.subset (Function.support_const_smul_subset _ _),
    ha.2.2.subset (Function.support_const_smul_subset _ _)⟩

/-- The constant algebra is complete for the filtration with the finite sequences as first step. -/
theorem isCompleteFiltration_finiteSequences : PrefactorizationAlgebra.IsCompleteFiltration
    (algebra X 0 0) (PrefactorizationAlgebra.twoStep (finiteSequences X)) where
  zero _ _ := eq_univ_of_forall fun _ => Or.inl rfl
  succ_subset _ _ _ := PrefactorizationAlgebra.succ_subset_twoStep
  exists_submodule _ _ _ := PrefactorizationAlgebra.exists_submodule_twoStep
  d_mem k U p a _ := Or.inr (Or.inl (Subtype.ext ((complex_d 0 p a).trans (by
    simp only [differential, zero_smul]
    rfl))))
  mul_mem := PrefactorizationAlgebra.mul_mem_twoStep
    (fun _ _ _ _ _ _ hr a ha b => (pairing_mem_finiteSequences hr ha).imp_right fun h hb => h hb.1)
    fun hU hV h p q r hr a b hb => by
      rw [(algebra X 0 0).mul_comm, Units.smul_def]
      exact zsmul_mem (S := Submodule ℝ _) (K := finiteSequences X _ r)
        (pairing_mem_finiteSequences (b := a) ((add_comm q p).trans hr) hb).1 _
  eq_zero _ _ _ h := PrefactorizationAlgebra.eq_zero_of_mem_twoStep (h 2)
  exists_limit _ _ := PrefactorizationAlgebra.exists_limit_twoStep

/-- The finite sequences are not closed: the constant sequence is a limit of them. -/
theorem not_isConvenientOn_finiteSequences (U : Opens X) :
    ¬IsConvenientOn (fun φ : coordinates 0 => φ.1)
      (PrefactorizationAlgebra.twoStep (finiteSequences X) 1 U 0) := by
  intro h
  -- the sequences of ones up to an index
  let x (k : ℕ) : values 0 := ⟨(0, fun i => if i < k then 1 else 0, 0), fun h => absurd rfl h,
    fun _ => rfl⟩
  have hx (k : ℕ) : x k ∈ PrefactorizationAlgebra.twoStep (finiteSequences X) 1 U 0 :=
    Or.inr (Or.inr ⟨rfl, rfl, (finite_lt_nat k).subset fun i hi => by
      by_contra hk
      exact hi (if_neg hk), by simp [x]⟩)
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℝ (values 0), (N : Set (values 0)) =
    PrefactorizationAlgebra.twoStep (finiteSequences X) 1 U 0 :=
      PrefactorizationAlgebra.exists_submodule_twoStep (F := algebra X 0 0)
  rw [← hN] at h hx
  let t (j k : ℕ) : ℝ := 1 / ((min j k : ℕ) + 1)
  have ht (j k : ℕ) : 0 < t j k := by positivity
  have hd (j k i : ℕ) : |((t j k)⁻¹ • (x j - x k)).1.2.1 i| ≤ i + 1 := by
    change |(t j k)⁻¹ * ((if i < j then 1 else 0) - if i < k then 1 else 0)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.2 (ht j k)), show (t j k)⁻¹ = (min j k : ℕ) + 1 by simp [t]]
    by_cases hi : min j k ≤ i
    · refine (mul_le_of_le_one_right (by positivity) ?_).trans
        (add_le_add_left (Nat.cast_le.2 hi) 1)
      split_ifs <;> simp
    · rw [if_pos (by omega), if_pos (by omega), sub_self, abs_zero, mul_zero]
      positivity
  have hN' {b : values 0} (hb : b ∈ N) : b.1.1 = 0 ∧ b.1.2.1.support.Finite := by
    obtain h | rfl | ⟨-, h⟩ := hN.le hb
    exacts [(one_ne_zero h).elim, ⟨rfl, by
      change (Function.support (0 : Seq)).Finite
      simp⟩, ⟨h.1, h.2.1⟩]
  have hB : IsScalarlyBounded (fun φ : coordinates 0 => φ.1)
      {b | b ∈ N ∧ ∀ i, |b.1.2.1 i| ≤ i + 1} := by
    refine isScalarlyBounded_iff.2 ⟨⟨0, fun b hb => ?_⟩, fun i => ⟨i + 1, fun b hb => ⟨hb.2 i, ?_⟩⟩⟩
    · rw [(hN' hb.1).1, abs_zero]
    · rw [b.2.2 zero_ne_one, Pi.zero_apply, abs_zero]
      positivity
  have ht0 : Tendsto (fun q : ℕ × ℕ => t q.1 q.2) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 fun m =>
      (eventually_ge_atTop (m, m)).mono fun q hq => le_min hq.1 hq.2)
  obtain ⟨a, ha, hlim⟩ := h.exists_tendsto x t _ hx (fun b hb => hb.1) hB ht0 fun j k =>
    ⟨(t j k)⁻¹ • (x j - x k), ⟨N.smul_mem _ (N.sub_mem (hx j) (hx k)), hd j k⟩,
      (smul_inv_smul₀ (ht j k).ne' _).symm⟩
  refine infinite_univ ((hN' ha).2.subset fun i _ => ?_)
  have h1 : a.1.2.1 i = 1 := tendsto_nhds_unique
    (hlim ⟨_, mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)⟩)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun k hk => (if_pos hk).symm))
  exact h1.trans_ne one_ne_zero

end SequenceAlgebra

end FurtherNotions
