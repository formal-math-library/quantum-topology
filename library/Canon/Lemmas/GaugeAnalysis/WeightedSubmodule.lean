/-
The weighted sections form a subspace.
-/
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.InstantonFloer.Admissible.SlowSections
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The weighted sections form a subspace
-/

open scoped Manifold ContDiff
open Set Filter
open InstantonWeb InstantonFloer.Admissible
open InstantonWeb.FlatModel (smul_zero_end star_zero_end)
noncomputable section

namespace GaugeAnalysis

section Growth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivatives of a sum are bounded by the sum of the bounds, and the larger weight absorbs
the smaller. -/
theorem norm_iteratedFDeriv_add_smul_le {f g : E → F} {p : E} {k : ℕ}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (c : ℝ) {a b e e' e'' : ℝ}
    (ha : ‖iteratedFDeriv ℝ k f p‖ ≤ a * e) (hb : ‖iteratedFDeriv ℝ k g p‖ ≤ b * e')
    (he : 0 ≤ e) (he' : 0 ≤ e') (hee : e ≤ e'') (hee' : e' ≤ e'') :
    ‖iteratedFDeriv ℝ k (fun q => f q + c • g q) p‖ ≤ (|a| + |c| * |b|) * e'' := by
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hg' : ContDiffAt ℝ ∞ (fun q => c • g q) p := hg.const_smul c
  rw [fun_iteratedFDeriv_add_apply (hf.of_le hk) (hg'.of_le hk),
    iteratedFDeriv_const_smul_apply' (hg.of_le hk)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul]
  refine add_le_add (ha.trans (mul_le_mul (le_abs_self a) hee he (abs_nonneg a))) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul (le_abs_self b) hee' he' (abs_nonneg b))) (abs_nonneg c)

end Growth

theorem star_add_smul_end (c : ℝ) (a b : End3) : star (a + c • b) = star a + c • star b := by
  rw [ContinuousLinearMap.star_eq_adjoint, map_add]
  congr 1
  exact LinearIsometryEquiv.map_smulₛₗ _ c b

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}

theorem contDiffAt_fst {u : FramePairPath A} (hu : u ∈ weightedSections P) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x) :=
  (hu.2.1 i).1.contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ t, hx⟩)

theorem contDiffAt_snd {u : FramePairPath A} (hu : u ∈ weightedSections P) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) (t : ℝ) (μ : Fin 3) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x) :=
  ((hu.2.1 i).2 μ).contDiffAt
    ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ t, hx⟩)

theorem isZeroForm_add_smul {a b : FrameZeroForm A} (ha : P.IsZeroForm a) (hb : P.IsZeroForm b)
    (c : ℝ) : P.IsZeroForm (a + c • b) := by
  refine ⟨fun i => (ha.1 i).add ((hb.1 i).const_smul c), fun i x hx => ?_, fun i x => ?_,
    fun i j U ψ h r hr hf => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, ha.2.1 i x hx, hb.2.1 i x hx]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, star_add_smul_end, ha.2.2.1 i x, hb.2.2.1 i x]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, add_mul, mul_add, smul_mul_end3, mul_smul_end3,
      ha.2.2.2 i j U ψ h r hr hf, hb.2.2.2 i j U ψ h r hr hf]

theorem isOneForm_add_smul {a b : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b)
    (c : ℝ) : P.IsOneForm (a + c • b) := by
  refine ⟨fun i μ => (ha.1 i μ).add ((hb.1 i μ).const_smul c), fun i x hx => ?_,
    fun i x μ => ?_, fun i j U ψ h r hr hf μ => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, ha.2.1 i x hx, hb.2.1 i x hx]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, star_add_smul_end, ha.2.2.1 i x μ, hb.2.2.1 i x μ]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ c, Finset.sum_add_distrib,
      ← Finset.smul_sum, add_mul, mul_add, smul_mul_end3, mul_smul_end3,
      ha.2.2.2 i j U ψ h r hr hf μ, hb.2.2.2 i j U ψ h r hr hf μ]

theorem add_smul_mem_weightedSections {u v : FramePairPath A} (hu : u ∈ weightedSections P)
    (hv : v ∈ weightedSections P) (c : ℝ) : u + c • v ∈ weightedSections P := by
  refine ⟨fun t => ⟨isZeroForm_add_smul (hu.1 t).1 (hv.1 t).1 c,
    isOneForm_add_smul (hu.1 t).2 (hv.1 t).2 c⟩,
    fun i => ⟨(hu.2.1 i).1.add ((hv.2.1 i).1.const_smul c),
      fun μ => ((hu.2.1 i).2 μ).add (((hv.2.1 i).2 μ).const_smul c)⟩, ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hu.2.2.1
    obtain ⟨δ', hδ', h'⟩ := hv.2.2.1
    refine ⟨min δ δ', lt_min hδ hδ', fun i C hC hCi k => ?_⟩
    obtain ⟨a, ha⟩ := h i C hC hCi k
    obtain ⟨b, hb⟩ := h' i C hC hCi k
    refine ⟨|a| + |c| * |b|, fun t ht x hx => ⟨?_, fun μ => ?_⟩⟩
    all_goals
      have he : Real.exp (-δ * |t|) ≤ Real.exp (-min δ δ' * |t|) :=
        Real.exp_le_exp.2 (by nlinarith [abs_nonneg t, min_le_left δ δ'])
      have he' : Real.exp (-δ' * |t|) ≤ Real.exp (-min δ δ' * |t|) :=
        Real.exp_le_exp.2 (by nlinarith [abs_nonneg t, min_le_right δ δ'])
    · exact norm_iteratedFDeriv_add_smul_le (contDiffAt_fst hu (hCi hx) t)
        (contDiffAt_fst hv (hCi hx) t) c (ha t ht x hx).1 (hb t ht x hx).1
        (Real.exp_nonneg _) (Real.exp_nonneg _) he he'
    · exact norm_iteratedFDeriv_add_smul_le (contDiffAt_snd hu (hCi hx) t μ)
        (contDiffAt_snd hv (hCi hx) t μ) c ((ha t ht x hx).2 μ) ((hb t ht x hx).2 μ)
        (Real.exp_nonneg _) (Real.exp_nonneg _) he he'
  · intro η hη i C hC hCi k
    obtain ⟨a, ha⟩ := hu.2.2.2 η hη i C hC hCi k
    obtain ⟨b, hb⟩ := hv.2.2.2 η hη i C hC hCi k
    refine ⟨|a| + |c| * |b|, fun t ht x hx => ⟨?_, fun μ => ?_⟩⟩
    · exact norm_iteratedFDeriv_add_smul_le (contDiffAt_fst hu (hCi hx) t)
        (contDiffAt_fst hv (hCi hx) t) c (ha t ht x hx).1 (hb t ht x hx).1
        (Real.exp_nonneg _) (Real.exp_nonneg _) le_rfl le_rfl
    · exact norm_iteratedFDeriv_add_smul_le (contDiffAt_snd hu (hCi hx) t μ)
        (contDiffAt_snd hv (hCi hx) t μ) c ((ha t ht x hx).2 μ) ((hb t ht x hx).2 μ)
        (Real.exp_nonneg _) (Real.exp_nonneg _) le_rfl le_rfl

theorem zero_mem_weightedSections : (0 : FramePairPath A) ∈ weightedSections P := by
  refine ⟨fun t => ⟨⟨fun i => contDiffOn_const, fun i x _ => rfl, fun i x => ?_, ?_⟩,
    fun i μ => contDiffOn_const, fun i x _ => rfl, fun i x μ => ?_, ?_⟩,
    fun i => ⟨contDiffOn_const, fun μ => contDiffOn_const⟩,
    ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ?_⟩⟩, fun η _ i C _ _ k => ⟨0, ?_⟩⟩
  all_goals first
    | exact star_zero_end.trans neg_zero.symm
    | simp [smul_zero_end]

variable (P) in
set_option synthInstance.maxHeartbeats 200000 in
-- the nested product of function spaces makes the search for the scalar action long
/-- The weighted sections over the cylinder as a subspace. -/
def weightedSubmodule : Submodule ℝ (FramePairPath A) where
  carrier := weightedSections P
  zero_mem' := zero_mem_weightedSections
  add_mem' {u v} hu hv := by simpa using add_smul_mem_weightedSections hu hv 1
  smul_mem' c {u} hu := by
    simpa using add_smul_mem_weightedSections zero_mem_weightedSections hu c

theorem pairI_add_smul (ξ : UnitField g) (u v : FramePair A) (c : ℝ) :
    ξ.pairI (u + c • v) = ξ.pairI u + c • ξ.pairI v := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  all_goals
    simp only [UnitField.pairI, starTwo, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_three]
    module

theorem pairI_congr (ξ : UnitField g) {u v : FramePair A} {i : A.Index} {x : Coord 3}
    (h₁ : u.1 i x = v.1 i x) (h₂ : ∀ μ, u.2 i x μ = v.2 i x μ) :
    (ξ.pairI u).1 i x = (ξ.pairI v).1 i x ∧ ∀ μ, (ξ.pairI u).2 i x μ = (ξ.pairI v).2 i x μ := by
  constructor
  · simp only [UnitField.pairI, h₂]
  · intro μ
    simp only [UnitField.pairI, starTwo, h₁, h₂]

end GaugeAnalysis

end
