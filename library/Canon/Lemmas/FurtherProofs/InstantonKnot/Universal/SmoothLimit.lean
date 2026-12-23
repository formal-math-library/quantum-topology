/-
Limits of sections with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize

/-!
# Limits of sections with all derivatives

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothLimit`: convergence with all derivatives,
  uniformly on compact sets.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.isSmoothLimit`: smooth families
  converge so when the parameter does.
-/

open scoped ContDiff Topology
open Set Filter

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {f : P → M → V}

private theorem continuousOn_enorm (hU : IsOpen U) (hf : F.IsSmoothFamily U f) :
    ContinuousOn (fun z : P × M => ‖f z.1 z.2‖ₑ) (U ×ˢ univ) := by
  rintro ⟨p, x⟩ ⟨hp, -⟩
  have h := (hf (T.index x)).continuousOn.continuousAt
    ((hU.prod (T.isOpen_source _)).mem_nhds ⟨hp, T.mem_source_index x⟩)
  exact (h.enorm.congr (Eventually.of_forall fun z =>
    (F.turn (T.index x) z.2).enorm_map _)).continuousWithinAt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The sections `A i` converge to `B` with all derivatives, uniformly on compact sets. -/
def IsSmoothLimit (F : MetricBundle T V) {ι : Type*} (l : Filter ι) (A : ι → M → V) (B : M → V) :
    Prop :=
  ∀ K, IsCompact K → ∀ m : ℕ, ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ K, F.orderSize m (A i - B) x ≤ ε

theorem IsSmoothLimit.comp {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'} {A : ι → M → V}
    {B : M → V} (h : F.IsSmoothLimit l A B) {φ : ι' → ι} (hφ : Tendsto φ l' l) :
    F.IsSmoothLimit l' (fun i => A (φ i)) B :=
  fun K hK m ε hε => hφ.eventually (h K hK m ε hε)

/-- The derivatives of a smooth family are continuous in the parameter and the point. -/
theorem IsSmoothFamily.continuousOn_orderSize (hU : IsOpen U) (hf : F.IsSmoothFamily U f) (m : ℕ) :
    ContinuousOn (fun z : P × M => F.orderSize m (f z.1) z.2) (U ×ˢ univ) := by
  induction m generalizing V with
  | zero => exact continuousOn_enorm hU hf
  | succ m ih => exact (continuousOn_enorm hU hf).add (ih (hf.gradient hU))

/-- **Smooth families are continuous** in the parameter. -/
theorem IsSmoothFamily.isSmoothLimit (hU : IsOpen U) (hf : F.IsSmoothFamily U f) {p : P}
    (hp : p ∈ U) : F.IsSmoothLimit (𝓝 p) f (f p) := fun K hK m ε hε => by
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  have h1 := ((hf.sub (hf.isSmooth hp).isSmoothFamily).continuousOn_orderSize hU m).continuousAt
    ((hU.prod isOpen_univ).mem_nhds (⟨hp, mem_univ x⟩ : (p, x) ∈ U ×ˢ univ))
  refine Tendsto.eventually_le_const ?_ h1
  exact (orderSize_eq_zero_of_notMem_tsupport m (by simp)).trans_lt hε

end FurtherProofs.InstantonKnot.MetricBundle
