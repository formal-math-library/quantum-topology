/-
Sections over an orbifold which is the disjoint union of finitely many parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutJets
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Sections over disjoint unions

Let an orbifold be the disjoint union of finitely many parts.  Then square integrable functions are
families of such functions over the parts, and sections of class `L²_1` are families of such
sections.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.AreParts`: the parts of an orbifold.
* `FurtherProofs.Orbifold.MetricFrame.AreParts.lpEquiv`: square integrable functions.
* `FurtherProofs.Orbifold.MetricFrame.AreParts.jetEquiv`: sections of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.AreParts.coeFn_lpEquiv`,
  `FurtherProofs.Orbifold.MetricFrame.AreParts.isJet_jetEquiv`: the restrictions to the parts.
-/

open scoped Topology
open MeasureTheory Set

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : κ → Type*} [∀ k, TopologicalSpace (N k)] [∀ k, OrbifoldSpace I' (N k)] {n : ℕ}
  {T : MetricFrame I M n} {T' : ∀ k, MetricFrame I' (N k) n}
  {j : ∀ k, OpenPartialHomeomorph (N k) M}

/-- The orbifold is the disjoint union of the images of the orbifolds `N k`. -/
structure AreParts (T' : ∀ k, MetricFrame I' (N k) n) (T : MetricFrame I M n)
    (j : ∀ k, OpenPartialHomeomorph (N k) M) : Prop where
  isIdentification (k : κ) : (T' k).IsIdentification T (j k)
  source_eq (k : κ) : (j k).source = univ
  existsUnique (y : M) : ∃! k, y ∈ (j k).target

namespace AreParts

variable (h : AreParts T' T j)
include h

theorem mem_target {k : κ} (x : N k) : j k x ∈ (j k).target :=
  (j k).map_source (h.source_eq k ▸ mem_univ x)

theorem isClosed_target (k : κ) : IsClosed (j k).target := by
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
  obtain ⟨l, hl, hl'⟩ := h.existsUnique y
  filter_upwards [(j l).open_target.mem_nhds hl] with z hz hzk
  exact hy ((h.existsUnique z).unique hzk hz ▸ hl)

/-- The function which is one on a part and zero off it is a cut-off. -/
theorem isSharedCutoff (k : κ) : (T' k).IsSharedCutoff T (j k) 0 (fun _ => 1)
    ((j k).target.indicator fun _ => 1) := by
  have h1 (y : M) : ∃ c : ℝ, (j k).target.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 y] fun _ => c := by
    by_cases hy : y ∈ (j k).target
    · exact ⟨1, Filter.mem_of_superset ((j k).open_target.mem_nhds hy) fun z hz =>
        indicator_of_mem hz _⟩
    · exact ⟨0, Filter.mem_of_superset ((h.isClosed_target k).isOpen_compl.mem_nhds hy) fun z hz =>
        indicator_of_notMem hz _⟩
  refine ⟨h.isIdentification k, isSmoothFunction_const 1, isSmoothFunction_iff.2 fun y => ?_,
    h.source_eq k ▸ subset_univ _, closure_minimal (fun y hy => ?_) (h.isClosed_target k),
    fun x _ => indicator_of_mem (h.mem_target x) _, fun y => ?_, le_rfl, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := h1 y
    exact ((isSmoothFunction_const c).isSmoothFunctionAt y).congr_of_eventuallyEq hc
  · by_contra hy'
    exact hy (indicator_of_notMem hy' _)
  · by_cases hy : y ∈ (j k).target <;> simp [hy]
  · obtain ⟨c, hc⟩ := h1 y
    simp [fun i => T.frameDeriv_congr i hc, T.frameDeriv_fun_const]

variable [Fintype κ]

/-- A sum over the parts has one term at each point. -/
theorem sum_eq {W : Type*} [AddCommMonoid W] (f : κ → W) {k : κ} {y : M}
    (hy : y ∈ (j k).target) (hf : ∀ l, y ∉ (j l).target → f l = 0) : ∑ l, f l = f k :=
  Fintype.sum_eq_single k fun l hl => hf l fun h' => hl ((h.existsUnique y).unique h' hy)

omit h

variable [I.Boundaryless] [I'.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [∀ k, MeasurableSpace (N k)]
  [∀ k, BorelSpace (N k)]

section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A function is the sum of its restrictions. -/
private theorem sum_cutLp_cutLp (h : AreParts T' T j) (f : Lp W 2 T.volume) :
    ∑ k, (h.isSharedCutoff k).symm.cutLp W ((h.isSharedCutoff k).cutLp W f) = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => (h.isSharedCutoff k).symm.cutLp W
    ((h.isSharedCutoff k).cutLp W f),
    ae_all_iff.2 fun k => (h.isSharedCutoff k).coeFn_cutLp_symm_cutLp f] with y h1 h2
  obtain ⟨k, hk, -⟩ := h.existsUnique y
  rw [h1, Finset.sum_apply, h.sum_eq _ hk fun l hl => by simp [h2, hl]]
  simp [h2, hk]

/-- A sum of functions on the parts has these restrictions. -/
private theorem cutLp_sum_cutLp (h : AreParts T' T j) (g : ∀ k, Lp W 2 (T' k).volume) (k : κ) :
    (h.isSharedCutoff k).cutLp W (∑ l, (h.isSharedCutoff l).symm.cutLp W (g l)) = g k := by
  refine Lp.ext ?_
  filter_upwards [(h.isSharedCutoff k).coeFn_cutLp (∑ l, (h.isSharedCutoff l).symm.cutLp W (g l)),
    (h.isIdentification k).ae_comp (Lp.coeFn_finsetSum Finset.univ fun l =>
      (h.isSharedCutoff l).symm.cutLp W (g l)),
    (h.isIdentification k).ae_comp (ae_all_iff.2 fun l =>
      (h.isSharedCutoff l).symm.coeFn_cutLp (g l))] with x h1 h2 h3
  have hx : x ∈ (j k).source := h.source_eq k ▸ mem_univ x
  rw [h1, one_smul, h2 hx, Finset.sum_apply, h.sum_eq _ (h.mem_target x) fun l hl => by
    simp [h3 hx, hl], h3 hx, indicator_of_mem (h.mem_target x), one_smul, (j k).left_inv hx]

variable (W) in
/-- **Square integrable functions** are families of such functions over the parts. -/
def lpEquiv (h : AreParts T' T j) : Lp W 2 T.volume ≃L[ℝ] ∀ k, Lp W 2 (T' k).volume :=
  .equivOfInverse (.pi fun k => (h.isSharedCutoff k).cutLp W)
    (∑ k, (h.isSharedCutoff k).symm.cutLp W ∘L .proj k) (fun f => by simp [h.sum_cutLp_cutLp])
    fun g => funext fun k => by simpa using h.cutLp_sum_cutLp g k

theorem coeFn_lpEquiv (h : AreParts T' T j) (f : Lp W 2 T.volume) (k : κ) :
    h.lpEquiv W f k =ᵐ[(T' k).volume] f ∘ j k :=
  ((h.isSharedCutoff k).coeFn_cutLp f).trans (.of_eq (funext fun x => one_smul ℝ (f (j k x))))

end Lp

section Jets

variable [T2Space M] [∀ k, T2Space (N k)] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : ∀ k, MetricBundle (T' k) V}

/-- **Sections of class `L²_1`** are families of such sections over the parts. -/
def jetEquiv (h : AreParts T' T j) (hF : ∀ k, (F' k).IsIdentification F (j k)) :
    F.jets ≃L[ℝ] ∀ k, (F' k).jets :=
  .equivOfInverse (.pi fun k => (h.isSharedCutoff k).cutJets (hF k))
    (∑ k, (h.isSharedCutoff k).symm.cutJets (hF k).symm ∘L .proj k)
    (fun J => F.injective_jetValue <| by
      simp [IsSharedCutoff.jetValue_cutJets, h.sum_cutLp_cutLp])
    fun g => funext fun k => (F' k).injective_jetValue <| by
      simpa [IsSharedCutoff.jetValue_cutJets] using
        h.cutLp_sum_cutLp (fun k => (F' k).jetValue (g k)) k

/-- Smooth sections are restricted. -/
theorem isJet_jetEquiv (h : AreParts T' T j) (hF : ∀ k, (F' k).IsIdentification F (j k))
    {J : F.jets} {w : M → V} (hJ : F.IsJet J.1 w) (k : κ) :
    (F' k).IsJet (h.jetEquiv hF J k).1 (w ∘ j k) :=
  (congrArg ((F' k).IsJet _) (funext fun _ => one_smul ℝ _)).mp
    ((h.isSharedCutoff k).isJet_cutJets (hF k) hJ)

end Jets

end AreParts

end FurtherProofs.Orbifold.MetricFrame
