/-
The paths between two singular connections over an orbifold.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Terms
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines

/-!
# Paths of singular connections over an orbifold

A smooth path of singular connections with exponentially small differences from two connections at
its ends is a smooth path over the orbifold of the link with its arc, and it tends uniformly to the
two connections.

## Main definition

* `SingularInstanton.extendedPath`: a path together with its two limits.

## Main result

* `FurtherProofs.Orbifold.IsSphere.isEndedPath_toForm`: **the path over the orbifold.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton
open FurtherProofs.InstantonKnot (readForm)

noncomputable section

namespace SingularInstanton

/-- The path `A` with the limits `α` and `β` at infinite times. -/
def extendedPath (α β : Form) (A : ℝ → Form) (p : EReal) : Form :=
  EReal.rec (motive := fun _ => Form) α A β p

end SingularInstanton

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ α β : Form} {A : ℝ → Form} {R : Gram} {r : X → ℍ[ℝ]}
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace (Cover I X)]

/-- The limits of a path are uniform. -/
theorem tendstoUniformly_toForm (h : IsSphere V G A₀ R F r) (hα : α ∈ configurationSpace V G A₀)
    (hA : ∀ t, A t ∈ configurationSpace V G A₀) {s : Set ℝ} {l : Filter ℝ} (hs : s ∈ l)
    (hl : Tendsto (fun t => |t|) l atTop) (he : IsExpSmall V G A₀ s fun t => (0, A t - α)) :
    TendstoUniformly (fun t => toForm V R r F (A t - A₀)) (toForm V R r F (α - A₀)) l := by
  obtain ⟨δ, hδ, hC⟩ := he
  obtain ⟨C, hC⟩ := hC 0 0
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 : Tendsto (fun t => C * Real.exp (-δ * |t|)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hl.const_mul_atTop hδ))).const_mul C
  filter_upwards [hs, h1.eventually_lt_const hε] with t ht h2 x
  rw [dist_comm, dist_eq_norm]
  refine (h.norm_le_of_forall ((h.isConnection_toForm (hA t)).1.sub (h.isConnection_toForm hα).1)
    (fun y hy => ?_) x).trans_lt h2
  have h3 : readForm R r (A t - A₀) y - readForm R r (α - A₀) y = readForm R r (A t - α) y :=
    PiLp.ext fun i => by simp [readForm, smul_sub]
  rw [toForm_apply _ hy, toForm_apply _ hy, h3, h.norm_readForm _ hy]
  exact hC t ht _ hy

variable (h : IsSphere V G A₀ R F r) (hα : α ∈ configurationSpace V G A₀)
  (hβ : β ∈ configurationSpace V G A₀)
  (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => A p.1 i (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V})
  (hA : ∀ t, A t ∈ configurationSpace V G A₀)
  (h₀ : IsExpSmall V G A₀ (Iic 0) fun t => (0, A t - α))
  (h₁ : IsExpSmall V G A₀ (Ici 0) fun t => (0, A t - β))

include h hα hβ hs hA h₀ h₁

/-- A smooth path of singular connections with exponential limits is smooth over the orbifold. -/
private theorem isConnectionPath : F.IsConnectionPath fun t => toForm V R r F (A t - A₀) := by
  refine ⟨?_, fun t => (h.isConnection_toForm (hA t)).2⟩
  have h1 := (isSmooth_cylinder_toSection (u := fun t => (0, A t - A₀)) (w := fun _ => 1)
    contDiffOn_const (fun i => (hs i).sub (ContDiffOn.comp (g := fun q => A₀ i (‖q‖⁻¹ • q))
      (h.smoothOn i) contDiffOn_snd fun _ hp => hp)) h (fun _ => zero_le_one)
      (fun _ => ⟨1, fun _ _ => le_rfl⟩) fun j l => ?_).1
  · exact (MetricBundle.isSmooth_prod.1 ((MetricBundle.isParallel_cylinder_prod _ _).isSmooth h1)).2
  obtain ⟨C, hC⟩ := h.exists_pairNorm_le hα hA h₀ j l
  obtain ⟨C', hC'⟩ := h.exists_pairNorm_le hβ hA h₁ j l
  refine ⟨max C C', fun t q hq => (mul_one (max C C')).symm ▸ ?_⟩
  exact (le_total t 0).elim (fun ht => (hC t ht q hq).trans (le_max_left _ _))
    fun ht => (hC' t ht q hq).trans (le_max_right _ _)

/-- **A smooth path of singular connections** with exponential limits is a smooth path over the
orbifold, which tends uniformly to the limits. -/
theorem isEndedPath_toForm [CompactSpace X] :
    F.IsEndedPath fun p => toForm V R r F (extendedPath α β A p - A₀) :=
  QuaternionBundle.isEndedPath (h.isConnectionPath hα hβ hs hA h₀ h₁) (h.isConnection_toForm hα)
    (h.isConnection_toForm hβ)
    (h.tendstoUniformly_toForm hα hA (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h₀)
    (h.tendstoUniformly_toForm hβ hA (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h₁)

end FurtherProofs.Orbifold.IsSphere
