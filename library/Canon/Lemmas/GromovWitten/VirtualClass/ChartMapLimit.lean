/-
The stable maps in the chart of a graph depend continuously on its points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPolynomial
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMapRoots
import Canon.Lemmas.GromovWitten.VirtualClass.GraphLimit
import Canon.Lemmas.GromovWitten.VirtualClass.RootVelocity
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelLimit

/-!
# The chart of a graph is continuous

When the points of the chart of a graph converge, their branch points stay in a disc that is smaller
than the unit disc.  So the polar maps at the vertices converge with their roots over the outside of
this disc, and the stable maps that are glued along them converge.

## Main results

* `GromovWitten.eventually_norm_lt_of_powerSum`: numbers with converging power sums.
* `GromovWitten.FixedMaps.IsChartMap.tendsto_toModuli`: the stable maps of converging points.
-/

open Set Filter Topology Polynomial StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

universe u

namespace GromovWitten

/-- A product of linear factors grows off a disc that contains the zeros. -/
theorem exists_mul_le_norm_prod {B : Multiset ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hB : ∀ b ∈ B, ‖b‖ < ρ) :
    ∃ δ > 0, ∀ z : ℂ, ρ ≤ ‖z‖ →
      δ * (1 + ‖z‖) ^ Multiset.card B ≤ ‖(B.map fun b => z - b).prod‖ := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons b B ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun b hb => hB b (Multiset.mem_cons_of_mem hb)
    have hb := hB b (Multiset.mem_cons_self b B)
    refine ⟨(ρ - ‖b‖) / (1 + ρ) * δ, mul_pos (div_pos (sub_pos.2 hb) (by linarith)) hδ,
      fun z hz => ?_⟩
    have h1 : (ρ - ‖b‖) / (1 + ρ) * (1 + ‖z‖) ≤ ‖z - b‖ := by
      refine le_trans ?_ (norm_sub_norm_le z b)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg b]
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    calc _ = (ρ - ‖b‖) / (1 + ρ) * (1 + ‖z‖) * (δ * (1 + ‖z‖) ^ Multiset.card B) := by ring
      _ ≤ _ := mul_le_mul h1 (h z hz) (by positivity) (norm_nonneg _)

/-- **Numbers with converging power sums** stay in a disc that contains those of the limit. -/
theorem eventually_norm_lt_of_powerSum {α : Type*} {l : Filter α} {B : α → Multiset ℂ}
    {B₀ : Multiset ℂ} (hcard : ∀ᶠ a in l, Multiset.card (B a) = Multiset.card B₀)
    (h : ∀ k, Tendsto (fun a => powerSum k (B a)) l (𝓝 (powerSum k B₀))) {ρ : ℝ} (hρ : 0 < ρ)
    (hB₀ : ∀ b ∈ B₀, ‖b‖ < ρ) : ∀ᶠ a in l, ∀ b ∈ B a, ‖b‖ < ρ := by
  obtain ⟨δ, hδ, hδB⟩ := exists_mul_le_norm_prod hρ hB₀
  have h1 : Tendsto (fun a => ∑ k ∈ Finset.range (Multiset.card B₀ + 1),
      ‖rootCoeff B₀ k - rootCoeff (B a) k‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (Multiset.card B₀ + 1)) fun k _ =>
      ((tendsto_const_nhds (x := rootCoeff B₀ k)).sub
        (tendsto_rootCoeff (m := k) fun i _ _ => h i)).norm
  filter_upwards [h1.eventually (gt_mem_nhds hδ), hcard] with a ha hc b hb
  by_contra! hbρ
  have h2 : ∀ S : Multiset ℂ, (S.map fun c => b - c).prod =
      ∑ k ∈ Finset.range (Multiset.card S + 1), rootCoeff S k * b ^ (Multiset.card S - k) :=
    fun S => by
      have := congrArg (eval b) (prod_X_sub_C_eq_sum_rootCoeff S)
      simpa [eval_multiset_prod, eval_finsetSum, Multiset.map_map] using this
  have h3 : (B₀.map fun c => b - c).prod = ∑ k ∈ Finset.range (Multiset.card B₀ + 1),
      (rootCoeff B₀ k - rootCoeff (B a) k) * b ^ (Multiset.card B₀ - k) := by
    have h4 := h2 (B a)
    rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, sub_self b⟩), hc] at h4
    simp only [sub_mul, Finset.sum_sub_distrib, ← h4, sub_zero, h2]
  refine (hδB b hbρ).not_gt ?_
  rw [h3]
  refine (norm_sum_le_of_le _ fun k _ => ?_).trans_lt
    ((Finset.sum_mul ..).symm.trans_lt (mul_lt_mul_of_pos_right ha (by positivity)))
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg b) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg b]) (Nat.sub_le _ _))) (norm_nonneg _)

/-- **The branch points** of converging vectors stay in a disc that contains those of the limit. -/
theorem VertexChart.eventually_norm_branch_lt {g n m r : ℕ} (X : VertexChart g n m r) {α : Type*}
    {l : Filter α} {x₀ : X.bundle.Total} {x : α → X.bundle.Total} (hx : Tendsto x l (𝓝 x₀))
    (h₀ : x₀ ∈ X.zeros) (h : ∀ a, x a ∈ X.zeros) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ b ∈ X.branch x₀, ‖b‖ < ρ) : ∀ᶠ a in l, ∀ b ∈ X.branch (x a), ‖b‖ < ρ :=
  eventually_norm_lt_of_powerSum
    (.of_forall fun a => (X.card_branch _ (h a)).trans (X.card_branch _ h₀).symm)
    (fun k => (X.continuousOn_powerSum k x₀ h₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx, .of_forall h⟩)) hρ hb

namespace FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d}

/-- The stable map of a point is glued along roots over the outside of every disc that contains the
branch points. -/
theorem IsChartMap.exists_isGraphGlued {y : GraphChart Γ hd} {f : StableMap g 0 d}
    (h : IsChartMap y f) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb : ∀ v, ∀ z ∈ (graphModel Γ hd v).branch (y.1 v), ‖z‖ < ρ) :
    ∃ P D, (∀ v, (P v).IsRoots ρ⁻¹ (D v)) ∧
      (∀ v, (graphModel Γ hd v).IsMap (y.1 v) (P v) fun i => curveDeriv (D v i) 0 1) ∧
        ∃ f' j, f ≈ f' ∧ IsGraphGlued Γ f' P ρ⁻¹ D j := by
  obtain ⟨P, t, R, D, j, hR, hP, hD, hDt, hj⟩ := h
  have hΓ (v) : (graphModel Γ hd v).IsComplete := isComplete_graphModel hd
  choose E hE hEt using fun v => (hΓ v).exists_isRoots (hP v) hρ0 (hb v)
  obtain ⟨f', j', hj'⟩ := exists_isGraphGlued_of_isStable Γ hd ((one_lt_inv₀ hρ0).2 hρ1) hE
    fun v => (hΓ v).isStable (hP v)
  refine ⟨P, E, hE, fun v => ?_, f', j', ?_, hj'⟩
  · simpa only [hEt] using hP v
  · exact hj.equiv_of_curveDeriv_eq hR ((one_lt_inv₀ hρ0).2 hρ1) hD hE
      (fun v i => (hDt v i).trans (hEt v i).symm) hj'

/-- **The chart of a graph is continuous**: the stable maps of converging points converge. -/
theorem IsChartMap.tendsto_toModuli {α : Type u} {l : Filter α} {y₀ : GraphChart Γ hd}
    {y : α → GraphChart Γ hd} (hy : Tendsto y l (𝓝 y₀)) {f₀ : StableMap g 0 d}
    {f : α → StableMap g 0 d} (h₀ : IsChartMap y₀ f₀) (h : ∀ᶠ a in l, IsChartMap (y a) (f a)) :
    Tendsto (fun a => (f a).toModuli) l (𝓝 f₀.toModuli) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := y₀.exists_norm_lt
  have hyv : ∀ v, Tendsto (fun a => (y a).1 v) l (𝓝 (y₀.1 v)) :=
    tendsto_pi_nhds.1 ((continuous_subtype_val.tendsto _).comp hy)
  set S := {a | IsChartMap (y a) (f a) ∧ ∀ v, ∀ z ∈ (graphModel Γ hd v).branch ((y a).1 v), ‖z‖ < ρ}
  have hS : S ∈ l := h.and (eventually_all.2 fun v => (graphModel Γ hd v).eventually_norm_branch_lt
    (hyv v) (y₀.2 v).1 (fun a => ((y a).2 v).1) hρ0 (hρ v))
  obtain ⟨P₀, D₀, hD₀, hP₀, f₀', j₀, he₀, hg₀⟩ := h₀.exists_isGraphGlued hρ0 hρ1 hρ
  choose P D hD hP f' j he hg using fun a : S => a.2.1.exists_isGraphGlued hρ0 hρ1 a.2.2
  obtain ⟨R, hR, hRρ⟩ := exists_between ((one_lt_inv₀ hρ0).2 hρ1)
  have key := IsGraphGlued.tendsto_toModuli hd hR (l := comap ((↑) : S → α) l) (fun v =>
    isContinuous_vertexModel hd _ _ _ ((hyv v).comp tendsto_comap) hR.le hRρ (hD₀ v)
      (fun a => hD a v) (hP₀ v) fun a => hP a v) (fun v => (hD₀ v).mono hRρ.le)
        (.of_forall fun a v => (hD a v).mono hRρ.le) ⟨j₀, IsGlued.mono hRρ.le hg₀⟩
          (.of_forall fun a => ⟨j a, IsGlued.mono hRρ.le (hg a)⟩)
  rw [show f₀.toModuli = f₀'.toModuli from Quotient.sound he₀,
    ← tendsto_comap'_iff (i := ((↑) : S → α)) (by simpa)]
  exact key.congr fun a => (Quotient.sound (he a)).symm

/-- The map from the chart of a graph to the space of stable maps is continuous. -/
theorem continuous_toModuli_of_isChartMap {f : GraphChart Γ hd → StableMap g 0 d}
    (hf : ∀ y, IsChartMap y (f y)) : Continuous fun y => (f y).toModuli :=
  continuous_iff_continuousAt.2 fun y => IsChartMap.tendsto_toModuli tendsto_id (hf y)
    (.of_forall hf)

end FixedMaps

end GromovWitten
