/-
The polar map of a vector has as many automorphisms as the vector.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Stabilizer
import Canon.Lemmas.GromovWitten.VirtualClass.ChartFibres
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMapRoots
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral

/-!
# The automorphisms of the polar map of a vector

The automorphisms of a polar map that keep its root vectors correspond to the automorphisms of the
vector to which it belongs in the chart at a vertex.

## Main definitions

* `GromovWitten.PolarMap.stabilizer`: the automorphisms that keep the root vectors.

## Main results

* `GromovWitten.FixedMaps.hasStabilizers_graphModel`: their number.
-/

open Function Set Filter Topology OnePoint Manifold StableMappingClass.Moduli
  StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n m r N k : ℕ} {μ : Fin k → ℕ}

/-- The **automorphisms of a polar map** that keep the vectors `t i` at the poles. -/
def PolarMap.stabilizer (P : PolarMap μ) (t : Fin k → ℂ) :
    Set (RiemannSurface.Biholomorph P.curve.carrier P.curve.carrier) :=
  {e | P.IsIso P e ∧ ∀ i, curveDeriv e.toEquiv (P.curve.mark i) (t i) = t i}

namespace VertexModel

/-- The polar maps of a chart have **as many automorphisms** that keep the root vectors as the
vectors. -/
def HasStabilizers (X : VertexModel g n m r μ) : Prop :=
  ∀ x P t, X.IsMap x P t → Nat.card (P.stabilizer t) = x.stabilizerCard

/-- The numbers of automorphisms do not depend on the labels of the poles. -/
theorem HasStabilizers.reindex {k' : ℕ} {μ' : Fin k' → ℕ} {X : VertexModel g n m r μ}
    (h : X.HasStabilizers) {σ : Fin k' ≃ Fin k} (hμ : ∀ i, μ (σ i) = μ' i) :
    (X.reindex σ hμ).HasStabilizers := by
  intro x P t hx
  have h1 : Nat.card ((P.relabel hμ).stabilizer fun i => t (σ.symm i)) = x.stabilizerCard :=
    h _ _ _ hx
  rw [← h1]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e =>
    and_congr (PolarMap.isIso_relabel_iff hμ).symm (σ.symm.surjective.forall (p := fun i =>
      curveDeriv e.toEquiv (P.curve.mark i) (t i) = t i)))

/-- If every component of a polar map has a pole, only the identity keeps the root vectors. -/
theorem IsComplete.card_stabilizer {X : VertexModel g n m r μ} (hX : X.IsComplete) {x P t}
    (h : X.IsMap x P t) (hP : ∀ y, ∃ i, y ∈ connectedComponent (P.curve.mark i)) :
    Nat.card (P.stabilizer t) = 1 := by
  obtain ⟨ρ, hρ, hb⟩ := (Multiset.finite_toSet (X.branch x)).isBounded.exists_pos_norm_lt
  obtain ⟨D, hD, ht⟩ := hX.exists_isRoots h hρ hb
  have key : ∀ e ∈ P.stabilizer t, e = biholRefl _ := fun e he => by
    have h1 := (isRootIso_iff (inv_pos.2 hρ) hD hD (σ := .refl _) (ζ := 1) (fun _ => rfl)
      fun _ => one_pow _).2 ⟨he.1, fun i => by
        rw [ht, he.2, Pi.one_apply, one_mul, Equiv.refl_apply, ht]⟩
    refine biholomorph_toEquiv_injective (Equiv.ext fun y => ?_)
    obtain ⟨i, hi⟩ := hP y
    refine apply_eq_of_eventuallyEq e.mdifferentiable_toFun mdifferentiable_id ?_ hi
    have h0 : (0 : ℂ) ∈ rootDisc (μ i) ρ⁻¹ := by
      rw [mem_rootDisc, norm_zero, zero_pow (P.order_pos i).ne']
      exact inv_pos.2 hρ
    rw [← hD.apply_zero i, EventuallyEq, ← (hD.isLocalDiffeomorphAt i 0 h0).map_nhds_eq',
      eventually_map]
    filter_upwards [(isOpen_rootDisc (μ i) ρ⁻¹).mem_nhds h0] with u hu
    exact (h1.apply_root i u hu).trans (congrArg (D i) (one_mul u))
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun e e' => Subtype.ext ((key e e.2).trans (key e' e'.2).symm)⟩,
      ⟨⟨biholRefl _, ⟨by simp [biholRefl], fun _ => rfl, fun _ => rfl⟩,
        fun i => congrArg (· (t i)) (mfderiv_id (I := 𝓘(ℂ)) (x := P.curve.mark i))⟩⟩⟩

/-- The vectors of a trivial bundle over the one sphere with three marked points have no
automorphisms but the identity. -/
theorem stabilizerCard_trivial {ι : Type} {w : ι → ℕ} (hg : g = 0) (hn : n = 3)
    (x : (CurveBundle.trivial g n w).Total) : x.stabilizerCard = 1 := by
  subst hg hn
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  obtain ⟨⟨h1⟩, -⟩ := Nat.card_eq_one_iff_unique.1 (automorphismCount_zero_three C)
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun ⟨e, he, _⟩ ⟨e', he', _⟩ => Subtype.ext ?_⟩,
    ⟨⟨_, isNodalIso_refl C, rfl⟩⟩⟩
  exact (congrArg Subtype.val (h1 ⟨e, fun i => (he.2 i).symm⟩ ⟨e', fun i => (he'.2 i).symm⟩) :)

/-- **A stable vertex**: the automorphisms of the polar map are those of the curve that fix the
polar parts. -/
theorem hasStabilizers_stable {μ k : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hg : 2 < 2 * g + n)
    (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hm : 0 < m)
    (hk : ∀ i, k i * μ i = m) (hr : r + 2 = 2 * g + n + ∑ i, μ i) :
    (stable hg hz hN hμ hm hk hr).HasStabilizers := by
  rintro _ P t ⟨C, x, f, i, j, rfl, hf, h⟩
  choose φ hφ hx hfφ hi hj using fun e : P.stabilizer t =>
    (h.map e.2.1 e.2.2).exists_isNodalIso_eq hz hN hμ hf.isPolarFunction hf.isPolarFunction h
  refine Nat.card_congr (Equiv.ofBijective
    (fun e => ⟨φ e, hφ e, Prod.ext (funext (hx e)) rfl⟩) ⟨fun e e' h1 => ?_, ?_⟩)
  · have h2 : φ e = φ e' := congrArg Subtype.val h1
    refine Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun y => ?_))
    obtain ⟨y | ⟨l, w⟩, rfl⟩ := h.bijective.2 y
    · have h3 := congrFun (hi e) y
      rw [h2] at h3
      exact h3.trans (congrFun (hi e') y).symm
    · exact (congrFun (hj e l l.2) w).trans (congrFun (hj e' l l.2) w).symm
  · rintro ⟨ψ, hψ, hψx⟩
    have hx1 : (polarBundle g μ k).map ψ hψ x.1 = x.1 := congrArg Prod.fst hψx
    have h1 := (existsUnique_isVertexFunction hg hμ (hz.order_mark C) ⟨f, hf.isPolarFunction⟩
      _).unique hf (IsVertexFunction.comp hz hN hμ hψ (hx1.symm ▸ hf)).1
    obtain ⟨e, he, het, hei⟩ := h.exists_isIso (h.comp hψ (fun l =>
      (congrArg Prod.fst (congrFun hx1 l)).symm) (fun _ => rfl) fun y _ => (congrFun h1 y).symm)
    refine ⟨⟨e, he, het⟩, Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun y =>
      h.curve.2.injective ?_))⟩
    exact (congrFun (hi ⟨e, he, het⟩) y).symm.trans (hei y)

/-- The end of one cover: there are no automorphisms. -/
theorem hasStabilizers_cover {μ : Fin 1 → ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : k * μ 0 = m) (hr : r = μ 0 - 1) : (cover hg hn hm hk hr).HasStabilizers := by
  intro x P t hx
  obtain ⟨j, hj⟩ := id hx
  refine ((isComplete_cover hg hn hm hk hr).card_stabilizer hx fun y => ?_).trans
    (stabilizerCard_trivial hg hn x).symm
  obtain ⟨w, rfl⟩ := hj.bijective.2 y
  exact ⟨0, (isPreconnected_range hj.mdifferentiable.continuous).subset_connectedComponent
    ⟨∞, hj.mark.symm⟩ ⟨w, rfl⟩⟩

/-- A node between two covers: there are no automorphisms. -/
theorem hasStabilizers_node {μ : Fin 2 → ℕ} {l : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : k * μ 0 = m) (hl : l * μ 1 = m) (hr : r = μ 0 + μ 1) :
    (node hg hn hm hk hl hr).HasStabilizers := by
  intro x P t hx
  obtain ⟨j, hj⟩ := id hx
  refine ((isComplete_node hg hn hm hk hl hr).card_stabilizer hx fun y => ?_).trans
    (stabilizerCard_trivial hg hn x).symm
  obtain ⟨i, w, rfl⟩ := hj.exists_apply_eq y
  exact ⟨i, (isPreconnected_range (hj.mdifferentiable i).continuous).subset_connectedComponent
    ⟨∞, (hj.mark i).symm⟩ ⟨w, rfl⟩⟩

end VertexModel

/-- **The polar maps of the chart of a graph at a vertex** have as many automorphisms that keep the
root vectors as the vectors. -/
theorem FixedMaps.hasStabilizers_graphModel {d a b e : ℕ} (Γ : FixedGraph g d 0 a b e) (hd : 0 < d)
    (v : Fin a ⊕ Fin b) : (graphModel Γ hd v).HasStabilizers := by
  rw [graphModel]
  by_cases h : IsPoint Γ ![] v
  · by_cases h1 : (slots Γ ![] v).length = 1
    · obtain ⟨hg, hn, hr, h2⟩ := vertexModel_of_length_eq_one hd d.factorial_pos
        (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) h h1
      rw [h2]
      exact (VertexModel.hasStabilizers_cover hg hn _ _ hr).reindex _
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at h
        omega
      obtain ⟨hg, hn, hr, h3⟩ := vertexModel_of_length_eq_two hd d.factorial_pos
        (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) h h2
      rw [h3]
      exact (VertexModel.hasStabilizers_node hg hn _ _ _ hr).reindex _
  · obtain ⟨hg, hN, hr, hn, h1⟩ := vertexModel_of_not_isPoint hd d.factorial_pos
      (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) h
    rw [h1]
    exact (VertexModel.hasStabilizers_stable hg _ hN _ _ _ hr).reindex _

end GromovWitten
