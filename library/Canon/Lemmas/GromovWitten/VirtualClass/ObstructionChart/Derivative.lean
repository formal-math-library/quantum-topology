/-
The section of the chart of the residues is the obstruction of the stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Graph
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionSequence

/-!
# The obstruction of the maps in the chart of the residues

The space of the stable maps to the sphere has a chart at the fixed maps with a graph: the zeros of
the residues of polar parts at the vertices.  At every zero the derivative of the residues is the
obstruction of the polar maps that belong to it, not only at the fixed maps.

## Main results

* `GromovWitten.FixedMaps.exists_obstructionSequence`: the section and its derivative.
* `GromovWitten.FixedMaps.rank_residueObstructionChart_add`: the virtual dimension.
-/

open Function Set Module RiemannSurface StableMappingClass.Moduli
open GromovWitten.TorusKnotBrane GromovWitten.VertexChart
open scoped Nat

noncomputable section

namespace GromovWitten

/-- The labels of the poles do not matter. -/
private theorem nonempty_obstructionSequence_of_relabel {g m n n' : ℕ} {μ : Fin n → ℕ}
    {μ' : Fin n' → ℕ} {σ : Fin n ≃ Fin n'} {P : PolarMap μ} {hμ : ∀ i, μ' (σ i) = μ i}
    {C : StableNodalCurve g m} {E : Type} [AddCommGroup E] [Module ℂ E]
    {ρ : E → Dual ℂ (regularOneForms C.node)} {u : E →ₗ[ℂ] Fin n' → ℂ} {x : E}
    (h : Nonempty ((P.relabel hμ).ObstructionSequence ρ u x)) :
    Nonempty (P.ObstructionSequence ρ (LinearMap.funLeft ℂ ℂ σ ∘ₗ u) x) := by
  obtain ⟨s⟩ := h
  have h1 : {k | (LinearMap.funLeft ℂ ℂ σ ∘ₗ u) x k = 0}.ncard = {k | u x k = 0}.ncard :=
    ncard_preimage_of_injective_subset_range (s := {k | u x k = 0}) σ.injective
      fun k _ => σ.surjective k
  have h2 v : (∀ k, u x k = 0 → u v k = 0) ↔ ∀ k, (LinearMap.funLeft ℂ ℂ σ ∘ₗ u) x k = 0 →
      (LinearMap.funLeft ℂ ℂ σ ∘ₗ u) v k = 0 :=
    σ.forall_congr_right.symm
  have hσ k : (P.relabel hμ).curve.mark (σ k) = P.curve.mark k :=
    congrArg P.curve.mark (σ.symm_apply_apply k)
  exact ⟨{ s with
    mark_mem_range_iff := fun k => by
      have h3 := s.mark_mem_range_iff (σ k)
      rwa [hσ] at h3
    nodes_eq := s.nodes_eq.trans (congrArg _ h1.symm)
    finrank_ker := s.finrank_ker.trans h1.symm
    mem_range_ofSections := fun v => (s.mem_range_ofSections v).trans (and_congr_left' (h2 v))
    mem_range_restrict := fun ω => (s.mem_range_restrict ω).trans
      (forall_congr' fun v => imp_congr_left (h2 v))
    smoothing := s.smoothing ∘ σ
    apply_smoothing := fun k => by
      refine (congrArg (· ∘ σ) (s.apply_smoothing (σ k))).trans (funext fun l => ?_)
      simp [Pi.single_apply]
    derivative_smoothing := fun k hk => by
      have h3 := s.derivative_smoothing (σ k) hk
      rwa [hσ] at h3 }⟩

namespace VertexModel

variable {g n m r N : ℕ} {μ k : Fin n → ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- The residues in the chart at a stable vertex have the obstruction of the maps as their
derivative. -/
theorem nonempty_obstructionSequence_stable (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hm : 0 < m) (hk : ∀ i, k i * μ i = m)
    (hr : r + 2 = 2 * g + n + ∑ i, μ i) {C : StableNodalCurve g n}
    {x : (stable hg hz hN hμ hm hk hr).bundle.fibre C} {P : PolarMap μ} {t : Fin n → ℂ}
    (h : (stable hg hz hN hμ hm hk hr).IsMap (.mk x) P t) :
    Nonempty (P.ObstructionSequence (C := C) (E := (stable hg hz hN hμ hm hk hr).bundle.fibre C)
      (fun v => polarForm hz C v.1) (polarNumbers μ) x) := by
  have hP := (isComplete_stable hg hz hN hμ hm hk hr).isStable h
  obtain ⟨C', x', f, i, j, hx, -, h⟩ := h
  obtain ⟨e, he, rfl⟩ := CurveBundle.Total.mk_eq_mk_iff.1 hx
  have h1 := h.comp he (x := x.1) (f := fun y => f (e.toEquiv y)) (fun k => rfl) (fun k => rfl)
    fun y _ => rfl
  have h2 := IsPolarJoin.nonempty_obstructionSequence (x := x) h1 hP (hz.order_mark C)
  exact (congrArg (fun ρ => Nonempty (P.ObstructionSequence (C := C) ρ (polarNumbers μ) x))
    (funext fun v => polarForm_eq_principalForm hz hμ v.1)).mpr h2

end VertexModel

namespace FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d}

/-- The residues in the chart at a vertex have the obstruction of the maps as their derivative. -/
private theorem exists_residue_eq (v : Fin a ⊕ Fin b)
    (C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)) :
    ∃ (ρ : (graphModel Γ hd v).bundle.fibre C → Dual ℂ (regularOneForms C.node)) (u : _ →ₗ[ℂ] _),
      (∀ x, (graphModel Γ hd v).residue (.mk x) =
        .mk (V := (hodgeBundle _ _).dual.power (d !)) (C := C) (ρ x)) ∧
        (¬ IsPoint Γ ![] v → ∀ x P t, (graphModel Γ hd v).IsMap (.mk x) P t →
          Nonempty (P.ObstructionSequence ρ u x)) := by
  by_cases hv : IsPoint Γ ![] v
  · have h (x : (graphModel Γ hd v).bundle.fibre C) : ∃ y : Dual ℂ (regularOneForms C.node),
        (graphModel Γ hd v).residue (.mk x) =
          .mk (V := (hodgeBundle _ _).dual.power (d !)) (C := C) y := by
      obtain ⟨C', y, hy⟩ := ((graphModel Γ hd v).residue (.mk x)).exists_mk
      obtain ⟨e, he⟩ := mk_eq_mk_iff.1
        ((congrArg CurveBundle.Total.proj hy).trans ((graphModel Γ hd v).proj_residue (.mk x)))
      exact ⟨_, hy.symm.trans (CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he, rfl⟩)⟩
    choose ρ hρ using h
    exact ⟨ρ, 0, hρ, fun h => absurd hv h⟩
  · obtain ⟨hg, hN, hr, hn, h1⟩ := vertexModel_of_not_isPoint hd d.factorial_pos
      (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _) hv
    rw [graphModel, h1]
    refine ⟨fun x => polarForm (isMarkCoordinates_markCoordinates _ _ _) C x.1,
      LinearMap.funLeft ℂ ℂ (finCongr hn) ∘ₗ polarNumbers _, fun x => rfl, fun _ x P t h => ?_⟩
    exact nonempty_obstructionSequence_of_relabel
      (VertexModel.nonempty_obstructionSequence_stable hg _ hN _ d.factorial_pos _ hr h)

/-- **The section of the chart of the residues is the obstruction of the stable maps**
(`GromovWitten.FixedMaps.residueObstructionChart`).  Over curves `C v` at the vertices the section
is a family of maps `ρ v` from vectors to the dual of `H⁰(C v, ω)`.  Its zeros are the vectors of
polar maps `P`, the parts of the stable maps (`GromovWitten.FixedMaps.IsChartMap`).  At each of them
the derivative of `ρ v` is the obstruction of `P`: on the vectors that keep the nodes of the domain
its cokernel is `H¹(P^* O(1))`.  At the other vertices, where covers end or meet in a point, the
genus is zero and there is no obstruction. -/
theorem exists_obstructionSequence
    (C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)) :
    ∃ (ρ : ∀ v, (graphModel Γ hd v).bundle.fibre (C v) → Dual ℂ (regularOneForms (C v).node))
      (u : ∀ v, (graphModel Γ hd v).bundle.fibre (C v) →ₗ[ℂ] Fin (slots Γ ![] v).length → ℂ),
      (∀ x : ∀ v, (graphModel Γ hd v).bundle.fibre (C v),
        (residueObstructionChart hd Γ).toFun (deformationTotal hd Γ fun v => .mk (x v)) =
          sideFormsTotal (two_lt_numPoints Γ ![]) d.factorial_pos fun v =>
            .mk (V := (hodgeBundle _ _).dual.power (d !)) (C := C v) (ρ v (x v))) ∧
      (∀ v x, ρ v x = 0 ↔ ∃ P t, (graphModel Γ hd v).IsMap (.mk x) P t) ∧
      ∀ v, ¬ IsPoint Γ ![] v → ∀ x P t, (graphModel Γ hd v).IsMap (.mk x) P t →
        Nonempty (P.ObstructionSequence (ρ v) (u v) x) := by
  choose ρ u hρ hP using fun v => exists_residue_eq (hd := hd) v (C v)
  refine ⟨ρ, u, fun x => (sideResidue_apply ..).trans (congrArg _ (funext fun v => hρ v (x v))),
    fun v x => ?_, hP⟩
  refine (CurveBundle.Total.mk_mem_range_zeroSection
    (V := (hodgeBundle _ _).dual.power (d !))).symm.trans ?_
  rw [← hρ v x]
  exact ⟨(isComplete_graphModel hd).exists_isMap _, fun ⟨_, _, h⟩ =>
    (isComplete_graphModel hd).mem_zeros h⟩

variable (hd Γ) in
/-- **The virtual dimension**: the space of the deformations has `2 g - 2 + 2 d` dimensions more
than there are obstructions. -/
theorem rank_residueObstructionChart_add : (residueObstructionChart hd Γ).rank +
    ∑ v, (3 * (Γ.genus v : ℕ) + numPoints Γ ![] v - 3) + 2 =
      (residueObstructionChart hd Γ).obstructionRank + (2 * g + 2 * d) := by
  have h : (∑ v, Fintype.card (graphVertex hd Γ v).coord) +
      ∑ v, (3 * (Γ.genus v : ℕ) + numPoints Γ ![] v - 3) =
        (∑ v, (Γ.genus v : ℕ)) + ∑ v, branchNumber Γ v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (graphVertex hd Γ v).card_coord
  have h1 : (residueObstructionChart hd Γ).obstructionRank = ∑ v, (Γ.genus v : ℕ) := by
    refine Eq.trans ?_ (Fintype.sum_sum_type fun v => (Γ.genus v : ℕ)).symm
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => Fintype.card_fin _)
      (Finset.sum_congr rfl fun _ _ => Fintype.card_fin _)
  rw [h1, ← sum_branchNumber_add_two hd Γ, ← add_assoc, ← h,
    Fintype.sum_sum_type fun v => Fintype.card (graphVertex hd Γ v).coord]
  rfl

end FixedMaps

end GromovWitten
