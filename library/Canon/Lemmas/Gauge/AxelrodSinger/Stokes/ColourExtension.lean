/-
The coloured edges extend to the parameters of trees.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourSmooth

/-!
# Coloured edges on the parameters of a tree

A component of a polar family in a parallel section extends to the blow-up of the diagonal over
the domain of the section, with the value of the boundary data.  A piece with no place at its
point at infinity meets the boundary only there, so the coloured edges extend continuously to the
parameters of every tree of a piece inside that domain and are bounded on them.

## Main definitions

* `Gauge.AxelrodSinger.componentBoundaryValue`: the value of a component on the blown-up diagonal.

## Main results

* `Gauge.AxelrodSinger.IsPolarFamily.extendsAs_familyComponent`
* `Gauge.AxelrodSinger.IsPolarFamily.isTreeBounded_pieceColourForms`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel familyPull ExtendsAs FamilyExtendsAt IsTreeBounded pieceMap)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  (B : LinearMap.BilinForm ℝ E)
  (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))

/-- The value of the component along `ξ ⊗ ζ` on the blown-up diagonal: the diagonal part less the
inner product times the angular form of the data. -/
def componentBoundaryValue (x₀ : M) (s : M → P.E) (ξ ζ : E) (q : ℝ × PolarSpace) :
    (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ :=
  (((ContinuousLinearMap.apply ℝ ℝ ζ).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)).compContinuousAlternatingMap
      (ρ (q.1, s (chartPair x₀ q.2).1))).compContinuousLinearMap (placeDifferential x₀ q) -
    B ξ ζ • angularForm
      (fun q : ℝ × PolarSpace => Manifold.framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
      (familyConnection α x₀) q

variable {B τ α ρ}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E}

/-- **A component extends to the blown-up diagonal over the domain of its section.** -/
theorem IsPolarFamily.extendsAs_familyComponent (h : IsPolarFamily Θ B τ α Ω ρ)
    (hs : IsParallelSection Θ U s) (x₀ : M) (ξ ζ : E) :
    ExtendsAs (familyComponent Ω s ξ ζ) (chartPair x₀) (chartPairDomain x₀ U)
      (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ E3).comp
        (ContinuousLinearMap.snd ℝ E3 (ℝ × E3)))
      (componentBoundaryValue B τ α ρ x₀ s ξ ζ) := by
  obtain ⟨F, hF, hFeq, hF0⟩ := h.boundary x₀ U s hs ξ ζ
  refine ⟨F, hF, fun q hq hpos => hFeq q hq (hpos 0), fun _ q hq h0 a b ha hb => ?_⟩
  rw [hF0 q hq h0 a b ha hb, componentBoundaryValue]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  congr 1
  refine congrArg (fun p : Fin 2 → ℝ × E3 => ρ (q.1, s (chartPair x₀ q.2).1) p ξ ζ)
    (funext fun i => ?_)
  fin_cases i <;> rfl

variable {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {f₀ : E3 → M} {r ε : ℝ} {z : Fin m → M}
  [T2Space M] (he : IsEndParametrisation o f₀) (hr : r ≤ 1) (hε : IsRadius f₀ r z ε)
  (hz : ∀ v, z v ≠ f₀ 0)
  (hzU : ∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U)
  (h : IsPolarFamily Θ B τ α Ω ρ) (hs : IsParallelSection Θ U s)
include he hr hε hz hzU h hs

/-- A component extends continuously to the parameters of a tree at every pair. -/
theorem IsPolarFamily.familyExtendsAt_component {S : Tree m} (hS : S.Valid)
    (hiff : ∀ a b, S.root a = S.root b ↔ place f₀ z a = place f₀ z b) {a b : Fin m} (hab : a ≠ b)
    (ξ ζ : E) (p₀ : Fin m → E3) :
    FamilyExtendsAt (familyComponent Ω s ξ ζ) S f₀ z ε (some a) (some b) p₀ := by
  have hU : ∀ c : Fin m, ∀ p ∈ closedParameters S f₀ z ε, placedPoint S f₀ z (some c) p ∈ U :=
    fun c p hp => hzU c _ (point_mem_ball hS hp (some c))
  by_cases hpl : z a = z b
  swap
  · refine ⟨univ, univ_mem, _, fun w hw => (?_ : ContinuousAt (familyPull (familyComponent Ω s ξ ζ)
      (placedPoint S f₀ z (some a)) (placedPoint S f₀ z (some b))) w).continuousWithinAt,
      fun _ _ => rfl⟩
    have hp := hw.2.2
    exact (h.familyPull_component (X := placedPoint S f₀ z (some a))
      (Y := placedPoint S f₀ z (some b)) hs ξ ζ
      ((eventually_contMDiffAt_placedPoint he hr hε hS hp _).and
        (eventually_contMDiffAt_placedPoint he hr hε hS hp _))
      (hU a _ hp) (hU b _ hp)
      (hε.ne_of_place_ne (some a) (some b) hpl _ (point_mem_ball hS hp _) _
        (point_mem_ball hS hp _))).1.continuousAt
  · have hne : (some a : Option (Fin m)) ≠ some b := fun e => hab (Option.some.inj e)
    obtain ⟨k, g, hg, hid, hg0⟩ :=
      exists_factor_closed (e := f₀) (z := z) (ε := ε) hS ((hiff (some a) (some b)).2 hpl) hne
    set x₀ := z a with hx₀
    have hmap : placeMap f₀ x₀ = (extChartAt (𝓡 3) x₀).symm := placeMap_finite (hz a)
    have hsum : ∀ p, S.point p (some a) + S.scale p k • g p = S.point p (some b) := fun p => by
      rw [← hid p]
      abel
    have hta : ∀ p ∈ closedParameters S f₀ z ε,
        S.point p (some a) ∈ (extChartAt (𝓡 3) x₀).target :=
      fun p hp => hε.mem_target (some a) (hz a) _ (point_mem_ball hS hp (some a))
    have htb : ∀ p ∈ closedParameters S f₀ z ε,
        S.point p (some b) ∈ (extChartAt (𝓡 3) x₀).target := fun p hp => by
      have := hε.mem_target (some b) (hz b) _ (point_mem_ball hS hp (some b))
      rwa [show place f₀ z (some b) = x₀ from hpl.symm] at this
    have hQ : ∀ p, chartPair x₀ (S.point p (some a), S.scale p k, g p) =
        ((extChartAt (𝓡 3) x₀).symm (S.point p (some a)),
          (extChartAt (𝓡 3) x₀).symm (S.point p (some b))) := fun p => by
      show ((extChartAt (𝓡 3) x₀).symm (S.point p (some a)),
          (extChartAt (𝓡 3) x₀).symm (S.point p (some a) + S.scale p k • g p)) = _
      rw [hsum]
    have hpts : ∀ p, (placedPoint S f₀ z (some a) p, placedPoint S f₀ z (some b) p) =
        chartPair x₀ (S.point p (some a), S.scale p k, g p) := fun p => by
      rw [hQ]
      unfold placedPoint
      rw [show place f₀ z (some b) = x₀ from hpl.symm, show place f₀ z (some a) = x₀ from rfl,
        hmap]
    refine Manifold3.KKT.exists_continuousOn_of_extendsAs (h.extendsAs_familyComponent hs x₀ ξ ζ)
      ⟨fun p => (S.point p (some a), S.scale p k, g p),
        (S.contDiff_point hS _).prodMk ((S.contDiff_scale k).prodMk hg), ?_,
        Eventually.of_forall fun p hp _ => S.scale_pos hp k,
        Eventually.of_forall hpts, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with p hp
      refine ⟨hta p hp, ?_, ?_, ?_, hg0 p hp⟩
      · show S.point p (some a) + S.scale p k • g p ∈ _
        rw [hsum]
        exact htb p hp
      · rw [← hpts]
        exact hU a p hp
      · rw [← hpts]
        exact hU b p hp
    · filter_upwards [self_mem_nhdsWithin] with p hp _
      have hd : ∀ u ∈ (extChartAt (𝓡 3) x₀).target,
          MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm u := fun u hu =>
        ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hu)).mdifferentiableAt (by simp)
      refine mdifferentiableAt_pair (fun q : E3 × ℝ × E3 => q.1)
        (fun q : E3 × ℝ × E3 => q.1 + q.2.1 • q.2.2) (by fun_prop) (by fun_prop)
        (hd _ (hta p hp)) (hd _ ?_)
      show S.point p (some a) + S.scale p k • g p ∈ _
      rw [hsum]
      exact htb p hp

variable {κ : Type*} {b : κ → E} {D : Jacobi.Diagram (Fin m) Empty}

/-- **The coloured edges are bounded on the trees of a piece.** -/
theorem IsPolarFamily.isTreeBounded_pieceColourForms (hD : D.HasNoLoop) (c : Fin m × Fin 3 → κ)
    {J : Set ℝ} (hJ : IsCompact J) {K : Set (Fin m → E3)}
    (hK : ∀ x ∈ K, ∀ v, x v ∈ Metric.closedBall (placeCentre f₀ (z v)) ε) :
    IsTreeBounded (place f₀ z) D.tailSlots (pieceColourForms Ω b D s f₀ z c) J K := by
  intro S hS
  let cmp : Fin m × Fin 3 → (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a => familyComponent Ω s (b (c a)) (b (c (D.slotPair a)))
  let Gp : Fin m × Fin 3 → ℝ × (Fin m → E3) → (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ := fun a =>
    familyPull (cmp a) (placedPoint S f₀ z (some a.1)) (placedPoint S f₀ z (some (D.slotPair a).1))
  have hbound : ∃ C : ℝ, ∀ t ∈ J, ∀ q ∈ closedParameters S f₀ z ε, S.Pos q →
      ∀ a ∈ D.tailSlots, ‖Gp a (t, q)‖ ≤ C := by
    refine (isCompact_closedParameters S f₀ z ε).induction_on
      (p := fun s => ∃ C : ℝ, ∀ t ∈ J, ∀ q ∈ s, S.Pos q → ∀ a ∈ D.tailSlots, ‖Gp a (t, q)‖ ≤ C)
      ⟨0, fun t _ q hq => absurd hq (notMem_empty q)⟩
      (fun s s' hss ⟨C, hC⟩ => ⟨C, fun t ht q hq => hC t ht q (hss hq)⟩)
      (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun t ht q hq hpos a ha =>
        hq.elim (fun h1 => (hC t ht q h1 hpos a ha).trans (le_max_left _ _))
          fun h1 => (hC' t ht q h1 hpos a ha).trans (le_max_right _ _)⟩) fun p₀ _ => ?_
    choose N hN F hF hEq using fun a : Fin m × Fin 3 =>
      h.familyExtendsAt_component he hr hε hz hzU hs hS.1 (fun u v => hS.2 u v) (slot_ends_ne hD a)
        (b (c a)) (b (c (D.slotPair a))) p₀
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (iInter_mem.2 fun a : Fin m × Fin 3 => hN a)
    have hc : IsCompact (J ×ˢ (Metric.closedBall p₀ δ ∩ closedParameters S f₀ z ε)) :=
      hJ.prod ((isCompact_closedBall p₀ δ).inter_right isClosed_closure)
    choose C hC using fun a : Fin m × Fin 3 => hc.exists_bound_of_continuousOn
      ((hF a).mono fun w hw => ⟨mem_univ _, mem_iInter.1 (hsub hw.2.1) a, hw.2.2⟩)
    refine ⟨Metric.closedBall p₀ δ ∩ closedParameters S f₀ z ε,
      inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p₀ hδ)) self_mem_nhdsWithin,
      ∑ a, |C a|, fun t ht q hq hpos a _ => ?_⟩
    rw [show Gp a (t, q) = F a (t, q) from
      hEq a ⟨mem_univ _, ⟨mem_iInter.1 (hsub hq.1) a, hq.2⟩, hpos⟩]
    exact ((hC a (t, q) ⟨ht, hq⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C, fun t ht q hq a ha u v => ?_⟩
  have hball : ∀ i : Fin m, S.point q (some i) ∈ Metric.closedBall (placeCentre f₀ (z i)) ε :=
    fun i => hK _ hq.2 i
  have hmem : q ∈ closedParameters S f₀ z ε := by
    refine subset_closure ⟨hq.1, ?_⟩
    rintro (_ | i)
    · rw [S.point_none, show place f₀ z none = f₀ 0 from rfl, placeCentre_infinity]
      exact Metric.mem_closedBall_self hε.pos.le
    · exact hball i
  have hd : ∀ i : Fin m, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun x : Fin m → E3 => pieceMap f₀ z x i) (Manifold3.KKT.treePoints S q) := fun i =>
    ((contMDiffAt_placeMap he hr hε (a := some i) (hball i)).comp (Manifold3.KKT.treePoints S q)
      (contDiff_apply ℝ E3 i).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hcomp := Manifold3.KKT.familyPull_comp (Ω := cmp a) (t := t) (hd a.1)
    (hd (D.slotPair a).1) ((Manifold3.KKT.contDiff_treePoints hS.1).differentiable (by simp) q)
  have heq : Manifold3.KKT.treeForms S (pieceColourForms Ω b D s f₀ z c) a (t, q) u v =
      Gp a (t, q) ![u, v] := by
    simp only [Manifold3.KKT.treeForms, Manifold3.KKT.pullForms, pieceColourForms,
      Manifold3.KKT.pieceForms, ContinuousLinearMap.bilinearComp_apply,
      Manifold3.KKT.twoFormBilin_apply]
    refine Eq.trans ?_ (DFunLike.congr_fun hcomp ![u, v]).symm
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  rw [heq, ← Manifold3.KKT.twoFormBilin_apply]
  exact (Manifold3.KKT.abs_twoFormBilin_le _ u v).trans
    (by gcongr; exact hC t ht q hmem hq.1.1 a ha)

end Gauge.AxelrodSinger

end
