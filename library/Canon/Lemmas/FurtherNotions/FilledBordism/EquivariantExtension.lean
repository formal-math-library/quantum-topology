import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantExtension
import Mathlib.Topology.Separation.Regular

/-!
# Equivariant maps from bundles over manifolds that need not be compact

A principal bundle over a locally Euclidean space with a countable base has a continuous
equivariant map to every space with a continuous action of the group and trivial homotopy groups,
and the map can be prescribed near a closed set of the base.  For a compact base this is
`FusionFieldTheory.exists_continuousMap_smul_eqOn`; here countably many coordinate cubes are added
one after another, and on each of them the map is changed only finitely often.

## Main results

* `FurtherNotions.exists_continuousMap_smul_eqOn_of_isClosed`: the map, given near a closed set.
* `FurtherNotions.exists_continuousMap_smul_of_secondCountable`: the map.
-/

open Set Metric Topology Bundle

namespace FurtherNotions

variable {G P M Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {p : P → M} {d : ℕ}

omit [IsTopologicalGroup G] in
/-- An equivariant map given near a closed set of the base extends, unchanged over that set, to a
neighbourhood of the union of the set with a coordinate cube over which the bundle is trivial. -/
theorem exists_extend_cube_of_isClosed [NormalSpace M] [LocallyCompactSpace M]
    (hp : IsPrincipalBundle G p) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    (c : Trivialization G p)
    (hc : ∀ q ∈ c.source, ∀ g : G, g • q ∈ c.source ∧ c (g • q) = ((c q).1, g * (c q).2))
    (e : OpenPartialHomeomorph M (Fin d → ℝ)) (z : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (hzR : closedBall z R ⊆ e.target) (hzc : ∀ y ∈ closedBall z R, e.symm y ∈ c.baseSet)
    {K V : Set M} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V) {f : P → Y}
    (hf : ContinuousOn f (p ⁻¹' V)) (hfg : ∀ q, p q ∈ V → ∀ g : G, f (g • q) = g • f q) :
    ∃ (V' : Set M) (f' : P → Y), IsOpen V' ∧ K ∪ e.symm '' ball z R ⊆ V' ∧
      ContinuousOn f' (p ⁻¹' V') ∧ (∀ q, p q ∈ V' → ∀ g : G, f' (g • q) = g • f' q) ∧
      EqOn f' f (p ⁻¹' K) := by
  classical
  have hC : IsCompact (e.symm '' closedBall z R) :=
    (isCompact_closedBall z R).image_of_continuousOn (e.continuousOn_symm.mono hzR)
  obtain ⟨D, hD, hCD⟩ := exists_compact_superset hC
  obtain ⟨U, hU, hKU, hUV⟩ := normal_exists_closure_subset hK hV hKV
  obtain ⟨V', f', hV', hsub, hf', hfg', hff'⟩ := FusionFieldTheory.exists_extend_cube hp hπ c hc
    continuous_id continuous_id (fun _ => rfl) e z hR hzR hzc (hD.inter_left isClosed_closure)
    hV (inter_subset_left.trans hUV) hf hfg
  have hUD : ∀ x ∈ U, x ∈ interior D → x ∈ closure U ∩ D := fun x hx hxD =>
    ⟨subset_closure hx, interior_subset hxD⟩
  have hUf : EqOn (fun q => if p q ∈ interior D then f' q else f q) f (p ⁻¹' U) := fun q hq => by
    by_cases hqD : p q ∈ interior D
    · exact (if_pos hqD).trans (hff' (hUD _ hq hqD))
    · exact if_neg hqD
  refine ⟨V' ∩ interior D ∪ U, fun q => if p q ∈ interior D then f' q else f q,
    (hV'.inter isOpen_interior).union hU, union_subset (hKU.trans subset_union_right) ?_, ?_, ?_,
    hUf.mono (preimage_mono hKU)⟩
  · exact fun x hx => Or.inl ⟨hsub (Or.inr hx), hCD (image_mono ball_subset_closedBall hx)⟩
  · rw [preimage_union]
    refine ContinuousOn.union_of_isOpen ?_ ?_ ((hV'.inter isOpen_interior).preimage hp.continuous)
      (hU.preimage hp.continuous)
    · exact (hf'.mono fun q hq => hq.1).congr fun q hq => if_pos hq.2
    · exact (hf.mono (preimage_mono (subset_closure.trans hUV))).congr hUf
  · intro q hq g
    have hpg : p (g • q) = p q := hp.map_smul g q
    by_cases hqD : p q ∈ interior D
    · have hqV : p q ∈ V' := hq.elim (fun h => h.1) fun h => hsub (Or.inl (hUD _ h hqD))
      simp only [hpg, if_pos hqD]
      exact hfg' q hqV g
    · have hqU : p q ∈ U := hq.resolve_left fun h => hqD h.2
      simp only [hpg, if_neg hqD]
      exact hfg q (hUV (subset_closure hqU)) g

/-- An equivariant map given near a closed set of a base with a countable base of its topology
that is locally homeomorphic to `ℝ^d` extends, unchanged over that set, to the whole bundle, when
the target has trivial homotopy groups. -/
theorem exists_continuousMap_smul_eqOn_of_isClosed [NormalSpace M] [LocallyCompactSpace M]
    [SecondCountableTopology M] (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin d → ℝ), x ∈ e.source)
    [Nonempty Y] (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    {K V₀ : Set M} (hK : IsClosed K) (hV₀ : IsOpen V₀) (hKV₀ : K ⊆ V₀) {f₀ : P → Y}
    (hf₀ : ContinuousOn f₀ (p ⁻¹' V₀))
    (hfg₀ : ∀ q, p q ∈ V₀ → ∀ g : G, f₀ (g • q) = g • f₀ q) :
    ∃ f : C(P, Y), (∀ (g : G) q, f (g • q) = g • f q) ∧ EqOn f f₀ (p ⁻¹' K) := by
  classical
  rcases isEmpty_or_nonempty M with hM0 | hM0
  · have : IsEmpty P := ⟨fun q => hM0.elim (p q)⟩
    exact ⟨⟨f₀, continuous_of_const fun q => isEmptyElim q⟩, fun _ q => isEmptyElim q,
      fun q => isEmptyElim q⟩
  choose e he using hM
  choose c hxc hc using hp.exists_leftChart
  have hRex : ∀ x, ∃ R > 0, closedBall (e x x) R ⊆ (e x).target ∩ (e x).symm ⁻¹' (c x).baseSet := by
    intro x
    refine nhds_basis_closedBall.mem_iff.1 (((e x).continuousOn_symm.isOpen_inter_preimage
      (e x).open_target (c x).open_baseSet).mem_nhds ⟨(e x).map_source (he x), ?_⟩)
    rw [mem_preimage, (e x).left_inv (he x)]
    exact hxc x
  choose R hR hRsub using hRex
  have hhalf : ∀ x, closedBall (e x x) (R x / 2) ⊆ ball (e x x) (R x) := fun x =>
    closedBall_subset_ball (by linarith [hR x])
  -- countably many small cubes cover the base
  let O : M → Set M := fun x => (e x).symm '' ball (e x x) (R x / 2)
  have hO : ∀ x, IsOpen (O x) := fun x => (e x).symm.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_closedBall.trans ((hhalf x).trans ball_subset_closedBall)).trans
      fun y hy => (hRsub x hy).1)
  have hxO : ∀ x, x ∈ O x := fun x =>
    ⟨e x x, mem_ball_self (by linarith [hR x]), (e x).left_inv (he x)⟩
  obtain ⟨S, hS, hSO⟩ := TopologicalSpace.countable_cover_nhds fun x => (hO x).mem_nhds (hxO x)
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hSO
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hSO
    exact (mem_empty_iff_false _).1 (hSO.symm ▸ mem_univ (Classical.arbitrary M))
  obtain ⟨s, rfl⟩ := hS.exists_eq_range hSne
  have hcover : ∀ x, ∃ n, x ∈ O (s n) := fun x => by
    have hx := hSO.symm ▸ mem_univ x
    simpa using hx
  -- the closed sets over which the map is already final
  let A : ℕ → Set M := fun n => K ∪ ⋃ i ∈ Finset.range n,
    (e (s i)).symm '' closedBall (e (s i) (s i)) (R (s i) / 2)
  have hcube : ∀ x, IsCompact ((e x).symm '' closedBall (e x x) (R x / 2)) := fun x =>
    (isCompact_closedBall _ _).image_of_continuousOn ((e x).continuousOn_symm.mono
      ((hhalf x).trans (ball_subset_closedBall.trans fun y hy => (hRsub x hy).1)))
  have hA : ∀ n, IsClosed (A n) := fun n => hK.union
    ((Finset.range n).finite_toSet.isClosed_biUnion fun i _ => (hcube (s i)).isClosed)
  have hAmono : Monotone A := fun m n hmn => union_subset_union subset_rfl
    (biUnion_subset_biUnion_left fun i hi => Finset.mem_coe.2
      (Finset.range_mono hmn (Finset.mem_coe.1 hi)))
  have hOA : ∀ n, O (s n) ⊆ A (n + 1) := fun n x hx => Or.inr
    (mem_biUnion (Finset.mem_coe.2 (Finset.self_mem_range_succ n))
      (image_mono ball_subset_closedBall hx))
  -- the maps, one after another
  let T : ℕ → Type _ := fun n => {F : Set M × (P → Y) // IsOpen F.1 ∧ A n ⊆ F.1 ∧
    ContinuousOn F.2 (p ⁻¹' F.1) ∧ ∀ q, p q ∈ F.1 → ∀ g : G, F.2 (g • q) = g • F.2 q}
  have hstep : ∀ n (F : T n), ∃ F' : T (n + 1), EqOn F'.1.2 F.1.2 (p ⁻¹' A n) := by
    rintro n ⟨⟨V, f⟩, hV, hAV, hf, hfg⟩
    obtain ⟨V', f', hV', hsub, hf', hfg', hff'⟩ := exists_extend_cube_of_isClosed hp hπ (c (s n))
      (hc (s n)) (e (s n)) (e (s n) (s n)) (hR (s n)) (fun y hy => (hRsub _ hy).1)
      (fun y hy => (hRsub _ hy).2) (hA n) hV hAV hf hfg
    refine ⟨⟨(V', f'), hV', ?_, hf', hfg'⟩, hff'⟩
    refine Subset.trans ?_ hsub
    rintro x (hx | hx)
    · exact Or.inl (Or.inl hx)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hi) with hin | rfl
      · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hin)) hxi))
      · exact Or.inr (image_mono (hhalf _) hxi)
  choose next hnext using hstep
  let F : ∀ n, T n := fun n => Nat.rec
    ⟨(V₀, f₀), hV₀, by simpa [A] using hKV₀, hf₀, hfg₀⟩ (fun n => next n) n
  have hF : ∀ m n, m ≤ n → EqOn (F n).1.2 (F m).1.2 (p ⁻¹' A m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih => exact fun q hq => (hnext n (F n) (hAmono hmn hq)).trans (ih hq)
  choose N hN using hcover
  let f : P → Y := fun q => (F (N (p q) + 1)).1.2 q
  have hfF : ∀ n, EqOn f (F n).1.2 (p ⁻¹' A n) := by
    intro n q hq
    have hq' : p q ∈ A (N (p q) + 1) := hOA _ (hN (p q))
    rcases le_total n (N (p q) + 1) with h | h
    · exact hF _ _ h hq
    · exact (hF _ _ h hq').symm
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun q => ?_⟩, fun g q => ?_, fun q hq =>
    hfF 0 (Or.inl hq)⟩
  · have hqO : p ⁻¹' O (s (N (p q))) ∈ 𝓝 q :=
      ((hO _).preimage hp.continuous).mem_nhds (hN (p q))
    refine (((F (N (p q) + 1)).2.2.2.1.mono (preimage_mono ((hOA _).trans
      (F (N (p q) + 1)).2.2.1))).continuousAt hqO).congr ?_
    filter_upwards [hqO] with q' hq'
    exact (hfF _ (hOA _ hq')).symm
  · have hpg : p (g • q) = p q := hp.map_smul g q
    have hq' : p q ∈ A (N (p q) + 1) := hOA _ (hN (p q))
    change f (g • q) = g • f q
    rw [hfF _ (show g • q ∈ p ⁻¹' A (N (p q) + 1) from hpg ▸ hq'), hfF _ hq']
    exact (F (N (p q) + 1)).2.2.2.2 q ((F (N (p q) + 1)).2.2.1 hq') g

/-- A principal bundle over a locally Euclidean space with a countable base has a continuous
equivariant map to every nonempty space with trivial homotopy groups and a continuous action. -/
theorem exists_continuousMap_smul_of_secondCountable [NormalSpace M] [LocallyCompactSpace M]
    [SecondCountableTopology M] (hp : IsPrincipalBundle G p)
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin d → ℝ), x ∈ e.source)
    [Nonempty Y] (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) :
    ∃ f : C(P, Y), ∀ (g : G) q, f (g • q) = g • f q := by
  obtain ⟨f, hf, -⟩ := exists_continuousMap_smul_eqOn_of_isClosed
    (f₀ := fun _ => Classical.arbitrary Y) hp hM hπ isClosed_empty isOpen_empty subset_rfl
    continuousOn_const fun q hq => absurd hq (notMem_empty _)
  exact ⟨f, hf⟩

end FurtherNotions
