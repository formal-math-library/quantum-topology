/-
Unique continuation on manifolds with products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Neck

/-!
# Unique continuation on manifolds with ends and necks

A connected Riemannian manifold is covered by an open set and disjoint products with connected
slices, such as its ends and necks.  A section of local class `L²_1` solves an equation of Dirac
type with a smooth potential on the open set, and an equation with terms on the slices on the
products.  Then it is zero if it vanishes on an open set that meets the first one, or on some slices
of a product.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsProductSystem T Ω t N J`: the set `Ω` and the
  products `N k` with the times `t k` in `J k`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.ae_eq_zero_of_isPreconnected`: unique
  continuation from an open set, on a connected set.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {κ : Type*}

/-- The manifold is covered by the open set `Ω` and disjoint products with connected slices, each of
which meets `Ω` in full slices. -/
structure MetricFrame.IsProductSystem (T : MetricFrame I M n) (Ω : Set M) (t : κ → M → ℝ)
    (N : κ → Set M) (J : κ → Set ℝ) : Prop where
  isOpen : IsOpen Ω
  isProduct (k : κ) : T.IsProduct (t k) (N k) (J k)
  mem_or_exists_mem (x : M) : x ∈ Ω ∨ ∃ k, x ∈ N k
  eq_of_mem (k l : κ) (x : M) : x ∈ N k → x ∈ N l → k = l
  exists_inter_eq (k : κ) : ∃ O, IsOpen O ∧ N k ∩ Ω = N k ∩ t k ⁻¹' O
  isPreconnected (k : κ) (O : Set ℝ) : IsOpen O → O.OrdConnected → O ⊆ J k →
    IsPreconnected (N k ∩ t k ⁻¹' O)

variable [NeZero n] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {Y : M → V →L[ℝ] W}
  {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V} {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M}
  {J : κ → Set ℝ} [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

/-- **Unique continuation on a manifold with products.**  A section which solves an equation of
Dirac type on `Ω`, and an equation with terms on the slices on the products, and vanishes on an open
set is zero on the connected sets which meet this set in `Ω`. -/
theorem MetricBundle.IsLocalJet.ae_eq_zero_of_isPreconnected
    (hfg : F.IsLocalJet f g) (hS : T.IsProductSystem Ω t N J) (hF : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hY : ∀ k p, ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun x => F'.turn k x (Y x ((F.turn k x).symm p))) (T.source k ∩ Ω))
    (hΩ : ∀ᵐ x ∂T.volume, x ∈ Ω → ∑ i, γ i (g x i) + Y x (f x) = 0)
    (hN : ∀ k, ∀ K ⊆ J k, IsCompact K → ∃ C : ℝ, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      ∫ x in N k, ‖χ (t k x) • ∑ i, γ i (g x i)‖ ^ 2 ∂T.volume ≤
        C * ∫ x in N k, ‖χ (t k x) • f x‖ ^ 2 ∂T.volume) {O : Set M} (hO : IsOpen O)
    (h0 : ∀ᵐ x ∂T.volume, x ∈ O → f x = 0) {C : Set M} (hC : IsPreconnected C)
    (hne : (C ∩ (Ω ∩ O)).Nonempty) : ∀ᵐ x ∂T.volume, x ∈ C → f x = 0 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  set Z : Set M := {x | ∃ U ∈ 𝓝 x, ∀ᵐ y ∂T.volume, y ∈ U → f y = 0}
  -- connected open subsets of the local part
  have hloc (C : Set M) (hC : IsOpen C) (hCc : IsPreconnected C) (hCΩ : C ⊆ Ω)
      (hCZ : (C ∩ Z).Nonempty) : ∀ᵐ x ∂T.volume, x ∈ C → f x = 0 := by
    obtain ⟨x, hxC, U, hU, hU0⟩ := hCZ
    refine hfg.ae_eq_zero hγ hF hC hCc (fun k p => (hY k p).mono (inter_subset_inter_right _ hCΩ))
      ?_ isOpen_interior ⟨x, hxC, mem_interior_iff_mem_nhds.2 hU⟩ ?_
    · filter_upwards [hΩ] with y hy hyC using hy (hCΩ hyC)
    · filter_upwards [hU0] with y hy hyU using hy (interior_subset hyU)
  -- the products
  have hneck (k : κ) (hk : (N k ∩ Ω ∩ Z).Nonempty) : N k ⊆ Z := by
    obtain ⟨x, hx, hxZ⟩ := hk
    have hP := hS.isProduct k
    obtain ⟨O', hO', hNΩ⟩ := hS.exists_inter_eq k
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO'.inter hP.isOpen_times) _
      ⟨(hNΩ.subset hx).2, hP.mapsTo hx.1⟩
    have h1 := hloc _ (hP.contMDiffOn.continuousOn.isOpen_inter_preimage hP.isOpen
      Metric.isOpen_ball) (hS.isPreconnected k _ Metric.isOpen_ball
        (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo) (hεO.trans inter_subset_right))
      (fun y hy => (hNΩ.superset ⟨hy.1, (hεO hy.2).1⟩).2) ⟨x, ⟨hx.1, Metric.mem_ball_self hε⟩, hxZ⟩
    have h2 := hfg.ae_eq_zero_of_isProduct hP hF hγ (hN k) Metric.isOpen_ball
      ⟨t k x, hP.mapsTo hx.1, Metric.mem_ball_self hε⟩ (by
        filter_upwards [h1] with y hy hyN hyt using hy ⟨hyN, hyt⟩)
    exact fun y hy => ⟨N k, hP.isOpen.mem_nhds hy, h2⟩
  -- everywhere
  set Q : Set M := Ω ∩ Z ∪ ⋃ k ∈ {k | N k ⊆ Z}, N k
  have hQZ : Q ⊆ Z := union_subset inter_subset_right (iUnion₂_subset fun k hk => hk)
  have hQ (x : M) : ∀ᶠ y in 𝓝 x, (x ∈ Q → y ∈ Q) ∧ (y ∈ Q → x ∈ Q) := by
    obtain hx | ⟨k, hk⟩ := hS.mem_or_exists_mem x
    · obtain ⟨C, hCΩ, hC, hxC, hCc⟩ :=
        PropertyP.exists_isOpen_isPreconnected (I := I) (hS.isOpen.mem_nhds hx)
      have h1 (y z : M) (hy : y ∈ C) (hz : z ∈ C) (hyQ : y ∈ Q) : z ∈ Q :=
        Or.inl ⟨hCΩ hz, C, hC.mem_nhds hz, hloc C hC hCc hCΩ ⟨y, hy, hQZ hyQ⟩⟩
      filter_upwards [hC.mem_nhds hxC] with y hy using ⟨h1 x y hxC hy, h1 y x hy hxC⟩
    · have h1 (y z : M) (hy : y ∈ N k) (hz : z ∈ N k) (hyQ : y ∈ Q) : z ∈ Q := by
        refine Or.inr (mem_iUnion₂.2 ⟨k, ?_, hz⟩)
        obtain hyQ | hyQ := hyQ
        · exact hneck k ⟨y, ⟨hy, hyQ.1⟩, hyQ.2⟩
        · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hyQ
          exact hS.eq_of_mem k l y hy hyl ▸ hl
      filter_upwards [(hS.isProduct k).isOpen.mem_nhds hk] with y hy
        using ⟨h1 x y hk hy, h1 y x hy hk⟩
  obtain ⟨x₀, hx₀C, hx₀Ω, hx₀O⟩ := hne
  exact PropertyP.ae_eq_zero_of_forall_mem fun x hx => hQZ (hC.induction₂'
    (fun x y => x ∈ Q → y ∈ Q) (fun x _ => (hQ x).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) hx₀C hx (Or.inl ⟨hx₀Ω, O, hO.mem_nhds hx₀O, h0⟩))

end FurtherProofs.InstantonKnot
