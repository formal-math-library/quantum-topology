/-
Unique continuation on orbifolds with products that may overlap.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Equation

/-!
# Unique continuation on orbifolds with overlapping products

A Riemannian orbifold is covered by an open set and products which may overlap in full slices.  An
equation may have terms on the slices of the products.  Its solutions are zero if they vanish on
some slices in each component.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsLayered T Ω t N J`: the set `Ω` and the products `N k`
  with the times `t k` in `J k`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSolutionAlong.ae_eq_zero_of_isLayered`: equations which
  see slices.
* `FurtherProofs.Orbifold.QuaternionBundle.hasContinuation_of_isLayered`: **unique continuation**
  for the linearised equation of anti-self-duality.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (isDiracSymbol_imaginarySymbol)
open FurtherProofs.InstantonKnot.QuaternionBundle (sliceThrough)
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {κ : Type*}

/-- The orbifold is covered by the open set `Ω` and products with connected slices.  Each product
meets `Ω` and the other products in full slices, and these are slices of both products. -/
structure MetricFrame.IsLayered (T : MetricFrame I X n) (Ω : Set X) (t : κ → X → ℝ)
    (N : κ → Set X) (J : κ → Set ℝ) : Prop where
  isOpen : IsOpen Ω
  isProduct (k : κ) : T.IsProduct (t k) (N k) (J k)
  mem_or_exists_mem (x : X) : x ∈ Ω ∨ ∃ k, x ∈ N k
  exists_inter_eq (k : κ) : ∃ O, IsOpen O ∧ N k ∩ Ω = N k ∩ t k ⁻¹' O
  exists_inter_eq' (k l : κ) : ∃ O, IsOpen O ∧ N k ∩ N l = N k ∩ t k ⁻¹' O
  eq_iff_eq {k l : κ} {x y : X} : x ∈ N k ∩ N l → y ∈ N k ∩ N l → (t k y = t k x ↔ t l y = t l x)
  isPreconnected (k : κ) (O : Set ℝ) : IsOpen O → O.OrdConnected → O ⊆ J k →
    IsPreconnected (N k ∩ t k ⁻¹' O)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]
  [T2Space X] {Ω : Set X} {t : κ → X → ℝ} {N : κ → Set X} {J : κ → Set ℝ} {U : Set X}

namespace MetricBundle

variable [NeZero n] {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
  {γ : Fin n → V →L[ℝ] W} {f : X → V} {g : X → PiLp 2 fun _ : Fin n => V}
  (h : F.IsSolutionAlong F' γ (sliceThrough Ω t N) f g) (hF : IsParallelSymbol F F' γ)
  (hγ : IsDiracSymbol γ) (hP : T.IsLayered Ω t N J)
include h hF hγ hP

/-- A solution which vanishes on some slices of a product vanishes on the product. -/
private theorem IsSolutionAlong.ae_eq_zero_of_slices (k : κ) {O : Set ℝ} (hO : IsOpen O)
    (hne : (J k ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ N k → t k x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ N k → f x = 0 := by
  obtain ⟨c, hc⟩ := h.exists_integral_le
  have hk := hP.isProduct k
  refine h.isLocalJet.ae_eq_zero_of_isProduct hk hF hγ (fun K hKJ hK => ⟨c, fun χ hχ hχK => ?_⟩) hO
    hne h0
  obtain ⟨h2, h3, -⟩ := hk.contMDiff_indicator hχ
    (hK.of_isClosed_subset (isClosed_tsupport χ) hχK) (hχK.trans hKJ)
  have h4 := hc _ (isBoundedCutoff_of_hasCompactSupport T h2 h3) fun x y hy => by
    obtain ⟨-, l, hx, hy, hyt⟩ := hy
    obtain ⟨O', -, h5⟩ := hP.exists_inter_eq' l k
    have h6 : y ∈ N k ↔ x ∈ N k := by
      have h7 {z} (hz : z ∈ N l) : z ∈ N k ↔ t l z ∈ O' :=
        ⟨fun h7 => (h5.subset ⟨hz, h7⟩).2, fun h7 => (h5.superset ⟨hz, h7⟩).2⟩
      rw [h7 hx, h7 hy, hyt]
    by_cases h7 : x ∈ N k
    · rw [indicator_of_mem h7, indicator_of_mem (h6.2 h7),
        (hP.eq_iff_eq ⟨h7, hx⟩ ⟨h6.2 h7, hy⟩).2 hyt]
    · rw [indicator_of_notMem h7, indicator_of_notMem (h6.not.2 h7)]
  rwa [T.integral_norm_indicator hk.isOpen.measurableSet,
    T.integral_norm_indicator hk.isOpen.measurableSet] at h4

/-- **Unique continuation for equations which see slices** of products that may overlap.  It begins
at some slices of a product in each component. -/
theorem IsSolutionAlong.ae_eq_zero_of_isLayered
    (hU : ∀ C : Set X, IsClopen C → C.Nonempty → ∃ k, (C ∩ N k).Nonempty ∧
      ∃ O, IsOpen O ∧ (J k ∩ O).Nonempty ∧ N k ∩ t k ⁻¹' O ⊆ U)
    (h0 : ∀ᵐ x ∂T.volume, x ∈ U → f x = 0) : ∀ᵐ x ∂T.volume, f x = 0 := by
  have := OrbifoldSpace.secondCountableTopology_quotient I X
  have := OrbifoldSpace.locallyConnectedSpace_quotient I X
  obtain ⟨Y, hY, hΩ⟩ := h.exists_field
  set Z : Set X := {x | ∃ U ∈ 𝓝 x, ∀ᵐ y ∂T.volume, y ∈ U → f y = 0}
  have hZ {A : Set X} (hA : A ⊆ Z) : ∀ᵐ x ∂T.volume, x ∈ A → f x = 0 :=
    PropertyP.ae_eq_zero_of_forall_mem hA
  have hZ' {A : Set X} (hA : IsOpen A) (h1 : ∀ᵐ x ∂T.volume, x ∈ A → f x = 0) : A ⊆ Z :=
    fun x hx => ⟨A, hA.mem_nhds hx, h1⟩
  -- connected open subsets of the local part
  have hloc {C : Set X} (hC : IsOpen C) (hCc : IsPreconnected C) (hCΩ : C ⊆ Ω)
      (hCZ : (C ∩ Z).Nonempty) : C ⊆ Z := by
    obtain ⟨x, hxC, U, hU, hU0⟩ := hCZ
    refine hZ' hC (h.isLocalJet.ae_eq_zero hγ hF hC hCc (fun k p => (hY k p).mono inter_subset_left)
      ?_ isOpen_interior ⟨x, hxC, mem_interior_iff_mem_nhds.2 hU⟩ ?_)
    · filter_upwards [hΩ Ω hP.isOpen fun x => disjoint_left.2 fun y hy => hy.1] with y hy hyC
        using hy (hCΩ hyC)
    · filter_upwards [hU0] with y hy hyU using hy (interior_subset hyU)
  -- the products
  have hslice (k : κ) {O : Set ℝ} (hO : IsOpen O) (hne : (J k ∩ O).Nonempty)
      (hOZ : N k ∩ t k ⁻¹' O ⊆ Z) : N k ⊆ Z :=
    hZ' (hP.isProduct k).isOpen (h.ae_eq_zero_of_slices hF hγ hP k hO hne (by
      filter_upwards [hZ hOZ] with y hy hyN hyt using hy ⟨hyN, hyt⟩))
  have hneck (k : κ) (hk : (N k ∩ Ω ∩ Z).Nonempty) : N k ⊆ Z := by
    obtain ⟨x, hx, hxZ⟩ := hk
    have hk := hP.isProduct k
    obtain ⟨O', hO', hNΩ⟩ := hP.exists_inter_eq k
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO'.inter hk.isOpen_times) _
      ⟨(hNΩ.subset hx).2, hk.mapsTo hx.1⟩
    exact hslice k Metric.isOpen_ball ⟨t k x, hk.mapsTo hx.1, Metric.mem_ball_self hε⟩
      (hloc (hk.continuousOn.isOpen_inter_preimage hk.isOpen Metric.isOpen_ball)
        (hP.isPreconnected k _ Metric.isOpen_ball
          (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo) (hεO.trans inter_subset_right))
        (fun y hy => (hNΩ.superset ⟨hy.1, (hεO hy.2).1⟩).2)
        ⟨x, ⟨hx.1, Metric.mem_ball_self hε⟩, hxZ⟩)
  have hneck' (k l : κ) (hl : N l ⊆ Z) (hkl : (N k ∩ N l).Nonempty) : N k ⊆ Z := by
    obtain ⟨x, hx⟩ := hkl
    obtain ⟨O', hO', hkl⟩ := hP.exists_inter_eq' k l
    exact hslice k hO' ⟨t k x, (hP.isProduct k).mapsTo hx.1, (hkl.subset hx).2⟩
      fun y hy => hl (hkl.superset hy).2
  -- everywhere
  set Q : Set X := Ω ∩ Z ∪ ⋃ k ∈ {k | N k ⊆ Z}, N k
  have hQZ : Q ⊆ Z := union_subset inter_subset_right (iUnion₂_subset fun k hk => hk)
  have hQ (x : X) : ∀ᶠ y in 𝓝 x, y ∈ Q ↔ x ∈ Q := by
    obtain hx | ⟨k, hk⟩ := hP.mem_or_exists_mem x
    · obtain ⟨C, ⟨hC, hxC, hCc⟩, hCΩ⟩ :=
        (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (hP.isOpen.mem_nhds hx)
      have h1 {y z : X} (hy : y ∈ C) (hz : z ∈ C) (hyQ : y ∈ Q) : z ∈ Q :=
        .inl ⟨hCΩ hz, hloc hC hCc.isPreconnected hCΩ ⟨y, hy, hQZ hyQ⟩ hz⟩
      filter_upwards [hC.mem_nhds hxC] with y hy using ⟨h1 hy hxC, h1 hxC hy⟩
    · have h1 {y z : X} (hy : y ∈ N k) (hz : z ∈ N k) (hyQ : y ∈ Q) : z ∈ Q := by
        refine .inr (mem_iUnion₂.2 ⟨k, ?_, hz⟩)
        obtain hyQ | hyQ := hyQ
        · exact hneck k ⟨y, ⟨hy, hyQ.1⟩, hyQ.2⟩
        · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hyQ
          exact hneck' k l hl ⟨y, hy, hyl⟩
      filter_upwards [(hP.isProduct k).isOpen.mem_nhds hk] with y hy using ⟨h1 hy hk, h1 hk hy⟩
  have hQc : IsClopen Qᶜ := ⟨⟨by
    rw [compl_compl]
    exact isOpen_iff_mem_nhds.2 fun x hx => (hQ x).mono fun y hy => hy.2 hx⟩,
      isOpen_iff_mem_nhds.2 fun x hx => (hQ x).mono fun y hy => hy.not.2 hx⟩
  have h1 : Qᶜ = ∅ := by
    by_contra h1
    obtain ⟨k, ⟨x, hx, hxk⟩, O, hO, hne, hOU⟩ := hU _ hQc (nonempty_iff_ne_empty.2 h1)
    refine hx (.inr (mem_iUnion₂.2 ⟨k, hZ' (hP.isProduct k).isOpen
      (h.ae_eq_zero_of_slices hF hγ hP k hO hne ?_), hxk⟩))
    filter_upwards [h0] with y hy hyN hyO using hy (hOU ⟨hyN, hyO⟩)
  filter_upwards [hZ hQZ] with x hx using hx (notMem_compl_iff.1 (h1 ▸ notMem_empty x))

end MetricBundle

/-- **Unique continuation for equations which see slices** of products that may overlap.  It begins
at some slices of a product in each component. -/
theorem QuaternionBundle.hasContinuation_of_isLayered {T : MetricFrame I X 4}
    (F : QuaternionBundle T) (hP : T.IsLayered Ω t N J)
    (hU : ∀ C : Set X, IsClopen C → C.Nonempty → ∃ k, (C ∩ N k).Nonempty ∧
      ∃ O, IsOpen O ∧ (J k ∩ O).Nonempty ∧ N k ∩ t k ⁻¹' O ⊆ U) :
    F.HasContinuation (sliceThrough Ω t N) U := fun _ _ h =>
  h.ae_eq_zero_of_isLayered isParallelSymbol_imaginarySymbol.adjoint
    isDiracSymbol_imaginarySymbol.adjoint hP hU

end FurtherProofs.Orbifold
