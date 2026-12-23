import Canon.Lemmas.Manifold.InteriorConnected
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Top simplices on a simplex of codimension one

In a `C¹` triangulation of an oriented manifold, with or without boundary, a simplex of codimension
one lies on at most two top simplices.

* `FurtherTheory.eq_or_eq_or_eq_of_face`
-/

open AlgebraicTopology Set Topology Module
open scoped Manifold

noncomputable section

namespace FurtherTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {o : Manifold.Orientation I M}

/-- A chain whose boundary misses an open set represents the orientation at all points of a
connected set of interior points in it or at none. -/
theorem isLocalCycleAt_of_isPreconnected {n : ℕ} (hn : finrank ℝ E = n) {A U : Set M}
    (hA : IsPreconnected A) (hint : A ⊆ I.interior M) (hU : IsOpen U) (hAU : A ⊆ U)
    {z : singularChain M n} (hz : singularChainBoundary M n z ∈ singularChainsIn M Uᶜ (n - 1))
    {x y : M} (hx : x ∈ A) (hy : y ∈ A) (h : Manifold.IsLocalCycleAt o z x) :
    Manifold.IsLocalCycleAt o z y := by
  classical
  have key : decide (Manifold.IsLocalCycleAt o z x) = decide (Manifold.IsLocalCycleAt o z y) := by
    refine hA.constant (f := fun y => decide (Manifold.IsLocalCycleAt o z y)) (fun a ha => ?_) hx hy
    obtain ⟨N, hN, hNU, -, -, hprop⟩ :=
      Manifold.exists_nhds_isLocalCycleAt o hn (hint ha) (hU.mem_nhds (hAU ha))
    have hb := singularChainsIn_mono (compl_subset_compl.2 hNU) _ hz
    refine (Filter.Tendsto.congr' (f₁ := fun _ => decide (Manifold.IsLocalCycleAt o z a)) ?_
      tendsto_const_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with b hbN
    exact decide_eq_decide.2 ⟨hprop z hb _ (mem_of_mem_nhds hN) _ hbN,
      hprop z hb _ hbN _ (mem_of_mem_nhds hN)⟩
  exact of_decide_eq_true (key.symm.trans (decide_eq_true h))

variable {T : TriangulationB M} {d : ℕ}

/-- **Cofaces.**  Of three top simplices on one simplex of codimension one two are equal. -/
theorem eq_or_eq_or_eq_of_face (hT : T.IsOfClass I 1) {ε : T.Simplex (d + 1) → ℤˣ}
    (h : Manifold.IsFundamentalCycle o (T.signedChain ε)) {s₁ s₂ s₃ : T.Simplex (d + 1)}
    {i₁ i₂ i₃ : Fin (d + 2)} (h₁₂ : s₁.face i₁ = s₂.face i₂) (h₁₃ : s₁.face i₁ = s₃.face i₃) :
    s₁ = s₂ ∨ s₁ = s₃ ∨ s₂ = s₃ := by
  classical
  by_contra! hne
  obtain ⟨h12, h13, h23⟩ := hne
  set t := s₁.face i₁ with ht
  have hb₀ : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  -- the other `d`-simplices form a closed set that misses the barycentre of `t`
  let K : Set M := ⋃ t' ∈ (Finset.univ.erase t : Finset (T.Simplex d)), range t'.toSingular
  have hK : IsClosed K := Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t' _ =>
    (isCompact_range t'.toSingular.continuous).isClosed
  have hxK : t.toSingular stdSimplex.barycenter ∉ K := by
    intro hx
    obtain ⟨t', ht', y, hy⟩ := mem_iUnion₂.1 hx
    exact (Finset.mem_erase.1 ht').1 (TriangulationB.Simplex.eq_of_toSingular_eq hb₀ hy)
  obtain ⟨N, hN, hNK, hNc⟩ := Manifold.exists_nhds_isPreconnected_inter_interior I
    (t.toSingular stdSimplex.barycenter) (hK.isOpen_compl.mem_nhds hxK)
  -- points of the neighbourhood inside `s₁` and inside `s₃`
  obtain ⟨b₁, hb₁, hy₁⟩ := s₁.exists_toSingular_mem_of_face i₁ stdSimplex.barycenter hN
  obtain ⟨b₃, hb₃, hy₃⟩ := s₃.exists_toSingular_mem_of_face i₃ stdSimplex.barycenter (h₁₃ ▸ hN)
  have hi₁ := hT.isInteriorPoint_toSingular h.1 s₁ hb₁
  have hi₃ := hT.isInteriorPoint_toSingular h.1 s₃ hb₃
  -- a combination of `s₁` and `s₂` in whose boundary `t` cancels
  let e₂ : ℤ := -((-1) ^ (i₁ : ℕ) * (-1) ^ (i₂ : ℕ) * ((ε s₁ : ℤˣ) : ℤ))
  have he₂ : (-1 : ℤ) ^ (i₁ : ℕ) * ((ε s₁ : ℤˣ) : ℤ) + (-1) ^ (i₂ : ℕ) * e₂ = 0 := by
    have h2 : ((-1 : ℤ) ^ (i₂ : ℕ)) * ((-1) ^ (i₂ : ℕ)) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-((-1 : ℤ) ^ (i₁ : ℕ) * ((ε s₁ : ℤˣ) : ℤ))) * h2
  have hface : ∀ (s : T.Simplex (d + 1)) (i : Fin (d + 2)) (a : ℤ), s.face i ≠ t →
      Finsupp.single (s.face i).toSSet a ∈ singularChainsIn M Kᶜᶜ d := by
    intro s i a hne
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y => ?_) _
    rw [TriangulationB.Simplex.toMap_toSSet, compl_compl]
    exact mem_iUnion₂.2 ⟨s.face i, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, y, rfl⟩
  have hbd : ∀ (s : T.Simplex (d + 1)) (i₀ : Fin (d + 2)) (a : ℤ), s.face i₀ = t →
      ∃ u ∈ singularChainsIn M Kᶜᶜ d, singularChainBoundary M (d + 1) (Finsupp.single s.toSSet a) =
        (Finsupp.single t.toSSet ((-1) ^ (i₀ : ℕ) * a) + u : singularChain M d) := by
    intro s i₀ a hi₀
    refine ⟨_, Submodule.sum_mem _ fun i (hi : i ∈ Finset.univ.erase i₀) => hface s i
      ((-1) ^ (i : ℕ) * a) fun e => (Finset.mem_erase.1 hi).1
        (s.face_injective (e.trans hi₀.symm)), ?_⟩
    rw [singularChainBoundary_single_eq_sum_single, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      TriangulationB.Simplex.toSSet_δ, hi₀]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [TriangulationB.Simplex.toSSet_δ])
  have hc : singularChainBoundary M (d + 1)
      (Finsupp.single s₁.toSSet ((ε s₁ : ℤˣ) : ℤ) + Finsupp.single s₂.toSSet e₂) ∈
      singularChainsIn M Kᶜᶜ d := by
    obtain ⟨u₁, hu₁, e₁'⟩ := hbd s₁ i₁ ((ε s₁ : ℤˣ) : ℤ) rfl
    obtain ⟨u₂, hu₂, e₂'⟩ := hbd s₂ i₂ e₂ h₁₂.symm
    rw [map_add, e₁', e₂', add_add_add_comm, ← Finsupp.single_add, he₂, Finsupp.single_zero,
      zero_add]
    exact Submodule.add_mem _ hu₁ hu₂
  -- the combination represents the orientation at the point inside `s₁`
  have hloc₁ : Manifold.IsLocalCycleAt o
      (Finsupp.single s₁.toSSet ((ε s₁ : ℤˣ) : ℤ) + Finsupp.single s₂.toSSet e₂)
      (s₁.toSingular b₁) := by
    refine (hT.isLocalCycleAt_single_of_isFundamentalCycle h s₁ hb₁).of_homologousRel
      ⟨0, Finsupp.single s₂.toSSet e₂, ?_, by rw [map_zero]; abel⟩
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    rw [TriangulationB.Simplex.toMap_toSSet] at hy
    exact h12 (TriangulationB.Simplex.eq_of_toSingular_eq hb₁ hy).symm
  -- hence at the point inside `s₃`, which it misses
  have hloc₃ := isLocalCycleAt_of_isPreconnected h.1 hNc inter_subset_right hK.isOpen_compl
    (inter_subset_left.trans hNK) hc ⟨hy₁, hi₁⟩ ⟨hy₃, hi₃⟩ hloc₁
  have hmiss : ∀ (s : T.Simplex (d + 1)) (a : ℤ), s ≠ s₃ →
      Finsupp.single s.toSSet a ∈ singularChainsIn M {s₃.toSingular b₃}ᶜ (d + 1) := fun s a hs => by
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    rw [TriangulationB.Simplex.toMap_toSSet] at hy
    exact hs (TriangulationB.Simplex.eq_of_toSingular_eq hb₃ hy)
  exact Manifold.IsLocalCycleAt.not_homologousRel_zero h.1 hi₃ hloc₃
    (.of_mem (Submodule.add_mem _ (hmiss s₁ _ h13) (hmiss s₂ _ h23)))

end FurtherTheory

end
