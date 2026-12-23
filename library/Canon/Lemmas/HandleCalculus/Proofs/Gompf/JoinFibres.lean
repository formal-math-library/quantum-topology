/-
The fibres of a map over an edge are joined by sets that are mapped into a thin tube of the edge.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellRegular

/-!
# Joining the fibres over the edges of a graph

Let a smooth map of closed four-manifolds be transverse to disjoint arcs of a closed thin set, such
as a graph, and let the part over each arc lie in a connected open set that is mapped into a chart.
Then the map is homotopic to one with the same part over the thin set for which the part over each
arc lies in a connected set that is mapped into a given convex part of the chart.

## Main results

* `HandleCalculus.Gompf.exists_pairwise_disjoint_thin`: disjoint connected sets off a thin set.
* `HandleCalculus.Gompf.exists_push_family`: pushes in several tubes.
* `HandleCalculus.Gompf.exists_curves`: the part over an arc is covered by finitely many curves.
* `HandleCalculus.Gompf.exists_joined_fibres`: the fibres are joined.
-/

open Set Function Filter Module Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- **Disjoint connected sets off a thin set.**  Finitely many disjoint finite subsets of a thin
set, each of them inside a connected open set, lie in disjoint compact connected thin sets there,
which meet the thin set in the given points only. -/
theorem exists_pairwise_disjoint_thin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (hE : 2 < finrank ℝ E) (hM : ∀ x : M, I.IsInteriorPoint x) {ι : Type*} [Finite ι]
    {V S : ι → Set M} {B : Set M} (hV : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsPreconnected (V i))
    (hB : IsThin I B) (hS : ∀ i, (S i).Finite) (hSV : ∀ i, S i ⊆ V i) (hSB : ∀ i, S i ⊆ B)
    (hd : Pairwise (Disjoint on S)) :
    ∃ X : ι → Set M, (∀ i, IsCompact (X i) ∧ IsPreconnected (X i) ∧ IsThin I (X i) ∧ S i ⊆ X i ∧
      X i ⊆ V i ∧ X i ∩ B ⊆ S i) ∧ Pairwise (Disjoint on X) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, ∃ X : ι → Set M, (∀ i ∈ s, IsCompact (X i) ∧ IsPreconnected (X i) ∧
      IsThin I (X i) ∧ S i ⊆ X i ∧ X i ⊆ V i ∧ X i ∩ B ⊆ S i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (X i) (X j) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨X, hX, hXd⟩ := ih
      obtain ⟨Y, h1, h2, h3, h4, h5, h6⟩ := exists_isPreconnected_thin (I := I) hE (hV a) (hVc a)
        (fun x _ => hM x) (hB.union (.iUnion fun i : s => (hX i i.2).2.2.1)) (hS a) (hSV a)
      have hY : ∀ i ∈ s, Disjoint Y (X i) := fun i hi => disjoint_left.2 fun x hx hxi => by
        have hxa : x ∈ S a := h6 ⟨hx, .inr (mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)⟩
        exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hi ha).symm) hxa
          ((hX i hi).2.2.2.2.2 ⟨hxi, hSB a hxa⟩)
      have hne : ∀ i ∈ s, update X a Y i = X i := fun i hi =>
        update_of_ne (ne_of_mem_of_not_mem hi ha) Y X
      refine ⟨update X a Y, fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [update_self]
          exact ⟨h1, h2, h3, h4, h5, fun x hx => h6 ⟨hx.1, .inl hx.2⟩⟩
        · rw [hne i hi]
          exact hX i hi
      · rcases Finset.mem_insert.1 hi with rfl | hi' <;>
          rcases Finset.mem_insert.1 hj with rfl | hj'
        · exact (hij rfl).elim
        · rw [update_self, hne j hj']
          exact hY j hj'
        · rw [update_self, hne i hi']
          exact (hY i hi').symm
        · rw [hne i hi', hne j hj']
          exact hXd i hi' j hj' hij
  obtain ⟨X, hX, hXd⟩ := key Finset.univ
  exact ⟨X, fun i => hX i (Finset.mem_univ i), fun i j hij =>
    hXd i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩

variable {M N : ClosedFour} {k l : ℕ}

/-- **Pushes in several tubes.**  Disjoint compact sets are pushed into convex parts of tubes, one
after the other, as in `HandleCalculus.Gompf.IsCellTube.exists_push`. -/
theorem exists_push_family {ι : Type*} [Finite ι] {φ : ι → CellModel k l → N.carrier}
    (hφ : ∀ i, IsCellTube N (φ i)) (f : C(M.carrier, N.carrier)) {Γ : Set N.carrier}
    (hΓ : IsClosed Γ) {X : ι → Set M.carrier} (hX : ∀ i, IsCompact (X i))
    (hXd : Pairwise (Disjoint on X)) {T : ι → Set (CellModel k l)} (hT : ∀ i, IsOpen (T i))
    (hTc : ∀ i, Convex ℝ (T i)) (h : ∀ i, ∃ z ∈ T i, ∀ y ∈ X i, ∃ x, φ i x = f y ∧
      (x ∉ T i → ∀ w ∈ segment ℝ x z, φ i w ∉ Γ)) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t y, F (t, y) = f y ∨ ∃ i, f y ∈ range (φ i) ∧ F (t, y) ∈ range (φ i)) ∧
      (∀ y, f y ∈ Γ ∨ g y ∈ Γ → g =ᶠ[𝓝 y] f) ∧ ∀ i, ∀ y ∈ X i, g y ∈ φ i '' T i := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t y, F (t, y) = f y ∨ ∃ i, f y ∈ range (φ i) ∧ F (t, y) ∈ range (φ i)) ∧
      (∀ y, f y ∈ Γ ∨ g y ∈ Γ → g =ᶠ[𝓝 y] f) ∧ (∀ i ∈ s, ∀ y ∈ X i, g y ∈ φ i '' T i) ∧
        ∀ i ∉ s, ∀ y ∈ X i, g =ᶠ[𝓝 y] f := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, .refl f, by simp, by simp, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨g, F, hF, hgΓ, hgs, hgs'⟩ := ih
      -- a neighbourhood of the next set, off the others, where nothing has changed
      obtain ⟨U, hU, hXU, hUX⟩ := normal_exists_closure_subset (hX a).isClosed
        (isClosed_iUnion_of_finite fun i : {i // i ≠ a} => (hX i).isClosed).isOpen_compl
        (subset_compl_iff_disjoint_right.2 (disjoint_iUnion_right.2 fun i => hXd i.2.symm))
      have hUX' : ∀ i ≠ a, ∀ y ∈ X i, y ∉ closure U := fun i hi y hy hyU =>
        hUX hyU (mem_iUnion.2 ⟨⟨i, hi⟩, hy⟩)
      have hU' : IsOpen {y | g =ᶠ[𝓝 y] f} := isOpen_setOfPred_eventually_nhds
      obtain ⟨z, hz, hzX⟩ := h a
      obtain ⟨g', F', hF', hg'Γ, hg'X, -⟩ := (hφ a).exists_push g hΓ (hX a) (hU.inter hU')
        (fun y hy => ⟨hXU hy, hgs' a ha y hy⟩) (hT a) (hTc a) hz fun y hy => by
          rw [(hgs' a ha y hy).eq_of_nhds]
          exact hzX y hy
      have hg' : ∀ y ∉ U, g' y = g y := fun y hy => by
        have h1 := hF' 1 y
        rw [F'.apply_one] at h1
        exact h1.resolve_right fun h2 => hy h2.1.1
      refine ⟨g', F.trans F', fun t y => ?_, fun y hy => ?_, fun i hi y hy => ?_,
        fun i hi y hy => ?_⟩
      · rw [ContinuousMap.Homotopy.trans_apply]
        split_ifs with ht
        · exact hF _ y
        · rcases hF' ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ y
            with h1 | ⟨h1, h2, h3⟩
          · rw [h1]
            simpa using hF 1 y
          · exact .inr ⟨a, h1.2.eq_of_nhds ▸ h2, h3⟩
      · have h1 : g' =ᶠ[𝓝 y] g := hg'Γ y (hy.imp_left fun h1 => by
          rwa [(hgΓ y (.inl h1)).eq_of_nhds])
        exact h1.trans (hgΓ y (hy.imp_right fun h2 => h1.eq_of_nhds ▸ h2))
      · rcases Finset.mem_insert.1 hi with rfl | hi'
        · exact hg'X y hy
        · rw [hg' y fun hyU => hUX' i (ne_of_mem_of_not_mem hi' ha) y hy (subset_closure hyU)]
          exact hgs i hi' y hy
      · rw [Finset.mem_insert, not_or] at hi
        refine EventuallyEq.trans ?_ (hgs' i hi.2 y hy)
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hUX' i hi.1 y hy)] with u hu
        exact hg' u fun h1 => hu (subset_closure h1)
  obtain ⟨g, F, hF, hg, hX, -⟩ := key Finset.univ
  exact ⟨g, F, hF, hg, fun i => hX i (Finset.mem_univ i)⟩

/-- **The part over an arc is covered by curves**, finitely many, which begin there and lie over the
edge and over a given neighbourhood of the arc. -/
theorem exists_curves {φ : CellModel 1 3 → N.carrier} (hφ : IsCellTube N φ)
    {f : M.carrier → N.carrier} (hf : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f) {K T : Set (CellModel 1 3)}
    (hK : IsCompact K) (hK0 : ∀ p ∈ K, p.2 = 0)
    (hs : ∀ y, f y ∈ φ '' K →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun φ (f y)).2) y))
    (hT : IsOpen T) (hKT : K ⊆ T) :
    ∃ (S : Set M.carrier) (c : M.carrier → ℝ → M.carrier), S.Finite ∧ S ⊆ f ⁻¹' (φ '' K) ∧
      (∀ y ∈ S, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (c y) ∧ c y 0 = y ∧
        ∀ t, f (c y t) ∈ φ '' (T ∩ {p | p.2 = 0})) ∧ f ⁻¹' (φ '' K) ⊆ ⋃ y ∈ S, range (c y) := by
  have hinv := leftInverse_invFun hφ.injective
  have hc : ∀ y ∈ f ⁻¹' (φ '' K), ∃ c : ℝ → M.carrier, (ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ c ∧ c 0 = y ∧
      ∀ t, f (c t) ∈ φ '' (T ∩ {p | p.2 = 0})) ∧ {z | f z ∈ φ '' K → z ∈ range c} ∈ 𝓝 y := by
    rintro y ⟨p, hp, hpy⟩
    have hU : f ⁻¹' (φ '' T) ∈ 𝓝 y :=
      ((hφ.isLocalDiffeomorph.isOpenMap _ hT).preimage hf.continuous).mem_nhds ⟨p, hKT hp, hpy⟩
    have hn : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡 3) ∞ (fun y => (invFun φ (f y)).2) z := by
      filter_upwards [hU] with z ⟨q, _, hq⟩
      exact contMDiffAt_snd.comp z (hφ.contMDiffAt_invFun_comp (hf z) ⟨q, hq⟩)
    have hy0 : (invFun φ (f y)).2 = 0 := by rw [← hpy, hinv, hK0 p hp]
    obtain ⟨c, hcs, hc0, hc, hcy⟩ := exists_curve_of_surjective_mfderiv
      BoundarylessManifold.isInteriorPoint hn (hs y ⟨p, hp, hpy⟩) (by simp) hU
    refine ⟨c, ⟨hcs, hc0, fun t => ?_⟩, ?_⟩
    · obtain ⟨⟨q, hq, hqt⟩, h0⟩ := hc t
      refine ⟨q, ⟨hq, ?_⟩, hqt⟩
      rwa [← hqt, hinv, hy0] at h0
    · filter_upwards [hcy] with z hz ⟨q, hq, hqz⟩
      refine hz ?_
      rw [hy0, ← hqz, hinv, hK0 q hq]
  choose! c hc hcn using hc
  obtain ⟨t, ht, hcov⟩ := ((hK.image hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed.preimage
    hf.continuous).isCompact.elim_nhds_subcover _ hcn
  refine ⟨t, c, t.finite_toSet, ht, fun y hy => hc y (ht y hy), fun z hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
  exact mem_iUnion₂.2 ⟨y, hy, hzy hz⟩

/-- **The fibres over finitely many arcs are joined.**  Let `Γ` be a closed thin set, and `f` a
smooth map for which the part over `Γ` is thin.  Let `f` be regular over disjoint compact arcs of
`Γ`, given by tubes `φ i`, and let the part over each arc lie in a connected open set which is
mapped into the chart `ψ i`.  If the arc lies in the convex open part `T i` of the chart, then `f`
is homotopic to a smooth map with the same germs over `Γ` for which the part over the arc lies in a
connected set that is mapped into `T i`. -/
theorem exists_joined_fibres {ι : Type*} [Finite ι] {Γ : Set N.carrier} (hΓ : IsClosed Γ)
    (hΓt : IsThin (𝓡∂ 4) Γ) {f : C(M.carrier, N.carrier)} (hf : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f)
    (hfΓ : IsThin (𝓡∂ 4) (f ⁻¹' Γ)) {φ : ι → CellModel 1 3 → N.carrier}
    (hφ : ∀ i, IsCellTube N (φ i)) (hφΓ : ∀ i x, φ i (x, 0) ∈ Γ) {C : ι → Set N.carrier}
    (hC : ∀ i, C i = φ i '' (Metric.closedBall 0 1 ×ˢ {0})) (hd : Pairwise (Disjoint on C))
    (hs : ∀ i y, f y ∈ C i →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun (φ i) (f y)).2) y))
    {ψ : ι → CellModel k l → N.carrier} (hψ : ∀ i, IsCellTube N (ψ i)) {V : ι → Set M.carrier}
    (hV : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsPreconnected (V i)) (hfV : ∀ i, f ⁻¹' C i ⊆ V i)
    (hVψ : ∀ i, MapsTo f (V i) (range (ψ i))) {T : ι → Set (CellModel k l)}
    (hT : ∀ i, IsOpen (T i)) (hTc : ∀ i, Convex ℝ (T i)) (hCT : ∀ i, C i ⊆ ψ i '' T i)
    {P : Set (M.carrier × N.carrier)} (hP : IsOpen P) (hfP : ∀ y, (y, f y) ∈ P)
    (hψP : ∀ i y, f y ∈ range (ψ i) → ∀ q ∈ range (ψ i), (y, q) ∈ P) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧ ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧
      (∀ y, (y, g y) ∈ P) ∧ (∀ y, f y ∈ Γ ∨ g y ∈ Γ → g =ᶠ[𝓝 y] f) ∧
      ∀ i, ∃ D, IsPreconnected D ∧ g ⁻¹' C i ⊆ D ∧ MapsTo g D (ψ i '' T i) := by
  have hCΓ : ∀ i, C i ⊆ Γ := fun i => by
    rw [hC i]
    rintro _ ⟨⟨x, _⟩, ⟨-, rfl⟩, rfl⟩
    exact hφΓ i x
  have hTo : ∀ i, IsOpen (ψ i '' T i) := fun i => (hψ i).isLocalDiffeomorph.isOpenMap _ (hT i)
  choose S c hS hSC hc hcov using fun i => exists_curves (hφ i) hf
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).prod isCompact_singleton)
    (fun p hp => hp.2) (fun y hy => hs i y ((hC i).superset hy))
    ((hTo i).preimage (hφ i).isLocalDiffeomorph.contMDiff.continuous)
    (image_subset_iff.1 ((hC i).superset.trans (hCT i)))
  simp only [← hC] at hSC hcov
  obtain ⟨X, hX, hXd⟩ := exists_pairwise_disjoint_thin (I := 𝓡∂ 4) (by simp)
    (fun x => BoundarylessManifold.isInteriorPoint) hV hVc hfΓ hS
    (fun i => (hSC i).trans (hfV i)) (fun i => (hSC i).trans (preimage_mono (hCΓ i)))
    fun i j hij => ((hd hij).preimage f).mono (hSC i) (hSC j)
  -- the push
  have hz : ∀ i, ∃ z ∈ T i, ∀ y ∈ X i, ∃ x, ψ i x = f y ∧
      (x ∉ T i → ∀ w ∈ segment ℝ x z, ψ i w ∉ Γ) := fun i => by
    obtain ⟨w, hw, -⟩ := hCT i ((hC i).superset ⟨0, by simp, rfl⟩)
    obtain ⟨z, hz, hzX⟩ := (hψ i).exists_forall_segment_notMem ((hX i).2.2.1.image hf) hΓt (hT i)
      ⟨w, hw⟩
    refine ⟨z, hz, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hVψ i ((hX i).2.2.2.2.1 hy)
    refine ⟨x, hx, fun hxT => hzX x (hx ▸ mem_image_of_mem f hy) fun hxΓ => hxT ?_⟩
    obtain ⟨p, hp, hpy⟩ := hCT i (hSC i ((hX i).2.2.2.2.2 ⟨hy, by rwa [mem_preimage, ← hx]⟩))
    rwa [(hψ i).injective (hx.trans hpy.symm)]
  obtain ⟨g, F, hF, hgΓ, hgX⟩ := exists_push_family hψ f hΓ (fun i => (hX i).1) hXd hT hTc hz
  have hgP : ∀ y, (y, g y) ∈ P := fun y => by
    have h1 := hF 1 y
    rw [F.apply_one] at h1
    rcases h1 with h1 | ⟨i, h1, h2⟩
    exacts [h1 ▸ hfP y, hψP i y h1 _ h2]
  -- the map is made smooth again
  obtain ⟨g', hgg', hg's, hg'P, hg'Γ⟩ := exists_contMDiff_eventuallyEq hΓ
    (fun y hy => (hgΓ y (.inr hy)).eventuallyEq_nhds.mono fun z hz =>
      (hf z).congr_of_eventuallyEq hz)
    (P := P ∩ ⋂ i, (X i ×ˢ (ψ i '' T i)ᶜ)ᶜ)
    (hP.inter (isOpen_iInter_of_finite fun i =>
      ((hX i).1.isClosed.prod (hTo i).isClosed_compl).isOpen_compl))
    fun y => ⟨hgP y, mem_iInter.2 fun i h => h.2 (hgX i y h.1)⟩
  have hfg' : ∀ y, f y ∈ Γ ∨ g' y ∈ Γ → g' =ᶠ[𝓝 y] f := fun y hy => by
    have h1 : g y ∈ Γ := hy.elim (fun h => (hgΓ y (.inl h)).eq_of_nhds ▸ h)
      fun h => (hg'Γ y (.inr h)).eq_of_nhds ▸ h
    exact (hg'Γ y (.inl h1)).trans (hgΓ y (.inr h1))
  refine ⟨g', .trans ⟨F⟩ hgg', hg's, fun y => (hg'P y).1, hfg', fun i =>
    ⟨⋃ y ∈ S i, (X i ∪ range (c i y)), ?_, ?_, ?_⟩⟩
  · rcases (S i).eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
    · simp [h0, isPreconnected_empty]
    · have h0 : ∀ y ∈ S i, IsPreconnected (X i ∪ range (c i y)) := fun y hy => by
        have h1 : y ∈ range (c i y) := ⟨0, (hc i y hy).2.1⟩
        exact .union y ((hX i).2.2.2.1 hy) h1 (hX i).2.1
          (isPreconnected_range (hc i y hy).1.continuous)
      rw [biUnion_eq_iUnion]
      exact isPreconnected_iUnion ⟨y₀, mem_iInter.2 fun y => .inl ((hX i).2.2.2.1 hy₀)⟩
        fun y => h0 y y.2
  · intro y hy
    have h1 : f y ∈ C i := (hfg' y (.inr (hCΓ i hy))).eq_of_nhds ▸ hy
    obtain ⟨y', hy', h2⟩ := mem_iUnion₂.1 (hcov i h1)
    exact mem_iUnion₂.2 ⟨y', hy', .inr h2⟩
  · intro y hy
    obtain ⟨y', hy', h1 | ⟨t, rfl⟩⟩ := mem_iUnion₂.1 hy
    · exact by_contra fun h => mem_iInter.1 (hg'P y).2 i ⟨h1, h⟩
    · obtain ⟨⟨x, _⟩, ⟨hp, rfl⟩, hpt⟩ := (hc i y' hy').2.2 t
      have h1 : f (c i y' t) ∈ Γ := hpt ▸ hφΓ i x
      rw [(hfg' _ (.inl h1)).eq_of_nhds, ← hpt]
      exact hp

end HandleCalculus.Gompf
