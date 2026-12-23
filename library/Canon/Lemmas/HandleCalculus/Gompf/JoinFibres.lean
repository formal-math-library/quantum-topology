/-
The fibres of a map over an edge are joined by sets that are mapped into a thin tube of the edge.
-/
import Canon.Lemmas.HandleCalculus.Gompf.ConePush

/-!
# Joining the fibres over the edges of a graph

Let a smooth map of closed four-manifolds be transverse to the edges of a finite graph, and let the
part over each edge lie in a connected open set that is mapped into a tube of the edge.  Then the
map is homotopic to one with the same part over the graph for which the part over the middle of each
edge lies in a connected set that is mapped into a given convex part of the tube.

## Main results

* `HandleCalculus.Gompf.exists_pairwise_disjoint_thin`: disjoint connected sets off a thin set.
* `HandleCalculus.Gompf.exists_push_family`: pushes in several tubes.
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

/-- In the coordinates of a tube a map is smooth where it is smooth. -/
theorem IsCellTube.contMDiffAt_invFun_comp {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    {f : M.carrier → N.carrier} {y : M.carrier} (hf : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y)
    (hy : f y ∈ range φ) :
    ContMDiffAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) ∞ (fun y => invFun φ (f y)) y := by
  obtain ⟨p, hp⟩ := hy
  have h := (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt
  rw [hp] at h
  exact h.comp y hf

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

/-- The closed edge of the tube of an arc. -/
def edge (φ : CellModel 1 3 → N.carrier) : Set N.carrier :=
  φ '' {p | ‖p.1‖ ≤ 1 ∧ p.2 = 0}

/-- The model of a closed edge is compact. -/
theorem isCompact_edgeModel : IsCompact {p : CellModel 1 3 | ‖p.1‖ ≤ 1 ∧ p.2 = 0} := by
  convert (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).prod
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))) using 1
  ext p
  simp

/-- A closed edge is compact. -/
theorem isCompact_edge {φ : CellModel 1 3 → N.carrier} (hφ : IsCellTube N φ) :
    IsCompact (edge φ) :=
  isCompact_edgeModel.image hφ.isLocalDiffeomorph.contMDiff.continuous

/-- A closed edge is thin. -/
theorem isThin_edge {φ : CellModel 1 3 → N.carrier} (hφ : IsCellTube N φ) :
    IsThin (𝓡∂ 4) (edge φ) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 3)) ∞
      fun t : ℝ => ((EuclideanSpace.single (0 : Fin 1) t, 0) : CellModel 1 3) := by
    refine ContMDiff.prodMk (ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)) contMDiff_const
    simp only [Subsingleton.elim i 0, PiLp.single_apply, if_true]
    fun_prop
  refine (IsThin.range (hφ.isLocalDiffeomorph.contMDiff.comp h)).mono ?_
  rintro _ ⟨⟨x, v⟩, ⟨-, hv⟩, rfl⟩
  refine ⟨x 0, congrArg φ (Prod.ext ?_ hv.symm)⟩
  ext i
  simp [Subsingleton.elim i 0]

/-- **The fibres over the edges are joined.**  Let a smooth map be transverse to the edges of a
finite graph, and let the part over each edge lie in a connected open set which is mapped into the
tube.  The map is homotopic to one with the same part over the graph for which the part over the
compact piece `K i` of the `i`-th open edge lies in a connected set that is mapped into the convex
open part `T i` of the tube. -/
theorem exists_joined_fibres {ι : Type*} [Finite ι] {φ : ι → CellModel 1 3 → N.carrier}
    (hφ : ∀ i, IsCellTube N (φ i))
    (hd : Pairwise fun i j => Disjoint (φ i '' {p | ‖p.1‖ < 1 ∧ p.2 = 0}) (edge (φ j)))
    {f : C(M.carrier, N.carrier)} (hf : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f)
    (hs : ∀ i y, f y ∈ edge (φ i) →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun (φ i) (f y)).2) y))
    {V : ι → Set M.carrier} (hV : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsPreconnected (V i))
    (hVφ : ∀ i, ∀ y ∈ V i, f y ∈ range (φ i)) {K T : ι → Set (CellModel 1 3)}
    (hK : ∀ i, IsCompact (K i)) (hK0 : ∀ i, ∀ p ∈ K i, p.2 = 0)
    (hfV : ∀ i y, f y ∈ φ i '' K i → y ∈ V i) (hT : ∀ i, IsOpen (T i))
    (hTn : ∀ i, (T i).Nonempty) (hTc : ∀ i, Convex ℝ (T i)) (hKT : ∀ i, K i ⊆ T i)
    (hT1 : ∀ i, ∀ p ∈ T i, ‖p.1‖ < 1) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t y, F (t, y) = f y ∨ ∃ i, f y ∈ range (φ i) ∧ F (t, y) ∈ range (φ i)) ∧
      (∀ i y, f y ∈ edge (φ i) ∨ g y ∈ edge (φ i) → g =ᶠ[𝓝 y] f) ∧
      ∀ i, ∃ D, IsPreconnected D ∧ g ⁻¹' (φ i '' K i) ⊆ D ∧ MapsTo g D (φ i '' T i) := by
  have hK1 : ∀ i, φ i '' K i ⊆ φ i '' {p | ‖p.1‖ < 1 ∧ p.2 = 0} := fun i =>
    image_mono fun p hp => ⟨hT1 i p (hKT i hp), hK0 i p hp⟩
  have hKe : ∀ i, φ i '' K i ⊆ edge (φ i) := fun i =>
    (hK1 i).trans (image_mono fun p hp => ⟨hp.1.le, hp.2⟩)
  set Γ := ⋃ i, edge (φ i) with hΓ
  have hΓc : IsClosed Γ := isClosed_iUnion_of_finite fun i => (isCompact_edge (hφ i)).isClosed
  have hΓt : IsThin (𝓡∂ 4) Γ := .iUnion fun i => isThin_edge (hφ i)
  -- the part over the graph is thin
  have hB : IsThin (𝓡∂ 4) (f ⁻¹' Γ) := by
    rw [hΓ, preimage_iUnion]
    refine .iUnion fun i => ?_
    obtain ⟨S, c, hS, -, hc, hcov⟩ := exists_curves (hφ i) hf isCompact_edgeModel
      (fun p hp => hp.2) (hs i) isOpen_univ (subset_univ _)
    rw [biUnion_eq_iUnion] at hcov
    have : Countable S := hS.countable
    exact (IsThin.iUnion fun y : S => .range (hc y y.2).1).mono hcov
  choose S c hS hSK hc hcov using fun i => exists_curves (hφ i) hf (hK i) (hK0 i)
    (fun y hy => hs i y (hKe i hy)) (hT i) (hKT i)
  have hSΓ : ∀ i, S i ⊆ f ⁻¹' Γ := fun i y hy => mem_iUnion.2 ⟨i, hKe i (hSK i hy)⟩
  obtain ⟨X, hX, hXd⟩ := exists_pairwise_disjoint_thin (I := 𝓡∂ 4) (by simp)
    (fun x => BoundarylessManifold.isInteriorPoint) hV hVc hB hS
    (fun i y hy => hfV i y (hSK i hy)) hSΓ fun i j hij => disjoint_left.2 fun y hy hy' =>
      disjoint_left.1 (hd hij) (hK1 i (hSK i hy)) (hKe j (hSK j hy'))
  have hz : ∀ i, ∃ z ∈ T i, ∀ y ∈ X i, ∃ x, φ i x = f y ∧
      (x ∉ T i → ∀ w ∈ segment ℝ x z, φ i w ∉ Γ) := fun i => by
    obtain ⟨z, hz, hzX⟩ := (hφ i).exists_forall_segment_notMem ((hX i).2.2.1.image hf) hΓt (hT i)
      (hTn i)
    refine ⟨z, hz, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hVφ i y ((hX i).2.2.2.2.1 hy)
    refine ⟨x, hx, fun hxT => hzX x (hx ▸ mem_image_of_mem f hy) fun hxΓ => hxT ?_⟩
    obtain ⟨p, hp, hpy⟩ := hSK i ((hX i).2.2.2.2.2 ⟨hy, by rwa [mem_preimage, ← hx]⟩)
    rw [(hφ i).injective (hx.trans hpy.symm)]
    exact hKT i hp
  obtain ⟨g, F, hF, hgΓ, hgX⟩ := exists_push_family hφ f hΓc (fun i => (hX i).1) hXd hT hTc hz
  refine ⟨g, F, hF, fun i y hy => hgΓ y (hy.imp (fun h => mem_iUnion.2 ⟨i, h⟩)
    fun h => mem_iUnion.2 ⟨i, h⟩), fun i => ⟨⋃ y ∈ S i, (X i ∪ range (c i y)), ?_, ?_, ?_⟩⟩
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
    have h0 : g y ∈ Γ := mem_iUnion.2 ⟨i, hKe i hy⟩
    have h1 : f y ∈ φ i '' K i := (hgΓ y (.inr h0)).eq_of_nhds ▸ hy
    obtain ⟨y', hy', h2⟩ := mem_iUnion₂.1 (hcov i h1)
    exact mem_iUnion₂.2 ⟨y', hy', .inr h2⟩
  · intro y hy
    obtain ⟨y', hy', h1 | ⟨t, rfl⟩⟩ := mem_iUnion₂.1 hy
    · exact hgX i y h1
    · obtain ⟨p, ⟨hp, hp0⟩, hpt⟩ := (hc i y' hy').2.2 t
      have h1 : f (c i y' t) ∈ Γ := mem_iUnion.2 ⟨i, p, ⟨(hT1 i p hp).le, hp0⟩, hpt⟩
      rw [(hgΓ _ (.inl h1)).eq_of_nhds]
      exact ⟨p, hp, hpt⟩

end HandleCalculus.Gompf
