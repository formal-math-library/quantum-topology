/-
The index of a piece of a pointed family taken as a periodic domain.
-/
import Canon.Lemmas.FloerAnalysis.LINK.PieceMeasure
import Canon.Lemmas.FloerAnalysis.LINK.PieceSideCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.Proofs.PieceModelExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.LINK.PieceEuler

/-!
# The index of a piece

A piece `A` of a pointed family of `d = g + k - 1` circles with a crossing family is a periodic
domain.  It is a sphere with holes, so its Euler measure is two less the number of its holes, and
its point measure at a tuple with one point on every circle is at most half this number; summed
over all pieces both sides of this are `d`.  So the index `e + n_x + n_y` of a piece is `2`.

## Main results

* `FloerAnalysis.Link.index_indicator_piece`: the index of a piece.
-/

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Link

open _root_.FloerAnalysis _root_.FloerAnalysis.Link
open FurtherProofs.RationalSurgery
open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped _root_.Manifold ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {k d g N : ℕ} {a b : Fin d → Circle → S} {w : Fin k → S} {j : Fin k} {f : ℂ → S}
  {idx : ℕ → Fin d} {i : Fin d} {p : S}

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- The adjacent quarters on one side of the first family lie in one piece. -/
theorem quadrantPoint_mem_piece_iff {A B : Set S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ A B p c) (u : S) :
    (quadrantPoint c 0 ∈ connectedComponentIn Aᶜ u ↔
      quadrantPoint c 1 ∈ connectedComponentIn Aᶜ u) ∧
    (quadrantPoint c 2 ∈ connectedComponentIn Aᶜ u ↔
      quadrantPoint c 3 ∈ connectedComponentIn Aᶜ u) := by
  have hm := fun j => CornerChart.middle_mem_sector j
  have key : ∀ z z' : ℂ, ‖z‖ < 1 → ‖z'‖ < 1 → 0 < z.im * z'.im →
      ((c.symm z : (univ : Set S)) : S) ∈ connectedComponentIn Aᶜ u →
      ((c.symm z' : (univ : Set S)) : S) ∈ connectedComponentIn Aᶜ u := fun z z' hz hz'
        him hmem => by
    have h := hc.mem_connectedComponentIn_lower hz hz' him
    rw [← compl_eq_univ_sdiff] at h
    rwa [connectedComponentIn_eq hmem]
  obtain ⟨n0, -, i0⟩ := (mem_sector_zero_iff _).1 (hm 0)
  obtain ⟨n1, -, i1⟩ := (mem_sector_one_iff _).1 (hm 1)
  obtain ⟨n2, -, i2⟩ := (mem_sector_two_iff _).1 (hm 2)
  obtain ⟨n3, -, i3⟩ := (mem_sector_three_iff _).1 (hm 3)
  exact ⟨⟨key _ _ n0 n1 (mul_pos i0 i1), key _ _ n1 n0 (mul_pos i1 i0)⟩,
    ⟨key _ _ n2 n3 (mul_pos_of_neg_of_neg i2 i3), key _ _ n3 n2 (mul_pos_of_neg_of_neg i3 i2)⟩⟩

omit [CompactSpace S] in
/-- Twice the mean of a piece at a crossing on a circle is at most the number of punctures of its
model at this circle. -/
theorem two_mul_pointMeasureAt_piece_le (h : INV.IsPieceModel w a j N f idx)
    (hγ : INV.IsPointedFamily w a) (hp : p ∈ range (a i)) :
    2 * pointMeasureAt (range ∘ a) (range ∘ b)
        ((connectedComponentIn (⋃ i, range (a i))ᶜ (w j)).indicator fun _ => (1 : ℤ)) p ≤
      (((Finset.range (N + 1)).filter (idx · = i)).card : ℚ) := by
  classical
  rw [pointMeasureAt]
  split_ifs with hcr
  swap
  · simp
  set c := crossingChart hcr
  have hc : IsCrossingChart univ (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) p c :=
    Classical.choose_spec hcr
  set T := connectedComponentIn (⋃ i, range (a i))ᶜ (w j) with hT
  have hsum : ∀ v : ZMod 4 → ℚ, ∑ j, v j = v 0 + v 1 + v 2 + v 3 := fun v => by
    exact Fin.sum_univ_four v
  obtain ⟨h01, h23⟩ := quadrantPoint_mem_piece_iff hc (w j)
  change quadrantPoint c 0 ∈ T ↔ quadrantPoint c 1 ∈ T at h01
  change quadrantPoint c 2 ∈ T ↔ quadrantPoint c 3 ∈ T at h23
  set L := (Finset.range (N + 1)).filter (idx · = i) with hL
  have hmemL : ∀ {l}, l ∈ L ↔ l ≤ N ∧ idx l = i := by simp [hL]
  have hone : quadrantPoint c 0 ∈ T ∨ quadrantPoint c 2 ∈ T → 1 ≤ L.card := by
    intro hq
    refine Finset.card_pos.2 ?_
    by_contra hne
    refine notMem_closure_piece h hγ hp
      (fun l hl he => hne ⟨l, hmemL.2 ⟨hl, he⟩⟩) ?_
    have hclose : ∀ j : ZMod 4, quadrantPoint c j ∈ T → p ∈ closure T := fun q hq => by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      set z : ℂ := (1 + Complex.I) / 2 * Complex.I ^ q.val with hz
      have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (CornerChart.middle_mem_sector q).1
      have him : z.im ≠ 0 := im_ne_zero_of_mem_sector (CornerChart.middle_mem_sector q)
      have htend : Tendsto (fun s : ℝ => ((c.symm (s • z) : (univ : Set S)) : S))
        (𝓝[>] 0) (𝓝 p) := by
        have h1 : ContinuousAt (fun z => ((c.symm z : (univ : Set S)) : S)) 0 :=
          continuous_subtype_val.continuousAt.comp
            (c.continuousAt_symm (hc.target_eq.symm ▸ h0))
        have h2 : Tendsto (fun s : ℝ => s • z) (𝓝 (0 : ℝ)) (𝓝 0) :=
          (by fun_prop : Continuous fun s : ℝ => s • z).tendsto' 0 0 (zero_smul ℝ z)
        rw [← hc.2.1]
        exact h1.tendsto.comp (h2.mono_left nhdsWithin_le_nhds)
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      have hn : ‖s • z‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg z) hs.2.le).trans_lt (mem_ball_zero_iff.1 hzb)
      have h' := hc.mem_connectedComponentIn_lower (mem_ball_zero_iff.1 hzb) hn (by
        simp only [Complex.smul_im, smul_eq_mul]
        rw [mul_left_comm]
        exact mul_pos hs.1 (mul_self_pos.2 him))
      rw [← compl_eq_univ_sdiff] at h'
      rw [hT, connectedComponentIn_eq hq]
      exact h'
    exact hq.elim (hclose 0) (hclose 2)
  have htwo : quadrantPoint c 0 ∈ T → quadrantPoint c 2 ∈ T → 2 ≤ L.card := by
    intro hq0 hq2
    by_contra hlt
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (hone (Or.inl hq0))
    have huniq : ∀ l' ≤ N, idx l' = i → l' = l := fun l' hl' he =>
      Finset.card_le_one.1 (by omega) _ (hmemL.2 ⟨hl', he⟩) _ hl
    have hcl := mem_closure_diff_piece h hγ hp (hmemL.1 hl).1 (hmemL.1 hl).2 huniq
    have hV : IsOpen ((fun z => ((c.symm z : (univ : Set S)) : S)) '' ball 0 1) := by
      rw [← image_image (fun x : (univ : Set S) => (x : S)) c.symm]
      exact isOpen_univ.isOpenMap_subtype_val _ (c.symm.isOpen_image_of_subset_source isOpen_ball
        (by rw [c.symm_source, hc.target_eq]))
    obtain ⟨y, ⟨z, hz, rfl⟩, hyK, hyT⟩ := mem_closure_iff.1 hcl _ hV
      ⟨0, mem_ball_self one_pos, hc.2.1⟩
    have him : z.im ≠ 0 := fun h0 => hyK ((hc.mem_lower_iff hz).2 h0)
    refine hyT ?_
    have key : ∀ q : ZMod 4, quadrantPoint c q ∈ T →
        0 < ((1 + Complex.I) / 2 * Complex.I ^ q.val).im * z.im →
          ((c.symm z : (univ : Set S)) : S) ∈ T := fun q hq hpos => by
      have h' := hc.mem_connectedComponentIn_lower (CornerChart.middle_mem_sector q).1
        (mem_ball_zero_iff.1 hz) hpos
      rw [← compl_eq_univ_sdiff] at h'
      rw [hT, connectedComponentIn_eq hq]
      exact h'
    rcases lt_or_gt_of_ne him with hn | hn
    · exact key 2 hq2 (mul_pos_of_neg_of_neg
        ((mem_sector_two_iff _).1 (CornerChart.middle_mem_sector 2)).2.2 hn)
    · exact key 0 hq0 (mul_pos
        ((mem_sector_zero_iff _).1 (CornerChart.middle_mem_sector 0)).2.2 hn)
  rw [hsum]
  simp only [indicator_apply, ← h01, ← h23]
  by_cases h0 : quadrantPoint c 0 ∈ T <;> by_cases h2 : quadrantPoint c 2 ∈ T
  · have := htwo h0 h2
    simp only [h0, h2, if_true]
    norm_num
    exact_mod_cast this
  · have := hone (Or.inl h0)
    simp only [h0, h2, if_true, if_false]
    norm_num
    exact Finset.card_pos.1 this
  · have := hone (Or.inr h2)
    simp only [h0, h2, if_true, if_false]
    norm_num
    exact Finset.card_pos.1 this
  · simp [h0, h2]

open scoped Classical in
/-- **The index of a piece** of a pointed family with a crossing family: the Euler measure and the
point measures at two tuples, each with a point on every circle, sum to `2`. -/
theorem index_indicator_piece (hS : _root_.Surface.IsOfType S g 0 0) (hd : d + 1 = g + k)
    (hd0 : 0 < d) (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hγ : INV.IsPointedFamily w a) {x y : Fin d → S}
    (hx : ∀ i, x i ∈ range (a i) ∧ IsCrossing (range ∘ a) (range ∘ b) (x i))
    (hy : ∀ i, y i ∈ range (a i) ∧ IsCrossing (range ∘ a) (range ∘ b) (y i)) (j : Fin k) :
    eulerMeasure (range ∘ a) (range ∘ b)
        ((connectedComponentIn (⋃ i, range (a i))ᶜ (w j)).indicator fun _ => (1 : ℤ)) +
      ∑ i, pointMeasureAt (range ∘ a) (range ∘ b)
        ((connectedComponentIn (⋃ i, range (a i))ᶜ (w j)).indicator fun _ => (1 : ℤ)) (x i) +
      ∑ i, pointMeasureAt (range ∘ a) (range ∘ b)
        ((connectedComponentIn (⋃ i, range (a i))ᶜ (w j)).indicator fun _ => (1 : ℤ)) (y i) =
          2 := by
  have : ConnectedSpace S := hS.connectedSpace
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set K : Set S := ⋃ i, range (a i)
  set T : Fin k → Set S := fun m => connectedComponentIn Kᶜ (w m)
  set F : Fin k → S → ℤ := fun m => (T m).indicator fun _ => 1
  have hone : ∀ q ∉ K, ∑ m, F m q = 1 := by
    intro q hq
    obtain ⟨m₀, hm₀, huniq⟩ := hγ.component q hq
    have hmem : ∀ m, q ∈ T m ↔ m = m₀ := fun m => by
      refine ⟨fun h => huniq m ?_, fun e => ?_⟩
      · show w m ∈ connectedComponentIn Kᶜ q
        rw [← connectedComponentIn_eq h]
        exact mem_connectedComponentIn (hγ.notMem m)
      · show q ∈ connectedComponentIn Kᶜ (w m)
        rw [e, ← connectedComponentIn_eq hm₀]
        exact mem_connectedComponentIn hq
    simp [F, indicator_apply, hmem]
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, -, hσb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rintro q hq (h | h) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    · obtain ⟨r, hr, e⟩ := hσa i t
      rw [(hzero _).2 hq] at e
      simp [hr.ne', ha.velocity_ne_zero i t] at e
    · obtain ⟨r, hr, e⟩ := hσb i t
      rw [(hzero _).2 hq] at e
      simp [hr.ne', hb.velocity_ne_zero i t, Complex.exp_ne_zero] at e
  have hreg : ∀ m, ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
      F m s = regionValue (F m) R := by
    rintro m R ⟨q, hq, rfl⟩ s hs
    have hsub : connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) q ⊆
        connectedComponentIn Kᶜ q :=
      connectedComponentIn_mono _ fun y hy h => hy (Or.inl h)
    have hne : (connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) q).Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne]
    simp only [F, indicator_apply]
    have hiff : ∀ u ∈ connectedComponentIn Kᶜ q, (u ∈ T m ↔ q ∈ T m) := fun u hu => by
      have hq' : q ∈ connectedComponentIn Kᶜ q :=
        mem_connectedComponentIn (fun h => hq (Or.inl h))
      show u ∈ connectedComponentIn Kᶜ (w m) ↔ q ∈ connectedComponentIn Kᶜ (w m)
      constructor <;> intro h
      · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hu]
        exact hq'
      · rw [connectedComponentIn_eq h]
        exact hu
    rw [if_congr (hiff s (hsub hs)) rfl rfl, if_congr (hiff _ (hsub hne.some_mem)) rfl rfl]
  -- the totals over the pieces
  have htotal : ∑ m, eulerMeasure (range ∘ a) (range ∘ b) (F m) = 2 - 2 * (g : ℚ) := by
    have e : ∀ m, ((∑ q ∈ Z, sgn q * F m q : ℤ) : ℚ) =
        4 * eulerMeasure (range ∘ a) (range ∘ b) (F m) := fun m =>
      IND.sum_mul_eq_four_mul_eulerMeasure (hreg m) hZ hsum
    have e1 : ∑ m, ∑ q ∈ Z, sgn q * F m q = ∑ q ∈ Z, sgn q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.mul_sum, hone q fun h => hZ hq (Or.inl h), mul_one]
    have e2 := congrArg (fun n : ℤ => (n : ℚ))
      (e1.trans (sum_sgn_eq_four_mul_eulerCharacteristic hσ hzero hsgn))
    rw [Int.cast_sum, Finset.sum_congr rfl fun m _ => e m, ← Finset.mul_sum,
      hS.eulerCharacteristic_eq_of_punctured] at e2
    push_cast at e2
    linarith
  have hmeas : ∀ z : Fin d → S, (∀ i, IsCrossing (range ∘ a) (range ∘ b) (z i)) →
      ∑ m, ∑ i, pointMeasureAt (range ∘ a) (range ∘ b) (F m) (z i) = d := by
    intro z hz
    rw [Finset.sum_comm, Finset.sum_eq_card_nsmul (b := (1 : ℚ)) fun i _ => ?_]
    · simp
    simp only [pointMeasureAt, dif_pos (hz i)]
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_eq_card_nsmul (b := (1 : ℚ)) fun q _ => ?_]
    · simp [ZMod.card]
    exact_mod_cast hone _ fun h => quadrantPoint_mem_offCurves (Classical.choose_spec (hz i)) q
      (Or.inl h)
  rcases eq_or_ne k 1 with hk | hk
  · subst hk
    have e0 := hmeas x fun i => (hx i).2
    have e0' := hmeas y fun i => (hy i).2
    simp only [Fin.sum_univ_one] at e0 e0' htotal
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have : (d : ℚ) = g := by exact_mod_cast (by omega : d = g)
    change eulerMeasure _ _ (F 0) + _ + _ = _
    linarith
  -- every piece has a model
  have hmodel : ∀ m : Fin k, ∃ (N : ℕ) (f : ℂ → S) (idx : ℕ → Fin d),
      INV.IsPieceModel w a m N f idx := by
    intro m
    have hK : IsClosed K :=
      isClosed_iUnion_of_finite fun i => (isCompact_range (ha.continuous i)).isClosed
    have hne : (frontier (T m)).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨⟨w m, mem_connectedComponentIn (hγ.notMem m)⟩, fun h => ?_⟩
      exact connectedComponentIn_subset Kᶜ (w m)
        (h.symm ▸ mem_univ (a ⟨0, hd0⟩ 1) : a ⟨0, hd0⟩ 1 ∈ T m) (mem_iUnion.2 ⟨_, mem_range_self _⟩)
    obtain ⟨q, hq⟩ := hne
    have hqK : q ∈ K := by_contra fun h => hq.2
      ((hK.isOpen_compl.connectedComponentIn).interior_eq.symm ▸
        INV.closure_connectedComponentIn_inter_subset (hγ.notMem m) ⟨hq.1, h⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hqK
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := j.2; omega⟩
    obtain ⟨N, f, idx, h, -⟩ := INV.exists_pieceModel hS (by omega) hγ m ⟨q, hq.1, hi⟩
    exact ⟨N, f, idx, h⟩
  choose N f idx h using hmodel
  have hχ : ∀ m, eulerMeasure (range ∘ a) (range ∘ b) (F m) = 1 - (N m : ℚ) := fun m => by
    obtain ⟨m', hm'⟩ : ∃ m', m' ≠ m := by
      have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (by have := j.2; omega)
      exact exists_ne m
    rw [show F m = _ from rfl, eulerMeasure_indicator_piece ha hb hab hsa hsb hγ hm',
      eulerCharacteristic_piece (h m) hγ]
    push_cast
    ring
  have hle : ∀ (z : Fin d → S), (∀ i, z i ∈ range (a i)) → ∀ m,
      2 * ∑ i, pointMeasureAt (range ∘ a) (range ∘ b) (F m) (z i) ≤ (N m : ℚ) + 1 := by
    intro z hz m
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => two_mul_pointMeasureAt_piece_le (h m) hγ (hz i)).trans
      (le_of_eq ?_)
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise fun l _ => Finset.mem_univ (idx m l),
      Finset.card_range]
    push_cast
    rfl
  have hN : ∑ m, ((N m : ℚ) + 1) = 2 * d := by
    have e := htotal
    simp only [hχ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at e
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have : (d : ℚ) + 1 = g + k := by exact_mod_cast hd
    linarith
  have heq : ∀ (z : Fin d → S), (∀ i, z i ∈ range (a i) ∧ IsCrossing (range ∘ a) (range ∘ b)
    (z i)) →
      2 * ∑ i, pointMeasureAt (range ∘ a) (range ∘ b) (F j) (z i) = (N j : ℚ) + 1 := by
    intro z hz
    refine (Finset.sum_eq_sum_iff_of_le fun m _ => hle z (fun i => (hz i).1) m).1 ?_ j
      (Finset.mem_univ j)
    rw [← Finset.mul_sum, hmeas z fun i => (hz i).2, hN]
  have ex := heq x hx
  have ey := heq y hy
  have ej := hχ j
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Link
