/-
The vertices of a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignActions

/-!
# The vertices of a closed bifold

The local groups of a three-dimensional bifold consist of even sign changes of three axes.  Their
orders divide four, and at most two of them fix a point other than the origin of a chart.

## Main results

* `FurtherProofs.Orbifold.Official.isSharp`: the regular points of a bifold.
* `FurtherProofs.Orbifold.Official.hasOrderAt`: its local groups.

An instance says that the orbifold of a closed three-dimensional bifold is
`FurtherProofs.Orbifold.IsNearlyDouble`.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  [LindelofSpace M] [T2Space M] {n : ℕ}

/-- All points near which the projection is injective are regular. -/
theorem isSharp (A : BifoldAtlas n I M S) : IsSharp 𝓘(ℝ, Coord n) (Bifold A) :=
  fun _ h => h

/-- The sign changes of some axes which fix a point are those of the axes on which it is zero. -/
private theorem mem_signGroup_filter {T : Finset (Fin n)} {x : Coord n} {s : Fin n → ℤˣ} :
    s ∈ signGroup (T.filter (x · = 0)) ↔ s ∈ signGroup T ∧ signAct s x = x := by
  have h1 : signAct s x = x ↔ ∀ k, x k ≠ 0 → s k = 1 := by
    refine ⟨fun h k hk => ?_, fun h => PiLp.ext fun k => ?_⟩
    · have h1 : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun v : Coord n => v k) h
      exact Units.ext (Int.cast_eq_one.1 (mul_right_cancel₀ hk (h1.trans (one_mul _).symm)))
    · show ((s k : ℤ) : ℝ) * x k = x k
      rcases eq_or_ne (x k) 0 with hk | hk
      · rw [hk, mul_zero]
      · rw [h k hk, Units.val_one, Int.cast_one, one_mul]
  rw [h1]
  refine ⟨fun h => ⟨⟨fun k hk => h.1 k (mt (fun h => (Finset.mem_filter.1 h).1) hk), h.2⟩,
    fun k hk => h.1 k (mt (fun h => (Finset.mem_filter.1 h).2) hk)⟩,
    fun h => ⟨fun k hk => ?_, h.1.2⟩⟩
  by_contra hs
  exact hk (Finset.mem_filter.2 ⟨not_not.1 (mt (h.1.1 k) hs), not_not.1 (mt (h.2 k) hs)⟩)

variable {A : BifoldAtlas n I M S}

/-- **The local groups of a bifold** consist of the even sign changes of the axes on which a point
is zero. -/
theorem hasOrderAt (y : Over A) : HasOrderAt 𝓘(ℝ, Coord n) (X := Bifold A)
    (signGroup ((A.axes y.index).filter (y.coord · = 0))).ncard y := by
  intro O hO
  set G := signGroup ((A.axes y.index).filter (y.coord · = 0))
  obtain ⟨W, hW, h⟩ := exists_nhds_signAct y.coord
  have hO' : W ∩ (Over.mk y.index ⁻¹' O ∩ A.domain y.index) ∈ 𝓝 y.coord := by
    refine Filter.inter_mem hW (Filter.inter_mem ?_ ((A.isOpen_domain _).mem_nhds y.coord_mem))
    rw [← Filter.mem_map, ← y.nhds_eq]
    exact hO
  set V := ⋂ s ∈ G, signAct s ⁻¹' (W ∩ (Over.mk y.index ⁻¹' O ∩ A.domain y.index))
  have hV : V ∈ 𝓝 y.coord := (Filter.biInter_mem (toFinite G)).2 fun s hs =>
    (GaugeAnalysis.continuous_signAct s).continuousAt.preimage_mem_nhds
      (by rwa [(mem_signGroup_filter.1 hs).2])
  have hGV {s} (hs : s ∈ G) {u : Coord n} (hu : u ∈ V) : signAct s u ∈ V := by
    refine mem_iInter₂.2 fun t ht => ?_
    have h1 : signAct t (signAct s u) = signAct (t * s) u := PiLp.ext fun k => by
      show ((t k : ℤ) : ℝ) * (((s k : ℤ) : ℝ) * u k) = (((t * s) k : ℤ) : ℝ) * u k
      rw [Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc]
    rw [mem_preimage, h1]
    refine mem_iInter₂.1 hu (t * s) ⟨fun k hk => ?_, ?_⟩
    · rw [Pi.mul_apply, ht.1 k hk, hs.1 k hk, one_mul]
    · simp only [Pi.mul_apply, Finset.prod_mul_distrib, ht.2, hs.2, one_mul]
  have hV1 {u : Coord n} (hu : u ∈ V) : u ∈ W ∩ (Over.mk y.index ⁻¹' O ∩ A.domain y.index) := by
    have h1 := mem_iInter₂.1 hu 1 ⟨fun _ _ => rfl, Finset.prod_const_one⟩
    rwa [mem_preimage, show signAct 1 u = u from PiLp.ext fun k => by
      show (((1 : Fin n → ℤˣ) k : ℤ) : ℝ) * u k = u k
      simp] at h1
  refine ⟨Over.coord ⁻¹' V ∩ {z : Over A | z.index = y.index},
    Filter.inter_mem (Over.contMDiff_coord.continuous.continuousAt hV)
      ((Over.isOpen_index_eq _).mem_nhds rfl), fun z hz => ?_, fun (u : Over A) hu hr => ?_⟩
  · have h1 := (hV1 hz.1).2.1
    rwa [mem_preimage, ← show Over.index z = y.index from hz.2, Over.mk_coord] at h1
  · have hui : u.index = y.index := hu.2
    have hud : u.coord ∈ A.domain y.index := hui ▸ u.coord_mem
    have hc {s} (hs : s ∈ G) :
        (Over.mk y.index (signAct s u.coord) : Over A).coord = signAct s u.coord :=
      Over.coord_mk (hV1 (hGV hs hu.1)).2.2
    have h1 : (Over.coord ⁻¹' V ∩ {z : Over A | z.index = y.index}) ∩ proj ⁻¹' {(proj u : Bifold A)}
        = (fun s => Over.mk y.index (signAct s u.coord)) '' G := by
      refine subset_antisymm ?_ ?_
      · rintro (z : Over A) ⟨⟨hz, hzi⟩, hzu⟩
        have hzi : z.index = y.index := hzi
        have hzu : A.chart u.index u.coord = A.chart z.index z.coord := hzu.symm
        rw [hui, hzi] at hzu
        obtain ⟨s, hs, e⟩ := (A.chart_eq_iff _ _ hud _ (hzi ▸ z.coord_mem)).1 hzu
        refine ⟨s, mem_signGroup_filter.2 ⟨hs, h s _ (hV1 hu.1).1 (e ▸ (hV1 hz).1)⟩, ?_⟩
        show Over.mk y.index (signAct s u.coord) = z
        rw [← e, ← hzi, Over.mk_coord]
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨⟨(congrArg (· ∈ V) (hc hs)).mpr (hGV hs hu.1), Over.index_mk _ _⟩, ?_⟩
        have h1 := (hV1 (hGV hs hu.1)).2.2
        refine (proj_mk h1).trans (((A.chart_eq_iff _ _ hud _ h1).2
          ⟨s, (mem_signGroup_filter.1 hs).1, rfl⟩).symm.trans ?_)
        rw [← hui, chart_coord]
    have h2 := mem_regular_iff.1 hr
    rw [hui] at h2
    rw [h1, InjOn.ncard_image fun s hs t ht e => GaugeAnalysis.eq_of_signAct_eq
      (mem_signGroup_filter.1 ht).1 (mem_signGroup_filter.1 hs).1 h2
        (by rw [← hc hs, ← hc ht]; exact congrArg Over.coord e)]

/-- The numbers of even sign changes of some of three axes. -/
private theorem ncard_signGroup_dvd (T : Finset (Fin 3)) :
    (signGroup T).ncard ∣ 4 ∧ (T ≠ Finset.univ → (signGroup T).ncard ∣ 2) := by
  have h1 : signGroup T = (Finset.univ.filter fun s : Fin 3 → ℤˣ =>
      (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 : Finset _) := by
    ext s
    simp [signGroup]
  rw [h1, ncard_coe_finset]
  clear h1
  revert T
  decide

/-- **The local groups of a closed three-dimensional bifold** have order at most two off finitely
many points. -/
instance [CompactSpace M] (A : BifoldAtlas 3 I M S) :
    IsNearlyDouble 𝓘(ℝ, Coord 3) (Bifold A) where
  isSharp := isSharp A
  hasOrder y := (hasOrderAt y).of_dvd (ncard_signGroup_dvd _).1
  exists_finite := by
    set P : Set (Bifold A) := {p | ∃ y : Over A, proj y = p ∧ ¬ HasOrderAt 𝓘(ℝ, Coord 3) 2 y}
    refine ⟨P, ?_, fun y hy => hasOrderAt_two_iff.1 (by_contra fun h => hy ⟨y, rfl, h⟩)⟩
    have h1 := (isCompact_univ (X := Bifold A)).induction_on (p := fun s => (P ∩ s).Finite)
      (by simp) (fun s t hst ht => ht.subset (inter_subset_inter_right _ hst))
      (fun s t hs ht => by rw [inter_union_distrib_left]; exact hs.union ht) fun x _ => ?_
    · rwa [inter_univ] at h1
    · obtain ⟨y, rfl⟩ : ∃ y : Over A, (proj y : Bifold A) = x := ⟨_, proj_lift x⟩
      have h2 : (proj : Over A → Bifold A) '' {z : Over A | z.index = y.index} ∈
          𝓝 (proj y : Bifold A) :=
        (isOpenMap_proj _ (Over.isOpen_index_eq _)).mem_nhds (mem_image_of_mem _ rfl)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds h2, (finite_singleton (A.chart y.index 0)).subset ?_⟩
      rintro p ⟨⟨z, rfl, hz⟩, (u : Over A), hu, e⟩
      have h3 : u.coord = 0 := by
        by_contra h
        refine hz (((hasOrderAt u).of_dvd ((ncard_signGroup_dvd _).2 fun hT => h ?_)).of_proj_eq e)
        exact PiLp.ext fun k => (Finset.mem_filter.1 (hT.symm ▸ Finset.mem_univ k :
          k ∈ (A.axes u.index).filter (u.coord · = 0))).2
      have h4 := chart_coord u
      rw [hu, h3] at h4
      exact e.symm.trans h4.symm

end FurtherProofs.Orbifold.Official
