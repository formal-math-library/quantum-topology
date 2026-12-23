/-
The truncated tetrahedra in the space of the whole ones.
-/
import Canon.Lemmas.SpineCalculus.Moves.CellMaps
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Truncated tetrahedra in the whole ones

Let tetrahedra be glued with one vertex.  Those with their corners cut off lie in the glued space
without the vertex, and their inside is homeomorphic to it.

## Main results

* `FurtherTheory.IdealExterior.exists_wholeMap_eq`
* `FurtherTheory.IdealExterior.exists_homeomorph_interior`
-/

noncomputable section

open Set Topology SpineCalculus TuraevViro

namespace FurtherTheory.IdealExterior

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] {T : GluedTetrahedra N}

/-- The truncated tetrahedra are the points of the whole ones at which no coordinate exceeds
`2 / 3`. -/
theorem exists_wholeMap_eq {z : (pairedGluing T).space}
    (h : (pairedGluing T).rootHeight univ z ≤ 2 / 3) : ∃ y, wholeMap T y = z := by
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  exact ⟨Quot.mk _ ⟨t, x.1, x.2, fun a _ => ((pairedGluing T).pieceHeight_le_iff univ ⟨t, x⟩
    (by norm_num)).1 h a (mem_univ _)⟩, rfl⟩

/-- Near a point at which the greatest coordinate is `2 / 3` it takes greater values. -/
theorem exists_lt_rootHeight {z : (pairedGluing T).space}
    (hz : (pairedGluing T).rootHeight univ z = 2 / 3) {U : Set (pairedGluing T).space}
    (hU : IsOpen U) (hzU : z ∈ U) : ∃ y ∈ U, 2 / 3 < (pairedGluing T).rootHeight univ y := by
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨a, ha⟩ : ∃ a, 2 / 3 ≤ x a := by
    by_contra! h
    have h' : (pairedGluing T).pieceHeight univ ⟨t, x⟩ < 2 / 3 := by
      rw [TetrahedralGluing.pieceHeight, Finset.sup'_lt_iff]
      intro a _
      split_ifs
      exacts [h a, by norm_num]
    exact h'.ne hz
  -- the segment to the vertex
  let c : ℝ → Fin 4 → ℝ := fun s => AffineMap.lineMap (x : Fin 4 → ℝ) (Pi.single a 1) s
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ stdSimplex ℝ (Fin 4) := fun s hs =>
    (convex_stdSimplex ℝ (Fin 4)).lineMap_mem x.2 (single_mem_stdSimplex ℝ a) hs
  let γ : Icc (0 : ℝ) 1 → (pairedGluing T).space := fun s => Quot.mk _ ⟨t, c s, hc s s.2⟩
  have hγ : Continuous γ := continuous_quot_mk.comp <|
    (continuous_sigmaMk (σ := fun _ : T.Tet => stdSimplex ℝ (Fin 4)) (i := t)).comp
      ((AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _)
  have h0 : γ 0 = Quot.mk _ ⟨t, x⟩ :=
    congrArg (fun y : stdSimplex ℝ (Fin 4) => (Quot.mk _ ⟨t, y⟩ : (pairedGluing T).space))
      (Subtype.ext (AffineMap.lineMap_apply_zero _ _))
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) 0 (mem_preimage.2 (h0 ▸ hzU))
  let s : Icc (0 : ℝ) 1 := ⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩
  have hs : (0 : ℝ) < s := lt_min (by positivity) one_pos
  have hcs : c s a = (1 - s) * x a + s := by simp [c, AffineMap.lineMap_apply_module]
  have hlt : 2 / 3 < c s a := by nlinarith [s.2.2]
  refine ⟨γ s, h ?_, hlt.trans_eq ((pairedGluing T).pieceHeight_eq univ ⟨t, c s, hc s s.2⟩
    (mem_univ _) (by change 1 / 2 ≤ c s a; linarith)).symm⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_pos hs]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- **Truncated tetrahedra in an open set.**  If the whole tetrahedra, without their single vertex,
glue to an open set of a space, then the truncated ones glue to a subset of it whose interior is
homeomorphic to it. -/
theorem exists_homeomorph_interior (hI : ∀ t a, T.ideal t a) {v : (pairedGluing T).space}
    (hv : ∀ t a, (pairedGluing T).vertex t a = v)
    {Φ : {z : (pairedGluing T).space // z ≠ v} → M} (hΦ : IsOpenEmbedding Φ) :
    ∃ S : Set M, S ⊆ range Φ ∧ Nonempty (N ≃ₜ S) ∧ Nonempty (interior S ≃ₜ range Φ) := by
  have := compactSpace_gluedSpace T.side T.perm T.ideal
  have := T.homeo.compactSpace
  have := (pairedGluing T).t2Space_space
  let ht := (pairedGluing T).rootHeight univ
  have hne : ∀ z, ht z < 1 ↔ z ≠ v := fun z => by
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    rw [TetrahedralGluing.rootHeight_lt_one_iff]
    exact ⟨fun h => hv t 0 ▸ h (t, 0) (mem_univ _), fun h d _ e => h (e.trans (hv _ _))⟩
  have hle : ∀ y, ht (wholeMap T y) ≤ 2 / 3 := fun y => by
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep y
    exact ((pairedGluing T).pieceHeight_le_iff univ ⟨t, x.1, x.2.1⟩ (by norm_num)).2
      fun a _ => x.2.2 a (hI t a)
  -- the truncated tetrahedra
  let w : N → {z // z ≠ v} := fun y =>
    ⟨wholeMap T (T.homeo.symm y), (hne _).1 ((hle _).trans_lt (by norm_num))⟩
  have hw : IsEmbedding w := (((continuous_wholeMap T).comp
    T.homeo.symm.continuous).subtype_mk _).isClosedEmbedding (fun y y' h =>
      T.homeo.symm.injective (injective_wholeMap T (congrArg Subtype.val h))) |>.isEmbedding
  -- the inside of them
  let j : {z // ht z < 2 / 3} → M := fun z => Φ ⟨z, (hne _).1 (z.2.trans (by norm_num))⟩
  have hj : IsOpenEmbedding j := hΦ.comp <| (IsOpenEmbedding.of_comp_iff
    (fun z : {z // ht z < 2 / 3} => (⟨z, (hne _).1 (z.2.trans (by norm_num))⟩ : {z // z ≠ v}))
    isOpen_ne.isOpenEmbedding_subtypeVal).1 (isOpen_lt ((pairedGluing T).continuous_rootHeight univ)
      continuous_const).isOpenEmbedding_subtypeVal
  have hr : interior (range (Φ ∘ w)) = range j := by
    refine Subset.antisymm (fun p hp => ?_) (interior_maximal ?_ hj.isOpen_range)
    · obtain ⟨y, rfl⟩ := interior_subset hp
      refine ⟨⟨w y, (hle _).lt_of_ne fun h => ?_⟩, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_rootHeight h
        (isOpen_ne.isOpenEmbedding_subtypeVal.isOpenMap _
          (isOpen_interior.preimage hΦ.continuous)) ⟨w y, hp, rfl⟩
      obtain ⟨y', hy'⟩ := interior_subset hz
      exact hlt.not_ge (hΦ.injective hy' ▸ hle _)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := exists_wholeMap_eq z.2.le
      exact ⟨T.homeo y, congrArg Φ (Subtype.ext
        ((congrArg (wholeMap T) (T.homeo.symm_apply_apply y)).trans hy))⟩
  obtain ⟨e, -⟩ := (pairedGluing T).exists_homeomorph_offRoots univ
  refine ⟨range (Φ ∘ w), range_comp_subset_range _ _, ⟨(hΦ.isEmbedding.comp hw).toHomeomorph⟩,
    ⟨(Homeomorph.setCongr hr).trans (hj.isEmbedding.toHomeomorph.symm.trans (e.trans ?_))⟩⟩
  exact (Homeomorph.setCongr (Set.ext hne)).trans hΦ.isEmbedding.toHomeomorph

end FurtherTheory.IdealExterior

end
