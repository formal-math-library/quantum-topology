/-
Winding fingers off a closed set that the cuts may cross.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Winding

/-!
# Winding off a closed set

A page on a Heegaard surface is crossed by the circles, and it has to stay in place while the rest
of the circles is wound round other circles.  So here the cuts of a family may cross the closed set
`C` that is to be fixed.  When the complement of `C` and the cuts is connected, every cut leaves
`C`, and the base point can be joined inside `C`, off the cuts, to the frontier of `C`, there are
winding fingers as in `FloerAnalysis.Isotopy.exists_windingFingers`, made by an isotopy that fixes
a neighbourhood of `C`.

## Main results

* `FloerAnalysis.Isotopy.IsCutFunction.exists_crossing`: a short path across a cut at any point.
* `FloerAnalysis.Isotopy.exists_loop_crossing_off`: loops round one cut off a closed set.
* `FloerAnalysis.Isotopy.exists_windingFinger_off`: one winding finger.
* `FloerAnalysis.Isotopy.exists_windingFingers_off`: those for every cut and sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FloerAnalysis.Isotopy

/-- **Across a cut near a point.**  In every neighbourhood of a point of a cut there is a path
which crosses the cut once, with a given sign. -/
theorem IsCutFunction.exists_crossing {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {p : X}
    (hp : p ∈ C) {N : Set X} (hN : N ∈ 𝓝 p) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ a q : X, a ∉ C ∧ q ∉ C ∧ ∃ σ : Path a q, (∀ t, σ t ∈ N) ∧ crossing h σ = e := by
  obtain ⟨U, Up, Um, g, hU, hpU, hUN, -, -, -, -, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
    h.sides p hp N hN
  have hV : IsOpen (pathComponentIn U p) := hU.pathComponentIn p
  have hpV : p ∈ pathComponentIn U p := mem_pathComponentIn_self hpU
  obtain ⟨xp, hxpV, hxp⟩ := mem_closure_iff.1 hclp _ hV hpV
  obtain ⟨xm, hxmV, hxm⟩ := mem_closure_iff.1 hclm _ hV hpV
  have hxm' : xm ∉ Up := fun h => disjoint_left.1 hd h hxm
  have hxpC : xp ∉ C := (hun.subset (Or.inl hxp)).2
  have hxmC : xm ∉ C := (hun.subset (Or.inr hxm)).2
  have hj : JoinedIn U xm xp := (hxmV : JoinedIn U p xm).symm.trans hxpV
  rcases he with rfl | rfl
  · exact ⟨xm, xp, hxmC, hxpC, hj.somePath, fun t => hUN (hj.somePath_mem t),
      crossing_eq_one _ hg hgp hgm _ hj.somePath_mem hxm' hxp⟩
  · exact ⟨xp, xm, hxpC, hxmC, hj.symm.somePath, fun t => hUN (hj.symm.somePath_mem t),
      crossing_eq_neg_one _ hg hgp hgm _ hj.symm.somePath_mem hxp hxm'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [LocallyPathConnectedSpace M] {ι : Type*} [Fintype ι]

/-- **Loops round one cut, off a closed set.**  When the complement of the closed set `C` and the
cuts is connected, there are loops off `C` at each of its points with any crossing number with a
given cut that leaves `C` and none with the others. -/
theorem exists_loop_crossing_off (F : CutFamily M ι) {C : Set M} (hC : IsClosed C)
    (hF : IsPathConnected (C ∪ F.union)ᶜ) {q : M} (hq : q ∉ C ∪ F.union) {i : ι}
    (hi : (F.curve i \ C).Nonempty) {e : ℝ} (he : e = 1 ∨ e = -1) (N : ℕ) :
    ∃ ℓ : Path q q, (∀ t, ℓ t ∉ C) ∧ crossing (F.isCut i) ℓ = e * N ∧
      ∀ j, j ≠ i → crossing (F.isCut j) ℓ = 0 := by
  classical
  obtain ⟨p, hpi, hpC⟩ := hi
  have hN : (C ∪ ⋃ j ∈ ({i}ᶜ : Set ι), F.curve j)ᶜ ∈ 𝓝 p := by
    refine (hC.union ((Set.toFinite _).isClosed_biUnion
      fun j _ => (F.isCut j).isClosed)).isOpen_compl.mem_nhds fun h => ?_
    rcases h with h | h
    · exact hpC h
    · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
      exact hj (F.eq_of_mem hpj hpi)
  obtain ⟨a, a', ha, ha', σ, hσ, hσi⟩ := (F.isCut i).exists_crossing hpi hN he
  have hoff : ∀ t, σ t ∉ C ∧ ∀ j, j ≠ i → σ t ∉ F.curve j := fun t =>
    ⟨fun h => hσ t (Or.inl h), fun j hj h => hσ t (Or.inr (mem_iUnion₂.2 ⟨j, hj, h⟩))⟩
  have hmem : ∀ {y t}, y ∉ F.curve i → σ t = y → y ∈ (C ∪ F.union)ᶜ := by
    rintro y t hy rfl (h | h)
    · exact (hoff t).1 h
    · obtain ⟨j, hj⟩ := F.mem_union.1 h
      exact (hoff t).2 j (fun he => hy (he ▸ hj)) hj
  have hin := hF.joinedIn q hq a (hmem ha σ.source)
  have hout := hF.joinedIn a' (hmem ha' σ.target) q hq
  have hzero : ∀ {x y : M} (h : JoinedIn (C ∪ F.union)ᶜ x y) j,
      crossing (F.isCut j) h.somePath = 0 := fun h j =>
    crossing_eq_zero _ _ fun t ht => h.somePath_mem t (Or.inr (F.mem_union.2 ⟨j, ht⟩))
  have hconst : ∀ j, crossing (F.isCut j) (Path.refl q) = 0 := fun j =>
    crossing_eq_zero _ _ fun _ h => hq (Or.inr (F.mem_union.2 ⟨j, h⟩))
  induction N with
  | zero => exact ⟨Path.refl q, fun _ h => hq (Or.inl h), by simp [hconst], fun j _ => hconst j⟩
  | succ N ih =>
    obtain ⟨ℓ, hℓ, hi, hj⟩ := ih
    refine ⟨((hin.somePath.trans σ).trans hout.somePath).trans ℓ, fun t => ?_, ?_,
      fun j hne => ?_⟩
    · have h1 : range (((hin.somePath.trans σ).trans hout.somePath).trans ℓ) ⊆ Cᶜ := by
        simp only [Path.trans_range, union_subset_iff, range_subset_iff]
        exact ⟨⟨⟨fun t h => hin.somePath_mem t (Or.inl h), fun t => (hoff t).1⟩,
          fun t h => hout.somePath_mem t (Or.inl h)⟩, hℓ⟩
      exact h1 (mem_range_self t)
    · simp only [crossing_trans, hzero, hσi, hi]
      push_cast
      ring
    · rw [crossing_trans, crossing_trans, crossing_trans, hzero, hzero, hj j hne,
        crossing_eq_zero _ σ fun t => (hoff t).2 j hne]
      simp

variable [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **One winding finger, off a closed set.**  An isotopy that fixes a neighbourhood of `C` carries
the cuts so that a short path from the base point `x` of `C` crosses one moved cut `e * N` times
and no other. -/
theorem exists_windingFinger_off (F : CutFamily M ι) {C : Set M} (hC : IsClosed C)
    (hF : IsPathConnected (C ∪ F.union)ᶜ) {U : Set M} (hU : IsOpen U) {x : M}
    (hx : ∃ p ∈ closure Cᶜ, JoinedIn (U ∩ (C \ F.union)) x p) {i : ι}
    (hi : (F.curve i \ C).Nonempty) {e : ℝ} (he : e = 1 ∨ e = -1) (N : ℕ) :
    ∃ (O : Set M) (D : AmbientIsotopy I O) (q : M), IsOpen O ∧ C ⊆ O ∧ q ∉ C ∧
      D.back 1 q ∉ F.union ∧ q ∈ U ∧
      ∃ γ : Path x q, (∀ t, γ t ∈ U) ∧ crossing ((F.comap (D.back 1)).isCut i) γ = e * N ∧
        ∀ j, j ≠ i → crossing ((F.comap (D.back 1)).isCut j) γ = 0 := by
  obtain ⟨p, hpC, hxp⟩ := hx
  have hV : IsOpen (pathComponentIn (U ∩ F.unionᶜ) p) :=
    (hU.inter F.isClosed_union.isOpen_compl).pathComponentIn p
  obtain ⟨q, hpq, hqC⟩ := mem_closure_iff.1 hpC _ hV
    (mem_pathComponentIn_self ⟨hxp.target_mem.1, hxp.target_mem.2.2⟩)
  have hxq : JoinedIn (U ∩ F.unionᶜ) x q :=
    (hxp.mono (inter_subset_inter_right U fun _ h => h.2)).trans hpq
  obtain ⟨ℓ, hℓ, hi, hj⟩ := exists_loop_crossing_off F hC hF
    (fun h => h.elim hqC hxq.target_mem.2) hi he N
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hℓL, hLC⟩ := exists_compact_between (isCompact_range ℓ.symm.continuous)
    hC.isOpen_compl (range_subset_iff.2 fun t => hℓ _)
  obtain ⟨Δ⟩ := exists_drag (I := I) isOpen_interior ℓ.symm fun t => hℓL (mem_range_self t)
  let D : AmbientIsotopy I Lᶜ :=
    { map := Δ.map
      contMDiff_map := Δ.contMDiff_map
      contMDiff_symm := Δ.contMDiff_symm
      map_zero := Δ.map_zero
      map_eq_self := fun t z hz => Δ.map_of_notMem t z fun h => hz (interior_subset h) }
  have hback : D.back 1 q = q := by
    conv_lhs => rw [← Δ.map_one]
    exact D.back_one_map q
  refine ⟨Lᶜ, D, q, hL.isClosed.isOpen_compl, subset_compl_comm.1 hLC, hqC,
    by rw [hback]; exact hxq.target_mem.2, hxq.target_mem.1, hxq.somePath,
    fun t => (hxq.somePath_mem t).1, ?_⟩
  have key : ∀ j, crossing ((F.comap (D.back 1)).isCut j) hxq.somePath =
      crossing (F.isCut j) ℓ := fun j => by
    rw [crossing_comap_drag F D Δ (fun _ => rfl) (subset_compl_comm.1 hLC hxp.source_mem.2.1)
      hxq.somePath j, crossing_symm, crossing_eq_zero (F.isCut j) hxq.somePath fun t h =>
        (hxq.somePath_mem t).2 (F.mem_union.2 ⟨j, h⟩), zero_sub, neg_neg]
  exact ⟨(key i).trans hi, fun j hne => (key j).trans (hj j hne)⟩

/-- **Winding fingers off a closed set**, for every cut and sign.  The isotopy fixes a
neighbourhood of the closed set `C`, which the cuts may cross. -/
theorem exists_windingFingers_off (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) {C : Set M}
    (hC : IsClosed C) (hF : IsPreconnected (C ∪ F.union)ᶜ)
    (hcut : ∀ i, (F.curve i \ C).Nonempty) {U : Set M} (hU : IsOpen U) {x : M}
    (hx : ∃ p ∈ closure Cᶜ, JoinedIn (U ∩ (C \ F.union)) x p) (N : ℕ) :
    ∃ (O : Set M) (A : AmbientIsotopy I O) (Q : Set M), IsOpen O ∧ C ⊆ O ∧ Q.Finite ∧
      Disjoint Q C ∧ Disjoint Q (F.comap (A.back 1)).union ∧ Q ⊆ U ∧
      ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y ∈ Q, ∃ γ : Path x y,
        (∀ t, γ t ∈ U) ∧ crossing ((F.comap (A.back 1)).isCut i) γ = e * N ∧
        ∀ j, j ≠ i → crossing ((F.comap (A.back 1)).isCut j) γ = 0 := by
  classical
  let sgn : Bool → ℝ := fun s => if s then 1 else -1
  suffices h : ∀ s : Finset (ι × Bool),
      ∃ (O : Set M) (A : AmbientIsotopy I O) (Q : Set M), IsOpen O ∧ C ⊆ O ∧ Q.Finite ∧
        Disjoint Q C ∧ Disjoint Q (F.comap (A.back 1)).union ∧ Q ⊆ U ∧
        ∀ k ∈ s, ∃ y ∈ Q, ∃ γ : Path x y, (∀ t, γ t ∈ U) ∧
          crossing ((F.comap (A.back 1)).isCut k.1) γ = sgn k.2 * N ∧
          ∀ j, j ≠ k.1 → crossing ((F.comap (A.back 1)).isCut j) γ = 0 by
    obtain ⟨O, A, Q, hO, hCO, hQ, hQC, hQF, hQU, h⟩ := h Finset.univ
    refine ⟨O, A, Q, hO, hCO, hQ, hQC, hQF, hQU, fun i e he => ?_⟩
    rcases he with rfl | rfl
    · simpa [sgn] using h (i, true) (Finset.mem_univ _)
    · simpa [sgn] using h (i, false) (Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨univ, AmbientIsotopy.refl, ∅, isOpen_univ, subset_univ C, finite_empty, by simp,
      by simp, by simp, by simp⟩
  | insert k s _ ih =>
    obtain ⟨O, A, Q, hO, hCO, hQ, hQC, hQF, hQU, hw⟩ := ih
    set F' := F.comap (A.back 1) with hF'
    have hfix : ∀ z ∈ C, A.back 1 z = z := fun z hz => A.back_eq_self 1 (hCO hz)
    have hmem : ∀ z ∈ C, ∀ j, z ∈ F'.curve j ↔ z ∈ F.curve j := fun z hz j => by
      show A.back 1 z ∈ F.curve j ↔ _
      rw [hfix z hz]
    have hmemu : ∀ z ∈ C, z ∈ F'.union ↔ z ∈ F.union := fun z hz => by
      simp only [CutFamily.mem_union, hmem z hz]
    -- the moved cuts and the tips
    have hpre : A.back 1 ⁻¹' C = C := by
      ext z
      refine ⟨fun hz => ?_, fun hz => by rwa [mem_preimage, hfix z hz]⟩
      have h1 := (A.back 1).injective (hfix _ hz)
      rw [mem_preimage, h1] at hz
      exact hz
    have himg : (C ∪ F'.union)ᶜ = A.back 1 ⁻¹' (C ∪ F.union)ᶜ := by
      rw [preimage_compl, preimage_union, ← F.union_comap, hpre]
    have hF'c : IsPreconnected (C ∪ F'.union)ᶜ := by
      rw [himg, Homeomorph.isPreconnected_preimage]
      exact hF
    have hC' : IsClosed (C ∪ Q) := hC.union hQ.isClosed
    have hset : (C ∪ Q ∪ F'.union)ᶜ = (C ∪ F'.union)ᶜ \ Q := by
      rw [union_right_comm, compl_union, sdiff_eq]
    have hcut' : ∀ i, (F'.curve i \ (C ∪ Q)).Nonempty := fun i => by
      obtain ⟨z, hz, hzC⟩ := hcut i
      have hz' : A.map 1 z ∈ F'.curve i := by
        show A.back 1 (A.map 1 z) ∈ F.curve i
        rwa [A.back_one_map]
      refine ⟨A.map 1 z, hz', fun h => h.elim (fun h => hzC ?_) fun h =>
        disjoint_left.1 hQF h (F'.mem_union.2 ⟨i, hz'⟩)⟩
      have h1 := hfix _ h
      rw [A.back_one_map] at h1
      exact h1 ▸ h
    have hpath : IsPathConnected (C ∪ Q ∪ F'.union)ᶜ := by
      rw [← (hC'.union F'.isClosed_union).isOpen_compl.isConnected_iff_isPathConnected]
      refine ⟨?_, ?_⟩
      · obtain ⟨z, hz, hzC⟩ := hcut' k.1
        obtain ⟨y, hy, hyF⟩ := F'.dense_compl_union.exists_mem_open hC'.isOpen_compl ⟨z, hzC⟩
        exact ⟨y, fun h => h.elim hyF hy⟩
      · rw [hset]
        exact Manifold.isPreconnected_diff_finite (I := I) hE
          (hC.union F'.isClosed_union).isOpen_compl hF'c
          (fun _ _ => BoundarylessManifold.isInteriorPoint (I := I)) hQ
    have hx' : ∃ p ∈ closure (C ∪ Q)ᶜ, JoinedIn (U ∩ ((C ∪ Q) \ F'.union)) x p := by
      obtain ⟨p, hp, hxp⟩ := hx
      refine ⟨p, ?_, hxp.mono fun z hz => ⟨hz.1, Or.inl hz.2.1, fun h =>
        hz.2.2 ((hmemu z hz.2.1).1 h)⟩⟩
      rw [compl_union, inter_comm]
      exact hQ.isClosed.isOpen_compl.inter_closure
        ⟨fun h => disjoint_left.1 hQC h hxp.target_mem.2.1, hp⟩
    have hsgn : sgn k.2 = 1 ∨ sgn k.2 = -1 := by cases k.2 <;> simp [sgn]
    obtain ⟨O', D, q, hO', hCO', hqC, hqF, hqU, γ, hγU, hγi, hγj⟩ :=
      exists_windingFinger_off (I := I) F' hC' hpath hU hx' (hcut' k.1) hsgn N
    obtain ⟨B, hB⟩ := (A.restrict (inter_subset_left (t := O'))).exists_trans subset_rfl
      (D.restrict (inter_subset_right (s := O)))
    have hfun : ∀ j, (F.comap (B.back 1)).cut j = (F'.comap (D.back 1)).cut j :=
      fun j => funext fun z => congrArg (F.cut j) (hB z).2
    have hunion : (F.comap (B.back 1)).union = D.back 1 ⁻¹' F'.union := by
      ext z
      rw [F.union_comap, hF', F.union_comap, mem_preimage, mem_preimage, mem_preimage]
      exact iff_of_eq (congrArg (· ∈ F.union) (hB z).2)
    refine ⟨O ∩ O', B, insert q Q, hO.inter hO',
      subset_inter hCO (subset_union_left.trans hCO'), hQ.insert q,
      disjoint_left.2 fun z hz hzC => ?_, disjoint_left.2 fun z hz hzF => ?_,
      insert_subset hqU hQU, fun k' hk' => ?_⟩
    · rcases hz with rfl | hz
      · exact hqC (Or.inl hzC)
      · exact disjoint_left.1 hQC hz hzC
    · rw [hunion, mem_preimage] at hzF
      rcases hz with rfl | hz
      · exact hqF hzF
      · rw [D.back_eq_self 1 (hCO' (Or.inr hz))] at hzF
        exact disjoint_left.1 hQF hz hzF
    · rcases Finset.mem_insert.1 hk' with rfl | hk'
      · refine ⟨q, mem_insert _ _, γ, hγU, ?_, fun j hj => ?_⟩
        · rw [crossing_congr _ ((F'.comap (D.back 1)).isCut k'.1) (hfun _) γ]
          exact hγi
        · rw [crossing_congr _ ((F'.comap (D.back 1)).isCut j) (hfun _) γ]
          exact hγj j hj
      · obtain ⟨y, hy, γ', hγ', h1, h2⟩ := hw k' hk'
        have hxC : x ∈ C := by
          obtain ⟨p, -, hxp⟩ := hx
          exact hxp.source_mem.2.1
        have hkeep : ∀ j, crossing ((F.comap (B.back 1)).isCut j) γ' =
            crossing (F'.isCut j) γ' := fun j => by
          refine (crossing_congr ((F.comap (B.back 1)).isCut j)
            ((F'.comap (D.back 1)).isCut j) (hfun j) γ').trans ?_
          exact crossing_comp_eq_self (e := D.back) D.continuous_back D.back_zero
            (F'.isCut j) (fun t => D.back_eq_self t (hCO' (Or.inl hxC)))
            (fun t => D.back_eq_self t (hCO' (Or.inr hy))) γ'
        exact ⟨y, mem_insert_of_mem _ hy, γ', hγ', (hkeep _).trans h1,
          fun j hj => (hkeep j).trans (h2 j hj)⟩

end FloerAnalysis.Isotopy
