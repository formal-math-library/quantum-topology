import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Bridge.Proofs.Surface.CutSystem.Resolution
import Canon.Bridge.Proofs.Surface.CutSystem.Steps

/-!
# Chains of dual cut systems

Two cut systems are dual when each curve of one crosses one curve of the other once and misses
the rest.  Every maximal cut system has a dual one, and any two maximal cut systems are the ends
of a chain in which neighbours are dual: two systems which differ by a simple move have a common
dual, a replacement of a curve by a disjoint one is two simple moves, and an isotopy is cut into
short ones, each of which passes through parallel curves in bands.  Only the connectedness of the
graph of smooth cut systems is used, not the complex of isotopy classes.

## Main definitions

* `FurtherProofs.GradingAgreement.IsDualVertex x y`: the vertices are dual after a renumbering.

## Main results

* `FurtherProofs.DInvariant.GradingAgreement.exists_dual_vertex`: every vertex has a dual vertex.
* `FurtherProofs.DInvariant.GradingAgreement.reflTransGen_isDualVertex`: dual vertices join all
  vertices. -/

noncomputable section

open Set Function Filter Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.GradingAgreement

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- A curve has parallels in a given open set, off the curve, which are transverse to given curves
and cross others as the curve does. -/
theorem exists_parallel (o : ManifoldOrientation (𝓡 2) F) {V : Set F} (hV : IsOpen V)
    {c : SimpleClosedCurve (𝓡 2) F} (hc : c.range ⊆ V) {ι : Type*} [Finite ι]
    {g : ι → SimpleClosedCurve (𝓡 2) F} (hg : ∀ i, c.IsTransverse (g i)) :
    ∃ c' : SimpleClosedCurve (𝓡 2) F, c'.range ⊆ V ∧ Disjoint c.range c'.range ∧
      ∀ i, c'.IsTransverse (g i) ∧
        (c'.range ∩ (g i).range).ncard = (c.range ∩ (g i).range).ncard := by
  obtain ⟨f, hf, rfl, hfV⟩ := exists_annularBand_subset o hV hc
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun i => hf.eventually_ncard_eq o (hg i))
  refine ⟨hf.parallel (δ / 2), range_subset_iff.2 fun t => hfV ⟨(t, δ / 2), rfl⟩,
    hf.disjoint_parallel (half_pos hδ).ne, fun i => hev ?_ i⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-- The room for one curve of a vertex: the points on none of the other curves. -/
def room (x : CutVertex n F) (i : Fin n) : Set F := {p | ∀ k, k ≠ i → p ∉ (x.curve k).range}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The room in terms of a union. -/
theorem room_eq (x : CutVertex n F) (i : Fin n) :
    room x i = (⋃ k ∈ {k | k ≠ i}, (x.curve k).range)ᶜ := by
  ext p
  simp [room]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The room is open. -/
theorem isOpen_room (x : CutVertex n F) (i : Fin n) : IsOpen (room x i) := by
  rw [room_eq]
  exact ((toFinite _).isClosed_biUnion fun k _ =>
    (x.curve k).isCompact_range.isClosed).isOpen_compl

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The curve lies in its room. -/
theorem range_subset_room (x : CutVertex n F) (i : Fin n) : (x.curve i).range ⊆ room x i :=
  fun _ hp _ hk hq => disjoint_left.1 (x.isCutSystem.1 hk) hq hp

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The room less the curve is the complement of the vertex. -/
theorem room_diff_curve (x : CutVertex n F) (i : Fin n) :
    room x i \ (x.curve i).range = (⋃ k, (x.curve k).range)ᶜ := by
  ext p
  simp only [room, Set.mem_sdiff, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
  exact ⟨fun h k => (eq_or_ne k i).elim (fun e => e ▸ h.2) (h.1 k), fun h => ⟨fun k _ => h k, h i⟩⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The room less the curve is connected. -/
theorem isPreconnected_room_diff (x : CutVertex n F) (i : Fin n) :
    IsPreconnected (room x i \ (x.curve i).range) :=
  room_diff_curve x i ▸ x.isCutSystem.2.isPreconnected

/-- A curve in the room which does not cut it can take the place. -/
theorem exists_update (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (i : Fin n)
    {d : SimpleClosedCurve (𝓡 2) F} (hd : d.range ⊆ room x i)
    (hpre : IsPreconnected (room x i \ d.range)) :
    ∃ z : CutVertex n F, z.curve i = d ∧ ∀ k, k ≠ i → z.curve k = x.curve k := by
  let e : Fin 1 ≃ {j : Fin n // j ∉ {j | j ≠ i}} :=
    ⟨fun _ => ⟨i, fun h => h rfl⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun j => Subtype.ext (not_not.1 j.2).symm⟩
  obtain ⟨z, hk, hi⟩ := CutVertex.exists_eq_of_isSystemIn o x {j | j ≠ i} e (w := fun _ => d)
    (room_eq x i ▸ ⟨fun _ => hd, fun k l h => absurd (Subsingleton.elim k l) h,
      by rwa [iUnion_const]⟩)
  exact ⟨z, hi 0, hk⟩

/-- A curve in the room which misses the old one and does not cut the room has a dual in common
with the old one, and this dual can take the place. -/
theorem exists_detour (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) {i : Fin n}
    {b : SimpleClosedCurve (𝓡 2) F} (hb : b.range ⊆ room x i)
    (hab : Disjoint (x.curve i).range b.range) (hpre : IsPreconnected (room x i \ b.range)) :
    ∃ z : CutVertex n F, (z.curve i).MeetsOnce (x.curve i) ∧ (z.curve i).MeetsOnce b ∧
      ∀ k, k ≠ i → z.curve k = x.curve k := by
  have hO := isOpen_room x i
  have ha := range_subset_room x i
  obtain ⟨e, he, hae, hae1⟩ := exists_dual o hO ha (isPreconnected_room_diff x i)
  obtain ⟨d, hd, hda, hda1, hdb, hdb1⟩ := exists_meetsOnce_both o hO hO Subset.rfl ha he hae.symm
    (by rw [inter_comm, hae1]) b hb hab hpre (by
      rw [Set.sdiff_sdiff_comm, room_diff_curve]
      exact x.maximal b fun k => (eq_or_ne k i).elim (fun e => e ▸ hab)
        fun hk => disjoint_right.2 fun _ hp => hb hp k hk)
  obtain ⟨z, hz, hk⟩ := exists_update o x i hd (isPreconnected_diff_of_odd o hO
    (room_eq x i ▸ x.isCutSystem.isPreconnected_compl _) hd ha hda (hda1 ▸ odd_one))
  exact ⟨z, hz ▸ ⟨hda, hda1⟩, hz ▸ ⟨hdb, hdb1⟩, hk⟩

/-- Each curve crosses its partner once and misses the others. -/
structure IsDualCurves (x y : Fin n → SimpleClosedCurve (𝓡 2) F) : Prop where
  /-- Curves with different numbers are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (x i).range (y j).range
  /-- Partners cross once. -/
  meetsOnce : ∀ i, (x i).MeetsOnce (y i)

/-- The curves of two vertices are dual after a renumbering. -/
def IsDualVertex (x y : CutVertex n F) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsDualCurves x.curve fun i => y.curve (σ i)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Duality of curves is symmetric. -/
theorem IsDualCurves.symm {x y : Fin n → SimpleClosedCurve (𝓡 2) F} (h : IsDualCurves x y) :
    IsDualCurves y x :=
  ⟨fun i j hij => (h.disjoint j i hij.symm).symm, fun i => (h.meetsOnce i).symm⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Duality of curves is kept by a common renumbering. -/
theorem IsDualCurves.comp {x y : Fin n → SimpleClosedCurve (𝓡 2) F} (h : IsDualCurves x y)
    (σ : Equiv.Perm (Fin n)) : IsDualCurves (fun i => x (σ i)) fun i => y (σ i) :=
  ⟨fun _ _ hij => h.disjoint _ _ (σ.injective.ne hij), fun _ => h.meetsOnce _⟩

/-- Duality depends only on the points of the curves. -/
theorem IsDualCurves.of_range_eq {x x' y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : IsDualCurves x y) (hx : ∀ i, (x i).range = (x' i).range) : IsDualCurves x' y :=
  ⟨fun i j hij => hx i ▸ h.disjoint i j hij, fun i => (h.meetsOnce i).of_range_eq (hx i)⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Duality of vertices is symmetric. -/
theorem IsDualVertex.symm {x y : CutVertex n F} (h : IsDualVertex x y) : IsDualVertex y x := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, by simpa using (hσ.comp σ.symm).symm⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Chains of dual vertices can be run backwards. -/
theorem reflTransGen_isDualVertex_symm {x y : CutVertex n F}
    (h : Relation.ReflTransGen IsDualVertex x y) : Relation.ReflTransGen IsDualVertex y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single hs.symm).trans ih

/-- Disjoint curves which with the curves of a vertex leave a connected set make a vertex. -/
theorem exists_cutVertex_of_union (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    {c : Fin n → SimpleClosedCurve (𝓡 2) F} (hd : ∀ i j, i ≠ j → Disjoint (c i).range (c j).range)
    (h : IsPreconnected ((⋃ i, (x.curve i).range)ᶜ \ ⋃ i, (c i).range)) :
    ∃ z : CutVertex n F, z.curve = c := by
  let e : Fin n ≃ {i : Fin n // i ∉ (∅ : Set (Fin n))} :=
    (Equiv.subtypeUnivEquiv fun i => notMem_empty i).symm
  have hpre : IsPreconnected (univ \ ⋃ i, (c i).range) := by
    have hu : (⋃ k, (Sum.elim x.curve c k).range) =
        (⋃ i, (x.curve i).range) ∪ ⋃ i, (c i).range := iUnion_sum
    refine isPreconnected_diff_of_subset_curves isOpen_univ (Sum.elim x.curve c) ?_
      (hu ▸ subset_union_right)
    rwa [hu, ← Set.sdiff_sdiff, ← compl_eq_univ_sdiff]
  obtain ⟨z, -, hz⟩ := CutVertex.exists_eq_of_isSystemIn o x ∅ e (w := c)
    ⟨fun _ => by simp, fun i j hij => hd i j hij, by simpa using hpre⟩
  exact ⟨z, funext hz⟩

/-- Curves in an open set which they do not cut have disjoint duals there, which with them do
not cut it. -/
theorem exists_duals (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (s : Finset (Fin n)) :
    ∀ {U : Set F}, IsOpen U → (∀ i ∈ s, (x.curve i).range ⊆ U) →
      IsPreconnected (U \ ⋃ i ∈ s, (x.curve i).range) →
      ∃ d : Fin n → SimpleClosedCurve (𝓡 2) F, (∀ i ∈ s, (d i).range ⊆ U) ∧
        (∀ i ∈ s, (x.curve i).MeetsOnce (d i)) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (x.curve i).range (d j).range ∧
          Disjoint (d i).range (d j).range) ∧
        IsPreconnected ((U \ ⋃ i ∈ s, (x.curve i).range) \ ⋃ i ∈ s, (d i).range) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun {U} _ _ h => ⟨x.curve, by simp, by simp, by simp, by simpa using h⟩
  | @insert a s has ih =>
    intro U hU hsub hpre
    simp only [Finset.forall_mem_insert] at hsub
    set W := U \ ⋃ i ∈ s, (x.curve i).range
    have hW : IsOpen W :=
      hU.sdiff (s.finite_toSet.isClosed_biUnion fun i _ => (x.curve i).isCompact_range.isClosed)
    have haW : (x.curve a).range ⊆ W := subset_sdiff.2 ⟨hsub.1, disjoint_iUnion₂_right.2
      fun i hi => x.isCutSystem.1 fun e => has (e ▸ hi)⟩
    have hWa : IsPreconnected (W \ (x.curve a).range) := by
      rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff] at hpre
      exact hpre
    obtain ⟨d₀, hd₀, ht, h1⟩ := exists_dual o hW haW hWa
    obtain ⟨hd₀U, hd₀x⟩ := subset_sdiff.1 hd₀
    rw [disjoint_iUnion₂_right] at hd₀x
    have hrest : ((U \ (x.curve a).range) \ d₀.range) \ ⋃ i ∈ s, (x.curve i).range =
        (W \ (x.curve a).range) \ d₀.range := by
      ext p
      simp only [W, Set.mem_sdiff]
      tauto
    obtain ⟨d, hdU, hdx, hdd, hdpre⟩ := ih (U := (U \ (x.curve a).range) \ d₀.range)
      ((hU.sdiff (x.curve a).isCompact_range.isClosed).sdiff d₀.isCompact_range.isClosed)
      (fun i hi => subset_sdiff.2 ⟨subset_sdiff.2 ⟨hsub.2 i hi,
        x.isCutSystem.1 fun e => has (e ▸ hi)⟩, (hd₀x i hi).symm⟩)
      (hrest ▸ isPreconnected_diff_diff_of_meetsOnce o hW haW hd₀ ht h1 hWa)
    have hne : ∀ i ∈ s, i ≠ a := fun i hi e => has (e ▸ hi)
    refine ⟨Function.update d a d₀, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.forall_mem_insert, Function.update_self]
      exact ⟨hd₀U, fun i hi => by
        rw [Function.update_of_ne (hne i hi)]
        exact (hdU i hi).trans (sdiff_subset.trans sdiff_subset)⟩
    · simp only [Finset.forall_mem_insert, Function.update_self]
      exact ⟨⟨ht, h1⟩, fun i hi => by rw [Function.update_of_ne (hne i hi)]; exact hdx i hi⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with rfl | hi' <;>
        rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact absurd rfl hij
      · rw [Function.update_self, Function.update_of_ne hij.symm]
        obtain ⟨h₁, h₂⟩ := subset_sdiff.1 (hdU j hj')
        exact ⟨(subset_sdiff.1 h₁).2.symm, h₂.symm⟩
      · rw [Function.update_self, Function.update_of_ne hij]
        obtain ⟨-, h₂⟩ := subset_sdiff.1 (hdU i hi')
        exact ⟨(hd₀x i hi').symm, h₂⟩
      · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
        exact hdd i hi' j hj' hij
    · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, Function.update_self,
        show (⋃ i ∈ s, (Function.update d a d₀ i).range) = ⋃ i ∈ s, (d i).range from
          iUnion₂_congr fun i hi => by rw [Function.update_of_ne (hne i hi)]]
      convert hdpre using 1
      ext p
      simp only [Set.mem_sdiff, mem_union]
      tauto

/-- **Every vertex has a dual vertex.** -/
theorem exists_dual_vertex (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) :
    ∃ y : CutVertex n F, IsDualCurves x.curve y.curve := by
  obtain ⟨d, -, hd, hdd, hpre⟩ := exists_duals o x Finset.univ (U := univ) isOpen_univ
    (fun i _ => subset_univ _)
    (by simpa [← compl_eq_univ_sdiff] using x.isCutSystem.2.isPreconnected)
  obtain ⟨y, hy⟩ := exists_cutVertex_of_union o x
    (fun i j hij => (hdd i (Finset.mem_univ i) j (Finset.mem_univ j) hij).2)
    (by simpa [← compl_eq_univ_sdiff] using hpre)
  exact ⟨y, hy ▸ ⟨fun i j hij => (hdd i (Finset.mem_univ i) j (Finset.mem_univ j) hij).1,
    fun i => hd i (Finset.mem_univ i)⟩⟩

/-- **A common dual.**  Two vertices which differ by a simple step have a common dual vertex. -/
theorem exists_common_dual (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F} {i : Fin n}
    (h : CutVertex.IsSimpleStepAt i x y) :
    ∃ e : CutVertex n F, IsDualCurves x.curve e.curve ∧ IsDualCurves y.curve e.curve := by
  classical
  obtain ⟨hm, hk⟩ := h
  set a := x.curve i
  set b := y.curve i
  set s := Finset.univ.erase i
  have hs : ∀ {j}, j ∈ s ↔ j ≠ i := by simp [s]
  have hxb : ∀ j, j ≠ i → Disjoint (x.curve j).range b.range := fun j hj =>
    (hk j hj).symm ▸ y.isCutSystem.1 hj
  have hb : b.range ⊆ room x i := fun p hp j hj hpj => disjoint_left.1 (hxb j hj) hpj hp
  -- duals in the other places, off the two curves
  obtain ⟨d, hdU, hd, hdd, hpre⟩ := exists_duals o x s (U := (a.range ∪ b.range)ᶜ)
    (a.isCompact_range.isClosed.union b.isCompact_range.isClosed).isOpen_compl
    (fun j hj => subset_compl_iff_disjoint_right.2
      (disjoint_union_right.2 ⟨x.isCutSystem.1 (hs.1 hj), hxb j (hs.1 hj)⟩))
    (by
      convert isPreconnected_diff_diff_of_meetsOnce o (isOpen_room x i) (range_subset_room x i)
        hb hm.1 hm.2 (isPreconnected_room_diff x i) using 1
      ext p
      simp only [Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion, exists_prop,
        room, mem_ofPred_eq, hs, not_exists, not_and, a, b]
      tauto)
  set W := (⋃ j ∈ s, ((x.curve j).range ∪ (d j).range))ᶜ
  have hW : IsOpen W := (s.finite_toSet.isClosed_biUnion fun j _ =>
    (x.curve j).isCompact_range.isClosed.union (d j).isCompact_range.isClosed).isOpen_compl
  have hdab : ∀ j ∈ s, Disjoint (d j).range a.range ∧ Disjoint (d j).range b.range := fun j hj =>
    disjoint_union_right.1 (subset_compl_iff_disjoint_right.1 (hdU j hj))
  have haW : a.range ⊆ W := subset_compl_iff_disjoint_right.2 (disjoint_iUnion₂_right.2 fun j hj =>
    disjoint_union_right.2 ⟨x.isCutSystem.1 (hs.1 hj).symm, (hdab j hj).1.symm⟩)
  have hbW : b.range ⊆ W := subset_compl_iff_disjoint_right.2 (disjoint_iUnion₂_right.2 fun j hj =>
    disjoint_union_right.2 ⟨(hxb j (hs.1 hj)).symm, (hdab j hj).2.symm⟩)
  -- the sum of parallels of the two curves crosses both once
  obtain ⟨b₁, hb₁W, hbb₁, hb₁⟩ := exists_parallel o hW hbW (g := fun _ : Unit => a)
    fun _ => hm.1.symm
  have hb₁a : b₁.MeetsOnce a := ⟨(hb₁ ()).1, by rw [(hb₁ ()).2, inter_comm, hm.2]⟩
  obtain ⟨a₁, ha₁W, haa₁, ha₁⟩ := exists_parallel o hW haW
    (g := fun t : Bool => bif t then b₁ else b) (Bool.rec hm.1 hb₁a.1.symm)
  have hab₁ : b₁.MeetsOnce a₁ := SimpleClosedCurve.MeetsOnce.symm ⟨(ha₁ true).1, by
    rw [show (a₁.range ∩ b₁.range).ncard = (a.range ∩ b₁.range).ncard from (ha₁ true).2,
      inter_comm, hb₁a.2]⟩
  have ha₁b : a₁.MeetsOnce b := ⟨(ha₁ false).1, by
    rw [show (a₁.range ∩ b.range).ncard = (a.range ∩ b.range).ncard from (ha₁ false).2, hm.2]⟩
  obtain ⟨f, hfW, hfK, hft⟩ := exists_resolution o hW hb₁W ha₁W hab₁ (K := a.range ∪ b.range)
    (a.isCompact_range.isClosed.union b.isCompact_range.isClosed)
    (disjoint_union_right.2 ⟨haa₁.symm.mono_left inter_subset_right,
      hbb₁.symm.mono_left inter_subset_left⟩)
  have hres : ∀ C ⊆ a.range ∪ b.range,
      f.range ∩ C = b₁.range ∩ C ∪ a₁.range ∩ C := fun C hC => by
    have := congrArg (· ∩ C) hfK
    simpa only [inter_assoc, inter_eq_right.2 hC, union_inter_distrib_right] using this
  have hfa : a.MeetsOnce f := SimpleClosedCurve.MeetsOnce.symm
    ⟨hft a subset_union_left hb₁a.1 (SimpleClosedCurve.isTransverse_of_disjoint haa₁.symm), by
      rw [hres _ subset_union_left, haa₁.symm.inter_eq, union_empty, hb₁a.2]⟩
  have hfb : b.MeetsOnce f := SimpleClosedCurve.MeetsOnce.symm
    ⟨hft b subset_union_right (SimpleClosedCurve.isTransverse_of_disjoint hbb₁.symm) ha₁b.1, by
      rw [hres _ subset_union_right, hbb₁.symm.inter_eq, empty_union, ha₁b.2]⟩
  have hfoff : ∀ j ∈ s, Disjoint f.range (x.curve j).range ∧ Disjoint f.range (d j).range :=
    fun j hj => disjoint_union_right.1
      (disjoint_iUnion₂_right.1 (subset_compl_iff_disjoint_right.1 hfW) j hj)
  -- the vertex of the duals and the sum
  set c := Function.update d i f
  have hci : c i = f := Function.update_self ..
  have hcj : ∀ j, j ≠ i → c j = d j := fun j hj => Function.update_of_ne hj ..
  have hWa : IsPreconnected (W \ a.range) := by
    have hWab : IsPreconnected ((W \ a.range) \ ⋃ _ : Unit, b.range) := by
      convert hpre using 1
      ext p
      simp only [W, iUnion_const, Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion,
        exists_prop, not_exists, not_and, not_or]
      exact ⟨fun ⟨⟨hxd, ha'⟩, hb'⟩ =>
          ⟨⟨⟨ha', hb'⟩, fun j hj => (hxd j hj).1⟩, fun j hj => (hxd j hj).2⟩,
        fun ⟨⟨⟨ha', hb'⟩, hx'⟩, hd'⟩ => ⟨⟨fun j hj => ⟨hx' j hj, hd' j hj⟩, ha'⟩, hb'⟩⟩
    simpa using isPreconnected_diff_of_subset_curves (hW.sdiff a.isCompact_range.isClosed)
      (fun _ : Unit => b) hWab (empty_subset _)
  obtain ⟨e, he⟩ : ∃ e : CutVertex n F, e.curve = c := by
    refine exists_cutVertex_of_union o x (fun j k hjk => ?_) ?_
    · rcases eq_or_ne j i with rfl | hj
      · rw [hci, hcj k hjk.symm]
        exact (hfoff k (hs.2 hjk.symm)).2
      · rcases eq_or_ne k i with rfl | hk'
        · rw [hci, hcj j hj]
          exact (hfoff j (hs.2 hj)).2.symm
        · rw [hcj j hj, hcj k hk']
          exact (hdd j (hs.2 hj) k (hs.2 hk') hjk).2
    · convert isPreconnected_diff_diff_of_meetsOnce o hW haW hfW hfa.1 hfa.2 hWa using 1
      ext p
      simp only [W, Set.mem_sdiff, mem_compl_iff, mem_iUnion, mem_union, exists_prop, not_exists,
        not_and, not_or, hs]
      constructor
      · rintro ⟨hx, hc⟩
        exact ⟨⟨fun j hj => ⟨hx j, hcj j hj ▸ hc j⟩, hx i⟩, hci ▸ hc i⟩
      · rintro ⟨⟨hW', ha'⟩, hf'⟩
        constructor <;> intro j <;> rcases eq_or_ne j i with rfl | hj
        exacts [ha', (hW' j hj).1, hci ▸ hf', hcj j hj ▸ (hW' j hj).2]
  refine ⟨e, ?_, ?_⟩ <;> rw [he] <;> constructor
  · intro j k hjk
    rcases eq_or_ne k i with rfl | hk'
    · rw [hci]
      exact (hfoff j (hs.2 hjk)).1.symm
    · rw [hcj k hk']
      rcases eq_or_ne j i with rfl | hj
      exacts [(hdab k (hs.2 hk')).1.symm, (hdd j (hs.2 hj) k (hs.2 hk') hjk).1]
  · intro j
    rcases eq_or_ne j i with rfl | hj
    exacts [hci ▸ hfa, hcj j hj ▸ hd j (hs.2 hj)]
  · intro j k hjk
    rcases eq_or_ne j i with rfl | hj
    · rw [hcj k hjk.symm]
      exact (hdab k (hs.2 hjk.symm)).2.symm
    · rw [← hk j hj]
      rcases eq_or_ne k i with rfl | hk'
      · rw [hci]
        exact (hfoff j (hs.2 hj)).1.symm
      · rw [hcj k hk']
        exact (hdd j (hs.2 hj) k (hs.2 hk') hjk).1
  · intro j
    rcases eq_or_ne j i with rfl | hj
    exacts [hci ▸ hfb, hcj j hj ▸ (hd j (hs.2 hj)).of_range_eq (hk j hj)]

/-- Vertices with the same curves, renumbered, are joined by dual vertices. -/
theorem reflTransGen_of_range_eq (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    (τ : Equiv.Perm (Fin n)) (h : ∀ i, (x.curve i).range = (y.curve (τ i)).range) :
    Relation.ReflTransGen IsDualVertex x y := by
  obtain ⟨d, hd⟩ := exists_dual_vertex o x
  exact (Relation.ReflTransGen.single ⟨1, hd⟩).tail ⟨τ, (hd.of_range_eq h).symm⟩

/-- Vertices which differ by a simple step are joined by dual vertices. -/
theorem reflTransGen_of_isSimpleStepAt (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    {i : Fin n} (h : CutVertex.IsSimpleStepAt i x y) :
    Relation.ReflTransGen IsDualVertex x y :=
  let ⟨_, hx, hy⟩ := exists_common_dual o h
  (Relation.ReflTransGen.single ⟨1, hx⟩).tail ⟨1, hy.symm⟩

/-- Vertices which differ by a disjoint step are joined by dual vertices. -/
theorem reflTransGen_of_isDisjointStepAt (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    {i : Fin n} (h : CutVertex.IsDisjointStepAt i x y) :
    Relation.ReflTransGen IsDualVertex x y := by
  have hr : room y i = room x i := by
    ext p
    exact forall₂_congr fun k hk => by rw [h.2 k hk]
  obtain ⟨z, hza, hzb, hk⟩ := exists_detour o x (hr ▸ range_subset_room y i) h.1
    (hr ▸ isPreconnected_room_diff y i)
  exact (reflTransGen_of_isSimpleStepAt o (i := i) ⟨hza.symm, fun k hki => by
    rw [hk k hki]⟩).trans (reflTransGen_of_isSimpleStepAt o (i := i) ⟨hzb, fun k hki => by
    rw [hk k hki, h.2 k hki]⟩)

/-- A move of one curve within a band about it, to a curve near its core, is a chain of dual
vertices. -/
theorem reflTransGen_map_of_band (o : ManifoldOrientation (𝓡 2) F) (v : CutVertex n F) (i : Fin n)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (hcore : (v.curve i).range = (he.parallel 0).range)
    {U : Set F} (hU : IsOpen U) (heU : range e ⊆ U)
    (hoff : ∀ j, j ≠ i → Disjoint U (v.curve j).range) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hfix : ∀ p ∉ U, φ p = p)
    (hnear : φ '' (v.curve i).range ⊆ e '' (univ ×ˢ Ioo (-(1 / 2)) (1 / 2))) :
    Relation.ReflTransGen IsDualVertex v (v.map φ) := by
  obtain ⟨q, hq, hmove⟩ := exists_isIsotopicToIdIn_parallel o hU he heU 0 (3 / 4)
  obtain ⟨ψ, rfl⟩ := hq.exists_diffeomorph
  have hkeep : ∀ (χ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F), (∀ p ∉ U, χ p = p) → ∀ j, j ≠ i →
      χ '' (v.curve j).range = (v.curve j).range := fun χ hχ j hj =>
    (image_congr fun p hp => hχ p (disjoint_right.1 (hoff j hj) hp)).trans (image_id' _)
  have hψfix : ∀ p ∉ U, ψ p = p := fun p hp => hq.apply_of_notMem hp
  have hψi : ψ '' (v.curve i).range = (he.parallel (3 / 4)).range := by
    rw [hcore, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hmove)
  have hfar : Disjoint (φ '' (v.curve i).range) (he.parallel (3 / 4)).range := by
    refine disjoint_left.2 fun p hp => ?_
    rintro ⟨t, rfl⟩
    obtain ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩ := hnear hp
    have := (he.injective_mod (u, s) (t, 3 / 4) hus).1
    simp only at this
    linarith [hs.2]
  have h1 : CutVertex.IsDisjointStepAt i v (v.map ψ) := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [CutVertex.range_map_curve, hψi, hcore]
      exact he.disjoint_parallel (by norm_num)
    · rw [CutVertex.range_map_curve, hkeep ψ hψfix j hj]
  have h2 : CutVertex.IsDisjointStepAt i (v.map ψ) (v.map φ) := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [CutVertex.range_map_curve, CutVertex.range_map_curve, hψi]
      exact hfar.symm
    · rw [CutVertex.range_map_curve, CutVertex.range_map_curve, hkeep ψ hψfix j hj,
        hkeep φ hfix j hj]
  exact (reflTransGen_of_isDisjointStepAt o h1).trans (reflTransGen_of_isDisjointStepAt o h2)

omit [IsManifold (𝓡 2) ∞ F] in
/-- The curves of a vertex have pairwise disjoint neighbourhoods. -/
theorem exists_nhds_curves (z : CutVertex n F) :
    ∃ U : Fin n → Set F, (∀ i, IsOpen (U i)) ∧ (∀ i, (z.curve i).range ⊆ U i) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  have h : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, SeparatedNhds (z.curve p.1.1).range
      (z.curve p.1.2).range := fun p => SeparatedNhds.of_isCompact_isCompact
    (z.curve p.1.1).isCompact_range (z.curve p.1.2).isCompact_range (z.isCutSystem.1 p.2)
  choose A B hA hB hzA hzB hAB using h
  refine ⟨fun i => ⋂ j : {j : Fin n // i ≠ j},
      (A ⟨(i, j.1), j.2⟩ ∩ B ⟨(j.1, i), j.2.symm⟩),
    fun i => isOpen_iInter_of_finite fun j => (hA _).inter (hB _),
    fun i => subset_iInter fun j => subset_inter (hzA ⟨(i, j.1), j.2⟩) (hzB ⟨(j.1, i), j.2.symm⟩),
    fun i j hij => ?_⟩
  exact (hAB ⟨(i, j), hij⟩).mono ((iInter_subset _ ⟨j, hij⟩).trans inter_subset_left)
    ((iInter_subset _ ⟨i, hij.symm⟩).trans inter_subset_right)

/-- Near stages of an isotopy give joined vertices. -/
theorem eventually_reflTransGen_map (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    {Φ : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => Φ p.1 p.2) (a : ℝ) :
    ∀ᶠ b in 𝓝 a, Relation.ReflTransGen IsDualVertex (x.map (Φ a)) (x.map (Φ b)) := by
  classical
  obtain ⟨U, hU, hzU, hUU⟩ := exists_nhds_curves (x.map (Φ a))
  choose e he hcore heU using fun i => exists_annularBand_subset o (hU i) (hzU i)
  set O : Fin n → Set F := fun i => e i '' (univ ×ˢ Ioo (-(1 / 2)) (1 / 2))
  set G : Fin n → ℝ × ℝ → F := fun i p => Φ p.1 (x.curve i p.2)
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (G i) := fun i => hΦ.comp
    (contDiff_fst.contMDiff.prodMk ((x.curve i).contMDiff_toFun.comp contDiff_snd.contMDiff))
  have hmid : ∀ i t, G i (a, t) = e i (t, 0) := fun i t =>
    (congrArg (fun γ : SimpleClosedCurve (𝓡 2) F => γ t) (hcore i)).symm
  have hev₁ : ∀ i, ∀ᶠ b in 𝓝 a, ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, (∀ p ∉ range (e i), φ p = p) ∧
      ∀ t, φ (G i (a, t)) = G i (b, t) := fun i =>
    ((he i).eventually_exists_isotopy finrank_euclideanSpace_fin (hG i)
      (fun u t => congrArg (Φ u) ((x.curve i).periodic t)) (hmid i)).mono fun b ⟨_, hh, hht, _⟩ => by
        obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
        exact ⟨φ, fun p hp => hh.apply_of_notMem hp, hht⟩
  have hOo : ∀ i, IsOpen (O i) := fun i =>
    (he i).isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hev₂ : ∀ i, ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc (0 : ℝ) 1, G i (b, t) ∈ O i := fun i =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      ((hOo i).preimage (hG i).continuous).mem_nhds
        ⟨(t, 0), ⟨trivial, by norm_num⟩, (hmid i t).symm⟩
  filter_upwards [eventually_all.2 hev₁, eventually_all.2 hev₂] with b hb hbO
  choose φ hfix hmove using hb
  have hin : ∀ i t, G i (b, t) ∈ O i := fun i t => by
    obtain ⟨s, hs, hst⟩ :=
      (show Periodic (fun t => G i (b, t)) 1 from fun t =>
        congrArg (Φ b) ((x.curve i).periodic t)).exists_mem_Ico₀ one_pos t
    exact hst.symm ▸ hbO i s ⟨hs.1, hs.2.le⟩
  have hGr : ∀ i c, Φ c '' (x.curve i).range = range fun t => G i (c, t) := fun i c =>
    (range_comp (Φ c) (x.curve i).toFun).symm
  have hO : ∀ i, Φ b '' (x.curve i).range ⊆ O i := fun i =>
    hGr i b ▸ range_subset_iff.2 (hin i)
  have hOU : ∀ i, O i ⊆ U i := fun i => (image_subset_range _ _).trans (heU i)
  suffices key : ∀ s : Finset (Fin n), ∃ v : CutVertex n F,
      (∀ i, (v.curve i).range = if i ∈ s then Φ b '' (x.curve i).range
        else Φ a '' (x.curve i).range) ∧
      Relation.ReflTransGen IsDualVertex (x.map (Φ a)) v by
    obtain ⟨v, hv, hj⟩ := key Finset.univ
    exact hj.trans (reflTransGen_of_range_eq o 1 fun i => by
      simpa using hv i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x.map (Φ a), by simp, .refl⟩
  | @insert i s his ih =>
    obtain ⟨v, hv, hj⟩ := ih
    have hvi : (v.curve i).range = Φ a '' (x.curve i).range := by rw [hv, if_neg his]
    have hsub : ∀ j, (v.curve j).range ⊆ U j := fun j => by
      rw [hv]
      split_ifs
      exacts [(hO j).trans (hOU j), (CutVertex.range_map_curve x (Φ a) j) ▸ hzU j]
    have hfix' : ∀ p ∉ U i, φ i p = p := fun p hp => hfix i p fun hr => hp (heU i hr)
    have himg : φ i '' (v.curve i).range = Φ b '' (x.curve i).range := by
      rw [hvi, hGr, hGr, ← range_comp]
      exact congrArg range (funext (hmove i))
    refine ⟨v.map (φ i), fun j => ?_, hj.trans (reflTransGen_map_of_band o v i (he i) ?_ (hU i)
      (heU i) (fun j hji => ((hUU j i hji).mono_left (hsub j)).symm) hfix' (himg ▸ hO i))⟩
    · rw [CutVertex.range_map_curve]
      rcases eq_or_ne j i with rfl | hji
      · rw [himg, if_pos (Finset.mem_insert_self j s)]
      · rw [image_congr fun p hp => hfix' p fun h =>
          disjoint_left.1 (hUU j i hji) (hsub j hp) h, image_id', hv]
        simp [Finset.mem_insert, hji]
    · rw [hvi, hcore, CutVertex.range_map_curve]

/-- An isotopy and a renumbering join a vertex to its image. -/
theorem reflTransGen_of_isIsotopyStep (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    (h : x.IsIsotopyStep y) : Relation.ReflTransGen IsDualVertex x y := by
  obtain ⟨_, σ, ⟨Φ, hΦ, -, h0, rfl, -⟩, hσ⟩ := h
  have hstart : Relation.ReflTransGen IsDualVertex x (x.map (Φ 0)) :=
    reflTransGen_of_range_eq o 1 fun i => by simp [h0]
  refine (hstart.trans ?_).trans
    (reflTransGen_of_range_eq o σ fun i => (CutVertex.range_map_curve x (Φ 1) i).trans (hσ i))
  refine isPreconnected_Icc.induction₂'
    (fun a b => Relation.ReflTransGen IsDualVertex (x.map (Φ a)) (x.map (Φ b)))
    (fun a _ => ?_) (fun a b c _ _ _ h h' => h.trans h') (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_reflTransGen_map o x hΦ a)]
    with b hb
  exact ⟨hb, reflTransGen_isDualVertex_symm hb⟩

/-- Neighbours in the graph of vertices are joined by dual vertices. -/
theorem reflTransGen_of_isStep (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    (h : x.IsStep y) : Relation.ReflTransGen IsDualVertex x y := by
  rcases h with (h | ⟨i, σ, hd, hk⟩) | ⟨i, h⟩
  · exact reflTransGen_of_isIsotopyStep o h
  · obtain ⟨z, hz, -⟩ := CutVertex.exists_renumber y σ
    exact (reflTransGen_of_isDisjointStepAt o (i := i) (y := z)
      ⟨hz i ▸ hd, fun j hj => hz j ▸ hk j hj⟩).trans
      (reflTransGen_of_range_eq o σ fun j => by rw [hz])
  · exact reflTransGen_of_isSimpleStepAt o h

/-- **Chains of dual vertices.**  Any two vertices are the ends of a chain of dual vertices. -/
theorem reflTransGen_isDualVertex (o : ManifoldOrientation (𝓡 2) F) (x y : CutVertex n F) :
    Relation.ReflTransGen IsDualVertex x y := by
  obtain ⟨p, hp, hx, hy⟩ := CutVertex.exists_isPath o x y
  induction p generalizing x with
  | nil => simp at hx
  | cons a p ih =>
    obtain rfl : a = x := Option.some.inj hx
    cases p with
    | nil =>
      obtain rfl : a = y := Option.some.inj hy
      exact .refl
    | cons b p =>
      obtain ⟨hab, hbp⟩ := List.isChain_cons_cons.1 hp
      exact (reflTransGen_of_isStep o hab).trans (ih b hbp rfl (by simpa using hy))

end FurtherProofs.DInvariant.GradingAgreement

end
