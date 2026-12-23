/-
Minimal sets of a taut foliation contain leaves with holonomy.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAction
import Canon.Lemmas.FurtherProofs.GraphManifold.TautReturn
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.InvariantMeasure
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.Potential
import Canon.Lemmas.FurtherProofs.TautFoliation.MinimalSets
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Minimal sets of taut foliations

Let `K` be a minimal set of a taut foliation of a closed three-manifold with finite first homology.
The leaves of the universal cover over `K` form a minimal set of the action of the fundamental group
on the space of leaves.  They have no isolated points since no leaf is compact.  An invariant length
of intervals would give a non-trivial homomorphism from the fundamental group to the real numbers.
So some deck transformation has an attracting fixed point over `K`.

## Main definitions

* `leavesOver F x K`: the leaves of the universal cover over the set `K`.

## Main results

* `IsMinimalSet.hasAttractingPoint`
-/

open Set Filter Topology Topology.Pseudogroup FurtherProofs.GraphManifold
open scoped unitInterval

noncomputable section

namespace FurtherProofs.TautFoliation

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {x : Y} {K : Set Y}

/-! ### Leaves and paths -/

/-- The points of a leaf are joined by paths in the leaf. -/
theorem exists_leaf_path {a b : Y} (h : b ∈ leaf F a) : ∃ δ : Path a b, IsLeafMap F δ := by
  have h1 := eq_of_mem_leaf (D := fun w => pathComponent (Leafwise.of F w)) (fun φ hφ z hz => by
    filter_upwards [Leafwise.isOpen_iff.1 (IsClopen.pathComponent (Leafwise.of F z)).isOpen z
      (mem_pathComponent_self _) φ hφ hz] with w hw h
    exact pathComponent_congr (hw h)) h
  have h2 : Leafwise.of F b ∈ pathComponent (Leafwise.of F a) := h1 ▸ mem_pathComponent_self _
  obtain ⟨δ, hδ, -⟩ := Leafwise.exists_path_eq h2.somePath
  exact ⟨δ, hδ⟩

/-- A path in a leaf stays in the leaf. -/
theorem mem_leaf_of_path {a b : Y} {δ : Path a b} (hδ : IsLeafMap F δ) : b ∈ leaf F a := by
  have h : IsLocallyConstant fun t => leaf F (δ t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      obtain ⟨φ, hφ, ht⟩ := F.exists_mem_charts (δ t)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source ht)
      filter_upwards [hδ t φ hφ ht, δ.continuous.continuousAt.eventually
        ((φ.open_source.eventually_mem ht).and ((φ.continuousAt ht).eventually
          (Metric.ball_mem_nhds _ hr)))] with s h1 h2
      exact leaf_eq_of_mem (mem_leaf_of_mem_box hφ hball ht h2.1 (Metric.mem_ball_self hr) h2.2 h1)
  have h1 := h.apply_eq_of_preconnectedSpace 1 0
  rw [δ.source, δ.target] at h1
  exact h1 ▸ mem_leaf_self F b

/-- The leaves of the universal cover over the set `K`. -/
def leavesOver (F : CodimensionFoliation 3 1 Y) (x : Y) (K : Set Y) : Set (LeafSpace F x) :=
  {l | ∃ z : UniversalCover Y x, z.proj ∈ K ∧ LeafSpace.mk F z.2 = l}

open LeafSpace UniversalCover

/-- The leaves through two points over one point differ by a deck transformation. -/
theorem exists_smul_mk_eq {y : Y} (g h : Path.Homotopic.Quotient x y) :
    ∃ s : FundamentalGroup Y x, s • mk F g = mk F h := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  induction h using Path.Homotopic.Quotient.ind with | mk h =>
  refine ⟨.fromPath (.mk (g.trans h.symm)), congrArg (mk F) ?_⟩
  show Path.Homotopic.Quotient.trans (.mk (g.trans h.symm).symm) (.mk g) = .mk h
  rw [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

theorem IsMinimalSet.leaf_subset (hK : IsMinimalSet F K) {y : Y} (hy : y ∈ K) : leaf F y ⊆ K :=
  hK.closure_leaf y hy ▸ subset_closure

theorem mk_mem_leavesOver_iff (hK : IsMinimalSet F K) {z : UniversalCover Y x} :
    mk F z.2 ∈ leavesOver F x K ↔ z.proj ∈ K := by
  refine ⟨fun ⟨w, hw, h⟩ => ?_, fun h => ⟨z, h, rfl⟩⟩
  obtain ⟨δ, hδ, -⟩ := mk_eq_mk_iff.1 h
  exact hK.leaf_subset hw (mem_leaf_of_path hδ)

/-- The leaves over a closed union of leaves form a closed set. -/
theorem mem_leavesOver_of_forall [PathConnectedSpace Y] (hK : IsMinimalSet F K)
    {z : UniversalCover Y x}
    (h : ∀ W ∈ 𝓝 z, ∃ w ∈ W, mk F w.2 ∈ leavesOver F x K) : mk F z.2 ∈ leavesOver F x K := by
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  refine (mk_mem_leavesOver_iff hK).2 (hK.isClosed.closure_subset (mem_closure_iff_nhds.2
    fun W hW => ?_))
  obtain ⟨w, hw, hwK⟩ := h _ ((isCoveringMap_proj hsc).continuous.continuousAt hW)
  exact ⟨_, hw, (mk_mem_leavesOver_iff hK).1 hwK⟩

section

variable [PathConnectedSpace Y] [PartialOrder (LeafSpace F x)] [IsLeafOrder (LeafSpace F x)]

/-- Between two leaves of an upward path in the universal cover lie only leaves that it meets. -/
theorem exists_mk_eq_of_strictMono (hS : IsCoorientation F S)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) {B : ℝ → UniversalCover Y x}
    (hB : Continuous B) (hf : StrictMono fun r => mk F (B r).2) {a b : ℝ} {k : LeafSpace F x}
    (ha : mk F (B a).2 < k) (hb : k < mk F (B b).2) : ∃ r ∈ Ioo a b, mk F (B r).2 = k := by
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  suffices h : ∃ r, mk F (B r).2 = k by
    obtain ⟨r, rfl⟩ := h
    exact ⟨r, ⟨hf.lt_iff_lt.1 ha, hf.lt_iff_lt.1 hb⟩, rfl⟩
  by_contra! h
  have hab : a ≤ b := (hf.lt_iff_lt.1 (ha.trans hb)).le
  have hcmp : ∀ r ∈ Icc a b, mk F (B r).2 < k ∨ k < mk F (B r).2 := fun r hr =>
    (LeafOrder.cmp_of_mem_Icc ⟨hf.monotone hr.1, hf.monotone hr.2⟩ ⟨ha.le, hb.le⟩).imp
      (fun h' => h'.lt_of_ne (h r)) fun h' => h'.lt_of_ne' (h r)
  obtain ⟨r, -, h1, h2⟩ := isPreconnected_Icc _ _ ((isOpen_setOf_mk_lt hS hsc hlt k).preimage hB)
    ((isOpen_setOf_lt_mk hS hsc hlt k).preimage hB) hcmp ⟨a, left_mem_Icc.2 hab, ha⟩
    ⟨b, right_mem_Icc.2 hab, hb⟩
  exact lt_asymm (α := LeafSpace F x) h1 h2

/-- The leaves of the universal cover that come close to a point are those close to its leaf. -/
theorem exists_forall_exists_mk_eq (hS : IsCoorientation F S)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (z : UniversalCover Y x)
    {W : Set (UniversalCover Y x)} (hW : W ∈ 𝓝 z) :
    ∃ a b, a < mk F z.2 ∧ mk F z.2 < b ∧ ∀ k, a < k → k < b → ∃ w ∈ W, mk F w.2 = k := by
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  obtain ⟨B, hB, hβ, ⟨v, rfl⟩, hBW⟩ := exists_isBox hS hsc z hW
  have hf : StrictMono fun r : ℝ => mk F (B (v.1, r)).2 := fun r s h =>
    (hlt _ _).2 (isBelow_of_isBox hsc hB.continuous hβ h)
  refine ⟨mk F (B (v.1, v.2 - 1)).2, mk F (B (v.1, v.2 + 1)).2, hf (sub_one_lt v.2),
    hf (lt_add_one v.2), fun k hk hk' => ?_⟩
  obtain ⟨r, -, rfl⟩ :=
    exists_mk_eq_of_strictMono hS hlt (hB.continuous.comp (by fun_prop)) hf hk hk'
  exact ⟨_, hBW ⟨_, rfl⟩, rfl⟩

/-- The leaves over a minimal set form a minimal set of the action of the fundamental group. -/
theorem isMinimalAction_leavesOver (hS : IsCoorientation F S)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m)
    {ρ : FundamentalGroup Y x →* (LeafSpace F x ≃o LeafSpace F x)} (hρ : ∀ g l, ρ g l = g • l)
    (hK : IsMinimalSet F K) : IsMinimalAction ρ (leavesOver F x K) where
  map_mem g := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hρ]
    exact ⟨⟨z.1, g.toPath.symm.trans z.2⟩, hz, rfl⟩
  exists_lt_lt {k m a b} hk hm ham hmb := by
    have := locallyPathConnectedSpace_of_foliation F
    have hsc := semilocallySimplyConnected_of_foliation F
    obtain ⟨z, hz, rfl⟩ := hk
    obtain ⟨w, hw, rfl⟩ := hm
    have hO := (isCoveringMap_proj hsc).isLocalHomeomorph.isOpenMap _
      ((isOpen_setOf_lt_mk hS hsc hlt a).inter (isOpen_setOf_mk_lt hS hsc hlt b))
    obtain ⟨_, ⟨w', hw', rfl⟩, hl⟩ := mem_closure_iff.1 (hK.closure_leaf _ hz ▸ hw) _ hO
      ⟨w, ⟨ham, hmb⟩, rfl⟩
    obtain ⟨δ, hδ⟩ := exists_leaf_path hl
    obtain ⟨g, hg⟩ := exists_smul_mk_eq (F := F) (z.2.trans (.mk δ)) w'.2
    refine ⟨g, ?_⟩
    rw [hρ, show mk F z.2 = mk F (z.2.trans (.mk δ)) from mk_eq_mk_iff.2 ⟨δ, hδ, rfl⟩, hg]
    exact hw'
  mem_of_gt {p y} hpy h := by
    obtain ⟨z, rfl⟩ : ∃ z : UniversalCover Y x, mk F z.2 = p := Quot.exists_rep p
    refine mem_leavesOver_of_forall hK fun W hW => ?_
    obtain ⟨a, b, ha, hb, hW⟩ := exists_forall_exists_mk_eq hS hlt z hW
    obtain ⟨v, hv, hvy, hvb⟩ := IsLeafOrder.exists_le_le hpy hb
    obtain ⟨k, hk, hpk, hkv⟩ := h v hv hvy
    obtain ⟨w, hw, rfl⟩ := hW k (ha.trans hpk) (hkv.trans_le hvb)
    exact ⟨w, hw, hk⟩
  mem_of_lt {y p} hyp h := by
    obtain ⟨z, rfl⟩ : ∃ z : UniversalCover Y x, mk F z.2 = p := Quot.exists_rep p
    refine mem_leavesOver_of_forall hK fun W hW => ?_
    obtain ⟨a, b, ha, hb, hW⟩ := exists_forall_exists_mk_eq hS hlt z hW
    obtain ⟨u, hu, hyu, hau⟩ := IsLeafOrder.exists_ge_ge hyp ha
    obtain ⟨k, hk, huk, hkp⟩ := h u hyu hu
    obtain ⟨w, hw, rfl⟩ := hW k (hau.trans_lt huk) (hkp.trans hb)
    exact ⟨w, hw, hk⟩

omit [IsLeafOrder (LeafSpace F x)] in
/-- The leaves over a minimal set are not isolated if no leaf is compact. -/
theorem exists_ne_mem_leavesOver [CompactSpace Y] (hS : IsCoorientation F S)
    (hC : ∀ C : Set (Leafwise F), IsOpen C → C.Nonempty → ¬ IsCompact C)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (hK : IsMinimalSet F K)
    {a k b : LeafSpace F x} (hk : k ∈ leavesOver F x K) (hak : a < k) (hkb : k < b) :
    ∃ m ∈ leavesOver F x K, m ≠ k ∧ a < m ∧ m < b := by
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  by_contra! h
  have h : ∀ w : UniversalCover Y x, w.proj ∈ K → a < mk F w.2 → mk F w.2 < b → mk F w.2 = k :=
    fun w hw h1 h2 => by_contra fun h3 => h _ ⟨w, hw, rfl⟩ h3 h1 h2
  have hO : IsOpen {w : UniversalCover Y x | a < mk F w.2 ∧ mk F w.2 < b} :=
    (isOpen_setOf_lt_mk hS hsc hlt a).inter (isOpen_setOf_mk_lt hS hsc hlt b)
  obtain ⟨z, hz, rfl⟩ := hk
  have hleaf : ∀ u ∈ K, u ∈ leaf F z.proj := fun u hu => by
    obtain ⟨_, ⟨w, hw, rfl⟩, hl⟩ := mem_closure_iff.1 (hK.closure_leaf _ hu ▸ hz) _
      ((isCoveringMap_proj hsc).isLocalHomeomorph.isOpenMap _ hO) ⟨z, ⟨hak, hkb⟩, rfl⟩
    obtain ⟨δ, hδ, -⟩ := mk_eq_mk_iff.1 (h w (hK.leaf_subset hu hl) hw.1 hw.2).symm
    exact (leaf_eq_of_mem (mem_leaf_of_path hδ)).subset (leaf_eq_of_mem hl ▸ mem_leaf_self F u)
  have hcont : ContinuousOn (Leafwise.of F) K := fun u hu => by
    obtain ⟨δ, hδ⟩ := exists_leaf_path (hleaf u hu)
    have hw : mk F (z.2.trans (.mk δ)) = mk F z.2 := (mk_eq_mk_iff.2 ⟨δ, hδ, rfl⟩).symm
    obtain ⟨B, hB, hβ, ⟨v, hv⟩, hBO⟩ := exists_isBox hS hsc ⟨u, z.2.trans (.mk δ)⟩
      (hO.mem_nhds ⟨hak.trans_eq hw.symm, hw.trans_lt hkb⟩)
    obtain rfl : (B v).proj = u := congrArg proj hv
    have hs : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
        Leafwise.of F (B (p.1, v.2)).proj :=
      Leafwise.continuous_of_comp_iff.2 ⟨hβ.isOpenEmbedding.continuous.comp (by fun_prop),
        (hβ.isLeafMap_iff hS (by fun_prop)).2 fun _ => .of_forall fun _ => rfl⟩
    have hvz : mk F (B v).2 = mk F z.2 := by rw [hv, hw]
    refine fun U hU => mem_map.2 (eventually_nhdsWithin_iff.2 ?_)
    have key : ∀ᶠ w in 𝓝 ((proj ∘ B) v), w ∈ K → Leafwise.of F w ∈ U := by
      rw [← hβ.isOpenEmbedding.map_nhds_eq v, eventually_map]
      filter_upwards [hs.continuousAt hU] with q hq hqK
      have hqz := hvz.trans (h (B q) hqK (hBO ⟨q, rfl⟩).1 (hBO ⟨q, rfl⟩).2).symm
      obtain hqv | hqv | hqv := lt_trichotomy q.2 v.2
      · exact absurd hqz ((hlt _ _).2 (isBelow_of_isBox hsc hB.continuous hβ hqv)).ne'
      · rwa [mem_preimage, ← hqv] at hq
      · exact absurd hqz ((hlt _ _).2 (isBelow_of_isBox hsc hB.continuous hβ hqv)).ne
    exact key
  refine hC (Leafwise.of F '' K) (isOpen_iff_forall_mem_open.2 ?_) (hK.nonempty.image _)
    (hK.isClosed.isCompact.image_of_continuousOn hcont)
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨pathComponent (Leafwise.of F u), fun w hw => ⟨(Leafwise.of F).symm w, ?_, by simp⟩,
    (IsClopen.pathComponent _).isOpen, mem_pathComponent_self _⟩
  obtain ⟨δ, hδ, -⟩ := Leafwise.exists_path_eq (a := u) (b := (Leafwise.of F).symm w) hw.somePath
  exact hK.leaf_subset hu (mem_leaf_of_path hδ)

/-- **Minimal sets have holonomy.**  In a taut co-oriented foliation of a closed three-manifold with
finite first homology some deck transformation has an attracting fixed point among the leaves over a
given minimal set. -/
theorem IsMinimalSet.hasAttractingPoint [CompactSpace Y]
    [Finite (Abelianization (FundamentalGroup Y x))] (hS : IsCoorientation F S)
    (hF : IsTopologicallyTaut F)
    (hC : ∀ C : Set (Leafwise F), IsOpen C → C.Nonempty → ¬ IsCompact C)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m)
    {ρ : FundamentalGroup Y x →* (LeafSpace F x ≃o LeafSpace F x)} (hρ : ∀ g l, ρ g l = g • l)
    (hK : IsMinimalSet F K) : HasAttractingPoint ρ (leavesOver F x K) := by
  have hL := isMinimalAction_leavesOver hS hlt hρ hK
  have hup (l : LeafSpace F x) : ∃ g, l < ρ g l := by
    obtain ⟨g, hg⟩ := exists_isBelow_smul hS hF l
    exact ⟨g, (hlt _ _).2 (hρ g l ▸ hg)⟩
  by_contra hA
  obtain ⟨y, hy⟩ := hK.nonempty
  obtain ⟨δ⟩ := PathConnectedSpace.joined x y
  obtain ⟨k, hk⟩ : ∃ k, k ∈ leavesOver F x K := ⟨_, ⟨y, .mk δ⟩, hy, rfl⟩
  obtain ⟨g, hg⟩ := hup k
  obtain ⟨μ, h1, h2, -, h4⟩ := hL.exists_length hA (exists_ne_mem_leavesOver hS hC hlt hK) hk
    ((ρ g).symm_apply_lt.2 hg) hg
  obtain ⟨τ, hτ⟩ := exists_hom_of_length hS hlt h1 h2
  have hτ1 : τ (g * g) = 1 := by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_of_finite (Abelianization.of (g * g)))
    have h' := congrArg (Abelianization.lift τ) h
    rw [map_pow, map_one, Abelianization.lift_apply_of] at h'
    exact (pow_eq_one_iff_left hn.ne').1 h'
  have hgg : ρ g k < ρ (g * g) k := by
    rw [map_mul]
    exact (ρ g).strictMono hg
  have h5 := hτ (g * g) _ (hg.trans hgg).le
  rw [hτ1] at h5
  exact (h4 _ _ _ (hL.map_mem g _ hk) hg hgg).ne h5

end

end FurtherProofs.TautFoliation
