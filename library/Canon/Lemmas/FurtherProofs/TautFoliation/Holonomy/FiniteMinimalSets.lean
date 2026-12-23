/-
A taut foliation has finitely many minimal sets.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.DevelopmentLift
import Canon.Lemmas.FurtherProofs.GraphManifold.NullLoops
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.MinimalSet

/-!
# Minimal sets of taut foliations are finite in number

In a taut foliation of a closed three-manifold with finite first homology every minimal set contains
a leaf with holonomy that attracts on one side, where the minimal set comes close.  So an open set
that meets the minimal set consists of leaves that accumulate at it, and there are finitely many
minimal sets.

## Main results

* `exists_lt_pow`: points that are moved towards a fixed point come close to it.
* `finite_setOf_isMinimalSet_of_isTopologicallyTaut`
-/

open Set Filter Topology Topology.Pseudogroup FurtherProofs.GraphManifold

noncomputable section

namespace FurtherProofs.TautFoliation

universe u

/-- Points that are moved up towards a fixed point come close to it. -/
theorem exists_lt_pow {L : Type*} [PartialOrder L] [IsLeafOrder L] {f : L ≃o L} {a b t : L}
    (hb : f b = b) (htb : t < b) (h : ∀ s, t ≤ s → s < b → s < f s) (hab : a < b) :
    ∃ n : ℕ, a < (f ^ n) t ∧ (f ^ n) t < b := by
  have hs : ∀ n : ℕ, (f ^ (n + 1)) t = f ((f ^ n) t) := fun n => by
    rw [pow_succ']
    rfl
  have hn : ∀ n : ℕ, t ≤ (f ^ n) t ∧ (f ^ n) t < b := fun n => by
    induction n with
    | zero => exact ⟨le_rfl, htb⟩
    | succ n ih =>
      rw [hs]
      exact ⟨ih.1.trans (h _ ih.1 ih.2).le, (f.strictMono ih.2).trans_eq hb⟩
  obtain ⟨u, hub, hau, htu⟩ := IsLeafOrder.exists_ge_ge hab htb
  by_contra! h'
  have hu : u ∈ Icc t b := ⟨htu, hub.le⟩
  obtain ⟨d, hd, hS⟩ := LeafOrder.exists_sup (x := t) (y := b)
    (S := range fun n : ℕ => (f ^ n) t) ⟨_, 0, rfl⟩
    (range_subset_iff.2 fun n => ⟨(hn n).1, (hn n).2.le⟩)
  have hdu : d ≤ u := (hS u hu).2 (by
    rintro _ ⟨n, rfl⟩
    refine (LeafOrder.cmp_of_mem_Icc ⟨(hn n).1, (hn n).2.le⟩ hu).elim id fun h1 => ?_
    obtain h1 | h1 := h1.eq_or_lt
    · exact h1.ge
    · exact absurd (hn n).2 (h' n (hau.trans_lt h1)))
  have hdS : ∀ n : ℕ, (f ^ n) t ≤ d := fun n => (hS d hd).1 le_rfl _ ⟨n, rfl⟩
  have hgd : d ≤ f.symm d := (hS _ ⟨f.le_symm_apply.2 ((hs 0).symm.trans_le (hdS 1)),
    f.symm_apply_le.2 (hd.2.trans_eq hb.symm)⟩).2 (by
      rintro _ ⟨n, rfl⟩
      exact f.le_symm_apply.2 ((hs n).symm.trans_le (hdS (n + 1))))
  exact (h d hd.1 (hdu.trans_lt hub)).not_ge (f.le_symm_apply.1 hgd)

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {x : Y} {K : Set Y}

open LeafSpace UniversalCover

/-- A minimal set with an attracting leaf meets an open set whose leaves accumulate at it. -/
theorem IsMinimalSet.exists_isOpen [PathConnectedSpace Y] [PartialOrder (LeafSpace F x)]
    [IsLeafOrder (LeafSpace F x)] (hS : IsCoorientation F S)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m)
    {ρ : FundamentalGroup Y x →* (LeafSpace F x ≃o LeafSpace F x)} (hρ : ∀ g l, ρ g l = g • l)
    (hK : IsMinimalSet F K) (h : HasAttractingPoint ρ (leavesOver F x K)) :
    ∃ U, IsOpen U ∧ (K ∩ U).Nonempty ∧ ∀ y ∈ U, (K ∩ closure (leaf F y)).Nonempty := by
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  obtain ⟨g, b, ⟨z, hz, rfl⟩, k, hk, hb, h⟩ := h
  have hgk := (isMinimalAction_leavesOver hS hlt hρ hK).map_mem g k hk
  -- a leaf whose translates come close to the attracting leaf accumulates at it
  have key (w : UniversalCover Y x) (hw : ∀ a b, a < LeafSpace.mk F z.2 →
      LeafSpace.mk F z.2 < b → ∃ g, a < ρ g (LeafSpace.mk F w.2) ∧ ρ g (LeafSpace.mk F w.2) < b) :
      (K ∩ closure (leaf F w.proj)).Nonempty := by
    refine ⟨z.proj, hz, mem_closure_iff_nhds.2 fun V hV => ?_⟩
    obtain ⟨a, b, ha, hb, hW⟩ := exists_forall_exists_mk_eq hS hlt z
      ((isCoveringMap_proj hsc).continuous.continuousAt hV)
    obtain ⟨g, h1, h2⟩ := hw a b ha hb
    obtain ⟨w', hw', h3⟩ := hW _ h1 h2
    rw [hρ] at h3
    obtain ⟨δ, hδ, -⟩ := mk_eq_mk_iff.1 h3.symm
    exact ⟨w'.proj, hw', mem_leaf_of_path hδ⟩
  have hopen := (isCoveringMap_proj (x₀ := x) hsc).isLocalHomeomorph.isOpenMap
  obtain ⟨hkb, h⟩ | ⟨hbk, h⟩ := h
  · refine ⟨_, hopen _ ((isOpen_setOf_lt_mk hS hsc hlt k).inter
      (isOpen_setOf_mk_lt hS hsc hlt (LeafSpace.mk F z.2))), ?_, ?_⟩
    · obtain ⟨w, hw, e⟩ := hgk
      exact ⟨_, hw, w, ⟨(h k le_rfl hkb).trans_eq e.symm,
        e.trans_lt (((ρ g).strictMono hkb).trans_eq hb)⟩, rfl⟩
    · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      refine key w fun a b ha hb' => ?_
      obtain ⟨n, h1, h2⟩ := exists_lt_pow hb hw' (fun s h1 => h s (hw.le.trans h1)) ha
      refine ⟨g ^ n, ?_⟩
      rw [map_pow]
      exact ⟨h1, h2.trans hb'⟩
  · refine ⟨_, hopen _ ((isOpen_setOf_lt_mk hS hsc hlt (LeafSpace.mk F z.2)).inter
      (isOpen_setOf_mk_lt hS hsc hlt k)), ?_, ?_⟩
    · obtain ⟨w, hw, e⟩ := hgk
      exact ⟨_, hw, w, ⟨hb.symm.trans_lt (((ρ g).strictMono hbk).trans_eq e.symm),
        e.trans_lt (h k hbk le_rfl)⟩, rfl⟩
    · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      refine key w fun a b ha hb' => ?_
      obtain ⟨n, h1, h2⟩ := exists_lt_pow (L := (LeafSpace F x)ᵒᵈ) (f := dualAction ρ g) hb hw
        (fun s h1 h2 => h s h2 (le_trans (α := LeafSpace F x) h1 hw'.le)) hb'
      rw [← map_pow] at h1 h2
      exact ⟨g ^ n, lt_trans (α := LeafSpace F x) ha h2, h1⟩

/-- **Finitely many minimal sets.**  A taut co-oriented foliation of a closed three-manifold with
finite first homology has finitely many minimal sets. -/
theorem finite_setOf_isMinimalSet_of_isTopologicallyTaut [CompactSpace Y] [PathConnectedSpace Y]
    [TopologicalSpace.MetrizableSpace Y] (x : Y) [Finite (Abelianization (FundamentalGroup Y x))]
    (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u) (hS : IsCoorientation F S)
    (hF : IsTopologicallyTaut F) : {K | IsMinimalSet F K}.Finite := by
  have := locallyPathConnectedSpace_of_foliation F
  have hV := nullLoopsClosed_of_isTopologicallyTaut hS hF hY
  obtain ⟨_, hlt, _⟩ := LeafSpace.exists_isLeafOrder hS
    (fun t d ht hd => ht.not_homotopic hS hV hd) x
  obtain ⟨ρ, hρ⟩ := LeafSpace.exists_hom_orderIso hlt
  exact finite_setOf_isMinimalSet fun K hK => hK.exists_isOpen hS hlt hρ
    (hK.hasAttractingPoint hS hF (fun _ => not_isCompact_of_isTopologicallyTaut hS hF hY) hlt hρ)

end FurtherProofs.TautFoliation
