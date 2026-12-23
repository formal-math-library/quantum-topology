/-
Paths parallel to a path in a leaf.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafTopology
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowAtlas
import Mathlib.Topology.UnitInterval

/-!
# Paths parallel to a path in a leaf

Next to a path in a leaf, the lines of a flow atlas carry parallel paths in the nearby leaves.
These paths form a ribbon: a continuous family, which for each chart of the atlas is a family of
curves at constant height on the lines.

## Main results

* `exists_isRibbon`: the ribbon.
* `IsRibbon.eventually_isParallelPath`: its curves are parallel paths.
-/

open Set Filter Topology Topology.Pseudogroup FurtherProofs.GraphManifold

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] {F : CodimensionFoliation 3 1 M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))} {γ : ℝ → M}
  {φ ψ : OpenPartialHomeomorph M (Plane × Line)} {a b : ℝ} {c : Line} {R : ℝ → Line → M}

/-- The lines of two charts agree near a common point. -/
theorem IsFlowAtlas.exists_height_change (hS : IsFlowAtlas F S) (hφ : φ ∈ S) (hψ : ψ ∈ S) {z : M}
    (hzφ : z ∈ φ.source) (hzψ : z ∈ ψ.source) : ∃ h : Line → Line, h (φ z).2 = (ψ z).2 ∧
      (∀ᶠ r in 𝓝 (φ z).2, ContinuousAt h r) ∧ ∀ᶠ p : M × Line in 𝓝 (z, (φ z).2),
        φ.symm ((φ p.1).1, p.2) = ψ.symm ((ψ p.1).1, h p.2) := by
  have hz : φ z ∈ (φ.symm.trans ψ).source :=
    ⟨φ.map_source hzφ, by simpa [φ.left_inv hzφ] using hzψ⟩
  obtain ⟨τ, g, -, -, -, he⟩ := hS.eventually_eq φ hφ ψ hψ _ hz
  have he := he.and ((φ.symm.trans ψ).open_source.mem_nhds hz)
  have h1 : ContinuousAt (fun r => ((φ z).1, r)) (φ z).2 := by fun_prop
  have h0 : ContinuousAt (fun p : M × Line => φ p.1) (z, (φ z).2) :=
    ContinuousAt.comp (g := φ) (f := Prod.fst) (φ.continuousAt hzφ) continuousAt_fst
  have h2 : ContinuousAt (fun p : M × Line => ((φ p.1).1, p.2)) (z, (φ z).2) :=
    h0.fst.prodMk continuousAt_snd
  refine ⟨fun r => (ψ (φ.symm ((φ z).1, r))).2, by simp [φ.left_inv hzφ], ?_, ?_⟩
  · filter_upwards [h1.eventually he] with r hr
    exact (ContinuousAt.comp (g := φ.symm.trans ψ) ((φ.symm.trans ψ).continuousAt hr.2)
      (by fun_prop : ContinuousAt (fun r => ((φ z).1, r)) r)).snd
  · have h1 : ContinuousAt (fun p : M × Line => ((φ z).1, p.2)) (z, (φ z).2) := by fun_prop
    filter_upwards [h2.eventually he, h1.eventually he, h0.eventually he,
      continuousAt_fst.eventually (φ.open_source.mem_nhds hzφ)] with p h3 h4 h5 h6
    have h7 : ψ p.1 = (τ (φ p.1).1, g (φ p.1).2) := by
      simpa [φ.left_inv h6] using h5.1
    have h8 : (ψ (φ.symm ((φ z).1, p.2))).2 = g p.2 := congrArg Prod.snd h4.1
    have h9 : ψ (φ.symm ((φ p.1).1, p.2)) = (τ (φ p.1).1, g p.2) := h3.1
    rw [h7, h8, ← h9]
    exact (ψ.left_inv h3.2.2).symm

/-- The curves `s ↦ R s u`, for `u` near `c`, are parallel to `γ` on the interval from zero to `a`:
near each time they are at constant height on the lines through `γ` in some chart. -/
def IsRibbon (S : Set (OpenPartialHomeomorph M (Plane × Line))) (γ : ℝ → M) (c : Line)
    (R : ℝ → Line → M) (a : ℝ) : Prop :=
  ∀ t ∈ Icc 0 a, ∃ φ ∈ S, ∃ g : Line → Line, γ t ∈ φ.source ∧ g c = (φ (γ t)).2 ∧
    (∀ᶠ u in 𝓝 c, ContinuousAt g u) ∧ ∀ᶠ p : ℝ × Line in 𝓝 (t, c), p.1 ∈ Icc 0 a →
      R p.1 p.2 = φ.symm ((φ (γ p.1)).1, g p.2)

/-- A ribbon is described by every chart of the atlas. -/
theorem IsRibbon.exists_height (h : IsRibbon S γ c R a) (hS : IsFlowAtlas F S) (hγ : Continuous γ)
    {t : ℝ} (ht : t ∈ Icc 0 a) (hψ : ψ ∈ S) (htψ : γ t ∈ ψ.source) :
    ∃ g : Line → Line, g c = (ψ (γ t)).2 ∧ (∀ᶠ u in 𝓝 c, ContinuousAt g u) ∧
      ∀ᶠ p : ℝ × Line in 𝓝 (t, c), p.1 ∈ Icc 0 a →
        R p.1 p.2 = ψ.symm ((ψ (γ p.1)).1, g p.2) := by
  obtain ⟨φ, hφ, g, htφ, hgc, hg, he⟩ := h t ht
  obtain ⟨k, hk, hkc, hke⟩ := hS.exists_height_change hφ hψ htφ htψ
  rw [← hgc] at hk hkc hke
  have h1 : ContinuousAt (fun p : ℝ × Line => (γ p.1, g p.2)) (t, c) :=
    (hγ.comp continuous_fst).continuousAt.prodMk
      (ContinuousAt.comp (g := g) hg.self_of_nhds continuousAt_snd)
  refine ⟨k ∘ g, hk, ?_, ?_⟩
  · filter_upwards [hg, hg.self_of_nhds.eventually hkc] with u h2 h3
    exact h3.comp h2
  · filter_upwards [he, h1.eventually hke] with p h2 h3 h4
    rw [h2 h4]
    exact h3

/-- A ribbon goes on as long as the path stays in a plaque. -/
theorem IsRibbon.exists_extension (h : IsRibbon S γ c R a) (hS : IsFlowAtlas F S)
    (hγ : Continuous γ) (ha : 0 ≤ a) (hab : a ≤ b) (hψ : ψ ∈ S)
    (hψγ : ∀ t ∈ Icc a b, γ t ∈ ψ.source ∧ (ψ (γ t)).2 = (ψ (γ a)).2) :
    ∃ R', IsRibbon S γ c R' b ∧ R' 0 = R 0 := by
  obtain ⟨g, hgc, hg, he⟩ := h.exists_height hS hγ (right_mem_Icc.2 ha) hψ
    (hψγ a (left_mem_Icc.2 hab)).1
  refine ⟨fun t u => if t ≤ a then R t u else ψ.symm ((ψ (γ t)).1, g u), fun t ht => ?_,
    funext fun u => if_pos ha⟩
  obtain hta | hta := lt_or_ge t a
  · obtain ⟨φ, hφ, k, htφ, hkc, hk, hke⟩ := h t ⟨ht.1, hta.le⟩
    refine ⟨φ, hφ, k, htφ, hkc, hk, ?_⟩
    filter_upwards [hke, continuousAt_fst.eventually (gt_mem_nhds hta)] with p h1 h2 h3
    rw [if_pos h2.le, h1 ⟨h3.1, h2.le⟩]
  · obtain ⟨h1, h2⟩ := hψγ t ⟨hta, ht.2⟩
    refine ⟨ψ, hψ, g, h1, hgc.trans h2.symm, hg, ?_⟩
    have h3 : ∀ᶠ p : ℝ × Line in 𝓝 (t, c), p.1 ≤ a → p.1 ∈ Icc 0 a →
        R p.1 p.2 = ψ.symm ((ψ (γ p.1)).1, g p.2) := by
      obtain rfl | hta := hta.eq_or_lt
      · exact he.mono fun p hp _ => hp
      · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hta)] with p hp hp'
        exact absurd hp hp'.not_gt
    filter_upwards [h3] with p h4 h5
    split_ifs with h6
    · exact h4 h6 ⟨h5.1, h6⟩
    · rfl

/-- **Parallel paths.**  Next to a path in a leaf there is a ribbon of parallel paths. -/
theorem exists_isRibbon (hS : IsFlowAtlas F S) (hγ : Continuous γ) (hl : IsLeafMap F γ)
    (hφ : φ ∈ S) (h0 : γ 0 ∈ φ.source) :
    ∃ R, IsRibbon S γ (φ (γ 0)).2 R 1 ∧ ∀ u, R 0 u = φ.symm ((φ (γ 0)).1, u) := by
  choose ψ hψ hψγ using fun t => hS.exists_mem_source (γ t)
  have hO (t : ℝ) : ∃ U, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, γ s ∈ (ψ t).source ∧ (ψ t (γ s)).2 = (ψ t (γ t)).2 := by
    obtain ⟨U, h1, h2, h3⟩ := mem_nhds_iff.1 ((hγ.continuousAt.eventually
      ((ψ t).open_source.mem_nhds (hψγ t))).and (hl t _ (hS.subset (hψ t)) (hψγ t)))
    exact ⟨U, h2, h3, h1⟩
  choose U hUo hU hUψ using hO
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, htU⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (zero_le_one' ℝ) (c := fun r : ℝ => Subtype.val ⁻¹' U r)
    (fun r => (hUo r).preimage continuous_subtype_val) fun s _ => mem_iUnion.2 ⟨s, hU s⟩
  have key (n : ℕ) : ∃ R, IsRibbon S γ (φ (γ 0)).2 R (t n) ∧
      R 0 = fun u => φ.symm ((φ (γ 0)).1, u) := by
    induction n with
    | zero =>
      refine ⟨fun s u => φ.symm ((φ (γ s)).1, u), fun s hs => ?_, rfl⟩
      rw [ht0, Icc_self] at hs
      obtain rfl := hs
      exact ⟨φ, hφ, id, h0, rfl, .of_forall fun _ => continuousAt_id, .of_forall fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨R, hR, hR0⟩ := ih
      obtain ⟨i, hi⟩ := htU n
      have hle : (t n : ℝ) ≤ t (n + 1) := htm n.le_succ
      have hsub (s : ℝ) (hs : s ∈ Icc (t n : ℝ) (t (n + 1))) : s ∈ U i :=
        hi (a := ⟨s, (t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩) hs
      obtain ⟨R', hR', hR0'⟩ := hR.exists_extension hS hγ (t n).2.1 hle (hψ i) fun s hs =>
        ⟨(hUψ i s (hsub s hs)).1, (hUψ i s (hsub s hs)).2.trans
          (hUψ i _ (hsub _ (left_mem_Icc.2 hle))).2.symm⟩
      exact ⟨R', hR', hR0'.trans hR0⟩
  obtain ⟨R, hR, hR0⟩ := key m
  rw [hm m le_rfl] at hR
  exact ⟨R, hR, congrFun hR0⟩

/-- The middle curve of a ribbon is the given path. -/
theorem IsRibbon.apply_self (h : IsRibbon S γ c R a) {t : ℝ} (ht : t ∈ Icc 0 a) : R t c = γ t := by
  obtain ⟨φ, -, g, htφ, hgc, -, he⟩ := h t ht
  rw [he.self_of_nhds ht, hgc]
  exact φ.left_inv htφ

/-- Near each time a ribbon is given by a chart in which its points lie. -/
theorem IsRibbon.eventually_eq (h : IsRibbon S γ c R a) (hγ : Continuous γ) {t : ℝ}
    (ht : t ∈ Icc 0 a) : ∃ φ ∈ S, ∃ g : Line → Line, γ t ∈ φ.source ∧ g c = (φ (γ t)).2 ∧
      ∀ᶠ p : ℝ × Line in 𝓝 (t, c), γ p.1 ∈ φ.source ∧ ((φ (γ p.1)).1, g p.2) ∈ φ.target ∧
        ContinuousAt g p.2 ∧ (p.1 ∈ Icc 0 a → R p.1 p.2 = φ.symm ((φ (γ p.1)).1, g p.2)) := by
  obtain ⟨φ, hφ, g, htφ, hgc, hg, he⟩ := h t ht
  have h1 : ContinuousAt (fun p : ℝ × Line => γ p.1) (t, c) := by fun_prop
  have h2 : ContinuousAt (fun p : ℝ × Line => ((φ (γ p.1)).1, g p.2)) (t, c) :=
    (ContinuousAt.comp (f := fun p : ℝ × Line => γ p.1) (x := (t, c)) (φ.continuousAt htφ)
      h1).fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (t, c)) hg.self_of_nhds
        continuousAt_snd)
  refine ⟨φ, hφ, g, htφ, hgc, ?_⟩
  have h3 : ((φ (γ t)).1, g c) ∈ φ.target := hgc ▸ φ.map_source htφ
  filter_upwards [he, h1.eventually (φ.open_source.mem_nhds htφ),
    h2.eventually (φ.open_target.mem_nhds h3), continuousAt_snd.eventually hg] with p h4 h5 h6 h7
  exact ⟨h5, h6, h7, h4⟩

/-- A ribbon is continuous near the given path. -/
theorem IsRibbon.eventually_continuousWithinAt (h : IsRibbon S γ c R a) (hγ : Continuous γ) :
    ∀ᶠ u in 𝓝 c, ∀ t ∈ Icc 0 a,
      ContinuousWithinAt (fun p : ℝ × Line => R p.1 p.2) (Icc 0 a ×ˢ univ) (t, u) := by
  suffices h' : ∀ᶠ u in 𝓝 c, ∀ t ∈ Icc 0 a, t ∈ Icc 0 a →
      ContinuousWithinAt (fun p : ℝ × Line => R p.1 p.2) (Icc 0 a ×ˢ univ) (t, u) from
    h'.mono fun u hu t ht => hu t ht ht
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  obtain ⟨φ, hφ, g, htφ, hgc, he⟩ := h.eventually_eq hγ ht
  have h1 : ContinuousAt (fun p : Line × ℝ => (p.2, p.1)) (c, t) := by fun_prop
  filter_upwards [h1.eventually he.eventually_nhds] with p hp hpa
  obtain ⟨h2, h3, h4, h5⟩ := hp.self_of_nhds
  have h6 : ContinuousAt (fun q : ℝ × Line => ((φ (γ q.1)).1, g q.2)) (p.2, p.1) :=
    (ContinuousAt.comp (f := fun q : ℝ × Line => γ q.1) (x := (p.2, p.1)) (φ.continuousAt h2)
      (by fun_prop)).fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (p.2, p.1)) h4
        continuousAt_snd)
  refine (ContinuousAt.comp (f := fun q : ℝ × Line => ((φ (γ q.1)).1, g q.2)) (x := (p.2, p.1))
    (φ.continuousAt_symm h3) h6).continuousWithinAt.congr_of_eventuallyEq ?_ (h5 hpa)
  filter_upwards [nhdsWithin_le_nhds hp, self_mem_nhdsWithin] with q h7 h8
  exact h7.2.2.2 h8.1

/-- **The curves of a ribbon are parallel paths**, as near to the given path as one likes. -/
theorem IsRibbon.eventually_isParallelPath (h : IsRibbon S γ c R 1) (hγ : Continuous γ)
    {V : Set (M × M)} (hV : V ∈ 𝓝ˢ (diagonal M)) :
    ∀ᶠ u in 𝓝 c, IsParallelPath S V γ fun t => R t u := by
  suffices h' : ∀ᶠ u in 𝓝 c, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → ∃ φ ∈ S,
      ∀ᶠ s in 𝓝[Icc 0 1] t, γ s ∈ φ.source ∧ R s u ∈ φ.source ∧ (φ (R s u)).1 = (φ (γ s)).1 ∧
        (φ (R s u)).2 = (φ (R t u)).2 ∧ ∀ r ∈ segment ℝ (φ (γ s)).2 (φ (R s u)).2,
          (γ s, φ.symm ((φ (γ s)).1, r)) ∈ V from h'.mono fun u hu t ht => hu t ht ht
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  obtain ⟨φ, hφ, g, htφ, hgc, he⟩ := h.eventually_eq hγ ht
  have h1 : ContinuousAt (fun p : Line × ℝ => (p.2, p.1)) (c, t) := by fun_prop
  have hφγ {s : ℝ} {r : Line} (hs : γ s ∈ φ.source) :
      ContinuousAt (fun p : ℝ × Line => φ (γ p.1)) (s, r) :=
    ContinuousAt.comp (f := fun p : ℝ × Line => γ p.1) (x := (s, r)) (φ.continuousAt hs)
      (by fun_prop)
  have h2 : ∀ᶠ p : ℝ × Line in 𝓝 (t, c), ∀ r ∈ segment ℝ (φ (γ p.1)).2 (g p.2),
      (γ p.1, φ.symm ((φ (γ p.1)).1, r)) ∈ V := by
    have h3 : ContinuousAt (fun p : ℝ × Line => (γ p.1, φ.symm ((φ (γ p.1)).1, p.2)))
        (t, (φ (γ t)).2) := by
      refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.comp
        (f := fun p : ℝ × Line => ((φ (γ p.1)).1, p.2)) (x := (t, (φ (γ t)).2))
        (φ.continuousAt_symm (φ.map_source htφ)) ((hφγ htφ).fst.prodMk continuousAt_snd))
    have h4 : V ∈ 𝓝 (γ t, φ.symm (φ (γ t))) := by
      rw [φ.left_inv htφ]
      exact mem_nhdsSet_iff_forall.1 hV _ rfl
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (h3.eventually h4)
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
    have h5 : ∀ᶠ p : ℝ × Line in 𝓝 (t, c), g p.2 ∈ Metric.ball (φ (γ t)).2 ε :=
      (ContinuousAt.comp (g := g) (f := Prod.snd) (x := (t, c)) he.self_of_nhds.2.2.1
        continuousAt_snd).eventually (Metric.isOpen_ball.mem_nhds (by simpa [hgc] using hε))
    filter_upwards [continuousAt_fst.eventually hU, h5,
      (hφγ htφ).snd.eventually (Metric.ball_mem_nhds _ hε)] with p h6 h7 h8 r hr
    exact hUW (mk_mem_prod h6 (hεW ((convex_ball _ ε).segment_subset h8 h7 hr)))
  filter_upwards [h1.eventually (he.and h2).eventually_nhds] with p hp hpt
  have h3 : ∀ᶠ s in 𝓝[Icc 0 1] p.2, γ s ∈ φ.source ∧ R s p.1 ∈ φ.source ∧
      φ (R s p.1) = ((φ (γ s)).1, g p.1) ∧ ∀ r ∈ segment ℝ (φ (γ s)).2 (g p.1),
        (γ s, φ.symm ((φ (γ s)).1, r)) ∈ V := by
    have h4 : ContinuousAt (fun s : ℝ => (s, p.1)) p.2 := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (h4.eventually hp), self_mem_nhdsWithin] with s h5 h6
    obtain ⟨⟨h7, h8, -, h9⟩, h10⟩ := h5
    rw [h9 h6]
    exact ⟨h7, φ.map_target h8, φ.right_inv h8, h10⟩
  refine ⟨φ, hφ, h3.mono fun s h4 => ?_⟩
  rw [h4.2.2.1, (h3.self_of_nhdsWithin hpt).2.2.1]
  exact ⟨h4.1, h4.2.1, rfl, rfl, h4.2.2.2⟩

end FurtherProofs.TautFoliation
