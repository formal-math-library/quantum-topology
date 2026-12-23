/-
Sliding paths in the leaves of a foliation along the leaves nearby.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafHeight
import Canon.Lemmas.FurtherProofs.GraphManifold.PathInduction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Sliding paths in leaves

A path in a leaf of a co-oriented foliation of codimension one slides to the leaves nearby, and two
paths that are homotopic in their leaf slide to paths that are homotopic in theirs, up to a short
path at the end.

## Main results

* `IsCoorientation.exists_slide`: a path in a leaf slides to the leaves nearby.
* `IsCoorientation.isHeightAt_slide`: sliding keeps the order of the heights.
* `IsLeafHomotopic.eventually_exists`, `eventually_exists_isLeafHomotopic`: paths in leaves that
  come close to homotopic ones are homotopic in their leaf, up to a short path at the end.
-/

open Set Filter Topology Topology.Pseudogroup
open TopologicalSpace (Opens)
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)}

/-- A map that runs in leaves has constant height on connected parts of a chart. -/
theorem IsLeafMap.snd_eq {Z : Type*} [TopologicalSpace Z] {f : Z → Y} (hf : IsLeafMap F f)
    {φ : HeightChart Y} (hφ : φ ∈ F.charts) {K : Set Z} (hK : IsPreconnected K)
    (hKφ : ∀ z ∈ K, f z ∈ φ.source) {z w : Z} (hz : z ∈ K) (hw : w ∈ K) :
    (φ (f z)).2 = (φ (f w)).2 :=
  hK.induction₂ (fun z w => (φ (f z)).2 = (φ (f w)).2)
    (fun z hz => ((hf z φ hφ (hKφ z hz)).filter_mono nhdsWithin_le_nhds).mono fun _ => Eq.symm)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hz hw

/-- Points that move in their leaves keep the order of their heights. -/
theorem IsCoorientation.isHeightAt_slide (hS : IsCoorientation F S) {Z : Type*} [TopologicalSpace Z]
    {f : Z × I → Y} (hf : Continuous f) (hl : ∀ z, IsLeafMap F fun t => f (z, t)) {a : Z → ℝ}
    {z : Z} {s : I} (h : IsHeightAt S (fun w => f (w, s)) a z) (t : I) :
    IsHeightAt S f (fun w => a w.1) (z, t) := by
  have loc : ∀ t₀, ∃ φ ∈ S, ∃ g : Z → ℝ, ∃ U ∈ 𝓝 z, ∃ N ∈ 𝓝 t₀, ∀ w ∈ U, ∀ t ∈ N,
      f (w, t) ∈ φ.source ∧ (φ (f (w, t))).2 0 = g w := fun t₀ => by
    obtain ⟨φ, hφ, ht⟩ := hS.exists_mem_source (f (z, t₀))
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
      (hf.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds ht))
    obtain ⟨b, c, ht', hN, hNV⟩ := exists_Icc_mem_subset_of_mem_nhds hV
    exact ⟨φ, hφ, fun w => (φ (f (w, t₀))).2 0, U, hU, Icc b c, hN, fun w hw t ht =>
      ⟨hUV ⟨hw, hNV ht⟩, congrArg (· 0) ((hl w).snd_eq (hS.subset_charts hφ) isPreconnected_Icc
        (fun r hr => hUV ⟨hw, hNV hr⟩) ht ht')⟩⟩
  have key : IsHeightAt S (fun w => f (w, t)) a z := by
    refine PreconnectedSpace.induction₂' (fun s t => IsHeightAt S (fun w => f (w, s)) a z →
      IsHeightAt S (fun w => f (w, t)) a z) (fun s => ?_) ⟨fun _ _ _ h h' => h' ∘ h⟩ s t h
    obtain ⟨φ, hφ, g, U, hU, N, hN, hg⟩ := loc s
    have hi : ∀ t ∈ N, IsHeightAt S (fun w => f (w, t)) a z ↔ SameOrder z a g := fun t ht => by
      have he : SameOrder z (fun w => (φ (f (w, t))).2 0) g :=
        .of_eventuallyEq (mem_of_superset hU fun w hw => (hg w hw t ht).2)
      rw [hS.isHeightAt_iff (f := fun w => f (w, t)) (by fun_prop) hφ
        (hg z (mem_of_mem_nhds hU) t ht).1]
      exact ⟨fun h => h.trans he, fun h => h.trans he.symm⟩
    filter_upwards [hN] with t ht
    rw [hi t ht, hi s (mem_of_mem_nhds hN)]
    exact ⟨id, id⟩
  obtain ⟨φ, hφ, g, U, hU, N, hN, hg⟩ := loc t
  have ht := hg z (mem_of_mem_nhds hU) t (mem_of_mem_nhds hN)
  have he : SameOrder (z, t) (fun w => g w.1) fun w => (φ (f w)).2 0 :=
    .of_eventuallyEq (mem_of_superset (prod_mem_nhds hU hN) fun w hw => (hg _ hw.1 _ hw.2).2.symm)
  have hz : SameOrder z a g :=
    ((hS.isHeightAt_iff (f := fun w => f (w, t)) (by fun_prop) hφ ht.1).1 key).trans
      (.of_eventuallyEq (mem_of_superset hU fun w hw => (hg w hw t (mem_of_mem_nhds hN)).2))
  exact (hS.isHeightAt_iff hf.continuousAt hφ ht.1).2
    ((hz.comp (q := Prod.fst) (x := (z, t)) continuousAt_fst).trans he)

open Leafwise in
/-- **Sliding.**  A path in a leaf slides to the leaves nearby. -/
theorem IsCoorientation.exists_slide (hS : IsCoorientation F S) {a b : Y} {d : Path a b}
    (hd : IsLeafMap F d) :
    ∃ (V : Opens Y) (ha : a ∈ V) (h : V → Y) (Φ : ∀ z : V, Path (z : Y) (h z)),
      Continuous (fun w : V × I => Φ w.1 w.2) ∧ (∀ z, IsLeafMap F (Φ z)) ∧
        ∀ t, Φ ⟨a, ha⟩ t = d t := by
  refine Path.induction_of_small (X := Leafwise F) (P := fun {x y} γ =>
    ∃ (V : Opens Y) (ha : (of F).symm x ∈ V) (h : V → Y) (Φ : ∀ z : V, Path (z : Y) (h z)),
      Continuous (fun w : V × I => Φ w.1 w.2) ∧ (∀ z, IsLeafMap F (Φ z)) ∧
        ∀ t, Φ ⟨(of F).symm x, ha⟩ t = (of F).symm (γ t)) ?_ ?_ (path d hd)
  · rintro x y z p q ⟨V, hV, h, Φ, hΦ, hl, hp⟩ ⟨V', hV', h', Φ', hΦ', hl', hq⟩
    have hh : Continuous h := by
      have := hΦ.comp (continuous_id.prodMk (continuous_const (y := (1 : I))))
      exact this.congr fun z => (Φ z).target
    have hy : h ⟨(of F).symm x, hV⟩ = (of F).symm y :=
      (Φ _).target.symm.trans ((hp 1).trans (congrArg _ p.target))
    let W : Opens Y := ⟨Subtype.val '' (h ⁻¹' V'),
      V.isOpen.isOpenMap_subtype_val _ (V'.isOpen.preimage hh)⟩
    have hW : ∀ w : W, ∃ hw : (w : Y) ∈ V, h ⟨w, hw⟩ ∈ V' := by
      rintro ⟨_, w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    let e : W → V := fun w => ⟨w, (hW w).1⟩
    let e' : W → V' := fun w => ⟨h (e w), (hW w).2⟩
    have he : Continuous e := continuous_subtype_val.subtype_mk _
    have he' : Continuous e' := (hh.comp he).subtype_mk _
    refine ⟨W, ⟨⟨_, hV⟩, by rw [mem_preimage, hy]; exact hV', rfl⟩, fun w => h' (e' w),
      fun w => (Φ (e w)).trans (Φ' (e' w)), ?_, fun w => (hl _).trans (hl' _), fun t => ?_⟩
    · exact Path.trans_continuous_family (fun w => Φ (e w)) (hΦ.comp (he.prodMap continuous_id))
        (fun w => Φ' (e' w)) (hΦ'.comp (he'.prodMap continuous_id))
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · exact hp _
      · have key : ∀ (v w : V') (r : I), v = w → Φ' v r = Φ' w r := by
          rintro v _ r rfl
          rfl
        exact (key _ ⟨_, hV'⟩ _ (Subtype.ext hy)).trans (hq _)
  · intro x
    obtain ⟨β, hβ, hx, -⟩ := hS.exists_isBox ((of F).symm x) univ_mem
    refine ⟨(of F).symm ⁻¹' range β, (hβ.isOpenEmbedding.isOpen_range.preimage
      continuous_of_symm).mem_nhds hx, fun {y z} p hp => ?_⟩
    obtain ⟨hpc, hpl⟩ := (continuous_of_comp_iff (F := F) (f := (of F).symm ∘ p)).1 p.continuous
    obtain ⟨g, v, hg, hgp⟩ := hβ.exists_leaf_comp_eq hS hpc hpl fun t => hp ⟨t, rfl⟩
    let V : Opens Y := ⟨range β, hβ.isOpenEmbedding.isOpen_range⟩
    let e := hβ.isOpenEmbedding.toIsEmbedding.toHomeomorph
    have he : ∀ w : V, β (e.symm w) = w := fun w => congrArg Subtype.val (e.apply_symm_apply w)
    have hc : Continuous fun w : V × I => ((e.symm w.1).1 + (g w.2 - g 0), (e.symm w.1).2) := by
      have := e.symm.continuous
      fun_prop
    refine ⟨V, hp ⟨0, p.source⟩, fun w => β ((e.symm w).1 + (g 1 - g 0), (e.symm w).2),
      fun w => ⟨⟨fun t => β ((e.symm w).1 + (g t - g 0), (e.symm w).2), ?_⟩, ?_, rfl⟩,
      hβ.isOpenEmbedding.continuous.comp hc, fun w => ?_, fun t => ?_⟩
    · exact hβ.isOpenEmbedding.continuous.comp (hc.comp (continuous_const.prodMk continuous_id))
    · simp [he]
    · exact (hβ.isLeafMap_iff hS (hc.comp (continuous_const.prodMk continuous_id))).2 fun _ =>
        .of_forall fun _ => rfl
    · have h0 : e.symm ⟨(of F).symm y, hp ⟨0, p.source⟩⟩ = (g 0, v) :=
        hβ.isOpenEmbedding.injective ((he _).trans
          ((congrArg (of F).symm p.source.symm).trans (hgp 0).symm))
      refine Eq.trans ?_ (hgp t)
      change β ((e.symm _).1 + (g t - g 0), (e.symm _).2) = _
      rw [h0, add_sub_cancel]

/-! ### Nearby paths in leaves -/

namespace Leafwise

theorem exists_path_eq {a b : Y} (c : Path (of F a) (of F b)) :
    ∃ (d : Path a b) (hd : IsLeafMap F d), path d hd = c :=
  ⟨c.map continuous_of_symm, isLeafMap_map c, rfl⟩

theorem path_trans {a b c : Y} {d : Path a b} {e : Path b c} (hd : IsLeafMap F d)
    (he : IsLeafMap F e) : path (d.trans e) (hd.trans he) = (path d hd).trans (path e he) := by
  refine Path.ext (funext fun t => ?_)
  change of F ((d.trans e) t) = _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- In a box a path in a leaf is homotopic in the leaf to one in a convex part that contains its
ends. -/
theorem exists_path_of_isBox (hS : IsCoorientation F S) {β : EuclideanSpace ℝ (Fin 2) × ℝ → Y}
    (hβ : IsBox S β) {B : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hB : Convex ℝ B) {x y : Leafwise F}
    (d : Path x y) (hd : ∀ t, (of F).symm (d t) ∈ range β) (hx : (of F).symm x ∈ β '' B)
    (hy : (of F).symm y ∈ β '' B) :
    ∃ c : Path x y, (∀ t, (of F).symm (c t) ∈ β '' B) ∧ c.Homotopic d := by
  obtain ⟨⟨x, v⟩, hxB, hx⟩ := hx
  obtain ⟨⟨y, w⟩, hyB, hy⟩ := hy
  obtain rfl := (of F).symm_apply_eq.1 hx.symm
  obtain rfl := (of F).symm_apply_eq.1 hy.symm
  obtain ⟨hdc, hdl⟩ := (continuous_of_comp_iff (F := F) (f := (of F).symm ∘ d)).1 d.continuous
  obtain ⟨g, r, hg, hgd⟩ := hβ.exists_leaf_comp_eq hS hdc hdl hd
  have h0 := hβ.isOpenEmbedding.injective ((hgd 0).trans (congrArg (of F).symm d.source))
  have h1 := hβ.isOpenEmbedding.injective ((hgd 1).trans (congrArg (of F).symm d.target))
  simp only [Prod.mk.injEq] at h0 h1
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨rfl, rfl⟩ := h1
  let f : C(EuclideanSpace ℝ (Fin 2), Leafwise F) := ⟨fun z => of F (β (z, r)),
    continuous_of_comp_iff.2 ⟨hβ.isOpenEmbedding.continuous.comp (by fun_prop),
      (hβ.isLeafMap_iff hS (by fun_prop)).2 fun _ => .of_forall fun _ => rfl⟩⟩
  let γ : Path (g 0) (g 1) := ⟨⟨g, hg⟩, rfl, rfl⟩
  have hd : d = γ.map f.continuous := Path.ext (funext fun t => (hgd t).symm)
  let c : Path (g 0) (g 1) := Path.segment (g 0) (g 1)
  refine ⟨c.map f.continuous, fun t => ⟨_, hB.lineMap_mem hxB hyB t.2, congrArg β ?_⟩, ?_⟩
  · exact Prod.ext (by simp [AffineMap.lineMap_apply, c]) (by simp [AffineMap.lineMap_apply])
  · rw [hd]
    exact (SimplyConnectedSpace.paths_homotopic c γ).map f

/-- The homotopy class of the beginning of a path, up to the parameter `t`. -/
def upTo {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (t : I) :
    Path.Homotopic.Quotient x (p t) :=
  .mk ((p.subpath 0 t).cast p.source.symm rfl)

theorem upTo_trans {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (s t : I) :
    (upTo p s).trans (.mk (p.subpath s t)) = upTo p t := by
  have key : ∀ {x x' y z : X} (h : x = x') (α : Path x' y) (β : Path y z) (γ : Path x' z),
      (α.trans β).Homotopic γ → ((α.cast h rfl).trans β).Homotopic (γ.cast h rfl) := by
    rintro x _ y z rfl α β γ h
    exact h
  exact Path.Homotopic.Quotient.eq.2
    (key _ _ _ _ ⟨Path.Homotopy.subpathTransSubpath p 0 s t⟩)

theorem homotopic_of_upTo {X : Type*} [TopologicalSpace X] {x y z : X} {p : Path x y} {q : Path x z}
    {c : Path (p 1) (q 1)} (h : (upTo p 1).trans (.mk c) = upTo q 1) :
    (p.trans (c.cast p.target.symm q.target.symm)).Homotopic q := by
  have key : ∀ (y' : X) (hy : y' = y) (z' : X) (hz : z' = z) (c : Path y' z'),
      ((p.cast rfl hy).trans c).Homotopic (q.cast rfl hz) →
      (p.trans (c.cast hy.symm hz.symm)).Homotopic q := by
    rintro _ rfl _ rfl c h
    exact h
  refine key _ p.target _ q.target c (Path.Homotopic.Quotient.eq.1 ?_)
  simpa [upTo] using h

variable {J : Type*} {l : Filter J}

/-- The paths `p u` tend to the path `γ` along the filter `l`, locally uniformly. -/
def TendstoPath (l : Filter J) (p : J → I → Y) (γ : I → Y) : Prop :=
  ∀ t, Tendsto (fun z : J × I => p z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 (γ t))

/-- The paths of a continuous family tend to each path of the family. -/
theorem TendstoPath.of_continuous {J : Type*} [TopologicalSpace J] {p : J → I → Y}
    (hp : Continuous fun z : J × I => p z.1 z.2) (u : J) : TendstoPath (𝓝 u) p (p u) := fun t => by
  rw [← nhds_prod_eq]
  exact hp.tendsto (u, t)

theorem TendstoPath.apply {p : J → I → Y} {γ : I → Y} (h : TendstoPath l p γ) (t : I) :
    Tendsto (fun u => p u t) l (𝓝 (γ t)) :=
  (h t).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem TendstoPath.eventually_forall {p : J → I → Y} {γ : I → Y} (h : TendstoPath l p γ)
    {K : Set I} (hK : IsCompact K) {O : Set Y} (hO : IsOpen O) (hγ : ∀ t ∈ K, γ t ∈ O) :
    ∀ᶠ u in l, ∀ t ∈ K, p u t ∈ O := by
  have := hK.mem_prod_nhdsSet_of_forall (l := l) (s := {z : J × I | p z.1 z.2 ∈ O}) fun t ht =>
    (h t).eventually (hO.mem_nhds (hγ t ht))
  exact (Eventually.curry (p := fun z => p z.1 z.2 ∈ O) this).mono fun _ h =>
    h.self_of_nhdsSet

/-- Paths in leaves that tend to `γ` and `δ` are joined at the parameter `t` by paths in leaves
within `W`, so that their beginnings become homotopic in the leaf. -/
def IsJoined (l : Filter J) (a : J → Leafwise F) (γ δ : I → Y) (t : I) (W : Set Y) : Prop :=
  ∀ (b b' : J → Leafwise F) (p : ∀ u, Path (a u) (b u)) (q : ∀ u, Path (a u) (b' u)),
    TendstoPath l (fun u r => (of F).symm (p u r)) γ →
    TendstoPath l (fun u r => (of F).symm (q u r)) δ →
    ∀ᶠ u in l, ∃ c : Path (p u t) (q u t), (∀ r, (of F).symm (c r) ∈ W) ∧
      (upTo (p u) t).trans (.mk c) = upTo (q u) t

theorem exists_isJoined (hS : IsCoorientation F S) (a : J → Leafwise F) {H : I × I → Y}
    (hH : Continuous H) (s t₀ : I) : ∃ N ∈ 𝓝 t₀, ∀ t ∈ N, ∀ t' ∈ N,
      (∀ W ∈ 𝓝 (H (s, t)), ∀ᶠ s' in 𝓝 s,
        IsJoined l a (fun r => H (s, r)) (fun r => H (s', r)) t W) →
      ∀ W ∈ 𝓝 (H (s, t')), ∀ᶠ s' in 𝓝 s,
        IsJoined l a (fun r => H (s, r)) (fun r => H (s', r)) t' W := by
  obtain ⟨β, hβ, ht₀, -⟩ := hS.exists_isBox (H (s, t₀)) univ_mem
  have hβo := hβ.isOpenEmbedding.isOpen_range
  obtain ⟨M, hM, N, hN, hMN⟩ := mem_nhds_prod_iff.1
    (hH.continuousAt.preimage_mem_nhds (hβo.mem_nhds ht₀))
  obtain ⟨c, d, -, hcd, hcdN⟩ := exists_Icc_mem_subset_of_mem_nhds hN
  refine ⟨Icc c d, hcd, fun t ht t' ht' h W hW => ?_⟩
  have hs := mem_of_mem_nhds hM
  have htt' : uIcc t t' ⊆ N := (ordConnected_Icc.uIcc_subset ht ht').trans hcdN
  obtain ⟨w, hw⟩ : H (s, t') ∈ range β := hMN ⟨hs, hcdN ht'⟩
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1
    (hβ.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds (by rwa [hw]))
  have hB : IsOpen (β '' Metric.ball w r) := hβ.isOpenEmbedding.isOpenMap _ Metric.isOpen_ball
  have hwB : H (s, t') ∈ β '' Metric.ball w r := ⟨w, Metric.mem_ball_self hr, hw⟩
  have hHt : Continuous fun s => H (s, t') := by fun_prop
  filter_upwards [h (range β) (hβo.mem_nhds (hMN ⟨hs, hcdN ht⟩)), hM,
    hHt.continuousAt.eventually (hB.mem_nhds hwB)] with s' h1 h2 h3 b b' p q hp hq
  filter_upwards [h1 b b' p q hp hq,
    hp.eventually_forall isCompact_uIcc hβo fun r hr => hMN ⟨hs, htt' hr⟩,
    hq.eventually_forall isCompact_uIcc hβo fun r hr => hMN ⟨h2, htt' hr⟩,
    (hp.apply t').eventually (hB.mem_nhds hwB), (hq.apply t').eventually (hB.mem_nhds h3)]
    with u ⟨c, hc, e⟩ k1 k2 k3 k4
  let d := ((p u).subpath t' t).trans (c.trans ((q u).subpath t t'))
  have hd : range d ⊆ (of F).symm ⁻¹' range β := by
    rw [Path.trans_range, Path.trans_range, Path.range_subpath, Path.range_subpath, uIcc_comm]
    exact union_subset (image_subset_iff.2 k1)
      (union_subset (range_subset_iff.2 hc) (image_subset_iff.2 k2))
  obtain ⟨c', hc', e'⟩ := exists_path_of_isBox hS hβ (convex_ball w r) d
    (fun r => hd (mem_range_self r)) k3 k4
  refine ⟨c', fun r => image_subset_iff.2 hrW (hc' r), ?_⟩
  rw [Path.Homotopic.Quotient.eq.2 e', Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, upTo_trans,
    ← Path.Homotopic.Quotient.trans_assoc, e, upTo_trans]

theorem eventually_isJoined (hS : IsCoorientation F S) (a : J → Leafwise F) {H : I × I → Y}
    (hH : Continuous H) (s t : I) : ∀ W ∈ 𝓝 (H (s, t)), ∀ᶠ s' in 𝓝 s,
      IsJoined l a (fun r => H (s, r)) (fun r => H (s', r)) t W := by
  refine PreconnectedSpace.induction₂' (fun t t' => (∀ W ∈ 𝓝 (H (s, t)), ∀ᶠ s' in 𝓝 s,
      IsJoined l a (fun r => H (s, r)) (fun r => H (s', r)) t W) →
    ∀ W ∈ 𝓝 (H (s, t')), ∀ᶠ s' in 𝓝 s,
      IsJoined l a (fun r => H (s, r)) (fun r => H (s', r)) t' W) (fun t => ?_)
    ⟨fun _ _ _ h h' => h' ∘ h⟩ 0 t fun W hW => .of_forall fun s' b b' p q hp hq => ?_
  · obtain ⟨N, hN, h⟩ := exists_isJoined (l := l) hS a hH s t
    filter_upwards [hN] with t' ht'
    exact ⟨h t (mem_of_mem_nhds hN) t' ht', h t' ht' t (mem_of_mem_nhds hN)⟩
  · filter_upwards [(hp.apply 0).eventually hW] with u hu
    refine ⟨(Path.refl (a u)).cast (p u).source (q u).source, fun r => ?_, ?_⟩
    · rwa [(p u).source] at hu
    · refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun r => ?_))
      simp [Path.trans_apply]

/-- A path in a leaf is a limit of paths in leaves with given beginnings nearby. -/
theorem exists_tendstoPath (hS : IsCoorientation F S) {x y : Y} {d : Path x y}
    (hd : IsLeafMap F d) {a : J → Y} (ha : Tendsto a l (𝓝 x)) :
    ∃ (b : J → Leafwise F) (p : ∀ u, Path (of F (a u)) (b u)),
      TendstoPath l (fun u r => (of F).symm (p u r)) d := by
  obtain ⟨V, hx, h, Φ, hΦ, hl, hΦd⟩ := hS.exists_slide hd
  have hp : ∀ u, ∃ (b : Leafwise F) (p : Path (of F (a u)) b), ∀ (hu : a u ∈ V) (t : I),
      (of F).symm (p t) = Φ ⟨a u, hu⟩ t := fun u => by
    by_cases hu : a u ∈ V
    · exact ⟨_, path (Φ ⟨a u, hu⟩) (hl _), fun _ _ => rfl⟩
    · exact ⟨_, Path.refl _, fun h => absurd h hu⟩
  choose b p hp using hp
  classical
  let Ψ : Y × I → Y := fun w => if hw : w.1 ∈ V then Φ ⟨w.1, hw⟩ w.2 else w.1
  have hΨV : ∀ (w : V) (t : I), Ψ (w, t) = Φ w t := fun w t => by simp [Ψ]
  have hΨ : ∀ t, ContinuousAt Ψ (x, t) := fun t =>
    ((V.isOpen.isOpenEmbedding_subtypeVal.prodMap .id).continuousAt_iff
      (x := ((⟨x, hx⟩ : V), t))).1
        (hΦ.continuousAt.congr (.of_forall fun w => (hΨV w.1 w.2).symm))
  refine ⟨b, p, fun t => ?_⟩
  have h1 : Tendsto (fun z : J × I => Ψ (a z.1, z.2)) (l ×ˢ 𝓝 t) (𝓝 (d t)) := by
    rw [← hΦd t, ← hΨV]
    refine (hΨ t).tendsto.comp ?_
    rw [nhds_prod_eq]
    exact (ha.comp tendsto_fst).prodMk tendsto_snd
  refine h1.congr' ?_
  filter_upwards [tendsto_fst.eventually (ha.eventually (V.isOpen.mem_nhds hx))] with z hz
  exact (hΨV ⟨_, hz⟩ _).trans (hp z.1 hz z.2).symm

end Leafwise

/-- **Paths in leaves close to homotopic ones.**  If the paths `p u` and `q u` in leaves have the
same beginnings and tend to paths that are homotopic in their leaf, then they are homotopic in
theirs, up to a short path at the end. -/
theorem IsLeafHomotopic.eventually_exists (hS : IsCoorientation F S) {J : Type*} {l : Filter J}
    {a b b' : J → Y} {p : ∀ u, Path (a u) (b u)} {q : ∀ u, Path (a u) (b' u)}
    (hpF : ∀ u, IsLeafMap F (p u)) (hqF : ∀ u, IsLeafMap F (q u)) {x y : Y} {γ δ : Path x y}
    (h : IsLeafHomotopic F γ δ) (hp : Leafwise.TendstoPath l (fun u => p u) γ)
    (hq : Leafwise.TendstoPath l (fun u => q u) δ) {W : Set Y} (hW : W ∈ 𝓝 y) :
    ∀ᶠ u in l, ∃ c : Path (b u) (b' u), IsLeafMap F c ∧ range c ⊆ W ∧
      IsLeafHomotopic F ((p u).trans c) (q u) := by
  obtain ⟨H, hH⟩ := h
  have ha : Tendsto a l (𝓝 x) := by simpa using hp.apply 0
  have hHs : ∀ s, IsLeafMap F (H.eval s) := fun s =>
    (Leafwise.continuous_of_comp_iff.1 ((Leafwise.continuous_of_comp_iff.2 ⟨H.continuous, hH⟩).comp
      (continuous_const.prodMk continuous_id : Continuous fun t : I => (s, t)))).2
  have key : Leafwise.IsJoined l (fun u => Leafwise.of F (a u)) (fun r => H (0, r))
      (fun r => H (1, r)) 1 W := by
    refine PreconnectedSpace.induction₂' (fun s s' => Leafwise.IsJoined l
      (fun u => Leafwise.of F (a u)) (fun r => H (s, r)) (fun r => H (s', r)) 1 W) (fun s => ?_)
      ⟨fun s t r h h' b b' p q hp hq => ?_⟩ 0 1
    · filter_upwards [Leafwise.eventually_isJoined (l := l) hS (fun u => Leafwise.of F (a u))
        H.continuous s 1 W (by simpa using hW)] with s' h
      refine ⟨h, fun b b' p q hp hq => ?_⟩
      filter_upwards [h b' b q p hq hp] with u ⟨c, hc, e⟩
      refine ⟨c.symm, fun r => hc _, ?_⟩
      rw [← e, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    · obtain ⟨k, g, hg⟩ := Leafwise.exists_tendstoPath hS (hHs t) ha
      filter_upwards [h b k p g hp hg, h' k b' g q hg hq] with u ⟨c, hc, e⟩ ⟨c', hc', e'⟩
      refine ⟨c.trans c', fun r => ?_, ?_⟩
      · rw [Path.trans_apply]
        split_ifs
        exacts [hc _, hc' _]
      · rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, e, e']
  rw [show (fun r => H (0, r)) = γ from funext H.apply_zero,
    show (fun r => H (1, r)) = δ from funext H.apply_one] at key
  filter_upwards [key _ _ (fun u => Leafwise.path (p u) (hpF u))
    (fun u => Leafwise.path (q u) (hqF u)) hp hq] with u ⟨c, hc, e⟩
  obtain ⟨d, hd, h⟩ := Leafwise.exists_path_eq (F := F) (a := b u) (b := b' u)
    (c.cast (Leafwise.path (p u) (hpF u)).target.symm (Leafwise.path (q u) (hqF u)).target.symm)
  refine ⟨d, hd, range_subset_iff.2 fun r => ?_,
    (Leafwise.isLeafHomotopic_iff ((hpF u).trans hd) (hqF u)).2 ?_⟩
  · exact (congrArg (fun e => (Leafwise.of F).symm (e r)) h).symm.subst (motive := (· ∈ W)) (hc r)
  · rw [Leafwise.path_trans (hpF u) hd, h]
    exact Leafwise.homotopic_of_upTo e

/-- If two paths of continuous families of paths in leaves are homotopic in their leaf, then so are
the paths nearby, up to a short path at the end. -/
theorem eventually_exists_isLeafHomotopic (hS : IsCoorientation F S) {J : Type*}
    [TopologicalSpace J] {a b b' : J → Y} {p : ∀ u, Path (a u) (b u)} {q : ∀ u, Path (a u) (b' u)}
    (hp : Continuous fun z : J × I => p z.1 z.2) (hq : Continuous fun z : J × I => q z.1 z.2)
    (hpF : ∀ u, IsLeafMap F (p u)) (hqF : ∀ u, IsLeafMap F (q u)) {u₀ : J} (hb : b u₀ = b' u₀)
    (h : IsLeafHomotopic F (p u₀) ((q u₀).cast rfl hb)) {W : Set Y} (hW : W ∈ 𝓝 (b u₀)) :
    ∀ᶠ u in 𝓝 u₀, ∃ c : Path (b u) (b' u), IsLeafMap F c ∧ range c ⊆ W ∧
      IsLeafHomotopic F ((p u).trans c) (q u) :=
  h.eventually_exists hS hpF hqF (.of_continuous hp u₀) (.of_continuous hq u₀) hW

end FurtherProofs.GraphManifold
