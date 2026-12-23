/-
Every minimal set of a taut foliation contains a smooth simple loop with holonomy.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.Germs
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.LeafSurface
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.ParallelPath
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.Proofs.SmoothLoop
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.Rises

/-!
# Leaf loops with holonomy

A minimal set `K` of a taut foliation of a closed three-manifold with finite first homology contains
a leaf with holonomy: in the universal cover some deck transformation fixes the leaf and moves
leaves over `K` close to it.  The action of the deck transformations near the leaf gives every loop
of the leaf a value in a group without elements of order two, so some value other than one is taken
on a smooth simple loop.  The paths parallel to this loop that start in `K` are not all closed.

## Main results

* `IsMinimalSet.exists_forall_smul_eq`: loops along which the parallel paths are closed have deck
  transformations that fix the leaves nearby.
* `IsMinimalSet.exists_isLeafLoop`
-/

open Set Filter Topology Topology.Pseudogroup FurtherProofs.GraphManifold
open scoped unitInterval

noncomputable section

namespace FurtherProofs.TautFoliation

universe u

/-! ### Values of paths -/

/-- The values of the images of paths. -/
theorem IsPathHom.comp {X Z G : Type*} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    {τ : ∀ ⦃a b : X⦄, Path a b → G} (hτ : IsPathHom τ) {j : Z → X} (hj : Continuous j) :
    IsPathHom fun ⦃a b : Z⦄ (p : Path a b) => τ (p.map hj) where
  trans p q := by rw [Path.map_trans, hτ.trans]
  eq_of_homotopic h := hτ.eq_of_homotopic (h.map ⟨j, hj⟩)

/-- The values of the paths of a part of a space, mapped to another group; the other paths have the
value one. -/
theorem IsPathHom.exists_comp {X Γ G : Type*} [TopologicalSpace X] [Group Γ] [Group G]
    {κ : ∀ ⦃a b : X⦄, Path a b → Γ} (hκ : IsPathHom κ) {P : X → Prop} {H : Subgroup Γ}
    (hP : ∀ ⦃a b : X⦄ (p : Path a b), P a → P b ∧ κ p ∈ H) (f : H →* G) :
    ∃ τ : ∀ ⦃a b : X⦄, Path a b → G, IsPathHom τ ∧
      (∀ ⦃a b : X⦄ (p : Path a b) (ha : P a), τ p = f ⟨κ p, (hP p ha).2⟩) ∧
        ∀ ⦃a b : X⦄ (p : Path a b), ¬ P a → τ p = 1 := by
  classical
  refine ⟨fun a b p => if ha : P a then f ⟨κ p, (hP p ha).2⟩ else 1, ⟨fun {a b c} p q => ?_,
    fun {a b p q} h => ?_⟩, fun a b p ha => dif_pos ha, fun a b p ha => dif_neg ha⟩
  · by_cases ha : P a
    · rw [dif_pos ha, dif_pos ha, dif_pos (hP p ha).1, ← map_mul]
      exact congrArg f (Subtype.ext (hκ.trans p q))
    · rw [dif_neg ha, dif_neg ha, dif_neg fun hb => ha (hP p.symm hb).1, one_mul]
  · simp only [hκ.eq_of_homotopic h]

open Path.Homotopic.Quotient in
/-- Paths from a base point to all points turn the paths of a space into elements of the fundamental
group. -/
theorem exists_isPathHom {X : Type*} [TopologicalSpace X] {x : X}
    (q : ∀ y, Path.Homotopic.Quotient x y) :
    ∃ κ : ∀ ⦃a b : X⦄, Path a b → FundamentalGroup X x, IsPathHom κ ∧
      ∀ ⦃a b : X⦄ (p : Path a b), (κ p).toPath.trans ((q a).trans (mk p)) = q b := by
  refine ⟨fun a b p => .fromPath ((q b).trans ((mk p.symm).trans (q a).symm)),
    ⟨fun {a b c} p p' => ?_, fun h => ?_⟩, fun a b p => ?_⟩
  · show _ = ((q c).trans ((mk p'.symm).trans (q b).symm)).trans
      ((q b).trans ((mk p.symm).trans (q a).symm))
    simp only [trans_assoc, Path.trans_symm, mk_trans]
    rw [← trans_assoc (q b).symm, symm_trans, refl_trans]
  · simp only [Path.Homotopic.Quotient.eq.2 h.symm₂]
  · show ((q b).trans ((mk p.symm).trans (q a).symm)).trans ((q a).trans (mk p)) = q b
    rw [trans_assoc, trans_assoc, ← trans_assoc (q a).symm, symm_trans, refl_trans, mk_symm,
      symm_trans, trans_refl]

/-! ### Parallel paths and deck transformations -/

variable {M : Type u} [TopologicalSpace M] {F : CodimensionFoliation 3 1 M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))} {x : M} {K : Set M}

theorem IsFlowAtlas.isCoorientation (hS : IsFlowAtlas F S) : IsCoorientation F S :=
  ⟨hS.subset, hS.exists_mem_source, fun _ hφ _ hψ => hS.preservesTransverseDirection hφ hψ⟩

/-- A parallel path runs in a leaf. -/
theorem IsParallelPath.isLeafMap (hS : S ⊆ F.charts) {V : Set (M × M)} {γ Γ : ℝ → M}
    (h : IsParallelPath S V γ Γ) (hΓ : Continuous fun t : I => Γ t) :
    IsLeafMap F fun t : I => Γ t := fun t ψ hψ ht => by
  obtain ⟨φ, hφ, he⟩ := h t t.2
  have he' : ∀ᶠ s : I in 𝓝 t, Γ s ∈ φ.source ∧ (φ (Γ s)).2 = (φ (Γ t)).2 := by
    rw [nhdsWithin_eq_map_subtype_coe t.2, eventually_map] at he
    exact he.mono fun s hs => ⟨hs.2.1, hs.2.2.2.1⟩
  filter_upwards [he', hΓ.continuousAt.eventually (eventually_snd_eq_iff (hS hφ) hψ
    he'.self_of_nhds.1 ht)] with s h1 h2
  exact h2.1 h1.2

open LeafSpace UniversalCover

/-- A deck transformation, on the leaf through the end of a path. -/
theorem smul_mk_eq {y : M} {s : FundamentalGroup M x} {g h : Path.Homotopic.Quotient x y}
    (e : s.toPath.trans g = h) : s • LeafSpace.mk F h = LeafSpace.mk F g := by
  refine congrArg (LeafSpace.mk F) (?_ : s.toPath.symm.trans h = g)
  rw [← e, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- If the holonomy along a loop in a leaf moves no point of `K` near the loop, then the deck
transformation of the loop fixes the nearby leaves over `K`. -/
theorem IsMinimalSet.exists_forall_smul_eq [PathConnectedSpace M] [PartialOrder (LeafSpace F x)]
    [IsLeafOrder (LeafSpace F x)] (hS : IsFlowAtlas F S)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (hK : IsMinimalSet F K) {γ : ℝ → M}
    (hγ : Continuous γ) (hl : IsLeafMap F γ) (hn : ¬ MovesNear S K γ) {a : M} {w : Path a a}
    (hw : ∀ t : I, w t = γ t) {q : Path.Homotopic.Quotient x a} {s : FundamentalGroup M x}
    (hs : s.toPath.trans (q.trans (.mk w)) = q) :
    ∃ u v, u < LeafSpace.mk F q ∧ LeafSpace.mk F q < v ∧
      ∀ t ∈ leavesOver F x K, u < t → t < v → s • t = t := by
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  have hπ := isCoveringMap_proj (x₀ := x) hsc
  have hco := hS.isCoorientation
  obtain ⟨V, hV, hn⟩ : ∃ V ∈ 𝓝ˢ (diagonal M), ∀ Γ, IsParallelPath S V γ Γ → Γ 0 ∈ K →
      Γ 1 = Γ 0 := by
    simpa [MovesNear] using hn
  obtain rfl : γ 0 = a := by rw [← w.source, hw, Icc.coe_zero]
  obtain ⟨φ, hφ, haφ⟩ := hS.exists_mem_source (γ 0)
  obtain ⟨R, hR, hR0⟩ := exists_isRibbon hS hγ hl hφ haφ
  set c := (φ (γ 0)).2
  have h1 : ∀ᶠ r in 𝓝 (c 0), (∀ t ∈ Icc (0 : ℝ) 1, ContinuousWithinAt
      (fun p : ℝ × Line => R p.1 p.2) (Icc 0 1 ×ˢ univ) (t, coordOne r)) ∧
      IsParallelPath S V γ (fun t => R t (coordOne r)) ∧
        ((φ (γ 0)).1, coordOne r) ∈ φ.target := by
    have h2 : Tendsto coordOne (𝓝 (c 0)) (𝓝 c) :=
      coordOne.continuous.tendsto' _ _ (coordOne_apply_zero c)
    have h3 : ContinuousAt (fun u : Line => ((φ (γ 0)).1, u)) c := by fun_prop
    exact h2.eventually ((hR.eventually_continuousWithinAt hγ).and
      ((hR.eventually_isParallelPath hγ hV).and
        (h3.eventually (φ.open_target.mem_nhds (φ.map_source haφ)))))
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨g, hg, hgo, ⟨v, hv⟩, hgr⟩ := exists_strictMono_isOpenEmbedding (c 0) hε
  have h1 := fun r => h1 (g r) (hgr ⟨r, rfl⟩)
  have hgc := hgo.continuous
  have hH : Continuous fun p : I × ℝ => R p.1 (coordOne (g p.2)) :=
    continuous_iff_continuousAt.2 fun p => Tendsto.comp
      (f := fun q : I × ℝ => ((q.1 : ℝ), coordOne (g q.2))) ((h1 p.2).1 p.1 p.1.2)
        (tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (by fun_prop) _ _ rfl,
          .of_forall fun q => ⟨q.1.2, mem_univ _⟩⟩)
  -- the lift of the vertical line and of the ribbon
  obtain ⟨B, ⟨hBv, hB⟩, -⟩ := hπ.existsUnique_continuousMap_lifts
    ⟨fun r => R (0 : I) (coordOne (g r)), hH.comp (continuous_const.prodMk continuous_id)⟩ v
      ⟨γ 0, q⟩ (by
        simp [hv, coordOne_apply_zero, hR0, c, φ.left_inv haφ]
        rfl)
  let T : C(I × ℝ, UniversalCover M x) := hπ.liftHomotopy ⟨_, hH⟩ B fun r => (congrFun hB r).symm
  have hT (p : I × ℝ) : (T p).proj = R p.1 (coordOne (g p.2)) :=
    congrFun (hπ.liftHomotopy_lifts _ _ _) p
  have hT0 (r : ℝ) : T (0, r) = B r := hπ.liftHomotopy_zero _ _ _ r
  have hB (r : ℝ) : (B r).proj = R 0 (coordOne (g r)) := congrFun hB r
  have hBφ (r : ℝ) : φ (B r).proj = ((φ (γ 0)).1, coordOne (g r)) := by
    rw [hB, hR0, φ.right_inv (h1 r).2.2]
  have hBh (r : ℝ) : IsHeightAt S (fun r => (B r).proj) (fun r => r) r :=
    (hco.isHeightAt_iff (f := fun r => (B r).proj) (hπ.continuous.comp B.continuous).continuousAt hφ
      (by
        rw [hB, hR0]
        exact φ.map_target (h1 r).2.2)).2 (.of_forall fun p => by
          simp only [hBφ]
          exact (hg.lt_iff_lt (a := p.1) (b := p.2)).symm)
  have hmono : StrictMono fun r => LeafSpace.mk F (B r).2 := fun r r' h =>
    (hlt _ _).2 (isBelow_of_isHeightAt hsc ((Path.segment r r').map B.continuous) fun s =>
      ((hBh _).comp (Path.segment r r').continuous.continuousAt).congr <| .of_forall fun p => by
        simp [AffineMap.lineMap_apply, h])
  let D (z : UniversalCover M x) : UniversalCover M x := ⟨z.1, s.toPath.symm.trans z.2⟩
  have hD : Continuous D := by
    let _ := mulAction x
    exact (isQuotientCoveringMap_proj hsc).continuous_const_smul (.op (.fromPath s.toPath.symm))
  have hT1 : T (1, v) = D (B v) := by
    obtain ⟨c', h0, h1, hc'⟩ : ∃ c : C(I, UniversalCover M x), c 0 = ⟨γ 0, q⟩ ∧
        c 1 = ⟨γ 0, q.trans (.mk w)⟩ ∧ ∀ t, (c t).proj = w t := by
      obtain ⟨c, hc⟩ := exists_lift hsc (z := ⟨γ 0, q⟩) (w := ⟨γ 0, q.trans (.mk w)⟩) (t := w) rfl
      exact ⟨c.toContinuousMap, c.source, c.target, hc⟩
    have h := congrFun (hπ.eq_of_comp_eq (g₁ := fun t => T (t, v)) (by fun_prop) c'.continuous
      (funext fun t => ?_) 0 ?_) 1
    · refine h.trans (h1.trans ?_)
      rw [hBv]
      refine congrArg (Sigma.mk (γ 0)) ?_
      rw [← congrArg s.toPath.symm.trans hs, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    · show (T (t, v)).proj = (c' t).proj
      rw [hT, hc', hw, hv, coordOne_apply_zero, hR.apply_self t.2]
    · rw [hT0, hBv, h0]
  obtain ⟨e, he, hπe⟩ := hπ.isLocalHomeomorph (T (1, v))
  have h2 : ∀ᶠ r in 𝓝 v, T (1, r) ∈ e.source ∧ D (B r) ∈ e.source := by
    have h3 : Tendsto (fun r => D (B r)) (𝓝 v) (𝓝 (T (1, v))) :=
      (hD.comp B.continuous).tendsto' _ _ hT1.symm
    have h4 : Tendsto (fun r => T (1, r)) (𝓝 v) (𝓝 (T (1, v))) :=
      Continuous.tendsto (by fun_prop) v
    exact (h4.eventually (e.open_source.mem_nhds he)).and
      (h3.eventually (e.open_source.mem_nhds he))
  obtain ⟨r₁, r₂, hr, hr₁₂⟩ := mem_nhds_iff_exists_Ioo_subset.1 h2
  have hBq : LeafSpace.mk F (B v).2 = LeafSpace.mk F q :=
    congrArg (fun z : UniversalCover M x => LeafSpace.mk F z.2) hBv
  refine ⟨LeafSpace.mk F (B r₁).2, LeafSpace.mk F (B r₂).2, (hmono hr.1).trans_eq hBq,
    hBq.symm.trans_lt (hmono hr.2), fun t ht h3 h4 => ?_⟩
  obtain ⟨r, hr, rfl⟩ := exists_mk_eq_of_strictMono hco hlt B.continuous hmono h3 h4
  have h5 := hn _ (h1 r).2.1 (hB r ▸ (mk_mem_leavesOver_iff hK).1 ht)
  have h6 : T (1, r) = D (B r) := e.injOn (hr₁₂ hr).1 (hr₁₂ hr).2 (by
    rw [← hπe, hT]
    exact h5.trans (hB r).symm)
  refine (congrArg (fun z : UniversalCover M x => LeafSpace.mk F z.2) h6).symm.trans ?_
  rw [← hT0]
  refine (mk_eq_of_isLeafMap hsc ⟨⟨fun t => T (t, r), by fun_prop⟩, rfl, rfl⟩ ?_).symm
  have h7 := (h1 r).2.1.isLeafMap hS.subset (hH.comp (continuous_id.prodMk continuous_const))
  exact (funext fun t => hT (t, r) : (fun t : I => (T (t, r)).proj) = _) ▸ h7

open Leafwise in
/-- **Leaf loops with holonomy.**  Let `K` be a minimal set of a taut foliation of a closed
three-manifold with finite first homology.  The holonomy along some smooth simple loop in a leaf
moves points of `K` arbitrarily near the loop. -/
theorem IsMinimalSet.exists_isLeafLoop [CompactSpace M] [PathConnectedSpace M]
    [TopologicalSpace.MetrizableSpace M] (x : M) [Finite (Abelianization (FundamentalGroup M x))]
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) (hS : IsFlowAtlas F S)
    (hF : IsTopologicallyTaut F) (hK : IsMinimalSet F K) :
    ∃ γ, IsLeafLoop S γ ∧ MovesNear S K γ := by
  have hco := hS.isCoorientation
  have := locallyPathConnectedSpace_of_foliation F
  have hV := nullLoopsClosed_of_isTopologicallyTaut hco hF hM
  obtain ⟨_, hlt, _⟩ := LeafSpace.exists_isLeafOrder hco
    (fun t d ht hd => ht.not_homotopic hco hV hd) x
  obtain ⟨ρ, hρ⟩ := LeafSpace.exists_hom_orderIso hlt
  obtain ⟨g, l, hl, k, hk, hgl, hg⟩ := hK.hasAttractingPoint hco hF
    (fun _ => not_isCompact_of_isTopologicallyTaut hco hF hM) hlt hρ
  have hinv := (isMinimalAction_leavesOver hco hlt hρ hK).map_mem
  obtain ⟨z, hz⟩ : ∃ z : UniversalCover M x, LeafSpace.mk F z.2 = l := Quot.exists_rep l
  obtain ⟨u, v, hu, hv, -⟩ := exists_forall_exists_mk_eq hco hlt z univ_mem
  rw [hz] at hu hv
  obtain ⟨H, G, _, f, hH, hG, hf⟩ := exists_germ_hom ρ hinv hu hv
  -- classes of paths to all points, which end in the leaf `l` where this is possible
  have hq (y : M) : ∃ q : Path.Homotopic.Quotient x y, ∀ q' : Path.Homotopic.Quotient x y,
      LeafSpace.mk F q' = l → LeafSpace.mk F q = l := by
    by_cases h : ∃ q' : Path.Homotopic.Quotient x y, LeafSpace.mk F q' = l
    · exact ⟨h.choose, fun _ _ => h.choose_spec⟩
    · exact ⟨.mk (PathConnectedSpace.somePath x y), fun q' hq' => (h ⟨q', hq'⟩).elim⟩
  choose q hq using hq
  obtain ⟨κ, hκ, hκq⟩ := exists_isPathHom q
  have hP {a b : M} (p : Path a b) (hp : IsLeafMap F p) (ha : LeafSpace.mk F (q a) = l) :
      LeafSpace.mk F (q b) = l ∧ κ p ∈ H := by
    have h1 := (mk_eq_mk_iff.2 ⟨p, hp, rfl⟩).symm.trans ha
    have h2 := hq _ _ h1
    refine ⟨h2, (hH _).2 ?_⟩
    rw [hρ, ← h2, smul_mk_eq (hκq p), h1, h2]
  obtain ⟨τ, hτ, hτf, hτ1⟩ := (hκ.comp (continuous_of_symm (F := F))).exists_comp
    (P := fun a => LeafSpace.mk F (q ((of F).symm a)) = l)
    (fun a b p => hP (p.map continuous_of_symm)
      ((continuous_of_comp_iff (F := F) (f := (of F).symm ∘ p)).1 p.continuous).2) f
  -- a loop whose deck transformation moves leaves close to `l`
  obtain ⟨y, hz⟩ : ∃ y, LeafSpace.mk F (q y) = l := ⟨z.1, hq z.1 z.2 hz⟩
  have hgz : LeafSpace.mk F (q y) = LeafSpace.mk F (g.toPath.symm.trans (q y)) :=
    (hz.trans hgl.symm).trans ((congrArg (ρ g) hz).symm.trans (hρ g _))
  obtain ⟨δ, hδ, hgδ⟩ := mk_eq_mk_iff.1 hgz
  have hκδ : (κ δ).toPath.trans g.toPath.symm = .refl x :=
    (Path.Homotopic.Quotient.trans_right_cancel_iff (q y)).1 (by
      rw [Path.Homotopic.Quotient.trans_assoc, hgδ, hκq, Path.Homotopic.Quotient.refl_trans])
  have hκδ : g = κ δ := inv_mul_eq_one.1 hκδ
  have hτδ : τ (Leafwise.path δ hδ) ≠ 1 := fun h => by
    rw [hτf (Leafwise.path δ hδ) hz, hf] at h
    obtain ⟨u, v, hu, hv, h⟩ := h
    obtain ⟨t, ht, h1, h2, h3⟩ := exists_ne_of_attracting hinv hk hgl hg hu hv
    refine h3 (Eq.trans ?_ (h t ht h1 h2))
    rw [hκδ]
    rfl
  obtain ⟨_, _, hL⟩ := hS.exists_isManifold
  obtain ⟨c, hc, hcp, hci, hcs, hcτ⟩ := hτ.exists_smooth_loop hG _ hτδ
  obtain ⟨hγ, hγl⟩ := (continuous_of_comp_iff (F := F) (f := (of F).symm ∘ c)).1 hc
  refine ⟨(of F).symm ∘ c, ⟨fun t => congrArg (of F).symm (hcp t), fun s hs t ht h => ?_,
    fun t => ?_⟩, by_contra fun hn => ?_⟩
  · obtain ⟨n, rfl⟩ := hci s t ((of F).symm.injective h)
    obtain rfl : n = 0 := by
      have h1 : -1 < n := by exact_mod_cast (by linarith [hs.2, ht.1] : (-1 : ℝ) < n)
      have h2 : n < 1 := by exact_mod_cast (by linarith [hs.1, ht.2] : (n : ℝ) < 1)
      omega
    simp
  · obtain ⟨φ, hφ, htφ, hφc⟩ := hL ((of F).symm (c t))
    refine ⟨φ, hφ, (hγ.continuousAt.eventually (φ.open_source.mem_nhds htφ)).and
      (hγl t φ (hS.subset hφ) htφ), ?_⟩
    simp only [← hφc]
    exact hcs t
  have h0 : c 1 = c 0 := by simpa using hcp 0
  let w : Path (c 0) (c 0) := ⟨⟨fun t => c t, by fun_prop⟩, by simp, by simp [h0]⟩
  refine hcτ w (fun t => rfl) ?_
  by_cases hw : LeafSpace.mk F (q ((of F).symm (c 0))) = l
  · have h1 := hK.exists_forall_smul_eq hS hlt hγ hγl hn (w := w.map continuous_of_symm)
      (fun t => rfl) (hκq _)
    rw [hτf w hw, hf]
    simpa only [hρ, hw] using h1
  · exact hτ1 w hw

end FurtherProofs.TautFoliation
