/-
The domains of the maps of long neck models swallow a compact set of old tuples.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# Old tuples in the domain of a long neck

A compact set of old tuples in which a tuple with a point at the centre is a crossing tuple lies,
for short parameters, in the set that `Θ` is defined on: away from the crossing tuples the points
keep a distance from the centre, and near one exactly one point is inside `‖ζ‖ < 1` and moving it
to the centre gives a tuple near the crossing tuple.

## Main results

* `FloerAnalysis.Stab.StabSetup.eventually_isFit_of_isCompact`: compact sets.
* `FloerAnalysis.Stab.StabSetup.mem_crossings_of_mem_range`: the values of the discs of index at
  most one with a point at the centre.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  (S : StabSetup D A J)

open Classical in
/-- The condition on a tuple under which a long neck of parameter `t` has it in its domain. -/
def StabSetup.IsFit (O : Set (SymmetricProductSpace D.Surface D.d)) (t : ℝ)
    (x : SymmetricProductSpace D.Surface D.d) : Prop :=
  (∀ a ∈ points x, a ∉ (S.coord.coord 0).symm '' closedBall 0 (2 * t ^ 5)) ∨
    ((points x).countP (fun a => a ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 a‖ < 1) = 1 ∧
      SymmetricProductSpace.map (collapseDisc S.coord 1) x ∈ O)

/-- Near a tuple, for short parameters, all tuples fit, if it has no point at the centre or is a
crossing tuple. -/
theorem StabSetup.eventually_isFit {O : Set (SymmetricProductSpace D.Surface D.d)}
    (hO : IsOpen O) (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) {x : SymmetricProductSpace D.Surface D.d}
    (hx : S.coord.point 0 ∈ points x → x ∈ S.crossings) :
    ∀ᶠ q : ℝ × SymmetricProductSpace D.Surface D.d in 𝓝[>] 0 ×ˢ 𝓝 x,
      S.IsFit O q.1 q.2 := by
  classical
  obtain ⟨p, rfl⟩ := mk_surjective x
  by_cases hp : S.coord.point 0 ∈ points (SymmetricProductSpace.mk p)
  · obtain ⟨-, hn, hout⟩ := S.points_crossing _ (hx hp)
    obtain ⟨k₀, hk₀⟩ := mem_points_mk.1 hp
    have hinj := nodup_points_mk.1 hn
    set In : Set D.Surface := (S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' ball 0 1 with hIn
    set Out : Set D.Surface := ((S.coord.coord 0).symm '' closedBall 0 1)ᶜ with hOut
    have hcont : Continuous fun q : Fin D.d → D.Surface =>
        SymmetricProductSpace.mk (Function.update q k₀ (S.coord.point 0)) :=
      SymmetricProductSpace.mk.continuous.comp (continuous_id.update k₀ continuous_const)
    set V : Set (Fin D.d → D.Surface) :=
      (Set.univ.pi fun k => if k = k₀ then In else Out) ∩
        (fun q => SymmetricProductSpace.mk (Function.update q k₀ (S.coord.point 0))) ⁻¹' O with hV
    have hVo : IsOpen V := by
      refine (isOpen_set_pi finite_univ fun k _ => ?_).inter (hO.preimage hcont)
      split_ifs
      exacts [(S.coord.coord 0).isOpen_inter_preimage isOpen_ball,
        (isClosed_disc S.target (by norm_num)).isOpen_compl]
    have hpV : p ∈ V := by
      refine ⟨fun k _ => ?_, ?_⟩
      · dsimp only
        split_ifs with hk
        · subst hk
          rw [hk₀, hIn, mem_inter_iff, mem_preimage, S.coord.coord_point 0]
          exact ⟨S.coord.point_mem 0, mem_ball_self one_pos⟩
        · rintro ⟨v, hv, hvp⟩
          refine hk (hinj ((hout _ (mem_points_mk.2 ⟨k, rfl⟩) ?_).trans hk₀.symm))
          rw [← hvp]
          exact (S.coord.coord 0).map_target
            (S.target.symm ▸ closedBall_subset_ball (by norm_num) hv)
      · show SymmetricProductSpace.mk (Function.update p k₀ (S.coord.point 0)) ∈ O
        rw [← hk₀, Function.update_eq_self]
        exact hξ _ (hx hp)
    filter_upwards [prod_mem_prod (univ_mem : (univ : Set ℝ) ∈ 𝓝[>] 0)
      ((SymmetricProductSpace.isOpenMap_mk _ hVo).mem_nhds ⟨p, hpV, rfl⟩)]
      with ⟨t, y⟩ ⟨_, q, hq, hqy⟩
    subst hqy
    have hiff : ∀ k, (q k ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 (q k)‖ < 1) ↔ k = k₀ := by
      intro k
      have hk' := hq.1 k (mem_univ k)
      dsimp only at hk'
      split_ifs at hk' with hk
      · exact iff_of_true ⟨hk'.1, mem_ball_zero_iff.1 hk'.2⟩ hk
      · exact iff_of_false (fun h => hk' ⟨_, mem_closedBall_zero_iff.2 h.2.le,
          (S.coord.coord 0).left_inv h.1⟩) hk
    refine Or.inr ⟨?_, ?_⟩
    · show Multiset.countP _ (points (SymmetricProductSpace.mk q)) = 1
      rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map, ← Finset.filter_val,
        ← Finset.card_def, Finset.card_eq_one]
      exact ⟨k₀, Finset.ext fun k => by simp [hiff k]⟩
    · show SymmetricProductSpace.map (collapseDisc S.coord 1) (SymmetricProductSpace.mk q) ∈ O
      rw [map_mk, show collapseDisc S.coord 1 ∘ q = Function.update q k₀ (S.coord.point 0) from
        funext fun k => by
          rw [Function.comp_apply, collapseDisc, Function.update_apply]
          exact if_congr (hiff k) rfl rfl]
      exact hq.2
  · -- a small disc about the centre misses the tuple
    have hfar : ∀ k, ∀ᶠ r : ℝ in 𝓝[>] 0, p k ∉ (S.coord.coord 0).symm '' closedBall 0 r := by
      intro k
      by_cases hs : p k ∈ (S.coord.coord 0).source
      · have hne : S.coord.coord 0 (p k) ≠ 0 := fun h => hp (mem_points_mk.2 ⟨k,
          (S.coord.coord 0).injOn hs (S.coord.point_mem 0) (h.trans (S.coord.coord_point 0).symm)⟩)
        filter_upwards [Ioo_mem_nhdsGT (lt_min (norm_pos_iff.2 hne) (by norm_num : (0 : ℝ) < 3))]
          with r hr
        rintro ⟨v, hv, hvp⟩
        have hv' : v ∈ (S.coord.coord 0).target := S.target.symm ▸ mem_ball_zero_iff.2
          (by linarith [mem_closedBall_zero_iff.1 hv, hr.2, min_le_right ‖S.coord.coord 0 (p k)‖ 3])
        rw [← hvp, (S.coord.coord 0).right_inv hv'] at hr
        linarith [hr.2, min_le_left ‖v‖ 3, mem_closedBall_zero_iff.1 hv]
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 by norm_num)] with r hr
        exact notMem_disc S.target (by linarith [hr.2]) hs
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 3 :=
      Ioo_mem_nhdsGT (show (0 : ℝ) < 3 by norm_num)
    obtain ⟨r, hr, hrk⟩ := (h3.and (eventually_all.2 hfar)).exists
    have hVo : IsOpen (Set.univ.pi fun _ : Fin D.d =>
        ((S.coord.coord 0).symm '' closedBall 0 r)ᶜ) :=
      isOpen_set_pi finite_univ fun _ _ =>
        (isClosed_disc S.target (by linarith [hr.2])).isOpen_compl
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * t ^ 5 < r := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      exact (show Continuous fun t : ℝ => 2 * t ^ 5 by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simpa using hr.1)
    filter_upwards [prod_mem_prod ht ((SymmetricProductSpace.isOpenMap_mk _ hVo).mem_nhds
      ⟨p, fun k _ => hrk k, rfl⟩)] with ⟨t, y⟩ ⟨hts, q, hq, hqy⟩
    subst hqy
    refine Or.inl fun a ha hmem => ?_
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hq k (mem_univ k) (image_mono (closedBall_subset_closedBall hts.le) hmem)

/-- **Compact sets fit**: for short parameters all tuples of a compact set in which the tuples
with a point at the centre are crossing tuples. -/
theorem StabSetup.eventually_isFit_of_isCompact
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) {R : Set (SymmetricProductSpace D.Surface D.d)}
    (hR : IsCompact R) (hx : ∀ x ∈ R, S.coord.point 0 ∈ points x → x ∈ S.crossings) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ R, S.IsFit O t x := by
  refine hR.induction_on (p := fun s => ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ s, S.IsFit O t x)
    (Eventually.of_forall fun _ _ h => h.elim)
    (fun s s' hss h => h.mono fun _ h x hx => h x (hss hx))
    (fun s s' h h' => (h.and h').mono fun _ h x hx => hx.elim (h.1 x) (h.2 x)) fun x hxR => ?_
  obtain ⟨T, hT, N, hN, hTN⟩ := Filter.mem_prod_iff.1 (S.eventually_isFit hO hξ (hx x hxR))
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN,
    mem_of_superset hT fun t ht y hy => hTN (mk_mem_prod ht hy)⟩

/-- A fitting tuple with a point near the cross is in the domain. -/
theorem IsNeckModel.sumTuple_mem_source {B : ℝ} {K : NNReal} {χ : AngleTorus → ℝ}
    {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
    {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
    {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
    {x : SymmetricProductSpace D.Surface D.d} (hx : S.IsFit O t x) :
    sumTuple x (AngleTorus.mk 1 1) ∈ Θ.source := by
  refine hM.mem_source x hx _ ⟨0, Or.inl (by simp), ?_⟩
  simp [AngleTorus.proj]

/-- **The values at the centre of the discs of index at most one are crossing tuples.** -/
theorem StabSetup.mem_crossings_of_mem_range {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hμ1 : μ ≤ 1)
    (hlev : ∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
      (n : WithTop ℤ) ≤ S.level)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    {z : closedBall (0 : ℂ) 1} (hz : S.coord.point 0 ∈ points (u z)) : u z ∈ S.crossings := by
  have hl : ∀ i t, D.lower i t ∉ (S.coord.coord 0).source := fun i t h =>
    Set.disjoint_left.1 S.disjoint h (Or.inl (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
  have hu' : ∀ i t, D.upper i t ∉ (S.coord.coord 0).source := fun i t h =>
    Set.disjoint_left.1 S.disjoint h (Or.inl (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩)))
  obtain ⟨hJ, hW, hcl, hol⟩ := hu
  -- not on the circle
  have hz1 : ‖(z : ℂ)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 => ?_
    rcases le_total 0 (z : ℂ).re with hre | hre
    · refine notMem_points_of_mem_torus (fun k hk => ?_) (hW.2.2.1 z h1 hre) hz
      obtain ⟨t, ht⟩ := hk
      exact hl k t (ht.symm ▸ S.coord.point_mem 0)
    · refine notMem_points_of_mem_torus (fun k hk => ?_) (hW.2.2.2 z h1 hre) hz
      obtain ⟨t, ht⟩ := hk
      exact hu' k t (ht.symm ▸ S.coord.point_mem 0)
  -- so the disc is not constant
  have hne : ∃ z z', u z ≠ u z' := by
    refine ⟨z, ⟨-Complex.I, by simp⟩, fun he => ?_⟩
    rw [he, hW.1 ⟨-Complex.I, by simp⟩ rfl] at hz
    refine notMem_points_of_mem_torus (fun k hk => ?_) x.2.1 hz
    obtain ⟨t, ht⟩ := hk
    exact hl k t (ht.symm ▸ S.coord.point_mem 0)
  have hstrip : stripForm u ((stripInv z).re, (stripInv z).im) = u z := by
    rw [stripForm, Complex.re_add_im, stripMap_stripInv hz1, diskExtension, dif_pos z.2]
  rw [← hstrip] at hz ⊢
  exact S.mem_crossings x y φ μ hμ hμ1 hlev u ⟨hJ, hW, hcl, hol⟩ hne _
    ⟨⟨(re_stripInv_pos hz1).le, (re_stripInv_lt_one hz1).le⟩, mem_univ _⟩ hz

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
