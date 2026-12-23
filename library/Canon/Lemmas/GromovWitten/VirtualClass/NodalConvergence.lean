/-
Nodal curves that converge with their nodes, by maps that forget the marked points.
-/
import Canon.Lemmas.GromovWitten.Hodge.NearLimit
import Canon.Lemmas.GromovWitten.VirtualClass.DiscExtension
import Canon.Lemmas.GromovWitten.VirtualClass.MarkedLimit

/-!
# Convergence of nodal curves off their marked points

Maps `h k : C → D k` by which nodal curves tend to a nodal curve `C` outside its nodes.  For stable
curves this is convergence in the moduli space together with that of the marked points.

## Main definitions

* `GromovWitten.IsNodalLimit C D h`: the curves `D k` tend to `C` by the maps `h k`, their marked
  points aside.

## Main results

* `GromovWitten.exists_isNodalLimit`: stable curves that converge in the moduli space do so by such
  maps, along a subsequence, and these carry marked points to marked points.
* `GromovWitten.IsNodalLimit.isNearLimit`: the converse, for marked points that converge.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- Being nearly within nodal data depends on the discs alone. -/
theorem NodalCurve.IsNearlyWithinBy.congr {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {C : NodalCurve n} {z z' : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r r' ε : ℝ}
    {h : X → C.carrier} (H : C.IsNearlyWithinBy z r ε h)
    (hb : ∀ s, (z s).symm '' ball 0 r = (z' s).symm '' ball 0 r')
    (hs : ∀ s, rim (z s) r = rim (z' s) r') : C.IsNearlyWithinBy z' r' ε h := by
  have hc : core z r = core z' r' := by simp only [core, hb]
  simpa only [NodalCurve.IsNearlyWithinBy, hc, hs] using H

/-- A neck of a stable curve is one of its nodal curve. -/
theorem IsNeck.toNodalCurve {D : StableNodalCurve g n} {A B N : Set D.carrier}
    (h : IsNeck D A B N) : (toNodalCurve D).IsNeck A B N := by
  have h1 : (Moduli.toNodalCurve D).specialSet = D.branchSet ∪ range D.mark := by
    rw [NodalCurve.specialSet, toNodalCurve_branchSet]
  have h2 : ∀ A p N, (Moduli.toNodalCurve D).IsMarkedDisc A p N ↔ IsMarkedDisc D A p N :=
    fun A p N => by
      rw [NodalCurve.IsMarkedDisc, h1]
      rfl
  simp only [NodalCurve.IsNeck, h1, h2]
  exact h

/-- **A curve that deforms onto a stable curve off its nodes** is nearly within the nodes without
its marked points, by a map that carries marked points to marked points. -/
theorem exists_isNearlyWithinBy_unmarked {C D : StableNodalCurve g n}
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (specialPoint C) z) {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hD : C.IsDeformationWithin (core (fun k => z (.inl k)) r) ε D) :
    ∃ h : C.carrier → D.carrier, (toNodalCurve D).unmarked.IsNearlyWithinBy
      (Sum.elim (fun k => z (.inl k)) Fin.elim0) r ε h ∧ ∀ i, h (C.mark i) = D.mark i := by
  set K := core (fun k => z (.inl k)) r
  have hK : core (Sum.elim (fun k => z (.inl k)) Fin.elim0) r = K := by
    ext x
    exact ⟨fun hx k => hx (.inl k), fun hx s => s.rec hx fun i => i.elim0⟩
  have hcore : core z r ⊆ K := fun x hx k => hx (.inl k)
  have hcentre : ∀ s, specialPoint C s ∈ (z s).symm '' ball 0 r := fun s =>
    ⟨0, mem_ball_self hr, by rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]⟩
  have hd : Disjoint K C.branchSet := Set.disjoint_left.2 fun x hx hb => by
    rw [← toNodalCurve_branchSet] at hb
    obtain ⟨p, rfl⟩ := hb
    exact hx p (hcentre (.inl p))
  obtain ⟨f, U, h, neck, cap, ⟨hU, hKU, hh, hinj, hdil, hnode, hmark, hlift, hcapeq⟩, hfree, hneck,
    hcap, hdisj, hcov⟩ := exists_pieces_of_isDeformationWithin hz hr hr1 hcore hd hD
  -- the discs of the marks
  have hdisc : ∀ i, (z (.inr i)).symm '' closedBall 0 r ⊆ K := by
    rintro i _ ⟨v, hv, rfl⟩ k ⟨u, hu, he⟩
    exact Sum.inl_ne_inr (hz.eq_of_symm_eq ((mem_ball_zero_iff.1 hu).le.trans hr1)
      ((mem_closedBall_zero_iff.1 hv).trans hr1) he).1
  have hcapd : ∀ i, cap i = h '' ((z (.inr i)).symm '' closedBall 0 r) := fun i => by
    rw [hcapeq]
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, ((hlift x (hKU (hdisc i hx)) y).1 hxy.symm).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, ((hlift x (hKU (hdisc i hx)) _).2 rfl).symm⟩
  refine ⟨h, ⟨U, neck, Fin.elim0, hU, hK.trans_subset hKU, hh, hinj, hK ▸ hdil, ?_,
    fun k => ⟨?_, ?_⟩, fun i => i.elim0, ?_, ?_⟩, fun i => ?_⟩
  · rw [hK, NodalCurve.specialSet_unmarked, toNodalCurve_branchSet]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hy
    have hn := hnode (toGlued_mem_nodeSet_iff.2 hy)
    rw [(hlift x (hKU hx) _).2 rfl, toGlued_mem_nodeSet_iff] at hn
    exact Set.disjoint_left.1 hd hx hn
  · exact (hneck k).1.toNodalCurve.unmarked
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, x, hxK, rfl⟩
      rw [hK] at hxK
      by_cases hxc : x ∈ core z r
      · exact (hneck k).2.subset ⟨hx, x, hxc, rfl⟩
      · obtain ⟨s, hs⟩ := not_forall_not.1 hxc
        obtain k' | i := s
        · exact absurd hs (hxK k')
        · exact absurd (show h x ∈ cap i from (hcapd i).superset
            ⟨x, image_mono ball_subset_closedBall hs, rfl⟩)
              (Set.disjoint_left.1 (hdisj (i := .inl k) (j := .inr i) (by simp)) hx)
    · rw [hK]
      exact (hneck k).2.superset.trans (inter_subset_inter_right _ (image_mono hcore))
  · rintro (k | i) (k' | i') hkk
    · exact hdisj fun hk => hkk (congrArg _ (Sum.inl_injective hk))
    exacts [i'.elim0, i.elim0, i.elim0]
  · refine univ_subset_iff.1 (hcov.symm.subset.trans ?_)
    rintro x ((⟨x, hx, rfl⟩ | hx) | hx)
    · exact .inl (.inl ⟨x, hK.superset (hcore hx), rfl⟩)
    · exact .inl (.inr hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨x, hxd, rfl⟩ := (hcapd i).subset hi
      exact .inl (.inl ⟨x, hK.superset (hdisc i hxd), rfl⟩)
  · refine ((hlift _ (hKU (hdisc i ?_)) _).1 (hmark i)).symm
    exact image_mono ball_subset_closedBall (hcentre (.inr i))

end StableMappingClass.Moduli

namespace GromovWitten

open StableMappingClass.Moduli RiemannSurface

variable {g n m : ℕ}

/-- The nodal curves `D k` **tend to the nodal curve** `C` by the maps `h k`, their marked points
aside: they are nearly within the nodes of `C`, outside discs whose radii tend to zero. -/
def IsNodalLimit (C : NodalCurve n) (D : ℕ → NodalCurve m) (h : ∀ k, C.carrier → (D k).carrier) :
    Prop :=
  ∃ (z : Fin C.nodes × Bool → OpenPartialHomeomorph C.carrier ℂ) (r : ℕ → ℝ),
    IsCoordinateSystem C.branch z ∧ Tendsto r atTop (𝓝[>] 0) ∧
      ∀ k, (D k).unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) (r k) (r k) (h k)

/-- A subsequence has the same limit. -/
theorem IsNodalLimit.comp {C : NodalCurve n} {D : ℕ → NodalCurve m}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNodalLimit C D h) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsNodalLimit C (fun k => D (φ k)) fun k => h (φ k) :=
  let ⟨z, r, hz, hr, hD⟩ := H
  ⟨z, fun k => r (φ k), hz, hr.comp hφ.tendsto_atTop, fun k => hD (φ k)⟩

/-- **Converging stable curves** converge with their nodes, along a subsequence, by maps that carry
marked points to marked points. -/
theorem exists_isNodalLimit {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    (hD : Tendsto (fun k => StableNodalCurve.Moduli.mk (D k)) atTop
      (𝓝 (StableNodalCurve.Moduli.mk C))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ∀ k, C.carrier → (D (φ k)).carrier,
      IsNodalLimit (toNodalCurve C) (fun k => toNodalCurve (D (φ k))) h ∧
        ∀ k i, h k (C.mark i) = (D (φ k)).mark i := by
  have := C.compactSpace
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem (specialPoint_injective C)
  set r : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hr : ∀ m, r m ∈ Ioc (0 : ℝ) 1 := fun m =>
    ⟨by positivity, by
      rw [div_le_one (by positivity)]
      linarith [m.cast_nonneg (α := ℝ)]⟩
  have hzn : IsCoordinateSystem (toNodalCurve C).branch fun k => z (.inl k) :=
    ⟨fun k => hz.1 (.inl k), hz.2.comp_of_injective Sum.inl_injective⟩
  obtain ⟨φ, hφ, hdef⟩ := extraction_forall_of_eventually' (P := fun m k =>
      C.IsDeformationWithin (core (fun k => z (.inl k)) (r m)) (r m) (D k)) fun m =>
    eventually_atTop.1 (tendsto_mk_iff.1 hD _ _ (hzn.isClosed_core (hr m).2).isCompact
      (Set.disjoint_left.2 fun x hx hb => by
        rw [← toNodalCurve_branchSet] at hb
        obtain ⟨p, rfl⟩ := hb
        exact hx p ⟨0, mem_ball_self (hr m).1, by
          rw [← (hzn.1 p).2.2.1, (z (.inl p)).left_inv (hzn.1 p).2.1]⟩) (hr m).1)
  choose h hh hm using fun m =>
    exists_isNearlyWithinBy_unmarked hz (hr m).1 (hr m).2 (hdef m)
  exact ⟨φ, hφ, h, ⟨_, r, hzn, tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun m => (hr m).1⟩, hh⟩, hm⟩

/-- A coordinate divided by `t`. -/
private theorem exists_scaled {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {z : OpenPartialHomeomorph X ℂ}
    (hz : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {t : ℝ} (ht : 0 < t) :
    ∃ w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, w.source = z.source ∧ (∀ x, w x = (t : ℂ)⁻¹ * z x) ∧
      (∀ u, (t : ℂ) * u ∈ z.target → u ∈ w.target) ∧ ∀ a : ℝ,
        w.symm '' closedBall 0 a = z.symm '' closedBall 0 (t * a) ∧
          w.symm '' ball 0 a = z.symm '' ball 0 (t * a) ∧ rim w a = rim z (t * a) := by
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have h : ∀ u, (affineHomeomorph 0 (inv_ne_zero h0)).symm u = t * u :=
    CoverDiscs.affineHomeomorph_inv_symm_apply ht
  have hi : ∀ S : Set ℂ, (z.transHomeomorph (affineHomeomorph 0 (inv_ne_zero h0))).symm '' S =
      z.symm '' ((t : ℂ) • S) := fun S => by
    rw [← image_smul, image_image]
    exact image_congr fun u _ => congrArg z.symm (h u)
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  refine ⟨z.transHomeomorph (affineHomeomorph 0 (inv_ne_zero h0)),
    transHomeomorph_affine_mem_maximalAtlas hz 0 _, rfl, fun x => zero_add _, fun u hu => ?_,
    fun a => ⟨?_, ?_, ?_⟩⟩
  · change (affineHomeomorph 0 (inv_ne_zero h0)).symm u ∈ z.target
    rwa [h]
  · rw [hi, smul_closedBall' h0, smul_zero, hn]
  · rw [hi, _root_.smul_ball h0, smul_zero, hn]
  · rw [rim, hi, smul_sphere' h0, smul_zero, hn, rim]

/-- **Marked points on converging nodal curves.**  Stable curves that converge with their nodes
converge when their marked points do so. -/
theorem IsNodalLimit.isNearLimit {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier}
    (H : IsNodalLimit (toNodalCurve C) (fun k => toNodalCurve (D k)) h)
    (hm : ∀ i, ∀ V ∈ 𝓝 (C.mark i), ∀ᶠ k in atTop, (D k).mark i ∈ h k '' V) :
    IsNearLimit C D h := by
  obtain ⟨z, r, hz, hr, hD⟩ := H
  have := C.compactSpace
  obtain ⟨z₁, hz₁⟩ := exists_isCoordinateSystem (specialPoint_injective C)
  refine ⟨z₁, hz₁, fun ρ hρ ε hε => ?_⟩
  have hρ2 : 0 < ρ / 2 := half_pos hρ.1
  -- small discs at the nodes
  have hsub : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p,
      (z p).symm '' closedBall 0 s ⊆ (z₁ (.inl p)).symm '' ball 0 δ := fun δ hδ => by
    refine eventually_all.2 fun p => eventually_nhdsWithin_of_eventually_nhds ?_
    have h0 : (0 : ℂ) ∈ (z p).target := (hz.1 p).2.2.2 (mem_closedBall_self zero_le_one)
    have h2 : (z p).symm ⁻¹' ((z₁ (.inl p)).symm '' ball 0 δ) ∈ 𝓝 (0 : ℂ) := by
      have hp : (z p).symm 0 = specialPoint C (.inl p) := by
        rw [← (hz.1 p).2.2.1, (z p).left_inv (hz.1 p).2.1]
        rfl
      refine ((z p).continuousAt_symm h0).preimage_mem_nhds ?_
      rw [hp]
      exact hz₁.disc_mem_nhds hδ.1 hδ.2 (.inl p)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 h2
    filter_upwards [gt_mem_nhds hη] with s hs
    exact image_subset_iff.2 ((closedBall_subset_ball hs).trans hball)
  have hs : Tendsto (fun k => r k / (ρ / 2)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff] at hr ⊢
    exact ⟨by simpa using hr.1.div_const (ρ / 2), hr.2.mono fun k hk => div_pos hk hρ2⟩
  filter_upwards [hr.eventually (hsub ρ hρ), hs.eventually (hsub 1 ⟨one_pos, le_rfl⟩),
    hr.eventually (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hε)),
    (tendsto_nhdsWithin_iff.1 hr).2, hs.eventually (eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds one_pos)), eventually_all.2 fun i => hm i _ (hz₁.disc_mem_nhds hρ2
        (by linarith [hρ.2]) (.inr i))] with k h1 h2 h3 h4 h5 h6
  have hsk : 0 < r k / (ρ / 2) := div_pos h4 hρ2
  have hrk : r k / (ρ / 2) * (ρ / 2) = r k := div_mul_cancel₀ _ hρ2.ne'
  choose w hwm hws hw hwt hwi using fun p => exists_scaled (hz.1 p).1 hsk
  -- the intermediate coordinates
  have hw' : IsCoordinateSystem (specialPoint C) (Sum.elim w fun i => z₁ (.inr i)) := by
    have hd : ∀ s, (Sum.elim w (fun i => z₁ (.inr i)) s).symm '' closedBall 0 1 ⊆
        (z₁ s).symm '' closedBall 0 1 := by
      rintro (p | i)
      · refine (hwi p 1).1.subset.trans ?_
        rw [mul_one]
        exact (h2 p).trans (image_mono ball_subset_closedBall)
      · exact Subset.rfl
    refine ⟨?_, fun s t hst => (hz₁.2 hst).mono (hd s) (hd t)⟩
    rintro (p | i)
    · refine ⟨hwm p, (hws p).superset (hz.1 p).2.1, ?_, fun u hu => hwt p u ((hz.1 p).2.2.2 ?_)⟩
      · refine (hw p _).trans ?_
        rw [show z p (specialPoint C (.inl p)) = 0 from (hz.1 p).2.2.1, mul_zero]
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsk.le]
        exact mul_le_one₀ h5 (norm_nonneg _) (mem_closedBall_zero_iff.1 hu)
    · exact hz₁.1 (.inr i)
  have hρ1 : ρ / 2 ≤ 1 := by linarith [hρ.2]
  have hnear : IsNearlyWithinBy (Sum.elim w fun i => z₁ (.inr i)) (ρ / 2) (r k) (D k) (h k) := by
    refine isNearlyWithinBy_toNodalCurve.1 (.of_unmarked hρ2
      (fun s => (closedBall_subset_closedBall hρ1).trans (hw'.1 s).2.2.2)
      (fun s t hst => (hw'.2 hst).mono (image_mono (closedBall_subset_closedBall hρ1))
        (image_mono (closedBall_subset_closedBall hρ1))) ?_ h6)
    refine (hD k).congr ?_ ?_
    · rintro (p | i)
      · exact (by rw [← hrk]; exact ((hwi p _).2.1).symm)
      · exact i.elim0
    · rintro (p | i)
      · exact (by rw [← hrk]; exact ((hwi p _).2.2).symm)
      · exact i.elim0
  refine (hnear.change_coordinates hw' hz₁ hρ2 hρ1 hρ.1 hρ.2 ?_).mono h3
  rintro (p | i)
  · refine (hwi p _).1.subset.trans ?_
    rw [hrk]
    exact h1 p
  · exact image_mono (closedBall_subset_ball (half_lt_self hρ.1))

end GromovWitten
