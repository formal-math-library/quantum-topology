/-
Isomorphisms of bifolds keep normal coordinates.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.SquareNear
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.FurtherProofs.ConicalBifolds.GermAtlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Stabiliser

/-!
# Normal coordinates and isomorphisms

An isomorphism of bifolds which is a diffeomorphism of the manifolds carries normal coordinates to
normal coordinates.  In two charts about a singular point the same number of axes vanishes there, as
it is determined by the order of the local group.

## Main results

* `InstantonWeb.BifoldAtlas.IsIsoAt.card_eq`: the number of axes.
* `InstantonWeb.BifoldAtlas.IsIsoAt.isConicalAt`: normal coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {n : ℕ}

/-- Half of the sign changes of some axes are even. -/
private theorem two_mul_ncard_signGroup {J : Finset (Fin n)} (hJ : J.Nonempty) :
    2 * (signGroup J).ncard = 2 ^ J.card := by
  classical
  obtain ⟨a, ha⟩ := hJ
  have h1 (s : Fin n → ℤˣ) (b : ℤˣ) :
      ∏ k, Function.update s a b k = b * ∏ k ∈ Finset.univ \ {a}, s k :=
    Finset.prod_update_of_mem (Finset.mem_univ a) s b
  have h2 (s : Fin n → ℤˣ) : ∏ k, s k = s a * ∏ k ∈ Finset.univ \ {a}, s k := by
    rw [← h1, Function.update_eq_self]
  let F : Finset (Fin n → ℤˣ) :=
    Fintype.piFinset fun k => if k ∈ J.erase a then Finset.univ else {1}
  have hF (t : Fin n → ℤˣ) : t ∈ F ↔ ∀ k, k ∉ J.erase a → t k = 1 := by
    refine Fintype.mem_piFinset.trans (forall_congr' fun k => ?_)
    split_ifs with h
    · exact iff_of_true (Finset.mem_univ _) fun h' => (h' h).elim
    · simp [h]
  have h3 : BijOn (fun s => Function.update s a 1) (signGroup J) F := by
    refine InvOn.bijOn (f' := fun t => Function.update t a (∏ k, t k))
      ⟨fun s hs => ?_, fun t ht => ?_⟩ (fun s hs => (hF _).2 fun k hk => ?_)
      fun t ht => ⟨fun k hk => ?_, ?_⟩
    · have h4 := hs.2
      rw [h2] at h4
      simp only [h1, one_mul, Function.update_idem, ← inv_eq_of_mul_eq_one_right h4,
        Int.units_inv_eq_self, Function.update_eq_self]
    · have h4 := (hF t).1 ht a (by simp)
      simp only [Function.update_idem]
      rw [← h4, Function.update_eq_self]
    · obtain rfl | h4 := eq_or_ne k a
      · simp
      · simpa [h4] using hs.1 k fun h => hk (Finset.mem_erase.2 ⟨h4, h⟩)
    · have h4 : k ≠ a := fun h => hk (h ▸ ha)
      simpa [h4] using (hF t).1 ht k fun h => hk (Finset.mem_of_mem_erase h)
    · rw [h1, h2 t, (hF t).1 ht a (by simp), one_mul, Int.units_mul_self]
  rw [h3.ncard_eq, ncard_coe_finset, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_univ, Finset.card_singleton, Fintype.card_units_int]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← pow_succ',
    Finset.card_erase_add_one ha]

end FoamBifolds

namespace InstantonWeb.BifoldAtlas.IsIsoAt

open FoamBifolds FurtherProofs.ConicalBifolds

variable {n : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {S : Set M} {S' : Set M'}
  {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I' M' S'} {h : M → M'} {g : M' → M} {p : M}
  {i : A.Index} {j : A'.Index} {x y : Coord n}

private theorem ncard_signGroup_le (hp : A.IsIsoAt A' h p) (hx : x ∈ A.domain i)
    (hxp : A.chart i x = p) (hy : y ∈ A'.domain j) (hyp : A'.chart j y = h p) :
    (signGroup {k ∈ A.axes i | x k = 0}).ncard ≤ (signGroup {k ∈ A'.axes j | y k = 0}).ncard := by
  obtain ⟨θ, rfl, hθ, hc⟩ := hp.exists_lift hx hxp hy hyp
  obtain ⟨U, hU, hUi⟩ := hθ.exists_injOn
  obtain ⟨V, hV, h1⟩ := exists_forall_signAct_iff (A'.axes j) (θ x)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (inter_mem
    (hθ.contMDiffAt.continuousAt hV) (inter_mem ((A.isOpen_domain i).mem_nhds hx) (inter_mem hc
      (hθ.contMDiffAt.continuousAt ((A'.isOpen_domain j).mem_nhds hy))))))
  obtain ⟨r, hr, hrf⟩ := closure_nonempty_iff.1 ⟨x, GaugeAnalysis.mem_closure_isFree (T := A.axes i)
    Metric.isOpen_ball (Metric.mem_ball_self hε)⟩
  have h2 (s) (hs : s ∈ signGroup {k ∈ A.axes i | x k = 0}) : signAct s r ∈ Metric.ball x ε :=
    mapsTo_signAct_ball (fun k hk => (Finset.mem_filter.1 hk).2) hs ε hr
  have h3 (s) (hs : s ∈ signGroup {k ∈ A.axes i | x k = 0}) :
      ∃ t ∈ signGroup {k ∈ A'.axes j | θ x k = 0}, θ (signAct s r) = signAct t (θ r) := by
    refine (h1 _ (hb hr).2.1 _ (hb (h2 s hs)).2.1).1 ?_
    refine (A'.chart_eq_iff j _ (hb hr).2.2.2.2 _ (hb (h2 s hs)).2.2.2.2).1 ?_
    have h4 : A.chart i r = A.chart i (signAct s r) := by
      refine (A.chart_eq_iff i r (hb hr).2.2.1 _ (hb (h2 s hs)).2.2.1).2
        ⟨s, ⟨fun k hk => hs.1 k fun h5 => hk (Finset.mem_filter.1 h5).1, hs.2⟩, rfl⟩
    exact (hb hr).2.2.2.1.trans ((congrArg h h4).trans (hb (h2 s hs)).2.2.2.1.symm)
  choose! F hF hFe using h3
  refine ncard_le_ncard_of_injOn F hF (fun s hs t ht e => ?_) (toFinite _)
  have h4 : signAct s r = signAct t r := hUi (hb (h2 s hs)).1 (hb (h2 t ht)).1
    ((hFe s hs).trans ((congrArg (fun u => signAct u (θ r)) e).trans (hFe t ht).symm))
  have h5 {k} (hk : k ∉ A.axes i) : s k * t k = 1 := by
    have h6 : k ∉ {k ∈ A.axes i | x k = 0} := fun h => hk (Finset.mem_filter.1 h).1
    rw [hs.1 k h6, ht.1 k h6, one_mul]
  have h6 : s * t = 1 := hrf _ ⟨fun k => h5, by
    rw [show ∏ k, (s * t) k = (∏ k, s k) * ∏ k, t k from Finset.prod_mul_distrib, hs.2, ht.2,
      one_mul]⟩ (FlatModel.coord_ext fun k => ?_)
  · exact (mul_eq_one_iff_eq_inv.1 h6).trans (funext fun k => Int.units_inv_eq_self _)
  · have h7 := congrArg (fun v : Coord n => ((t k : ℤ) : ℝ) * v k) h4
    simp only [FlatModel.signAct_apply, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self] at h7
    simpa [mul_comm] using h7

/-- Isomorphisms of bifolds keep the number of the axes on which a singular point vanishes. -/
theorem card_eq (hp : A.IsIsoAt A' h p) (hg : ∀ᶠ q in 𝓝 p, g (h q) = q) (hpS : p ∈ S)
    (hx : x ∈ A.domain i) (hxp : A.chart i x = p) (hy : y ∈ A'.domain j)
    (hyp : A'.chart j y = h p) :
    {k ∈ A.axes i | x k = 0}.card = {k ∈ A'.axes j | y k = 0}.card := by
  have h1 := le_antisymm (hp.ncard_signGroup_le hx hxp hy hyp)
    ((hp.symm hg).ncard_signGroup_le hy hyp hx (hxp.trans hg.self_of_nhds.symm))
  have h2 := (A.chart_mem_iff i x hx).1 (hxp ▸ hpS)
  rw [GaugeAnalysis.WebAtlas.isFree_iff] at h2
  push Not at h2
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := h2
  have h3 := two_mul_ncard_signGroup (J := {k ∈ A.axes i | x k = 0})
    ⟨a, Finset.mem_filter.2 ⟨ha, ha0⟩⟩
  have h4 : 1 < {k ∈ A.axes i | x k = 0}.card := Finset.one_lt_card.2
    ⟨a, Finset.mem_filter.2 ⟨ha, ha0⟩, b, Finset.mem_filter.2 ⟨hb, hb0⟩, hab⟩
  obtain h5 | h5 := {k ∈ A'.axes j | y k = 0}.eq_empty_or_nonempty
  · rw [h1, h5, show signGroup (∅ : Finset (Fin n)) = {1} from
      ext fun s => FlatModel.mem_signGroup_empty, ncard_singleton] at h3
    exact absurd (Nat.pow_right_injective le_rfl (h3.symm.trans (pow_one 2).symm)) h4.ne'
  · exact Nat.pow_right_injective le_rfl (h3.symm.trans (h1 ▸ two_mul_ncard_signGroup h5))

/-- **Isomorphisms of bifolds keep normal coordinates**, if they are diffeomorphisms. -/
theorem isConicalAt (hp : A.IsIsoAt A' h p) (hh : IsLocalDiffeomorphAt I I' ∞ h p) (hpS : p ∈ S)
    (hA : A.IsConicalAt p) : A'.IsConicalAt (h p) := by
  classical
  obtain ⟨i, φ, ψ, q, h0, hφp, hφ, hψ, hq, hc⟩ := hA
  obtain ⟨j, y, hy, hyp⟩ := A'.exists_chart (h p)
  obtain ⟨θ, hθy, hθ, hθc⟩ := hp.exists_lift h0 hφp hy hyp
  have h1 := hp.card_eq hh.localInverse_eventuallyEq_left hpS h0 hφp hy hyp
  have hq0 : ψ 0 = p := by
    rw [← hφp, hc.self_of_nhds,
      (StatementNotions.ConicalBifold.differentiableAt_of_isSquareAcross hq).1]
  let e := (Finset.equivOfCardEq h1).extendSubtype
  have he (k : Fin n) : k ∈ ({k ∈ A.axes i | φ 0 k = 0} : Finset _) ↔
      e k ∈ ({k ∈ A'.axes j | y k = 0} : Finset _) :=
    ⟨(Finset.equivOfCardEq h1).extendSubtype_mem k, fun h => by_contra fun h' =>
      (Finset.equivOfCardEq h1).extendSubtype_not_mem k h' h⟩
  let P : Coord n ≃ₗᵢ[ℝ] Coord n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hP : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ P.symm 0 :=
    P.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0
  have hP0 : P.symm 0 = 0 := map_zero _
  have hy0 : (θ ∘ φ ∘ P.symm) 0 = y := by simp [hθy]
  refine ⟨j, θ ∘ φ ∘ P.symm, h ∘ ψ ∘ P.symm, fun v => P (q (P.symm v)), by rwa [hy0],
    by rwa [hy0], ?_, ?_, ?_, ?_⟩
  · exact (hP.comp (g := φ) _ _ (hP0 ▸ hφ)).comp (g := θ) _ _ (by rwa [Function.comp_apply, hP0])
  · refine (hP.comp (g := ψ) _ _ (hP0 ▸ hψ)).comp (g := h) _ _ ?_
    rwa [Function.comp_apply, hP0, hq0]
  · rw [hy0]
    refine GaugeAnalysis.TetrahedralCone.isSquareAcross_conj hq P h1.symm fun r v => ?_
    refine FlatModel.coord_ext fun k => ?_
    have h2 := he (e.symm k)
    rw [e.apply_symm_apply] at h2
    by_cases h3 : k ∈ ({k ∈ A'.axes j | y k = 0} : Finset _)
    · have h4 := h2.2 h3
      simp only [stretch, P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        if_pos h3, if_pos h4]
    · have h4 := mt h2.1 h3
      simp only [stretch, P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        if_neg h3, if_neg h4]
  · have h2 : Tendsto P.symm (𝓝 0) (𝓝 0) := by
      simpa using P.symm.continuous.tendsto 0
    filter_upwards [h2.eventually hc, h2.eventually (hφ.contMDiffAt.continuousAt.eventually hθc)]
      with v h3 h4
    simp [h3, h4]

end InstantonWeb.BifoldAtlas.IsIsoAt
