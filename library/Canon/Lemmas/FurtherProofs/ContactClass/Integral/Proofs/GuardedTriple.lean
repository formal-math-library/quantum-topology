/-
Lemmas only: a guard of a pair makes admissible triples.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.Guard
import Canon.Lemmas.FloerAnalysis.LINK.SpannedPotentials
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.WoundPairs
import Canon.Lemmas.Surface.FirstCohomologyRank

/-!
# Admissible triples from guards

On the surface of a stage let the circles of a third system be combinations of those of the second
one in homology, and let the periodic domains of the second and the third system vanish on a guard
of the first two.  A sum of periodic domains of the three pairs with a coefficient on the first
system takes on the guard the values of a periodic domain of the first two, and without one it is a
periodic domain of the last two.  So the triple is admissible.

## Main results

* `FurtherProofs.ContactClass.isAdmissibleTriple_of_isGuard`: the triple.
* `FurtherProofs.ContactClass.exists_isPeriodicLift_nsmul`: multiples of combinations along one
  system are combinations along one that spans it.
-/

open Set Function Topology Module Canon HeegaardFloer HeegaardFloer.CurveFamily Bruschlinsky
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Cuts

variable {S : Type*} [TopologicalSpace S] {ι : Type*} [Fintype ι]

/-- The class of the map to the circle of a combination of cuts is additive in the combination. -/
private theorem exists_cutClass (F : CutFamily S ι) :
    ∃ φ : (ι → ℤ) →+ H1 S, ∀ n, φ n = cls (Link.Cuts.circleMap F n) :=
  ⟨AddMonoidHom.mk' (fun n => cls (Link.Cuts.circleMap F n)) fun n n' => by
    rw [← cls_mul]
    refine congrArg cls (ContinuousMap.ext fun x => ?_)
    rw [ContinuousMap.mul_apply, Link.Cuts.circleMap_apply, Link.Cuts.circleMap_apply,
      Link.Cuts.circleMap_apply, ← Circle.exp_add, F.combo_add, mul_add], fun _ => rfl⟩

/-- The map of a combination winds zero times along a loop in the cuts. -/
private theorem degree_circleMap (F : CutFamily S ι) (n : ι → ℤ) {γ : C(Circle, S)}
    (hγ : range γ ⊆ F.union) : Circle.degree ((Link.Cuts.circleMap F n).comp γ) = 0 :=
  isNull_iff_degree_eq_zero.1 ⟨⟨fun z => 2 * Real.pi * F.combo n (γ z), continuous_const.mul
    (((locallyFinite_of_finite F.curve).continuousOn_iUnion (fun i => (F.isCut i).isClosed)
      fun i => Link.Cuts.continuousOn_combo_curve F n i).comp_continuous γ.continuous
        fun z => hγ ⟨z, rfl⟩)⟩, fun z => Link.Cuts.circleMap_apply F n (γ z)⟩

/-- When the classes of two combinations add up to zero the combinations have a lift. -/
private theorem exists_isPeriodicLift_of_cls {G H : CutFamily S ι} {u v : ι → ℤ} (w : S)
    (h : cls (Link.Cuts.circleMap G u) + cls (Link.Cuts.circleMap H v) = 0) :
    ∃ L, IsPeriodicLift G H {w} u v L := by
  obtain ⟨g, hg⟩ : IsNull (Link.Cuts.circleMap G u * Link.Cuts.circleMap H v) :=
    cls_eq_zero_iff.1 ((cls_mul _ _).trans h)
  have hval : ∀ x, ∃ k : ℤ, g x / (2 * Real.pi) - (G.combo u x + H.combo v x) = k := fun x => by
    have h1 := hg x
    rw [ContinuousMap.mul_apply, Link.Cuts.circleMap_apply, Link.Cuts.circleMap_apply,
      ← Circle.exp_add, eq_comm, Circle.exp_eq_exp] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    rw [hk]
    field_simp
    exact add_sub_cancel_left _ _
  set C := g w / (2 * Real.pi) - (G.combo u w + H.combo v w) with hC
  refine ⟨⟨fun x => g x / (2 * Real.pi) - C, (g.continuous.div_const _).sub continuous_const⟩,
    fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨k, hk⟩ := hval x
    obtain ⟨k', hk'⟩ := hval w
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨k - k', ?_⟩
    simp only [zsmul_eq_mul, mul_one, ContinuousMap.coe_mk]
    push_cast
    linarith
  · rw [mem_singleton_iff.1 hy]
    simp only [liftValue, ContinuousMap.coe_mk, hC]
    exact sub_eq_zero.2 (sub_sub_cancel _ _)

/-- **A multiple of a sum of lifts** of the three pairs, less a lift of the last two families with
the coefficients of the sum on the third, is a lift of the first two. -/
theorem exists_isPeriodicLift_of_sum {F G H : CutFamily S ι} {w : S} {N : ℕ}
    {v₁ u₁ u₂ w₂ v₃ w₃ u' : ι → ℤ} {L₁ L₂ L₃ L' : C(S, ℝ)}
    (hL₁ : IsPeriodicLift F G {w} v₁ u₁ L₁) (hL₂ : IsPeriodicLift G H {w} u₂ w₂ L₂)
    (hL₃ : IsPeriodicLift F H {w} v₃ w₃ L₃)
    (hL' : IsPeriodicLift G H {w} u' ((N : ℤ) • (w₂ + w₃)) L') :
    ∃ u L, IsPeriodicLift F G {w} ((N : ℤ) • (v₁ + v₃)) u L ∧
      ∀ x, liftValue F G ((N : ℤ) • (v₁ + v₃)) u L x = N * (liftValue F G v₁ u₁ L₁ x +
        liftValue G H u₂ w₂ L₂ x + liftValue F H v₃ w₃ L₃ x) -
          liftValue G H u' ((N : ℤ) • (w₂ + w₃)) L' x := by
  have hsmul : ∀ (K : CutFamily S ι) (n : ι → ℤ) x, K.combo ((N : ℤ) • n) x = N * K.combo n x :=
    fun K n x => by simp [CutFamily.combo, Finset.mul_sum, mul_assoc]
  have hsub : ∀ (K : CutFamily S ι) (n n' : ι → ℤ) x,
      K.combo (n - n') x = K.combo n x - K.combo n' x := fun K n n' x => by
    simp [CutFamily.combo, sub_mul]
  let L : C(S, ℝ) := (N : ℝ) • (L₁ + L₂ + L₃) - L'
  have hval : ∀ x, liftValue F G ((N : ℤ) • (v₁ + v₃)) ((N : ℤ) • (u₁ + u₂) - u') L x =
      N * (liftValue F G v₁ u₁ L₁ x + liftValue G H u₂ w₂ L₂ x + liftValue F H v₃ w₃ L₃ x) -
        liftValue G H u' ((N : ℤ) • (w₂ + w₃)) L' x := fun x => by
    simp only [L, liftValue, hsmul, hsub, CutFamily.combo_add, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
    ring
  refine ⟨_, L, ⟨fun x => ?_, fun y hy => ?_⟩, hval⟩
  · obtain ⟨k₁, hk₁⟩ := hL₁.exists_int x
    obtain ⟨k₂, hk₂⟩ := hL₂.exists_int x
    obtain ⟨k₃, hk₃⟩ := hL₃.exists_int x
    obtain ⟨k', hk'⟩ := hL'.exists_int x
    have h := hval x
    rw [hk', hk₁, hk₂, hk₃] at h
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨N * (k₁ + k₂ + k₃) - k', ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    exact h.symm
  · rw [hval, hL'.2 y hy, hL₁.2 y hy, hL₂.2 y hy, hL₃.2 y hy]
    simp

omit [TopologicalSpace S] in
/-- The values that a flavour asks for can be read on a multiple. -/
theorem isFlavourWitness_of_nsmul {f : Flavour} {N : ℕ} (hN : 0 < N) {k : ℝ} {V W : S → ℝ}
    {Q : Set S} (h : IsFlavourWitness f (N * k) W Q) (hW : ∀ q ∈ Q, W q = N * V q) :
    IsFlavourWitness f k V Q := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨fun hf n hn => ?_, fun hf h0 => ?_⟩
  · obtain ⟨q, hq, hlt⟩ := h.1 hf (N * n) (by
      rw [hn]
      push_cast
      exact mul_left_comm _ _ _)
    rw [hW q hq, Nat.cast_mul] at hlt
    exact ⟨q, hq, lt_of_mul_lt_mul_left hlt hNR.le⟩
  · obtain ⟨⟨q, hq, hlt⟩, q', hq', hlt'⟩ := h.2 hf (by rw [h0, mul_zero])
    rw [hW q hq] at hlt
    rw [hW q' hq'] at hlt'
    exact ⟨⟨q, hq, pos_of_mul_pos_right hlt hNR.le⟩, q', hq', neg_of_mul_neg_right hlt' hNR.le⟩

end Cuts

section Systems

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {b c : Fin A.diagram.d → Circle → A.diagram.Surface}
  {G H : CutFamily A.diagram.Surface (Fin A.diagram.d)}

/-- A system does not separate, so a lift without coefficients on the other family has none on
the cuts along the system. -/
theorem coeff_eq_zero_of_isSystem (hb : IsSystem (range A.diagram.w) b)
    (hG : G.union = Manifold3.circleSet b) {F : CutFamily A.diagram.Surface (Fin A.diagram.d)}
    {m : Fin A.diagram.k} {u : Fin A.diagram.d → ℤ} {L : C(A.diagram.Surface, ℝ)}
    (hL : IsPeriodicLift F G {A.diagram.w m} 0 u L) : u = 0 := by
  have hlp : LocallyPathConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  have hwG : A.diagram.w m ∉ G.union := by
    rw [hG]
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hb.disjoint_avoid i) hi (mem_range_self _)
  have hpre : IsPreconnected G.unionᶜ := by
    rw [hG]
    exact hb.isPreconnected_compl
  exact hL.eq_zero_of_joinedIn fun y hy => ⟨A.diagram.w m, rfl,
    (G.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨_, hwG⟩, hpre⟩).joinedIn _ hwG y hy⟩

/-- **Multiples of combinations along a spanned system** are combinations along the spanning one up
to functions constant on the regions off both. -/
theorem exists_isPeriodicLift_nsmul (hb : IsSystem (range A.diagram.w) b)
    (hc : IsSystem (range A.diagram.w) c) (hG : G.union = Manifold3.circleSet b)
    (hH : H.union = Manifold3.circleSet c)
    (hspan : ∀ i, ∃ n : Fin A.diagram.d → ℤ, ∀ u : C(A.diagram.Surface, Circle),
      Circle.degree (u.comp ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩) =
        ∑ k, n k * Circle.degree
          (u.comp ⟨b k, (hb.isSmoothEmbedding k).isEmbedding.continuous⟩))
    (w : A.diagram.Surface) (v : Fin A.diagram.d → ℤ) :
    ∃ (N : ℕ) (u : Fin A.diagram.d → ℤ) (L : C(A.diagram.Surface, ℝ)), 0 < N ∧
      IsPeriodicLift G H {w} u ((N : ℤ) • v) L := by
  obtain ⟨hfin, -, hrk⟩ := A.diagram.isOfType.finrank_H1
  obtain ⟨U, hU⟩ := MinusParity.Target.exists_dual_circleMaps hc.isSmoothEmbedding hc.disjoint
    hc.isPreconnected_compl
  let D : H1 A.diagram.Surface →ₗ[ℤ] Fin A.diagram.d → ℤ :=
    LinearMap.pi fun i => degree ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩
  have hD : ∀ (u : C(A.diagram.Surface, Circle)) i, D (cls u) i =
      Circle.degree (u.comp ⟨c i, (hc.isSmoothEmbedding i).isEmbedding.continuous⟩) :=
    fun u i => degree_cls _ _
  have hsurj : Surjective D := fun x => ⟨∑ i, x i • cls (U i), funext fun j => by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hD, smul_eq_mul]
    refine (Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (hU i j)).trans ?_
    simp⟩
  have hker : finrank ℤ (LinearMap.ker D) ≤ A.diagram.d := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
    rw [(D.quotKerEquivOfSurjective hsurj).finrank_eq, hrk rfl, finrank_fin_fun] at h
    have := A.diagram.d_add_one
    have := A.k_eq_one
    omega
  obtain ⟨φ, hφ⟩ := exists_cutClass G
  obtain ⟨χ, hχ⟩ := exists_cutClass H
  have hGD : ∀ u, D (φ u) = 0 := fun u => funext fun i => by
    obtain ⟨n, hn⟩ := hspan i
    rw [hφ]
    refine (hD _ i).trans ((hn _).trans (Finset.sum_eq_zero fun k _ => ?_))
    rw [degree_circleMap G u (hG.ge.trans' (subset_iUnion (fun k => range (b k)) k)), mul_zero]
  have hHD : ∀ u, D (χ u) = 0 := fun u => funext fun i => by
    rw [hχ]
    exact (hD _ i).trans
      (degree_circleMap H u (hH.ge.trans' (subset_iUnion (fun i => range (c i)) i)))
  -- the classes of the spanning cuts and the multiples of one more
  let ψ : (Fin A.diagram.d → ℤ) × ℤ →ₗ[ℤ] LinearMap.ker D :=
    (φ.toIntLinearMap.coprod
      (χ.toIntLinearMap ∘ₗ LinearMap.toSpanSingleton ℤ _ v)).codRestrict _ fun p =>
        (map_add D (φ p.1) (χ (p.2 • v))).trans (by rw [hGD, hHD, add_zero])
  have hψ : ¬ Injective ψ := fun h => by
    have := LinearMap.finrank_le_finrank_of_injective h
    rw [finrank_prod, finrank_fin_fun, finrank_self] at this
    omega
  obtain ⟨⟨u, t⟩, hut, hne⟩ : ∃ p, ψ p = 0 ∧ p ≠ 0 := by
    by_contra! h
    exact hψ ((injective_iff_map_eq_zero _).2 h)
  replace hut : φ u + χ (t • v) = 0 := congrArg Subtype.val hut
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, add_zero, hφ] at hut
    obtain ⟨L, hL⟩ := exists_isPeriodicLift_of_cls (G := G) (H := G) (u := 0) (v := u)
      (A.diagram.w (Fin.cast A.k_eq_one.symm 0)) (by rw [← hφ, map_zero, hut, add_zero])
    exact hne (Prod.ext (coeff_eq_zero_of_isSystem hb hG hL) rfl)
  obtain ⟨u', hu'⟩ : ∃ u', φ u' + χ ((t.natAbs : ℤ) • v) = 0 := by
    rcases t.natAbs_eq with h | h
    · exact ⟨u, h ▸ hut⟩
    · refine ⟨-u, ?_⟩
      rw [h, neg_smul, map_neg] at hut
      rw [map_neg, ← neg_eq_zero, neg_add, neg_neg, hut]
  rw [hφ, hχ] at hu'
  obtain ⟨L, hL⟩ := exists_isPeriodicLift_of_cls w hu'
  exact ⟨t.natAbs, u', L, Int.natAbs_pos.2 ht, hL⟩

end Systems

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {A : Stage X.toClosed}
  {a b c : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- **Guards make admissible triples.** -/
theorem isAdmissibleTriple_of_isGuard (hw : A.map '' range A.diagram.w = {X.basepoint})
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a c) (hbc : Crosses b c)
    (hguard : IsGuard X.orientation f s A a b Q)
    (hadm : Manifold3.IsAdmissibleDiagram univ b c (range A.diagram.w))
    (hspan : ∀ i, ∃ n : Fin A.diagram.d → ℤ, ∀ u : C(A.diagram.Surface, Circle),
      Circle.degree (u.comp ⟨c i, (g'.upper.isSmoothEmbedding i).isEmbedding.continuous⟩) =
        ∑ k, n k * Circle.degree
          (u.comp ⟨b k, (g.upper.isSmoothEmbedding k).isEmbedding.continuous⟩))
    (hQc : Disjoint Q (Manifold3.circleSet c))
    (hQ : ∀ φ : A.diagram.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet b)
      (Manifold3.circleSet c) (range A.diagram.w) φ → ∀ q ∈ Q, φ q = 0) :
    A.IsAdmissibleTriple f a b c (A.pairing s a b) (A.pairing s a c) := by
  obtain ⟨hQd, F, G, h, hFu, hGu, hh, hwit⟩ := hguard
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w A m₀
  rw [hw₀] at hwit
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hz : A.map (A.diagram.w m₀) = X.basepoint := by
    have h' := hw
    rwa [hw₀, image_singleton, singleton_eq_singleton_iff] at h'
  have hfa := FloerTheory.isCurveFamily_of_isSystem g.lower
  have hfb := FloerTheory.isCurveFamily_of_isSystem g.upper
  have hfc := FloerTheory.isCurveFamily_of_isSystem g'.upper
  obtain ⟨H, hH⟩ := exists_cutFamily_of_circles g'.upper.isSmoothEmbedding g'.upper.disjoint
  have hHu : H.union = Manifold3.circleSet c := by
    simp only [CutFamily.union, Manifold3.circleSet, hH]
  have hwn : A.diagram.w m₀ ∉ F.union ∪ G.union ∪ H.union := by
    rw [hFu, hGu, hHu]
    rintro ((h' | h') | h') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · exact disjoint_left.1 (g.lower.disjoint_avoid i) hi (mem_range_self _)
    · exact disjoint_left.1 (g.upper.disjoint_avoid i) hi (mem_range_self _)
    · exact disjoint_left.1 (g'.upper.disjoint_avoid i) hi (mem_range_self _)
  have hQn : Q ⊆ (F.union ∪ G.union ∪ H.union)ᶜ := by
    rw [hFu, hGu, hHu]
    rintro q hq (h' | h')
    · exact disjoint_left.1 hQd hq h'
    · exact disjoint_left.1 hQc hq h'
  unfold Stage.IsAdmissibleTriple
  rw [hS, ← hz]
  refine isAdmissibleForPairings_of_sums
    (h := h.comp (-AddMonoidHom.id (Fin A.diagram.d → ℤ))) hι hfa hfb hfc g.crosses hbc g'.crosses
    hFu hGu hHu hwn hQn (fun φ k v u L hL hv hk => ?_) (fun _ _ hk => hk)
    (fun φ k v u L hL hv hk => ?_) (hw₀ ▸ hadm)
    fun v₁ u₁ L₁ u₂ w₂ L₂ v₃ w₃ L₃ hL₁ hL₂ hL₃ hv => ?_
  · simpa using (hh.eq_of_lift hι hS hfa hfb g.crosses hFu hGu hL hv).1 hk
  · simpa using (hh.eq_of_lift hι hS hfa hfc g'.crosses hFu hHu hL hv).1 hk
  obtain ⟨N, u', L', hN, hL'⟩ := exists_isPeriodicLift_nsmul g.upper g'.upper hGu hHu hspan
    (A.diagram.w m₀) (w₂ + w₃)
  have hzero : ∀ q ∈ Q, liftValue G H u' ((N : ℤ) • (w₂ + w₃)) L' q = 0 := fun q hq => by
    obtain ⟨ψ, hψ, hψv⟩ := hL'.exists_isPeriodicDomain
    rw [hψv, hQ ψ (by rwa [← hGu, ← hHu, hw₀]) q hq, Int.cast_zero]
  obtain ⟨u, L, hL, hval⟩ := exists_isPeriodicLift_of_sum hL₁ hL₂ hL₃ hL'
  refine isFlavourWitness_of_nsmul hN ?_ fun q hq => (hval q).trans (by rw [hzero q hq, sub_zero])
  have hW := hwit _ _ _ hL (smul_ne_zero (Int.natCast_ne_zero.2 hN.ne') hv)
  rwa [map_zsmul, zsmul_eq_mul, Int.cast_natCast] at hW

end FurtherProofs.ContactClass

end
