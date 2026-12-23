/-
A piece with an abelian fundamental group and a simply connected filling: the suture generates.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.CoverTransfer
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.GroupoidMeet
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# The fundamental group of a piece with a simply connected filling

If the open side of a piece has an abelian fundamental group and the filling, with one handle, is
simply connected, then the filled suture generates the fundamental group: every set in the open
side that holds its part near the suture is onto.

## Main results

* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_of_cocycles`
* `FurtherTheorems.ZeroSurgery.cocycle_loop_eq_one`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_of_isFilling`
-/

open Set Metric Function Topology Canon Canon.Sutured FarFloer.FibredDetection VanKampen
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

section Cocycles

variable {X : Type} [TopologicalSpace X]

/-- In a set with an abelian fundamental group a path connected subset is onto if the cocycles
that are trivial on it are trivial on loops. -/
theorem isGroupoidOnto_of_cocycles {A S : Set X} (hS : IsPathConnected S) (hA : IsPathConnected A)
    (hAS : A ⊆ S) (hcomm : ∀ (x : S) (a b : FundamentalGroup S x), a * b = b * a)
    (h : ∀ {H : Type} [Group H] {Φ : ∀ a b : X, Path a b → H}, IsCocycleOn S Φ →
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ A) → Φ _ _ p = 1) →
        ∀ {a : X} (l : Path a a), (∀ t, l t ∈ S) → Φ _ _ l = 1) : IsGroupoidOnto A S := by
  obtain ⟨o, ho⟩ := hA.nonempty
  refine isGroupoidOnto_of_ends (E := {o}) hAS (fun x hx => ⟨o, rfl, hA.joinedIn x hx o ho⟩)
    (fun x hx => ⟨o, ho, hS.joinedIn x hx o (hAS ho)⟩) ?_
  rintro _ x rfl rfl l hl
  let K : Subgroup (FundamentalGroup S ⟨x, hAS ho⟩) :=
    (FundamentalGroup.map (ContinuousMap.inclusion hAS) ⟨x, ho⟩).range
  have : K.Normal := ⟨fun n hn g => by rwa [hcomm, inv_mul_cancel_left]⟩
  obtain ⟨Φ, hΦ, hΦl⟩ := exists_isCocycleOn_of_hom hS (hAS ho) (QuotientGroup.mk' K)
  obtain ⟨u, hu, -, huA⟩ := exists_gauge_of_eq (A := {x}) (Ψ := fun _ _ _ => 1)
    (fun y hy => ⟨x, rfl, hA.joinedIn y hy x ho⟩) (hΦ.mono hAS)
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩ (by
      rintro _ _ rfl rfl q hq
      rw [hΦl q fun t => hAS (hq t), inv_eq_one, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)), rfl⟩)
  have h1 := h (hΦ.gauge u) huA l hl
  rw [hu x rfl, inv_one, one_mul, mul_one, hΦl l hl, inv_eq_one, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at h1
  obtain ⟨c, hc⟩ := h1
  induction c using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact ⟨q.map continuous_subtype_val, fun t => (q t).2, hl, fun t => hAS (q t).2,
    (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
      (Path.Homotopic.Quotient.eq.1 hc)).symm⟩

/-- **A handle.**  In a simply connected union of two open sets a cocycle on the first is trivial
on loops if it is trivial on a set that is onto in the meet. -/
theorem cocycle_loop_eq_one {C U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    [SimplyConnectedSpace ↥(U ∪ V)] (hC : IsGroupoidOnto C (U ∩ V)) {H : Type} [Group H]
    {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn U Φ)
    (h : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ C) → Φ _ _ p = 1) {a : X} (l : Path a a)
    (hl : ∀ t, l t ∈ U) : Φ _ _ l = 1 := by
  have hone : ∀ S : Set X, IsCocycleOn S fun (a b : X) (_ : Path a b) => (1 : H) := fun S =>
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩
  obtain ⟨u, -, -, hu⟩ := exists_gauge_of_eq (A := C)
    (fun x hx => by
      obtain ⟨y, hy, η, hη⟩ := hC.joined x hx
      exact ⟨y, hy, η, hη⟩) (hΦ.mono inter_subset_left) (hone _)
    fun {x y} hx hy p hp => hC.eq_of_eqOn (hΦ.mono inter_subset_left) (hone _) h hx hy p hp
  obtain ⟨Ψ, hΨ, hΨU, -⟩ := exists_isCocycleOn_union_of_eq hU hV (hΦ.gauge u) (hone V)
    fun p hpU hpV => hu p fun t => ⟨hpU t, hpV t⟩
  have ha : a ∈ U := by simpa using hl 0
  have h1 := cocycle_eq_of_simplyConnected hΨ Subset.rfl (p := l) (q := Path.refl a)
    (fun t => .inl (hl t)) fun _ => .inl ha
  rw [hΨ.refl (.inl ha), hΨU l hl] at h1
  rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h1

end Cocycles

/-- A thin annulus is onto in the outside of the cylinder in the chart about a handle. -/
private theorem isGroupoidOnto_annulus {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsGroupoidOnto {p : ℂ × ℝ | 1 < ‖p.1‖ ∧ ‖p.1‖ < 1 + δ ∧ |p.2| < δ}
      {p : ℂ × ℝ | p ∈ handleBox ∧ 1 < ‖p.1‖} := by
  let r : I → ℝ := fun u => 1 - u * (1 - δ / 2)
  have hr : ∀ u : I, 0 < r u ∧ r u ≤ 1 := fun u => by
    constructor <;> simp only [r] <;> nlinarith [u.2.1, u.2.2]
  have hr1 : r 1 = δ / 2 := by simp [r]
  let h : I × (ℂ × ℝ) → ℂ × ℝ := fun q =>
    (((1 + r q.1 * (‖q.2.1‖ - 1)) / ‖q.2.1‖) • q.2.1, r q.1 * q.2.2)
  have hn : ∀ u (p : ℂ × ℝ), 1 < ‖p.1‖ → ‖(h (u, p)).1‖ = 1 + r u * (‖p.1‖ - 1) := fun u p hp => by
    have h0 : 0 < 1 + r u * (‖p.1‖ - 1) := by nlinarith [(hr u).1]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0.le (norm_nonneg _)),
      div_mul_cancel₀ _ (zero_lt_one.trans hp).ne']
  have ht : ∀ u (p : ℂ × ℝ), |(h (u, p)).2| = r u * |p.2| := fun u p => by
    simp only [h, abs_mul, abs_of_pos (hr u).1]
  refine (IsGroupoidEquiv.of_push (fun p hp => ?_) h ?_ ?_ ?_ ?_ ?_).toIsGroupoidOnto
  · exact ⟨⟨mem_ball_zero_iff.2 (by linarith [hp.2.1]), abs_lt.1 (by linarith [hp.2.2])⟩, hp.1⟩
  · have hc : ContinuousOn (fun q : I × (ℂ × ℝ) => (1 + r q.1 * (‖q.2.1‖ - 1)) / ‖q.2.1‖)
        (univ ×ˢ {p | p ∈ handleBox ∧ 1 < ‖p.1‖}) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => (zero_lt_one.trans hq.2.2).ne'
    exact (hc.smul (by fun_prop)).prodMk (by fun_prop)
  · rintro ⟨z, t⟩ ⟨-, hz⟩
    have : ‖z‖ ≠ 0 := (zero_lt_one.trans hz).ne'
    simp [h, r, this]
  · rintro u p ⟨⟨hp1, hp2⟩, hp⟩
    refine ⟨⟨mem_ball_zero_iff.2 ?_, abs_lt.1 ?_⟩, ?_⟩
    · rw [hn u p hp]
      nlinarith [hr u, mem_ball_zero_iff.1 hp1]
    · rw [ht]
      nlinarith [hr u, abs_lt.2 hp2, abs_nonneg p.2]
    · rw [hn u p hp]
      nlinarith [hr u]
  · rintro u p ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hn u p h1]
      nlinarith [hr u]
    · rw [hn u p h1]
      nlinarith [hr u]
    · rw [ht]
      nlinarith [hr u, abs_nonneg p.2]
  · rintro p ⟨⟨hp1, hp2⟩, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hn 1 p hp]
      nlinarith [hr 1]
    · rw [hn 1 p hp, hr1]
      nlinarith [mem_ball_zero_iff.1 hp1]
    · rw [ht, hr1]
      nlinarith [abs_lt.2 hp2, abs_nonneg p.2]

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- **The suture generates.**  If the open side of a piece has an abelian fundamental group and its
filling with one handle is simply connected, then a path connected set in the open side that holds
its part near the filled suture is onto. -/
theorem isGroupoidOnto_of_isFilling (hQ : IsFilling ι γ P Q) (hf : IsConnected P.filled)
    (hsc : SimplyConnectedSpace ↥{y | 0 < Q.height y}) (hB : IsPathConnected {x | 0 < P.height x})
    (hcomm : ∀ (x : ↥{x | 0 < P.height x}) (a b : FundamentalGroup ↥{x | 0 < P.height x} x),
      a * b = b * a) {A O : Set N} (hA : IsPathConnected A) (hAB : A ⊆ {x | 0 < P.height x})
    (hO : IsOpen O) (hfO : P.filled ⊆ O) (hOA : O ∩ {x | 0 < P.height x} ⊆ A) :
    IsGroupoidOnto A {x | 0 < P.height x} := by
  obtain ⟨e, τ, hch, hconst, -, hcover⟩ := hQ.exists_charts
  obtain ⟨x, hx⟩ := hf.nonempty
  have hcc : connectedComponentIn P.filled x = P.filled := hf.isPreconnected.connectedComponentIn hx
  have he : ∀ y ∈ P.filled, e y = e x := fun y hy => (hconst x hx y (hcc.symm ▸ hy)).1
  have h := hch x hx
  obtain ⟨E, hPE, hE, -, -⟩ := hQ.exists_partialHomeomorph
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  set B := {x | 0 < P.height x}
  have hBE : B ⊆ E.source := fun y hy => hPE (show 0 ≤ P.height y from le_of_lt hy)
  have hBo : IsOpen B := P.isCompactSide.isOpen_pos
  have hU : IsOpen (ι '' B) := hE ▸ E.isOpen_image_of_subset_source hBo hBE
  set V := e x '' handleBox ∩ {y | 0 < Q.height y}
  have hV : IsOpen V := (h.isOpen_image hbox subset_rfl).inter Q.isCompactSide.isOpen_pos
  have hUV : {y | 0 < Q.height y} = ι '' B ∪ V := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ inter_subset_right)
    · by_cases hyP : y ∈ ι '' P.side
      · obtain ⟨w, hw, rfl⟩ := hyP
        rcases (show 0 ≤ P.height w from hw).lt_or_eq with h0 | h0
        · exact .inl (mem_image_of_mem ι h0)
        rcases hQ.mem_edge_or_mem_band hch hconst hcover h0.symm with h1 | ⟨z, hz, p, hp, -, h1, -⟩
        · exact absurd h1 (ne_of_gt hy)
        · exact .inr ⟨⟨p, hp, he z hz ▸ h1⟩, hy⟩
      · obtain ⟨z, hz, hy'⟩ := hcover y ⟨show 0 ≤ Q.height y from le_of_lt hy, hyP⟩
        exact .inr ⟨he z hz ▸ hy', hy⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hQ.height_pos_image hw
  have hmeet : ι '' B ∩ V = e x '' {p | p ∈ handleBox ∧ 1 < ‖p.1‖} := by
    ext y
    constructor
    · rintro ⟨⟨w, hw, hwy⟩, ⟨p, hp, rfl⟩, -⟩
      exact ⟨p, ⟨hp, (h.height_iff_norm hQ hPE hE hp (hBE hw) hwy).1.1 hw⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h1⟩, rfl⟩
      obtain ⟨w, hw, hwy⟩ := (h.mem_side p hp).2 h1.le
      have hw' := (h.height_iff_norm hQ hPE hE hp (hPE hw) hwy).1.2 h1
      exact ⟨⟨w, hw', hwy⟩, ⟨p, hp, rfl⟩, hwy ▸ hQ.height_pos_image hw'⟩
  -- a thin annulus near the suture
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ, 0 < δ ∧
      thickening δ (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}) ⊆ handleBox ∩ e x ⁻¹' (ι '' (E.source ∩ O)) := by
    refine ((isCompact_sphere _ _).prod isCompact_singleton).exists_thickening_subset_open
      (h.continuousOn.isOpen_inter_preimage hbox (hE ▸ E.isOpen_image_of_subset_source
        (E.open_source.inter hO) inter_subset_left)) fun p hp => ⟨?_, ?_⟩
    · exact ⟨mem_ball_zero_iff.2 (by linarith [mem_sphere_zero_iff_norm.1 hp.1]), by
        rw [mem_singleton_iff.1 hp.2]; norm_num⟩
    · obtain ⟨y, hy, hyp⟩ := hcc ▸ h.circle.le (mem_image_of_mem _ hp)
      exact ⟨y, ⟨hPE (P.filled_subset hy).1.ge, hfO hy⟩, hyp⟩
  set T := {p : ℂ × ℝ | 1 < ‖p.1‖ ∧ ‖p.1‖ < 1 + min δ 1 ∧ |p.2| < min δ 1}
  have hTA : ∀ p ∈ T, ∃ y ∈ A, ι y = e x p := by
    rintro ⟨z, t⟩ ⟨h1, h2, h3⟩
    have hz : ‖z‖ ≠ 0 := (zero_lt_one.trans h1).ne'
    obtain ⟨hp, y, hy, hyp⟩ := hδO (show (z, t) ∈ _ from mem_thickening_iff.2
      ⟨((‖z‖⁻¹ : ℝ) • z, 0), ⟨mem_sphere_zero_iff_norm.2 (by simp [hz]), rfl⟩, by
        have h4 : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z := by rw [sub_smul, one_smul]
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, h4, norm_smul, Real.norm_of_nonneg
          (sub_nonneg.2 (inv_le_one_of_one_le₀ h1.le)), sub_mul, inv_mul_cancel₀ hz, one_mul,
          dist_zero_right, Real.norm_eq_abs]
        exact ⟨by linarith [min_le_left δ 1], h3.trans_le (min_le_left _ _)⟩⟩)
    exact ⟨y, hOA ⟨hy.2, (h.height_iff_norm hQ hPE hE hp hy.1 hyp).1.2 h1⟩, hyp⟩
  let G : OpenPartialHomeomorph (ℂ × ℝ) M := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (h.injOn.toPartialEquiv (e x) handleBox) h.continuousOn h.isOpenEmbedding.isOpenMap hbox
  have hT := isGroupoidOnto_annulus (lt_min hδ one_pos) (min_le_right δ 1)
  have hG : ∀ p ∈ handleBox, G.symm (e x p) = p := fun p hp => G.left_inv hp
  have hC : IsGroupoidOnto (e x '' T) (ι '' B ∩ V) := by
    rw [hmeet]
    refine hT.of_inverse (f := e x) (g := G.symm) (h.continuousOn.mono fun p hp => hp.1)
      (mapsTo_image _ _) (G.continuousOn_symm.mono (image_mono fun p hp => hp.1)) ?_ ?_
      (image_mono hT.subset) (mapsTo_image _ _) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (hG p hp.1).symm ▸ hp
    · rintro _ ⟨p, hp, rfl⟩
      rw [hG p hp.1]
    · rintro _ ⟨p, hp, rfl⟩
      exact (hG p (hT.subset hp).1).symm ▸ hp
  have hEB : ∀ y ∈ B, E.symm (ι y) = y := fun y hy => hE ▸ E.left_inv (hBE hy)
  have : SimplyConnectedSpace ↥(ι '' B ∪ V) := hUV ▸ hsc
  refine isGroupoidOnto_of_cocycles hB hA hAB hcomm fun {H} _ Φ hΦ hΦA a l hl => ?_
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_isCocycleOn_mapOn (f := E.symm) (B := ι '' B) (B' := B)
    (E.continuousOn_symm.mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact hE ▸ E.map_source (hBE hy)))
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hEB y hy).symm ▸ hy) hΦ
  have hlι : ContinuousOn ι (range l) :=
    hE ▸ E.continuousOn.mono (range_subset_iff.2 fun t => hBE (hl t))
  have h1 := cocycle_loop_eq_one hU hV hC hΨ (fun {c d} p hp => ?_) (l.map' hlι)
    fun t => mem_image_of_mem ι (hl t)
  · rw [hΨe _ fun t => mem_image_of_mem ι (hl t)] at h1
    exact (congr_of_forall_eq Φ _ _ fun t => (hEB _ (hl t)).symm).trans h1
  · rw [hΨe p fun t => (hC.subset (hp t)).1]
    refine hΦA _ fun t => ?_
    obtain ⟨q, hq, hqp⟩ := hp t
    obtain ⟨y, hy, hyq⟩ := hTA q hq
    show E.symm (p t) ∈ A
    rwa [← hqp, ← hyq, hEB y (hAB hy)]

end FurtherTheorems.ZeroSurgery
