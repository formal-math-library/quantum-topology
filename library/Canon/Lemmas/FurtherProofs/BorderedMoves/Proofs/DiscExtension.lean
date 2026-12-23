/-
Extending over a disc an embedding of the rest of a closed surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Discs
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.StandardSum
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.TypeUnion
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Extension over a disc

An embedding of a closed surface less an open disc into a closed surface of no larger genus leaves
out an open disc, so it extends to a homeomorphism.

## Main results

* `FurtherProofs.exists_homeomorph_extension`.
-/

open Set Topology Metric Function Surface

noncomputable section

namespace FurtherProofs

/-- **Extension over a disc.**  An injective map on a neighbourhood of a closed surface less an
open disc to a closed surface of no larger genus extends, from the complement of the disc, to a
homeomorphism. -/
theorem exists_homeomorph_extension {S C : Type} [TopologicalSpace S] [TopologicalSpace C]
    {g m : ℕ} (hS : IsOfType S g 0 0) (hC : IsOfType C m 0 0) (hm : m ≤ g) {e : ℂ → S}
    (he : IsOpenEmbedding e) {O : Set S} (hO : IsOpen O) (hKO : (e '' ball 0 1)ᶜ ⊆ O) {f : S → C}
    (hf : ContinuousOn f O) (hfi : InjOn f O) : ∃ ψ : S ≃ₜ C, EqOn ψ f (e '' ball 0 1)ᶜ := by
  obtain ⟨θ⟩ := nonempty_homeomorph_of_isOfType hC
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard m)))
  obtain ⟨σ⟩ := nonempty_homeomorph_of_isOfType hS
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g)))
  suffices h : ∃ ψ : S ≃ₜ standard m, EqOn ψ (fun x => θ (f x)) (e '' ball 0 1)ᶜ by
    obtain ⟨ψ, hψ⟩ := h
    exact ⟨ψ.trans θ.symm, fun x hx => by simp [hψ hx]⟩
  have hST : IsOfType (standard m) m 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hST.connectedSpace
  have := hS.compactSpace
  have := hS.t2Space
  have : CompactSpace (standard m) := isCompact_iff_compactSpace.1 (isCompact_standard m)
  have hpl : ∀ x : standard m, IsPlanarAt x := StandardModel.exists_chart m
  have hT' : ∀ n, Canon.HasPlaneCharts (standard n) := fun n y => by
    obtain ⟨c, hc⟩ := StandardModel.exists_chart n y
    exact ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
      hc, trivial⟩
  have hT := hT' m
  have hSc : Canon.HasPlaneCharts S := fun x => by
    obtain ⟨c, hc⟩ := hT' g (σ x)
    exact ⟨σ.toOpenPartialHomeomorph.trans c, trivial, hc⟩
  set F : S → standard m := fun x => θ (f x) with hF
  have hFc : ContinuousOn F O := θ.continuous.comp_continuousOn hf
  have hFi : InjOn F O := fun x hx y hy h => hfi hx hy (θ.injective h)
  clear_value F
  clear hf hfi hF
  -- the two sides of the rim
  set N := (e '' ball 0 1)ᶜ
  set U := (e '' closedBall 0 1)ᶜ
  have hN : IsClosed N := (he.isOpenMap _ isOpen_ball).isClosed_compl
  have hU : IsOpen U := ((isCompact_closedBall _ _).image he.continuous).isClosed.isOpen_compl
  have hUN : U ⊆ N := compl_subset_compl.2 (image_mono ball_subset_closedBall)
  have hUo : IsOpen (F '' U) := Canon.isOpen_image_of_planeCharts hSc hT hU
    (hFc.mono (hUN.trans hKO)) (hFi.mono (hUN.trans hKO))
  set L := F '' N
  set Q := (F '' U)ᶜ
  have hLc : IsClosed L := (hN.isCompact.image_of_continuousOn (hFc.mono hKO)).isClosed
  have hQc : IsClosed Q := hUo.isClosed_compl
  have hcov : L ∪ Q = univ := eq_univ_of_forall fun y => by
    by_cases h : y ∈ F '' U
    · exact Or.inl (image_mono hUN h)
    · exact Or.inr h
  have hmemN : ∀ z, e z ∈ N ↔ 1 ≤ ‖z‖ := fun z => by
    rw [mem_compl_iff, he.injective.mem_set_image, mem_ball_zero_iff, not_lt]
  have hmemU : ∀ z, e z ∈ U ↔ 1 < ‖z‖ := fun z => by
    rw [mem_compl_iff, he.injective.mem_set_image, mem_closedBall_zero_iff, not_le]
  let γ : Circle → standard m := fun u => F (e u)
  have hrimN : ∀ u : Circle, e u ∈ N := fun u => (hmemN u).2 (Circle.norm_coe u).ge
  have hγ : Continuous γ := hFc.comp_continuous (he.continuous.comp continuous_subtype_val)
    fun u => hKO (hrimN u)
  have hγi : Injective γ := fun u v h =>
    Subtype.ext (he.injective (hFi (hKO (hrimN u)) (hKO (hrimN v)) h))
  have hLQ : L ∩ Q = range γ := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hxU : x ∉ U := fun h => hy (mem_image_of_mem F h)
      obtain ⟨z, hz, rfl⟩ := not_not.1 hxU
      have h1 := le_antisymm (mem_closedBall_zero_iff.1 hz) ((hmemN z).1 hx)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨mem_image_of_mem F (hrimN u), ?_⟩
      rintro ⟨x, hx, h⟩
      rw [hFi (hKO (hUN hx)) (hKO (hrimN u)) h, hmemU, Circle.norm_coe] at hx
      exact lt_irrefl _ hx
  -- the part left out is connected
  have hQconn : IsConnected Q := by
    refine ⟨⟨γ 1, (hLQ.ge (mem_range_self 1)).2⟩, isPreconnected_iff_subset_of_disjoint_closed.2 ?_⟩
    have key : ∀ u v : Set (standard m), IsClosed u → IsClosed v → Q ⊆ u ∪ v → Q ∩ (u ∩ v) = ∅ →
        range γ ⊆ u → Q ⊆ u ∨ Q ⊆ v := by
      intro u v hu hv hQuv hd hγu
      have h1 : univ ⊆ (L ∪ Q ∩ u) ∪ Q ∩ v := fun y _ => by
        by_cases hy : y ∈ Q
        · exact (hQuv hy).elim (fun h => Or.inl (Or.inr ⟨hy, h⟩)) fun h => Or.inr ⟨hy, h⟩
        · exact Or.inl (Or.inl ((hcov.ge (mem_univ y)).resolve_right hy))
      have h2 : univ ∩ ((L ∪ Q ∩ u) ∩ (Q ∩ v)) = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => by
        obtain ⟨-, hy | hy, hyQ, hyv⟩ := hy
        · exact hd.le ⟨hyQ, hγu (hLQ.le ⟨hy, hyQ⟩), hyv⟩
        · exact hd.le ⟨hyQ, hy.2, hyv⟩
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_univ (L ∪ Q ∩ u) (Q ∩ v)
        (hLc.union (hQc.inter hu)) (hQc.inter hv) h1 h2 with h | h
      · exact Or.inl fun y hy => (h (mem_univ y)).elim (fun hL => hγu (hLQ.le ⟨hL, hy⟩)) And.right
      · exact Or.inr fun y _ => (h (mem_univ y)).2
    intro u v hu hv hQuv hd
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hγ) u v hu hv
      ((hLQ.ge.trans inter_subset_right).trans hQuv) (subset_empty_iff.1 ((inter_subset_inter_left _
        (hLQ.ge.trans inter_subset_right)).trans hd.le)) with h | h
    · exact key u v hu hv hQuv hd h
    · exact (key v u hv hu (union_comm u v ▸ hQuv) (inter_comm u v ▸ hd) h).symm
  -- a collar of the rim
  obtain ⟨r, hr, hrO⟩ :=
    exists_pos_lt_subset_ball one_pos (hO.preimage he.continuous).isClosed_compl
      (show (e ⁻¹' O)ᶜ ⊆ ball (0 : ℂ) 1 from fun z hz => by
        by_contra h
        exact hz (hKO ((hmemN z).2 (not_lt.1 fun h' => h (mem_ball_zero_iff.2 h')))))
  have hrad : ∀ z : ℂ, r < ‖z‖ → e z ∈ O := fun z hz => by
    by_contra h
    exact lt_irrefl _ (hz.trans (mem_ball_zero_iff.1 (hrO h)))
  let φ : ℝ → ℝ := OpenPartialHomeomorph.univUnitBall
  have hφe : IsOpenEmbedding φ :=
    OpenPartialHomeomorph.isOpenEmbedding _ OpenPartialHomeomorph.univUnitBall_source
  have hφ : ∀ t, φ t < 1 ∧ (0 ≤ φ t ↔ 0 ≤ t) ∧ φ 0 = 0 := fun t => by
    refine ⟨?_, ?_, by simp [φ]⟩
    · have h : φ t ∈ ball (0 : ℝ) 1 := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ t)
      exact (abs_lt.1 (mem_ball_zero_iff.1 h)).2
    · simp only [φ, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul]
      exact mul_nonneg_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  have hlog : Real.log r < 0 := Real.log_neg hr.1 hr.2
  let P : Circle × ℝ → ℂ := fun p => (Real.exp (Real.log r * φ p.2) : ℂ) * p.1
  have hpolar : IsOpenEmbedding fun p : Circle × ℝ => Real.exp p.2 • (p.1 : ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      ((Homeomorph.prodCongr (.refl _ : Circle ≃ₜ Metric.sphere (0 : ℂ) 1)
        Real.expOrderIso.toHomeomorph).trans (homeomorphUnitSphereProd ℂ).symm).isOpenEmbedding
  simp only [Complex.real_smul] at hpolar
  have hP : IsOpenEmbedding P := by
    show IsOpenEmbedding ((fun p : Circle × ℝ => (Real.exp p.2 : ℂ) * (p.1 : ℂ)) ∘
      Prod.map id fun t => Real.log r * φ t)
    exact hpolar.comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ _ hlog.ne).isOpenEmbedding.comp hφe))
  have hPn : ∀ p, ‖P p‖ = Real.exp (Real.log r * φ p.2) := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hPr : ∀ p, r < ‖P p‖ := fun p => by
    rw [hPn, ← Real.log_lt_iff_lt_exp hr.1]
    nlinarith [(hφ p.2).1]
  let κ : Unit → Circle × ℝ → standard m := fun _ p => F (e (P p))
  have hκ : ∀ i, IsOpenEmbedding (κ i) := fun _ => by
    have hV : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hc : ContinuousOn (F ∘ e) {z : ℂ | r < ‖z‖} :=
      hFc.comp he.continuous.continuousOn fun z hz => hrad z hz
    have hi : InjOn (F ∘ e) {z : ℂ | r < ‖z‖} := fun z hz w hw h =>
      he.injective (hFi (hrad z hz) (hrad w hw) h)
    refine .of_continuous_injective_isOpenMap (hc.comp_continuous hP.continuous hPr)
      (fun p q h => hP.injective (hi (hPr p) (hPr q) h)) fun V hV => ?_
    rw [show (fun p => F (e (P p))) '' V = (F ∘ e) '' (P '' V) from
      (image_image (F ∘ e) P V).symm]
    have hsub : P '' V ⊆ {z : ℂ | r < ‖z‖} := image_subset_iff.2 fun p _ => hPr p
    exact Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane hT (hP.isOpenMap V hV)
      (hc.mono hsub) (hi.mono hsub)
  have hκ0 : ∀ u, κ () (u, 0) = γ u := fun u => by simp [κ, P, γ, (hφ 0).2.2]
  have hκmem : ∀ i p, κ i p ∈ Q ↔ 0 ≤ p.2 := fun _ p => by
    have h1 : κ () p ∈ F '' U ↔ 1 < ‖P p‖ := by
      rw [← hmemU]
      refine ⟨?_, mem_image_of_mem F⟩
      rintro ⟨x, hx, h⟩
      rwa [← hFi (hKO (hUN hx)) (hrad _ (hPr p)) h]
    rw [← (hφ p.2).2.1]
    refine (not_congr h1).trans ?_
    rw [hPn, not_lt, Real.exp_le_one_iff]
    exact ⟨fun h => by by_contra h'; nlinarith, fun h => by nlinarith⟩
  have hor : ∀ y ∈ Q, y ∈ interior Q ∨ ∃ i z, κ i (z, 0) = y := fun y hy => by
    by_cases h : y ∈ L
    · obtain ⟨u, rfl⟩ := hLQ.le ⟨h, hy⟩
      exact Or.inr ⟨(), u, hκ0 u⟩
    · refine Or.inl (interior_maximal (fun x hx => ?_) hLc.isOpen_compl h)
      exact (hcov.ge (mem_univ x)).resolve_left hx
  obtain ⟨g', n, hQ, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars hT
    (Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation m).toOther) hκ
    (fun i j h => absurd rfl h) hQc.isCompact hQconn hκmem hor
  have hnp' : ∀ y : Q, ¬ IsPlanarAt y ↔ (y : standard m) ∈ range γ := fun y => by
    rw [hnp]
    exact ⟨fun ⟨_, z, h⟩ => ⟨z, (hκ0 z).symm.trans h⟩, fun ⟨z, h⟩ => ⟨(), z, (hκ0 z).trans h⟩⟩
  -- it has one rim
  have hn : n = 1 := by
    obtain ⟨D, E, hD, hDd, hDE, -, ⟨ε⟩⟩ := id hQ
    have h1 := card_connectedComponents_not_isPlanarAt_of_homeomorph D (E : Set (standard g'))
      (StandardModel.exists_chart g') (fun j => (hD j).continuous) (fun j => (hD j).injective)
      hDd E.finite_toSet hDE ε
    let eU : {x : Q // ¬ IsPlanarAt x} ≃ₜ ↥(⋃ _ : Unit, range γ) :=
      { toFun := fun x => ⟨x.1.1, mem_iUnion.2 ⟨(), (hnp' x.1).1 x.2⟩⟩
        invFun := fun c => ⟨⟨c.1, (hLQ.ge (mem_iUnion.1 c.2).choose_spec).2⟩,
          (hnp' _).2 (mem_iUnion.1 c.2).choose_spec⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    rw [FinitePieces.card_connectedComponents_congr eU,
      FinitePieces.card_connectedComponents (fun _ => isConnected_range hγ)
        (fun _ => (isCompact_range hγ).isClosed) (fun i j h => absurd rfl h)] at h1
    simpa using h1.symm
  subst hn
  -- the other side has the whole genus
  have hNT : IsOfType N g 1 0 := by
    have h := isOfType_compl_image_ball σ (he.comp
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenEmbedding)
    refine h.of_homeomorph (Homeomorph.setCongr (congrArg compl ?_))
    rw [image_comp]
    exact congrArg (e '' ·) ((Complex.orthonormalBasisOneI.repr.symm.image_ball 0 1).trans
      (by rw [map_zero]))
  have hL : IsOfType L g 1 0 := by
    have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
    have h : IsClosedEmbedding (N.domRestrict F) :=
      (continuousOn_iff_continuous_domRestrict.1 (hFc.mono hKO)).isClosedEmbedding
        (hFi.mono hKO).injective
    exact hNT.of_homeomorph (h.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_domRestrict F N)))
  have hnpL : ∀ x : L, (x : standard m) ∈ range γ → ¬ IsPlanarAt x := fun ⟨_, hx⟩ ⟨z, hz⟩ => by
    subst hz
    refine hL.not_isPlanarAt_of_isOpen_diff hpl hγ hγi (hLQ.ge.trans inter_subset_left) ?_ z
    convert hUo using 1
    rw [← hLQ, sdiff_self_inter, Set.sdiff_eq, compl_compl]
    exact inter_eq_right.2 (image_mono hUN)
  have hsum := hL.union_of_inter_eq_range (n₁ := 0) (n₂ := 0) hQ hγ hγi hLQ hnpL fun x hx =>
    (hnp' x).2 hx
  have hg : g' = 0 := by
    have h := (hsum.of_homeomorph ((Homeomorph.setCongr hcov).trans
      (Homeomorph.Set.univ _))).genus_unique hST
    omega
  subst hg
  -- so what is left out is a disc, and its rim is parametrised
  obtain ⟨β⟩ := hQ.nonempty_homeomorph_closedBall
  have hβ : IsEmbedding fun z => (β.symm z : standard m) :=
    IsEmbedding.subtypeVal.comp β.symm.isEmbedding
  have hβr : (fun z => (β.symm z : standard m)) '' {z | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} =
      range γ := by
    have h : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ (β.symm z : standard m) ∈ range γ := fun z => by
      rw [← hnp', isPlanarAt_homeomorph_iff, TopManifold.isPlanarAt_closedBall_iff, not_lt]
      exact ⟨fun h => h.ge, le_antisymm (mem_closedBall_zero_iff.1 z.2)⟩
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (h z).1 hz) fun y hy => ?_
    have hyQ : y ∈ Q := (hLQ.ge hy).2
    exact ⟨β ⟨y, hyQ⟩, (h _).2 (by simpa using hy), by simp⟩
  obtain ⟨ρ, hρ, hργ⟩ := FloerTheory.BorderedUniqueness.exists_rimChange hβ
    (hγ.isClosedEmbedding hγi).isEmbedding hβr
  -- the two maps together
  classical
  set K := e '' closedBall 0 1
  have hK : IsClosed K := ((isCompact_closedBall _ _).image he.continuous).isClosed
  let η : closedBall (0 : ℂ) 1 ≃ₜ K := he.isEmbedding.homeomorphImage _
  have hη : ∀ z, (η z : S) = e z := fun _ => rfl
  let G : closedBall (0 : ℂ) 1 → standard m := fun z => β.symm (ρ z)
  have hG : Continuous G := by fun_prop
  have hGi : Injective G := fun z w h => ρ.injective (β.symm.injective (Subtype.ext h))
  let ψ : S → standard m := fun x => if h : x ∈ K then G (η.symm ⟨x, h⟩) else F x
  have hψK : ∀ z : closedBall (0 : ℂ) 1, ψ (e z) = G z := fun z => by
    have h : e z ∈ K := mem_image_of_mem e z.2
    simp only [ψ, dif_pos h]
    exact congrArg G (η.symm_apply_eq.2 rfl)
  have hGrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → G z = F (e z) := fun z hz =>
    hργ z ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ rfl
  have hψN : EqOn ψ F N := fun x hx => by
    by_cases h : x ∈ K
    · obtain ⟨z, hz, rfl⟩ := h
      exact (hψK ⟨z, hz⟩).trans (hGrim ⟨z, hz⟩
        (le_antisymm (mem_closedBall_zero_iff.1 hz) ((hmemN z).1 hx)))
    · exact dif_neg h
  have hψ : Continuous ψ := by
    rw [← continuousOn_univ, ← show K ∪ N = univ from eq_univ_of_forall fun x =>
      (em (x ∈ K)).imp_right fun h => hUN h]
    refine ContinuousOn.union_of_isClosed ?_ ((hFc.mono hKO).congr hψN) hK hN
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hG.comp η.symm.continuous).congr fun x => ?_
    have h : ψ x = G (η.symm ⟨x, x.2⟩) := dif_pos x.2
    exact h.symm
  have hout : ∀ x ∉ N, ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∧ e z = x := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := not_not.1 hx
    exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
  have hmix : ∀ x ∈ N, ∀ y ∉ N, ψ x ≠ ψ y := fun x hx y hy h => by
    obtain ⟨z, hz, rfl⟩ := hout y hy
    rw [hψN hx, hψK] at h
    obtain ⟨u, hu⟩ := hLQ.le ⟨mem_image_of_mem F hx, h ▸ (β.symm (ρ z)).2⟩
    have h1 := hGi ((hGrim ⟨u, sphere_subset_closedBall u.2⟩ (Circle.norm_coe u)).trans
      (hu.trans h))
    rw [← h1, Circle.norm_coe] at hz
    exact lt_irrefl _ hz
  have hψi : Injective ψ := fun x y h => by
    by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
    · exact hFi (hKO hx) (hKO hy) ((hψN hx).symm.trans (h.trans (hψN hy)))
    · exact absurd h (hmix x hx y hy)
    · exact absurd h.symm (hmix y hy x hx)
    · obtain ⟨z, -, rfl⟩ := hout x hx
      obtain ⟨w, -, rfl⟩ := hout y hy
      rw [hψK, hψK] at h
      rw [hGi h]
  have hψs : Surjective ψ := fun y => by
    rcases hcov.ge (mem_univ y) with ⟨x, hx, rfl⟩ | hy
    · exact ⟨x, hψN hx⟩
    · exact ⟨e (ρ.symm (β ⟨y, hy⟩)), by simp [hψK, G]⟩
  exact ⟨hψ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψi, hψs⟩), hψN⟩

end FurtherProofs

end
