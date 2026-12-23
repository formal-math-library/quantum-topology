/-
Homotopic homeomorphisms of a compact surface with boundary are isotopic.
-/
import Canon.Bridge.Proofs.Manifold3.BoundarySmoothing
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Bridge.Proofs.Surface.SmallDiscs
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Manifold.FamilyFollow
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.FurtherTheorems.FibredClass.CollarRemainder
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.BaerModel
import Canon.Lemmas.Surface.CirclePunctures
import Canon.Lemmas.Surface.PointPush.ContinuousPush

/-!
# Homotopic homeomorphisms of compact surfaces with boundary are isotopic

A compact surface with boundary is a closed surface less open discs, so it completes the closed
surface less finitely many points by circles.  A homeomorphism homotopic to the identity is isotopic
to one which is the identity near the boundary and smooth inside.  By Baer's theorem for punctured
surfaces that one is smoothly isotopic to the identity inside; the isotopy is cut off near the
punctures, and what remains has support in collars of the boundary.

## Main results

* `Surface.ClosedOriented.exists_isotopicThrough_diffeomorph`: the homeomorphism near the boundary.
* `Surface.IsOfType.isotopicThrough_of_homotopic`: homotopic homeomorphisms are isotopic.
-/

open Set Function Topology TopologicalSpace Jordan
open Homeomorph (IsotopicThrough)
open scoped unitInterval NNReal ComplexConjugate Manifold ContDiff

noncomputable section

namespace Surface

section Extension

variable {S F : Type*} [TopologicalSpace S] [TopologicalSpace F] {j : S → F}

/-- A homeomorphism that keeps the image of an embedding restricts to the embedded space. -/
theorem exists_homeomorph_restrict (hj : IsEmbedding j) {e : F ≃ₜ F}
    (he : ∀ x, x ∈ range j ↔ e x ∈ range j) : ∃ f : S ≃ₜ S, ∀ s, j (f s) = e (j s) := by
  let h := hj.toHomeomorph
  exact ⟨h.trans ((e.subtype he).trans h.symm), fun s =>
    congrArg Subtype.val (h.apply_symm_apply (e.subtype he (h s)))⟩

/-- A motion of an open piece which moves only a compact set ends in a homeomorphism of the whole
space isotopic to the identity. -/
theorem exists_isotopicThrough_extension [T2Space F] (hj : IsOpenEmbedding j) {T : I → S → S}
    (hT : Continuous fun p : I × S => T p.1 p.2) (hb : ∀ t, Bijective (T t))
    (h0 : ∀ s, T 0 s = s) {C : Set S} (hC : IsCompact C) (hs : ∀ t, ∀ s ∉ C, T t s = s) :
    ∃ a : F ≃ₜ F, IsotopicThrough ⊤ a 1 ∧ (∀ s, a (j s) = j (T 1 s)) ∧ ∀ x ∉ range j, a x = x := by
  obtain ⟨H, hH, hHj, hHC⟩ := BorderedFloer.exists_motion_extend hj hT hb hC hs
  have hH' : ∀ t, ∀ x ∉ range j, H t x = x := fun t x hx => hHC t x fun h =>
    hx (image_subset_range j C h)
  have h1 := (Homeomorph.isotopicThrough_of_family hH fun _ => Subgroup.mem_top _).symm
  rw [show H 0 = 1 from Homeomorph.ext fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨s, rfl⟩ := hx
      exact (hHj 0 s).trans (congrArg j (h0 s))
    · exact hH' 0 x hx] at h1
  exact ⟨H 1, h1, hHj 1, hH' 1⟩

end Extension

/-- A homeomorphism of a compact surface which is smooth on a closed set becomes smooth everywhere
after a motion of the source that fixes a closed set in the interior of the first. -/
theorem exists_motion_diffeomorph_rel {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] (b : M ≃ₜ M) {K L : Set M}
    (hK : IsClosed K) (hKb : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b x) (hL : IsClosed L)
    (hLK : L ⊆ interior K) :
    ∃ (T : I → M ≃ₜ M) (d : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M), Continuous (fun p : I × M => T p.1 p.2) ∧
      (∀ x, T 0 x = x) ∧ (∀ s, ∀ x ∈ L, T s x = x) ∧ ∀ x, d x = b (T 1 x) := by
  let U : Opens M := ⟨Lᶜ, hL.isOpen_compl⟩
  let W : Opens M := ⟨b '' Lᶜ, b.isOpenMap _ hL.isOpen_compl⟩
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  let bU : U ≃ₜ W := b.subtype fun x => (b.injective.mem_set_image (s := Lᶜ)).symm
  have hU : ∀ x : U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → M) x :=
    Manifold.isLocalDiffeomorph_subtype_val U
  have hW : ∀ x : W, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val : W → M) x :=
    Manifold.isLocalDiffeomorph_subtype_val W
  obtain ⟨T, Q, hQ, hT, hTb, hT0, hTQ, hTd⟩ :=
    BorderedFloer.exists_compact_motion_localDiffeomorphAt (J := 𝓡 2) bU (K := Subtype.val ⁻¹' K)
      (C := Subtype.val ⁻¹' (interior K)ᶜ) (hK.preimage continuous_subtype_val)
      (fun x hx => Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hW _)
        ((hU x).comp (K := 𝓡 2) (P := M) (hKb _ hx)))
      (IsInducing.subtypeVal.isCompact_preimage' isOpen_interior.isClosed_compl.isCompact
        fun x hx => ⟨⟨x, fun h => hx (hLK h)⟩, rfl⟩)
      (fun x _ => by
        obtain ⟨N, hN, hNx⟩ := exists_compact_mem_nhds x
        obtain ⟨c, hc, hcN⟩ := Manifold3.SmoothUniqueness.exists_complexChart_subset
          isOpen_interior (mem_interior_iff_mem_nhds.2 hNx)
        exact ⟨c, hc, hN.of_isClosed_subset isClosed_closure
          (closure_minimal (hcN.trans interior_subset) hN.isClosed)⟩)
      fun x _ => (Manifold3.SmoothUniqueness.exists_complexChart_subset isOpen_univ
        (mem_univ (bU x))).imp fun _ h => h.1
  obtain ⟨G, hG, hGT, hGQ⟩ := BorderedFloer.exists_motion_extend U.2.isOpenEmbedding_subtypeVal
    hT hTb hQ hTQ
  have hQL : ∀ x ∈ L, x ∉ Subtype.val '' Q := by
    rintro _ hx ⟨y, -, rfl⟩
    exact y.2 hx
  have hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b ∘ G 1) := fun x => by
    by_cases hx : x ∈ L
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hKb x (interior_subset (hLK hx))) ?_
      filter_upwards [(hQ.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds (hQL x hx)]
        with y hy
      exact congrArg b (hGQ 1 y hy).symm
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (hU ⟨x, hx⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hTd ⟨x, hx⟩
          ((em (x ∈ K)).imp_right fun h h' => h (interior_subset h'))).comp (K := 𝓡 2) (P := M)
            (hW _)) (.of_forall fun y => congrArg b (hGT 1 y).symm))
  refine ⟨G, hf.diffeomorphOfBijective (b.bijective.comp (G 1).bijective), hG, fun x => ?_,
    fun s x hx => hGQ s x (hQL x hx), fun x => rfl⟩
  by_cases hx : x ∈ L
  · exact hGQ 0 x (hQL x hx)
  · exact (hGT 0 ⟨x, hx⟩).trans (congrArg Subtype.val (hT0 ⟨x, hx⟩))

/-- Turning the circle by the inversion is conjugation of the plane. -/
theorem rimPoint_zpow {ε : ℤ} (h : ε = 1 ∨ ε = -1) (u : Circle) (y : ℝ≥0) :
    rimPoint (u ^ ε, y) = if ε = 1 then rimPoint (u, y) else conj (rimPoint (u, y)) := by
  rcases h with rfl | rfl
  · simp
  · simp [rimPoint, ← Circle.coe_inv_eq_conj]

/-- A closed surface less open discs completes the surface less their centres by circles.  A
homeomorphism of the completion which is standard near the circles comes from one of the closed
surface which near the centres is the identity or the conjugation. -/
theorem IsCircleCompletion.exists_homeomorph_closed {M : Type} {κ F : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [TopologicalSpace κ]
    [Finite κ] [TopologicalSpace F] {Λ : κ × ℂ → M} {U : Opens M} {j : U → F}
    {c : κ × Circle × ℝ≥0 → F} (hF : IsCircleCompletion j c) (hΛ : IsOpenEmbedding Λ)
    (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x)
    (hc : ∀ (w : U) k u y, Λ (k, rimPoint (u, y)) = w → c (k, u, y) = j w) {e : F ≃ₜ F}
    (he : ∀ x, x ∈ range j ↔ e x ∈ range j) {τ : κ → κ} {ε : κ → ℤ}
    (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (heτ : ∀ k u, ∀ y ≤ 1 / 2, e (c (k, u, y)) = c (τ k, u ^ ε k, y)) :
    ∃ (fU : U ≃ₜ U) (b : M ≃ₜ M), (∀ w, j (fU w) = e (j w)) ∧ (∀ w : U, b w = fU w) ∧
      ∀ k z, ‖z‖ ≤ 1 / 2 → b (Λ (k, z)) = Λ (τ k, if ε k = 1 then z else conj z) := by
  obtain ⟨fU, hfU⟩ := exists_homeomorph_restrict hF.interior.toIsEmbedding he
  have hfin : ((U : Set M)ᶜ).Finite := (finite_range fun k => Λ (k, 0)).subset fun x hx => by
    rw [mem_compl_iff, SetLike.mem_coe, hU] at hx
    push Not at hx
    exact hx
  obtain ⟨b, hb⟩ := exists_homeomorph_extension hfin fU
  refine ⟨fU, b, hfU, hb, fun k => ?_⟩
  have hU' : ∀ k {z : ℂ}, z ≠ 0 → Λ (k, z) ∈ U := fun k z hz =>
    (hU _).2 fun k' h => hz (congrArg Prod.snd (hΛ.injective h)).symm
  have hσ : ∀ {z : ℂ}, z ≠ 0 → (if ε k = 1 then z else conj z) ≠ 0 := fun {z} hz => by
    split_ifs <;> simpa
  have key : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 →
      b (Λ (k, z)) = Λ (τ k, if ε k = 1 then z else conj z) := fun z hz hz' => by
    have h1 := hc ⟨_, hU' k hz⟩ k (dir z) ‖z‖₊ (by rw [rimPoint_dir hz])
    have h2 := hc ⟨_, hU' (τ k) (hσ hz)⟩ (τ k) (dir z ^ ε k) ‖z‖₊ (by
      rw [rimPoint_zpow (hε k), rimPoint_dir hz])
    have h3 := hfU ⟨_, hU' k hz⟩
    rw [← h1, heτ _ _ _ (NNReal.coe_le_coe.1 (by simpa using hz')), h2] at h3
    rw [hb ⟨_, hU' k hz⟩, hF.interior.injective h3]
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · have hσc : Continuous fun z : ℂ => if ε k = 1 then z else conj z := by
      split_ifs
      · exact continuous_id
      · exact Complex.continuous_conj
    have h1 : Continuous fun z : ℂ => b (Λ (k, z)) :=
      b.continuous.comp (hΛ.continuous.comp (by fun_prop))
    have h2 : Continuous fun z : ℂ => Λ (τ k, if ε k = 1 then z else conj z) :=
      hΛ.continuous.comp (by fun_prop)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0) ((h1.tendsto 0).mono_left
      nhdsWithin_le_nhds) ((h2.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))] with z h h'
    exact key z h (mem_closedBall_zero_iff.1 h')
  · exact key z hz0 hz

section Completion

variable {g : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {κ F : Type*} [TopologicalSpace κ] [Finite κ]
  [TopologicalSpace F] {Λ : κ × ℂ → M} {U : Opens M} {j : U → F} {c : κ × Circle × ℝ≥0 → F}

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [Finite κ] in
/-- What is left of a compact space off open discs about the points left out is compact. -/
theorem isCompact_off_discs (hΛ : IsOpenEmbedding Λ) (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x) {r : ℝ}
    (hr : 0 < r) : IsCompact {w : U | ∀ k z, ‖z‖ < r → Λ (k, z) ≠ w} := by
  have h1 : IsOpen (Λ '' (univ ×ˢ Metric.ball 0 r)) :=
    hΛ.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
  have h2 : {w : U | ∀ k z, ‖z‖ < r → Λ (k, z) ≠ w} =
      ((↑) : U → M) ⁻¹' (Λ '' (univ ×ˢ Metric.ball 0 r))ᶜ := by
    ext w
    simp
  rw [h2]
  refine IsInducing.subtypeVal.isCompact_preimage' h1.isClosed_compl.isCompact fun x hx => ?_
  exact ⟨⟨x, (hU x).2 fun k hk => hx ⟨(k, 0), ⟨trivial, Metric.mem_ball_self hr⟩, hk⟩⟩, rfl⟩

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [TopologicalSpace κ] in
/-- There is one point left out for each disc. -/
theorem finite_ncard_compl_centres (hΛ : Injective Λ) (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x) :
    ((U : Set M)ᶜ).Finite ∧ ((U : Set M)ᶜ).ncard = Nat.card κ := by
  have h1 : (U : Set M)ᶜ = range fun k => Λ (k, 0) := by
    ext x
    rw [mem_compl_iff, SetLike.mem_coe, hU]
    push Not
    rfl
  refine ⟨h1 ▸ finite_range _, ?_⟩
  rw [h1, ← image_univ, ncard_image_of_injective _ fun k k' h => congrArg Prod.fst (hΛ h),
    ncard_univ]

variable [IsManifold (𝓡 2) ∞ M] [DiscreteTopology κ] [CompactSpace F] [T2Space F]

/-- A homeomorphism of the completion homotopic to the identity is isotopic to one which is the
identity near the circles and smooth on the open surface. -/
theorem ClosedOriented.exists_isotopicThrough_diffeomorph (Sg : ClosedOriented M g)
    (hF : IsCircleCompletion j c) (hΛ : IsOpenEmbedding Λ)
    (hΛs : ∀ k z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => Λ (k, z)) z)
    (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x)
    (hc : ∀ (w : U) k u y, Λ (k, rimPoint (u, y)) = w → c (k, u, y) = j w)
    (hg : 2 < 2 * g + Nat.card κ) {e : F ≃ₜ F} (h : (e : C(F, F)).Homotopic (.id F)) :
    ∃ (e' : F ≃ₜ F) (d : U ≃ₘ⟮𝓡 2, 𝓡 2⟯ U), IsotopicThrough ⊤ e e' ∧
      (∀ w, e' (j w) = j (d w)) ∧ (∀ x ∉ range j, e' x = x) ∧
      (∀ (w : U) k z, ‖z‖ ≤ 1 / 8 → Λ (k, z) = w → d w = w) ∧
      d.toHomeomorph ∈ diffeoGroup (Sg.orientation.restrictOpens U) (∅ : Set U) ∧
      (d.toHomeomorph : C(U, U)).Homotopic (.id U) := by
  have he : ∀ x, x ∈ range j ↔ e x ∈ range j := fun x => (hF.homeomorph_mem_range_iff e).symm
  obtain ⟨e₁, τ, ε, hee, -, hε, he₁⟩ := hF.exists_isotopicThrough_standard e he
  obtain ⟨f₁, b, hf₁, hb, hbΛ⟩ := hF.exists_homeomorph_closed hΛ hU hc
    (fun x => (hF.homeomorph_mem_range_iff e₁).symm) hε he₁
  -- smoothing
  have hD : ∀ r, IsClosed (Λ '' (univ ×ˢ Metric.closedBall 0 r)) := fun r =>
    ((isCompact_univ.prod (isCompact_closedBall 0 r)).image hΛ.continuous).isClosed
  obtain ⟨T, d, hT, hT0, hTD, hd⟩ := exists_motion_diffeomorph_rel b (hD (1 / 4)) (by
    rintro _ ⟨⟨k, z⟩, ⟨-, hz⟩, rfl⟩
    have hσ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z : ℂ => if ε k = 1 then z else conj z) z := by
      split_ifs
      · exact (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph z
      · exact Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := fun z => Λ (k, z)) (hΛs k z)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hσ.comp (𝓡 2) M (hΛs (τ k) _)) ?_)
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    refine (hbΛ k y ?_).symm
    have h1 := norm_sub_norm_le y z
    have h2 := mem_ball_iff_norm.1 hy
    have h3 := mem_closedBall_zero_iff.1 hz
    linarith) (hD (1 / 8)) ((image_mono (prod_mono_right (Metric.closedBall_subset_ball
      (by norm_num)))).trans (interior_maximal (image_mono (prod_mono_right
        Metric.ball_subset_closedBall)) (hΛ.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball))))
  have hTΛ : ∀ s k z, ‖z‖ ≤ 1 / 8 → T s (Λ (k, z)) = Λ (k, z) := fun s k z hz =>
    hTD s _ ⟨(k, z), ⟨trivial, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
  have hTU : ∀ s x, x ∈ U ↔ T s x ∈ U := fun s x => by
    rw [hU, hU]
    exact forall_congr' fun k => not_congr
      ⟨fun h => h ▸ (hTΛ s k 0 (by simp)).symm, fun h => (T s).injective
        ((hTΛ s k 0 (by simp)).trans h)⟩
  let TU : I → U ≃ₜ U := fun s => (T s).subtype (hTU s)
  obtain ⟨a₁, ha₁, ha₁j, ha₁'⟩ := exists_isotopicThrough_extension hF.interior (T := fun s => TU s)
    ((hT.comp (by fun_prop : Continuous fun p : I × U => (p.1, (p.2 : M)))).subtype_mk _)
    (fun s => (TU s).bijective) (fun w => Subtype.ext (hT0 w))
    (isCompact_off_discs hΛ hU (r := 1 / 8) (by norm_num)) fun s w hw => by
      obtain ⟨k, z, hz, hw⟩ : ∃ k z, ‖z‖ < 1 / 8 ∧ Λ (k, z) = w := by
        by_contra! h
        exact hw h
      exact Subtype.ext ((congrArg (T s) hw).symm.trans ((hTΛ s k z hz.le).trans hw))
  have hdf : ∀ w : U, d w = f₁ (TU 1 w) := fun w => (hd w).trans (hb (TU 1 w))
  obtain ⟨dU, hdU⟩ := Manifold.exists_diffeomorph_opens (V := U) (U := U)
    (fun x _ => d.isLocalDiffeomorph x) d.injective.injOn (by
      refine subset_antisymm ?_ fun x hx => ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [hdf ⟨x, hx⟩]
        exact Subtype.prop _
      · obtain ⟨w, hw⟩ := ((TU 1).trans f₁).surjective ⟨x, hx⟩
        exact ⟨w, w.2, (hdf w).trans (congrArg Subtype.val hw)⟩)
  have he₂ : ∀ w, (e₁ * a₁) (j w) = j (dU w) := fun w => by
    show e₁ (a₁ (j w)) = _
    rw [ha₁j, ← hf₁]
    exact congrArg j (Subtype.ext ((hdf w).symm.trans (hdU w).symm))
  have hee₂ : IsotopicThrough ⊤ e (e₁ * a₁) := by
    have h1 := hee.mul ha₁.symm
    rwa [mul_one] at h1
  -- the diffeomorphism is homotopic to the identity
  have hdh : (dU.toHomeomorph : C(U, U)).Homotopic (.id U) := by
    obtain ⟨ρ, -, hρ, -⟩ := hF.exists_homotopic_id
    let J : C(U, F) := ⟨j, hF.interior.continuous⟩
    have h1 : (ρ.comp J).comp (dU.toHomeomorph : C(U, U)) =
        ρ.comp (((e₁ * a₁ : F ≃ₜ F) : C(F, F)).comp J) :=
      ContinuousMap.ext fun w => congrArg ρ (he₂ w).symm
    have h2 := hρ.comp (.refl (dU.toHomeomorph : C(U, U)))
    have h3 := (ContinuousMap.Homotopic.refl ρ).comp ((hee₂.homotopic.symm.trans h).comp (.refl J))
    rw [h1] at h2
    exact h2.symm.trans (h3.trans hρ)
  -- so it fixes the points left out and preserves orientation
  obtain ⟨hfin, hcard⟩ := finite_ncard_compl_centres hΛ.injective hU
  have hgn : g = 0 → 3 ≤ ((U : Set M)ᶜ).ncard := fun h0 => by omega
  have hinner : ∀ x, dU.toHomeomorph.Induces (MonoidHom.id (FundamentalGroup U x)) 1 := fun x =>
    Homeomorph.induces_id_one_of_homotopic hdh
  have hor := (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves d).2
    (Sg.homeomorphPreserves_of_inner U hfin hgn dU.toHomeomorph hdU hinner)
  have hdΛ : ∀ k z, ‖z‖ ≤ 1 / 8 → d (Λ (k, z)) = Λ (τ k, if ε k = 1 then z else conj z) :=
    fun k z hz => by rw [hd, hTΛ 1 k z hz, hbΛ k z (by linarith)]
  have hτ1 : ∀ k, τ k = k := fun k => by
    have h1 := Sg.apply_eq_self_of_inner (f := d.toHomeomorph) U hfin hgn dU.toHomeomorph hdU hinner
      fun h => (hU (Λ (k, 0))).1 h k rfl
    exact congrArg Prod.fst (hΛ.injective ((hdΛ k 0 (by simp)).symm.trans h1))
  have hε1 : ∀ k, ε k = 1 := fun k => (hε k).resolve_right fun hk => by
    refine hor.not_conj (hΛs k 0) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 8 by norm_num)]
      with z hz
    rw [hdΛ k z (mem_closedBall_zero_iff.1 hz), hτ1, if_neg (by simp [hk])]
  refine ⟨e₁ * a₁, dU, hee₂, he₂, fun x hx => ?_, fun w k z hz hw => Subtype.ext ?_, ?_, hdh⟩
  · show e₁ (a₁ x) = x
    rw [ha₁' x hx]
    rw [hF.mem_range_iff] at hx
    push Not at hx
    obtain ⟨k, u, rfl⟩ := hx
    rw [he₁ k u 0 zero_le, hτ1, hε1, zpow_one]
  · rw [hdU, ← hw, hdΛ k z hz, hτ1, if_pos (hε1 k)]
  · exact mem_diffeoGroup_empty dU.contMDiff dU.symm.contMDiff
      (Manifold.Orientation.preserves_restrictOpens_of_comp hdU (dU.mdifferentiable (by simp))
        (fun x _ => d.mdifferentiable (by simp) x) fun x _ => hor x)

/-- **Baer's theorem for a completion by circles.**  A homeomorphism of the completion homotopic to
the identity is isotopic to it. -/
theorem ClosedOriented.isotopicThrough_one_of_completion (Sg : ClosedOriented M g)
    (hF : IsCircleCompletion j c) (hΛ : IsOpenEmbedding Λ)
    (hΛs : ∀ k z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => Λ (k, z)) z)
    (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x)
    (hc : ∀ (w : U) k u y, Λ (k, rimPoint (u, y)) = w → c (k, u, y) = j w)
    (hg : 2 < 2 * g + Nat.card κ) {e : F ≃ₜ F} (h : (e : C(F, F)).Homotopic (.id F)) :
    IsotopicThrough ⊤ e 1 := by
  obtain ⟨e', d, hee, hed, he', hd, hdG, hdh⟩ :=
    Sg.exists_isotopicThrough_diffeomorph hF hΛ hΛs hU hc hg h
  obtain ⟨hfin, hcard⟩ := finite_ncard_compl_centres hΛ.injective hU
  obtain ⟨Φ, hΦ, hΦs, hΦ0, hΦ1⟩ := (mem_smoothIsotopicToOne.1
    ((Sg.isOfType.of_finite_compl U hfin).mem_smoothIsotopicToOne_of_homotopic (hcard ▸ hg)
      (f := ⟨_, hdG⟩) hdh)).symm
  -- the isotopy cut off
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) U
  obtain ⟨θ, hθ, hθ0, ⟨C, hC, hθC⟩, hθ1⟩ := Manifold.exists_supported_isotopy_eqOn hΦs
    (fun t => contMDiff_symm_of_mem_diffeoGroup (hΦ t)) hΦ0 (isCompact_off_discs hΛ hU one_pos)
  obtain ⟨a, ha, haj, ha'⟩ := exists_isotopicThrough_extension hF.interior
    (T := fun t : I => θ t) (hθ.continuous.comp (by fun_prop : Continuous fun p : I × U =>
      ((p.1 : ℝ), p.2))) (fun t => (θ t).bijective) hθ0 hC fun t => hθC t
  -- the rest has support in the collars
  have hCn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k z, ‖z‖ ≤ δ → Λ (k, z) ∉ ((↑) : U → M) '' C := by
    refine Filter.eventually_all.2 fun k => ?_
    obtain ⟨r, hr, hrC⟩ := Metric.mem_nhds_iff.1 ((hΛ.continuous.comp
      (Continuous.prodMk_right k)).continuousAt.preimage_mem_nhds
        ((hC.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds (x := Λ (k, 0))
          fun ⟨w, _, hw⟩ => (hU w).1 w.2 k hw.symm))
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ z hz
    exact hrC (mem_ball_zero_iff.2 (hz.trans_lt hδ.2))
  obtain ⟨δ, hδ, hδ0, hδ1⟩ :=
    (hCn.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  have hθs : ∀ w w', θ 1 w = w' → (θ 1).symm w' = w := fun w w' h => by
    rw [← h, Diffeomorph.symm_apply_apply]
  have h1 : IsotopicThrough ⊤ (a⁻¹ * e') 1 := by
    refine hF.isotopicThrough_one_of_support hΛ hΛs hU hc (r := (d.trans (θ 1).symm).toHomeomorph)
      (d.trans (θ 1).symm).contMDiff (d.trans (θ 1).symm).symm.contMDiff hδ0 (R := 1)
      (fun w k z hz hw => ?_) (fun w hw => ?_) (fun w => ?_) fun x hx => ?_
    · show (θ 1).symm (d w) = w
      rw [hd w k z (hz.trans hδ1.le) hw]
      exact hθs w w (hθC 1 w fun h => hδ k z hz ⟨w, h, hw.symm⟩)
    · exact hθs w (d w) ((hθ1 hw).trans (congrArg (fun f : U ≃ₜ U => f w) hΦ1))
    · show a.symm (e' (j w)) = j ((θ 1).symm (d w))
      rw [hed, Homeomorph.symm_apply_eq, haj]
      exact congrArg j ((θ 1).apply_symm_apply (d w)).symm
    · show a.symm (e' x) = x
      rw [Homeomorph.symm_apply_eq, he' x hx, ha' x hx]
  have h2 := ha.mul_one h1
  rw [mul_inv_cancel_left] at h2
  exact hee.trans h2

end Completion

/-- Disjoint open embeddings of one space, numbered by a discrete space, are one open embedding. -/
theorem isOpenEmbedding_of_disjoint {κ X Y : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
    [TopologicalSpace X] [TopologicalSpace Y] {g : κ → X → Y} (hg : ∀ k, IsOpenEmbedding (g k))
    (hd : Pairwise fun k k' => Disjoint (range (g k)) (range (g k'))) :
    IsOpenEmbedding fun p : κ × X => g p.1 p.2 := by
  refine .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun k => (hg k).continuous) ?_ ?_
  · rintro ⟨k, x⟩ ⟨k', x'⟩ h
    obtain rfl : k = k' := by
      by_contra hk
      exact disjoint_left.1 (hd hk) ⟨x, rfl⟩ ⟨x', h.symm⟩
    exact Prod.ext rfl ((hg k).injective h)
  · refine isOpenMap_iff_nhds_le.2 ?_
    rintro ⟨k, x⟩
    rw [nhds_prod_eq, nhds_discrete κ, Filter.pure_prod, Filter.map_map]
    exact ((hg k).map_nhds_eq x).ge

/-- **Homotopy implies isotopy.**  Homotopic homeomorphisms of a compact surface of negative Euler
characteristic, with or without boundary, are isotopic. -/
theorem IsOfType.isotopicThrough_of_homotopic {Q : Type*} [TopologicalSpace Q] {g n : ℕ}
    (hQ : IsOfType Q g n 0) (hgn : 2 < 2 * g + n) {e e' : Q ≃ₜ Q}
    (h : (e : C(Q, Q)).Homotopic (e' : C(Q, Q))) : IsotopicThrough ⊤ e e' := by
  let Sg : ClosedOriented (standard g) g :=
    ⟨standardOrientation g, isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  have : Infinite (standard g) := by
    refine not_finite_iff_infinite.1 fun h => ?_
    obtain ⟨x⟩ : Nonempty (standard g) := inferInstance
    have hd : Dense ((⊥ : Opens (standard g)) : Set (standard g)) :=
      dense_of_cofinite (toFinite _)
    simpa using hd x
  obtain ⟨Φ, hΦ, hΦd⟩ := Manifold.exists_smallDiscs (U := fun _ : Fin n => univ)
    (p := fun i => Infinite.natEmbedding (standard g) i)
    ((Infinite.natEmbedding _).injective.comp Fin.val_injective) fun i => ⟨isOpen_univ, trivial⟩
  let L := Complex.orthonormalBasisOneI.repr
  have hL : IsOpenEmbedding L := L.toHomeomorph.isOpenEmbedding
  have hΦo : ∀ i, IsOpenEmbedding (Φ i) := fun i =>
    (Φ i).toOpenPartialHomeomorph.isOpenEmbedding (hΦ i).1
  let Λ : Fin n × ℂ → standard g := fun p => Φ p.1 (L p.2)
  have hΛ : IsOpenEmbedding Λ := isOpenEmbedding_of_disjoint (fun i => (hΦo i).comp hL)
    fun i j hij => (hΦd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  let U : Opens (standard g) := ⟨(range fun i => Λ (i, 0))ᶜ, (finite_range _).isClosed.isOpen_compl⟩
  have hU : ∀ x, x ∈ U ↔ ∀ i, Λ (i, 0) ≠ x := fun x => mem_range.not.trans not_exists
  let F : Set (standard g) := (⋃ i, Φ i '' Metric.ball 0 1)ᶜ
  have hFΛ : ∀ x, x ∈ F ↔ ∀ i z, ‖z‖ < 1 → Λ (i, z) ≠ x := fun x => by
    refine (not_congr mem_iUnion).trans (not_exists.trans (forall_congr' fun i => ?_))
    refine ⟨fun h z hz hx => h ⟨L z, ?_, hx⟩, ?_⟩
    · rwa [mem_ball_zero_iff, L.norm_map]
    · rintro h ⟨v, hv, hx⟩
      refine h (L.symm v) ?_ ((congrArg (Φ i) (L.apply_symm_apply v)).trans hx)
      rwa [L.symm.norm_map, ← mem_ball_zero_iff]
  have hFo : IsOpen (⋃ i, Φ i '' Metric.ball 0 1) :=
    isOpen_iUnion fun i => (hΦo i).isOpenMap _ Metric.isOpen_ball
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFo.isClosed_compl.isCompact
  have hF : IsOfType F g n 0 := ⟨fun i => Φ i, ∅, hΦo, fun i j hij =>
    (hΦd hij).mono (image_subset_range _ _) (image_subset_range _ _), by simp, rfl,
    ⟨Homeomorph.setCongr (by simp [F])⟩⟩
  obtain ⟨j, c, hj, -, hc⟩ := exists_isCircleCompletion_compl_balls hΛ hU hFΛ
  refine hF.isotopicThrough_of_model hQ (fun a ha => ?_) h
  refine Sg.isotopicThrough_one_of_completion hj hΛ (fun i z => ?_) hU hc (by simpa using hgn) ha
  exact (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (𝓡 2) (standard g)
    ((Φ i).isLocalDiffeomorphAt _ _ _ ((hΦ i).1 ▸ mem_univ (L z)))

end Surface
