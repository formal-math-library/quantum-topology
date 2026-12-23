/-
The opened piece of a trisection is the model.
-/
import Canon.Lemmas.HandleCalculus.Flow.Increase
import Canon.Lemmas.HandleCalculus.Model.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.SoftPiece
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.TubeField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence

/-!
# The opened piece

A piece that closes a straight angle along the surface is, with its corner opened along any
sector tube, diffeomorphic to the model: an inner copy of the model and the piece with its corner
smoothed are crossed outwards by the flow of the field of the tube, along which the height of the
model increases between them.

* `HandleCalculus.IsPieceMap.exists_localInverse`.
* `HandleCalculus.IsSectorTube.exists_openedPiece_map`: the diffeomorphism.
-/

open Set Function Topology Filter Trisection Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M} {c : Fin 3} {k : ℕ}
  {f : EuclideanSpace ℝ (Fin 4) → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Near the image of a point off the surface the piece is read in a local inverse of its map. -/
theorem IsPieceMap.exists_localInverse (hf : IsPieceMap T c k f) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ model k \ f ⁻¹' ⋂ c', T c') :
    ∃ P : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞,
      q ∈ P.source ∧ EqOn f P P.source ∧ P.symm (f q) = q ∧
      ∀ᶠ y in 𝓝 (f q), y ∈ P.target ∧ ∀ x ∈ model k, f x = y → x = P.symm y := by
  obtain ⟨P, hqP, hP⟩ := hf.isLocalDiffeomorphOn ⟨q, hq⟩
  refine ⟨P, hqP, hP, by rw [hP hqP]; exact P.left_inv hqP, ?_⟩
  have hfar : IsClosed (f '' (model k \ P.source)) :=
    (((Model.isCompact_model k).diff P.open_source).image_of_continuousOn
      (hf.continuousOn.mono fun x hx => hx.1)).isClosed
  have hnot : f q ∉ f '' (model k \ P.source) := by
    rintro ⟨x, ⟨hx, hxP⟩, e⟩
    exact hxP (hf.injOn hx hq.1 e ▸ hqP)
  filter_upwards [P.open_target.mem_nhds (hP hqP ▸ P.map_source hqP : f q ∈ P.target),
    hfar.isOpen_compl.mem_nhds hnot] with y hy hy'
  refine ⟨hy, fun x hx e => ?_⟩
  have hxP : x ∈ P.source := not_not.1 fun hn => hy' ⟨x, ⟨hx, hn⟩, e⟩
  rw [← e, hP hxP]
  exact (P.left_inv hxP).symm

omit [T2Space M] in
/-- The derivative of a function along a flow at time zero. -/
theorem hasDerivAt_flow_comp {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin 4)}
    (hφ : Canon.IsFlowOf φ X) {g : M → ℝ} {x : M} (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g x) :
    HasDerivAt (fun t => g (φ t x)) (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x (X x)) 0 := by
  have hg' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g (φ 0 x) := (hφ.map_zero x).symm ▸ hg
  have h := hg'.hasMFDerivAt.comp (0 : ℝ) (hφ.isIntegralCurve x 0)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g (φ 0 x)
  have h1 : HasFDerivAt (fun t => g (φ t x))
      (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 x)))) 0 := h
  have h2 : HasDerivAt (fun t => g (φ t x)) (L (X (φ 0 x))) 0 := by simpa using h1.hasDerivAt
  refine h2.congr_deriv ?_
  show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g (φ 0 x) (X (φ 0 x)) = _
  rw [hφ.map_zero]

omit [T2Space M] in
/-- Along the field the height read in a local inverse changes at the pulled back rate. -/
theorem hasDerivAt_flow_height {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin 4)}
    (hφ : Canon.IsFlowOf φ X) {P : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ P.source) (hP : EqOn f P P.source)
    {w : EuclideanSpace ℝ (Fin 4)} (hw : mfderiv (𝓡 4) (𝓡 4) f x w = X (f x)) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y => Model.height k (P.symm y)) (f x) ∧
      HasDerivAt (fun t => Model.height k (P.symm (φ t (f x))))
        (fderiv ℝ (Model.height k) x w) 0 := by
  have hfx : f x ∈ P.target := hP hx ▸ P.map_source hx
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) P.symm (f x) :=
    (P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds hfx)).mdifferentiableAt (by simp)
  have hH : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (Model.height k) (P.symm (f x)) :=
    mdifferentiableAt_iff_differentiableAt.2 ((Model.contDiff_height k).differentiable (by simp) _)
  refine ⟨hH.comp (f x) hd, (hasDerivAt_flow_comp hφ (hH.comp (f x) hd)).congr_deriv ?_⟩
  rw [mfderiv_comp (f x) hH hd, mfderiv_eq_fderiv, ← pullRate_eq hP hx hw]
  rfl

omit [T2Space M] [IsManifold (𝓡 2) ∞ S] in
/-- Along a field that is the vector of the tube the smoothed form grows at unit rate. -/
theorem IsSectorTube.hasDerivAt_softForm (h : IsSectorTube T Φ) {φ : ℝ → M → M}
    {X : M → EuclideanSpace ℝ (Fin 4)} (hφ : Canon.IsFlowOf φ X) {ε : ℝ}
    {z : S × EuclideanSpace ℝ (Fin 2)} (hX : X (Φ z) = tubeVector Φ c z) {g : M → ℝ}
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g (Φ z)) (hgΦ : ∀ z', g (Φ z') = softForm ε c z'.2) :
    HasDerivAt (fun t => g (φ t (Φ z))) 1 0 := by
  refine (hasDerivAt_flow_comp hφ hg).congr_deriv ?_
  rw [hX]
  have hγ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (softForm ε c) z.2 :=
    mdifferentiableAt_iff_differentiableAt.2 ((contDiff_softForm ε c).differentiable (by simp) _)
  have e := mfderiv_comp z hg (h.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  rw [show g ∘ Φ = softForm ε c ∘ Prod.snd from funext hgΦ,
    mfderiv_comp z hγ mdifferentiableAt_snd, mfderiv_snd, mfderiv_eq_fderiv] at e
  exact (congrArg (fun L => L ((0, outward c) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) e).symm.trans
      (fderiv_softForm_outward ε c z.2)

omit [IsManifold (𝓡 2) ∞ S] in
/-- The image of a deep sublevel of the model is crossed outwards. -/
theorem IsPieceMap.isOutwardDomain_image (hf : IsPieceMap T c k f) {φ : ℝ → M → M}
    {X : M → EuclideanSpace ℝ (Fin 4)} (hφ : Canon.IsFlowOf φ X) {η : ℝ} (hη : 0 < η)
    (hrate : ∀ q ∈ model k \ f ⁻¹' ⋂ c', T c', -η ≤ Model.height k q →
      ∀ w, mfderiv (𝓡 4) (𝓡 4) f q w = X (f q) → 0 < fderiv ℝ (Model.height k) q w) :
    IsOutwardDomain (𝓡 4) φ (f '' {q | Model.height k q ≤ -η}) := by
  have hsub : {q | Model.height k q ≤ -η} ⊆ model k := fun q hq =>
    Model.mem_model_iff.2 (hq.trans (neg_nonpos.2 hη.le))
  have hclosed : IsClosed (f '' {q | Model.height k q ≤ -η}) :=
    (((Model.isCompact_model k).of_isClosed_subset
      (isClosed_le (Model.continuous_height k) continuous_const) hsub).image_of_continuousOn
        (hf.continuousOn.mono hsub)).isClosed
  refine ⟨hclosed, fun y hy => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hclosed.frontier_subset hy
  have hqT : q ∈ model k \ f ⁻¹' ⋂ c', T c' := ⟨hsub hq, fun hT =>
    hf.notMem_interior (hsub hq) hT (by rw [Model.interior_model]; exact lt_of_le_of_lt hq (neg_lt_zero.2 hη))⟩
  obtain ⟨P, hqP, hP, hPq, hev⟩ := hf.exists_localInverse hqT
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡 4) (𝓡 4) f q w = X (f q) :=
    (hf.bijective_mfderiv hqT).2 (X (f q))
  obtain ⟨-, hder⟩ := hasDerivAt_flow_height (k := k) hφ hqP hP hw
  have hfx : f q ∈ P.target := hP hqP ▸ P.map_source hqP
  have hsm : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => Model.height k (P.symm p)) (f q) :=
    (Model.contDiff_height k).contMDiff.contMDiffAt.comp (f q)
      (P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds hfx))
  have hiff : ∀ᶠ p in 𝓝 (f q), ContinuousAt (fun p => Model.height k (P.symm p)) p ∧
      (p ∈ f '' {q | Model.height k q ≤ -η} ↔ Model.height k (P.symm p) ≤ -η) := by
    filter_upwards [hev] with p ⟨hp, hinv⟩
    refine ⟨(Model.continuous_height k).continuousAt.comp
      (P.contMDiffOn_invFun.continuousOn.continuousAt (P.open_target.mem_nhds hp)), ?_,
      fun h => ⟨P.symm p, h, (hP (P.map_target hp)).trans (P.right_inv hp)⟩⟩
    rintro ⟨x, hx, rfl⟩
    rwa [← hinv x (hsub hx) rfl]
  have hqη : Model.height k q = -η := by
    refine hq.eq_of_not_lt fun hlt => hy.2 ?_
    rw [mem_interior_iff_mem_nhds]
    have hlt' : ∀ᶠ p in 𝓝 (f q), Model.height k (P.symm p) < -η :=
      (hsm.continuousAt.eventually (eventually_lt_nhds
        ((congrArg (Model.height k) hPq).trans_lt hlt)))
    filter_upwards [hiff, hlt'] with p hp hp' using hp.2.2 hp'.le
  refine ⟨fun p => Model.height k (P.symm p) + η, hsm.add contMDiffAt_const,
    by show Model.height k (P.symm (f q)) + η = 0; rw [hPq, hqη]; ring,
    hiff.mono fun p hp => ⟨hp.1.add continuousAt_const, hp.2.trans ⟨fun h => by linarith,
      fun h => by linarith⟩⟩, _, hrate q hqT hqη.ge w hw, hder.add_const η⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- The smoothed piece is crossed outwards. -/
theorem IsSectorTube.isOutwardDomain_softenedPiece [CompactSpace S] (h : IsSectorTube T Φ)
    (hf : IsPieceMap T c k f) {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin 4)}
    (hφ : Canon.IsFlowOf φ X) {r η ε : ℝ}
    (hX : ∀ z : S × EuclideanSpace ℝ (Fin 2), ‖z.2‖ ≤ r → X (Φ z) = tubeVector Φ c z)
    (hη : 0 < η)
    (hrate : ∀ q ∈ model k \ f ⁻¹' ⋂ c', T c', -η ≤ Model.height k q →
      ∀ w, mfderiv (𝓡 4) (𝓡 4) f q w = X (f q) → 0 < fderiv ℝ (Model.height k) q w)
    (hε : 0 < ε) (hεr : 5 * ε < r) :
    IsOutwardDomain (𝓡 4) φ (softenedPiece Φ T c ε) := by
  have hTc : IsClosed (T c) := hf.image_eq ▸
    ((Model.isCompact_model k).image_of_continuousOn hf.continuousOn).isClosed
  have hclosed := h.isClosed_softenedPiece (c := c) hε hTc
  refine ⟨hclosed, fun x hx => ?_⟩
  have hxD := hclosed.frontier_subset hx
  by_cases hxU : x ∈ Φ '' (univ ×ˢ ball 0 r)
  · obtain ⟨z, ⟨-, hz⟩, rfl⟩ := hxU
    have : Nonempty S := ⟨z.1⟩
    set E := h.isOpenEmbedding.toOpenPartialHomeomorph Φ
    let g : M → ℝ := fun p => softForm ε c (E.symm p).2
    have hgΦ : ∀ z', g (Φ z') = softForm ε c z'.2 := fun z' => by
      show softForm ε c (E.symm (Φ z')).2 = _
      rw [h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    have hgs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ g (range Φ) :=
      ((contDiff_softForm ε c).contMDiff.comp contMDiff_snd).comp_contMDiffOn h.contMDiffOn_symm
    have hgat : ∀ z', ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ g (Φ z') := fun z' =>
      hgs.contMDiffAt (h.isOpenEmbedding.isOpen_range.mem_nhds ⟨z', rfl⟩)
    refine ⟨g, hgat z, ?_, ?_, 1, one_pos,
      h.hasDerivAt_softForm hφ (hX z (mem_ball_zero_iff.1 hz).le)
        ((hgat z).mdifferentiableAt (by simp)) hgΦ⟩
    · rw [hgΦ]
      refine le_antisymm ((h.mem_softenedPiece_tube_iff z).1 hxD) (not_lt.1 fun hlt => hx.2 ?_)
      refine interior_maximal ?_ (h.isOpenEmbedding.isOpenMap _
        ((isOpen_lt (contDiff_softForm ε c).continuous continuous_const).preimage continuous_snd))
        ⟨z, hlt, rfl⟩
      rintro _ ⟨z', hz', rfl⟩
      exact (h.mem_softenedPiece_tube_iff z').2 (le_of_lt hz')
    · filter_upwards [h.isOpenEmbedding.isOpen_range.mem_nhds ⟨z, rfl⟩] with p hp
      obtain ⟨z', rfl⟩ := hp
      exact ⟨(hgat z').continuousAt, by rw [hgΦ, h.mem_softenedPiece_tube_iff]⟩
  · set W := (Φ '' (univ ×ˢ closedBall 0 (5 * ε)))ᶜ
    have hW : W ∈ 𝓝 x := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      h.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds fun hm =>
        hxU (image_mono (prod_mono_right (closedBall_subset_ball hεr)) hm)
    have hWiff : ∀ᶠ p in 𝓝 x, p ∈ softenedPiece Φ T c ε ↔ p ∈ T c := by
      filter_upwards [hW] with p hp
      exact h.mem_softenedPiece_iff_of_far hε fun hm =>
        hp (image_mono (prod_mono_right ball_subset_closedBall) hm)
    obtain ⟨q, hq, rfl⟩ := hf.image_eq.symm.subset (h.softenedPiece_subset hε hxD)
    have hqT : q ∈ model k \ f ⁻¹' ⋂ c', T c' :=
      ⟨hq, fun hT => h.notMem_softenedPiece hε hT hxD⟩
    have hq0 : Model.height k q = 0 := by
      refine (Model.mem_model_iff.1 hq).eq_of_not_lt fun hlt => hx.2 ?_
      rw [mem_interior_iff_mem_nhds]
      have hint : q ∈ interior (model k) := by rw [Model.interior_model]; exact hlt
      filter_upwards [mem_interior_iff_mem_nhds.1 (hf.mem_interior_piece hint), hWiff] with p hp hp'
        using hp'.2 hp
    obtain ⟨P, hqP, hP, hPq, hev⟩ := hf.exists_localInverse hqT
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡 4) (𝓡 4) f q w = X (f q) :=
      (hf.bijective_mfderiv hqT).2 (X (f q))
    obtain ⟨-, hder⟩ := hasDerivAt_flow_height (k := k) hφ hqP hP hw
    refine ⟨fun p => Model.height k (P.symm p),
      (Model.contDiff_height k).contMDiff.contMDiffAt.comp (f q) (P.contMDiffOn_invFun.contMDiffAt
        (P.open_target.mem_nhds (hP hqP ▸ P.map_source hqP))),
      by show Model.height k (P.symm (f q)) = 0; rw [hPq, hq0], ?_,
      _, hrate q hqT (by rw [hq0]; linarith) w hw, hder⟩
    filter_upwards [hev, hWiff] with p ⟨hp, hinv⟩ hp'
    refine ⟨(Model.continuous_height k).continuousAt.comp
      (P.contMDiffOn_invFun.continuousOn.continuousAt (P.open_target.mem_nhds hp)), ?_⟩
    rw [hp', ← Model.mem_model_iff, ← hf.image_eq]
    exact ⟨fun ⟨x, hx, e⟩ => hinv x hx e ▸ hx,
      fun hm => ⟨_, hm, (hP (P.map_target hp)).trans (P.right_inv hp)⟩⟩

/-- **The opened piece is the model**: a map of the model onto the piece, closed along the
surface, gives a diffeomorphism of the model onto the piece opened along a sector tube. -/
theorem IsSectorTube.exists_openedPiece_map [CompactSpace S] [CompactSpace M]
    (h : IsSectorTube T Φ) (hf : IsPieceMap T c k f) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → M, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (model k) ∧
      InjOn g (model k) ∧ g '' model k = openedPiece Φ T c := by
  obtain ⟨r, hr, X, hXs, hX, η₁, hη₁, hrate⟩ := h.exists_tubeField hf
  obtain ⟨φ, hφ⟩ := Canon.exists_isFlowOf hXs
  obtain ⟨η₀, hη₀, hshrink⟩ := Model.exists_shrink k
  set η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  have hrate' : ∀ q ∈ model k \ f ⁻¹' ⋂ c', T c', -η ≤ Model.height k q →
      ∀ w, mfderiv (𝓡 4) (𝓡 4) f q w = X (f q) → 0 < fderiv ℝ (Model.height k) q w :=
    fun q hq hqη => hrate q hq (by linarith [min_le_right η₀ η₁])
  obtain ⟨G₁, hG₁s, hG₁⟩ := hshrink η hη (min_le_left _ _)
  set L := {q | Model.height k q ≤ -η}
  have hLN : L ⊆ model k := fun q hq => Model.mem_model_iff.2 (hq.trans (neg_nonpos.2 hη.le))
  have hLint : L ⊆ interior (model k) := fun q hq => by
    rw [Model.interior_model]; exact lt_of_le_of_lt hq (neg_lt_zero.2 hη)
  have hD := hf.isOutwardDomain_image hφ hη hrate'
  -- the scale of smoothing
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ z : S × EuclideanSpace ℝ (Fin 2), ‖z.2‖ ≤ ρ → Φ z ∉ f '' L := by
    obtain ⟨u, v, -, hvo, hu, h0, huv⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2))))
      ((hD.isClosed.isOpen_compl.preimage h.isOpenEmbedding.continuous)) (by
        rintro z ⟨-, hz⟩ ⟨q, hq, e⟩
        refine hf.notMem_interior (hLN hq) ?_ (hLint hq)
        rw [e, h.iInter_eq]
        exact ⟨z, ⟨mem_univ _, hz⟩, rfl⟩)
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hvo.mem_nhds (h0 (mem_singleton 0)))
    exact ⟨ρ, hρ, fun z hz => huv ⟨hu (mem_univ z.1), hball (by simpa using hz)⟩⟩
  set ε := min r ρ / 6
  have hmin : 0 < min r ρ := lt_min hr hρ
  have hε : 0 < ε := div_pos hmin (by norm_num)
  have hεr : 5 * ε < r ∧ 5 * ε < ρ := by
    have := min_le_left r ρ; have := min_le_right r ρ
    constructor <;> simp only [ε] <;> linarith
  have hE := h.isOutwardDomain_softenedPiece hf hφ hX hη hrate' hε hεr.1
  have hsub : f '' L ⊆ interior (softenedPiece Φ T c ε) := by
    refine (show f '' L ⊆ interior (T c) ∩ (Φ '' (univ ×ˢ closedBall 0 (5 * ε)))ᶜ from ?_).trans
      (interior_maximal (fun p hp => (h.mem_softenedPiece_iff_of_far hε fun hm =>
        hp.2 (image_mono (prod_mono_right ball_subset_closedBall) hm)).2 (interior_subset hp.1))
        (isOpen_interior.inter ((isCompact_univ.prod (isCompact_closedBall _ _)).image
          h.isOpenEmbedding.continuous).isClosed.isOpen_compl))
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hf.mem_interior_piece (hLint hq), ?_⟩
    rintro ⟨z, ⟨-, hz⟩, e⟩
    exact hfar z (by linarith [mem_closedBall_zero_iff.1 hz]) ⟨q, hq, e.symm⟩
  -- the height carried to the piece
  set F : M → ℝ := fun p => Model.height k (invFunOn f (model k) p)
  have hFf : ∀ q ∈ model k, F (f q) = Model.height k q := fun q hq => by
    simp only [F, hf.injOn (invFunOn_mem ⟨q, hq, rfl⟩) hq (invFunOn_eq ⟨q, hq, rfl⟩)]
  have hFc : ContinuousOn F (T c) := continuousOn_iff_isClosed.2 fun C hC =>
    ⟨f '' (model k ∩ Model.height k ⁻¹' C),
      (((Model.isCompact_model k).inter_right (hC.preimage (Model.continuous_height k))
        ).image_of_continuousOn (hf.continuousOn.mono inter_subset_left)).isClosed, by
      rw [← hf.image_eq]
      ext p
      constructor
      · rintro ⟨hp, q, hq, rfl⟩
        exact ⟨⟨q, ⟨hq, by rw [mem_preimage, ← hFf q hq]; exact hp⟩, rfl⟩, q, hq, rfl⟩
      · rintro ⟨⟨q, ⟨hq, hqC⟩, rfl⟩, -⟩
        exact ⟨by rw [mem_preimage, hFf q hq]; exact hqC, q, hq, rfl⟩⟩
  set K := softenedPiece Φ T c ε \ interior (f '' L)
  have hKT : K ⊆ T c := fun p hp => h.softenedPiece_subset hε hp.1
  have hKrate : ∀ p ∈ K, ∃ d > 0,
      HasDerivWithinAt (fun t => F (φ t p)) d {t | φ t p ∈ K} 0 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hf.image_eq.symm.subset (hKT hp)
    have hqT : q ∈ model k \ f ⁻¹' ⋂ c', T c' :=
      ⟨hq, fun hT => h.notMem_softenedPiece hε hT hp.1⟩
    obtain ⟨P, hqP, hP, hPq, hev⟩ := hf.exists_localInverse hqT
    have hqη : -η ≤ Model.height k q := not_lt.1 fun hlt => hp.2 <| by
      refine mem_interior_iff_mem_nhds.2 ?_
      have hc : ContinuousAt (fun y => Model.height k (P.symm y)) (f q) :=
        (Model.continuous_height k).continuousAt.comp (P.contMDiffOn_invFun.continuousOn.continuousAt
          (P.open_target.mem_nhds hev.self_of_nhds.1))
      filter_upwards [hev, hc.eventually
        (eventually_lt_nhds ((congrArg (Model.height k) hPq).trans_lt hlt))] with y hy hy'
      exact ⟨P.symm y, hy'.le, (hP (P.map_target hy.1)).trans (P.right_inv hy.1)⟩
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡 4) (𝓡 4) f q w = X (f q) :=
      (hf.bijective_mfderiv hqT).2 (X (f q))
    obtain ⟨-, hder⟩ := hasDerivAt_flow_height (k := k) hφ hqP hP hw
    have horb : Tendsto (fun t => φ t (f q)) (𝓝 0) (𝓝 (f q)) := by
      simpa [hφ.map_zero, Function.comp_def] using
        (hφ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).tendsto
          (X := ℝ) (0 : ℝ) (f := (fun p : ℝ × M => φ p.1 p.2) ∘ fun t => (t, f q))
    refine ⟨_, hrate' q hqT hqη w hw, hder.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by show F (φ 0 (f q)) = _; rw [hφ.map_zero, hFf q hq, hPq])⟩
    filter_upwards [nhdsWithin_le_nhds (horb.eventually hev), self_mem_nhdsWithin] with t ht htK
    obtain ⟨x, hx, e⟩ := hf.image_eq.symm.subset (hKT htK)
    show F (φ t (f q)) = Model.height k (P.symm (φ t (f q)))
    rw [← ht.2 x hx e, ← e, hFf x hx]
  obtain ⟨G, hGs, hG⟩ := hD.exists_partialDiffeomorph_of_increase hφ.contMDiff hφ.map_zero
    hφ.map_add hE hsub (h := F) (hE.isClosed.sdiff isOpen_interior).isCompact (hFc.mono hKT) hKrate
  obtain ⟨e, he⟩ := h.exists_diffeomorph_softenedPiece c hε
  have hG₁mem : ∀ q ∈ model k, G₁ q ∈ L := fun q hq => hG₁ ▸ mem_image_of_mem _ hq
  refine ⟨e ∘ G ∘ f ∘ G₁, ?_, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have hq' := hG₁mem q hq
    exact IsLocalDiffeomorphAt.comp (𝓡 4) M (IsLocalDiffeomorphAt.comp (𝓡 4) M
      (IsLocalDiffeomorphAt.comp (𝓡 4) M ⟨G₁, hG₁s hq, fun _ _ => rfl⟩
        (hf.isLocalDiffeomorphOn ⟨G₁ q, hLN hq', fun hT => hf.notMem_interior (hLN hq') hT (hLint hq')⟩))
      ⟨G, hGs ⟨_, hq', rfl⟩, fun _ _ => rfl⟩) (e.isLocalDiffeomorph _)
  · intro a ha b hb hab
    have h1 := G.toPartialEquiv.injOn (hGs (mem_image_of_mem f (hG₁mem a ha)))
      (hGs (mem_image_of_mem f (hG₁mem b hb))) (e.injective hab)
    exact G₁.toPartialEquiv.injOn (hG₁s ha) (hG₁s hb)
      (hf.injOn (hLN (hG₁mem a ha)) (hLN (hG₁mem b hb)) h1)
  · rw [image_comp, image_comp, image_comp, hG₁, hG, he]

end HandleCalculus
