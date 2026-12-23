/-
A diffeomorphism that exchanges two circles which cross once.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Plumbing
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Exchanging two circles that cross once

A map of the plane that commutes with the lattice and is the identity modulo it away from the
lattice lines acts on the plumbing of two circles that cross once and, by the identity, on the
rest of the surface.  The quarter turn of the torus so gives an orientation preserving
diffeomorphism that exchanges the two circles and fixes a given closed set that they miss.

## Main results

* `FloerTheory.AbsoluteGrading.exists_implant`: maps of the plane acting on the surface.
* `FloerTheory.AbsoluteGrading.exists_onceSwap`: the exchange.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- A diffeomorphism of a connected surface that is the identity near a point preserves the
orientation. -/
theorem det_mfderiv_pos_of_eventuallyEq_id {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [ConnectedSpace S] {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {w : S}
    (hw : e =ᶠ[𝓝 w] id) (y : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det := by
  set J : S → ℝ := fun x => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det
  have hs : ∀ x, ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e z := fun _ =>
    Eventually.of_forall fun z => e.contMDiff z
  have h1 : J w = 1 := by
    have h : J w = (ContinuousLinearMap.id ℝ ℂ).det := by
      simp only [J, hw.mfderiv_eq, mfderiv_id]
      rfl
    rw [h]
    exact LinearMap.det_id
  exact isPreconnected_univ.subset_left_of_subset_union
    (isOpen_iff_mem_nhds.2 fun x hx => eventually_det_mfderiv_pos (hs x) hx)
    (isOpen_iff_mem_nhds.2 fun x hx => MOV.eventually_det_mfderiv_neg (hs x) hx)
    (disjoint_left.2 fun x (h : 0 < J x) (h' : J x < 0) => h.asymm h')
    (fun x _ => (MOV.det_mfderiv_ne_zero e x).lt_or_gt.symm)
    ⟨w, mem_univ w, show 0 < J w by rw [h1]; exact one_pos⟩ (mem_univ y)

/-- The neighbourhoods of the lattice lines are open. -/
theorem isOpen_cross (ε : ℝ) : IsOpen (cross ε) :=
  (isOpen_lt (f := fun p : ℝ × ℝ => |Real.sin (p.1 / 2)|) (by fun_prop) continuous_const).union
    (isOpen_lt (f := fun p : ℝ × ℝ => |Real.sin (p.2 / 2)|) (by fun_prop) continuous_const)

/-- A map that differs from the identity by lattice vectors off `C`, a set near the lines, and
commutes with the lattice keeps the points near the lines, if it is injective modulo the lattice. -/
theorem mem_cross_iff_map {ε : ℝ} {E : ℝ × ℝ → ℝ × ℝ} {C : Set (ℝ × ℝ)}
    (hinj : ∀ p q, IsLatticeVector (E q - E p) → IsLatticeVector (q - p))
    (hC : C ⊆ cross ε) (hid : ∀ p ∉ C, IsLatticeVector (E p - p)) (p : ℝ × ℝ) :
    E p ∈ cross ε ↔ p ∈ cross ε := by
  constructor <;> intro h
  · by_contra hp
    refine hp ?_
    rw [← mem_cross_iff_add (hid p fun h' => hp (hC h')), add_sub_cancel]
    exact h
  · by_contra hp
    refine hp ?_
    rw [← add_sub_cancel p (E p),
      mem_cross_iff_add (hinj _ _ (hid (E p) fun h' => hp (hC h')))]
    exact h

/-- **Implants.**  A smooth map of the plane that commutes with the lattice, is injective modulo
it and differs from the identity by lattice vectors off a closed set near the lines acts smoothly
on a surface through coordinates near the lines, and by the identity off their image. -/
theorem exists_implant {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {Ψ : ℝ × ℝ → S} {ε : ℝ} (hper : ∀ p v, IsLatticeVector v → Ψ (p + v) = Ψ p)
    (hloc : ∀ p ∈ cross ε, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Ψ p)
    (hinj : ∀ p ∈ cross ε, ∀ q ∈ cross ε, Ψ p = Ψ q → IsLatticeVector (q - p))
    {E : ℝ × ℝ → ℝ × ℝ} (hE : ContDiff ℝ ∞ E)
    (hEv : ∀ p v, IsLatticeVector v → IsLatticeVector (E (p + v) - E p))
    (hEi : ∀ p q, IsLatticeVector (E q - E p) → IsLatticeVector (q - p))
    {C : Set (ℝ × ℝ)} (hCc : IsClosed C) (hC : C ⊆ cross ε)
    (hid : ∀ p ∉ C, IsLatticeVector (E p - p)) :
    ∃ f : S → S, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧ (∀ p ∈ cross ε, f (Ψ p) = Ψ (E p)) ∧
      ∀ y ∉ Ψ '' cross ε, f =ᶠ[𝓝 y] id := by
  classical
  have key : ∀ p q, IsLatticeVector (q - p) → Ψ (E q) = Ψ (E p) := fun p q h => by
    have := hper (E p) _ (hEv p _ h)
    simpa [add_sub_cancel] using this
  set f : S → S := fun y => if y ∈ Ψ '' cross ε then Ψ (E (invFunOn Ψ (cross ε) y)) else y
  have hfΨ : ∀ p ∈ cross ε, f (Ψ p) = Ψ (E p) := fun p hp => by
    simp only [f, if_pos (mem_image_of_mem Ψ hp)]
    exact key _ _ (hinj p hp _ (invFunOn_mem ⟨p, hp, rfl⟩) (invFunOn_eq ⟨p, hp, rfl⟩).symm)
  set B : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) π
  set K : Set S := Ψ '' (C ∩ B)
  have hK : IsClosed K :=
    (((isCompact_Icc.prod isCompact_Icc).inter_left hCc).image_of_continuousOn fun p hp =>
      (hloc p (hC hp.1)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hfK : ∀ y ∉ K, f y = y := fun y hy => by
    by_cases h : y ∈ Ψ '' cross ε
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hfΨ p hp]
      set p' : ℝ × ℝ := (centred p.1, centred p.2)
      have hv : IsLatticeVector (p - p') := isLatticeVector_sub_centred p
      have hp' : p' ∉ C := fun h => hy ⟨p', ⟨h, ⟨(centred_mem _).1, (centred_mem _).2.le⟩,
        (centred_mem _).1, (centred_mem _).2.le⟩, (by simpa using (hper p' _ hv).symm)⟩
      rw [key p' p hv]
      calc Ψ (E p') = Ψ (p' + (E p' - p')) := by rw [add_sub_cancel]
        _ = Ψ p' := hper _ _ (hid p' hp')
        _ = Ψ p := by simpa using (hper p' _ hv).symm
    · simp only [f, if_neg h]
  have hoff : ∀ y ∉ Ψ '' cross ε, f =ᶠ[𝓝 y] id := fun y hy =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds fun h => hy (image_mono (fun _ h => hC h.1) h))
      hfK
  refine ⟨f, fun y => ?_, hfΨ, hoff⟩
  by_cases h : y ∈ Ψ '' cross ε
  · obtain ⟨p, hp, rfl⟩ := h
    set hl := hloc p hp
    have hΛp : hl.localInverse (Ψ p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    have hΛ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ hl.localInverse (Ψ p) :=
      hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
    have hm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => Ψ (E (hl.localInverse y))) (Ψ p) := by
      refine ContMDiffAt.comp _ ?_ (hE.contMDiff.contMDiffAt.comp _ hΛ)
      simp only [hΛp]
      exact (hloc _ ((mem_cross_iff_map hEi hC hid p).2 hp)).contMDiffAt
    refine hm.congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source,
      hΛ.continuousAt.preimage_mem_nhds ((isOpen_cross ε).mem_nhds (by rwa [hΛp]))] with z hz hzc
    conv_lhs => rw [← hl.localInverse_right_inv hz]
    exact hfΨ _ hzc
  · exact contMDiffAt_id.congr_of_eventuallyEq (hoff y h)

/-- **The exchange.**  Two smooth circles of a connected compact surface that cross in one point,
transversally, are exchanged by an orientation preserving diffeomorphism that fixes that point
and a given non-empty closed set that they miss. -/
theorem exists_onceSwap {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [ConnectedSpace S] {b c : Circle → S}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x : S}
    (hbc : range b ∩ range c = {x})
    (htr : ∀ u v, b u = c v → (conj (velocity b u) * velocity c v).im ≠ 0)
    {W : Set S} (hW : IsClosed W) (hWn : W.Nonempty)
    (hbW : Disjoint (range b) W) (hcW : Disjoint (range c) W) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det) ∧ (∀ y ∈ W, e y = y) ∧
      e x = x ∧ e '' range b = range c ∧ e '' range c = range b := by
  obtain ⟨Ψ, ε, hε, hper, hloc, hΨW, hinj, hΨb, hΨc⟩ := exists_plumbing hb hc hbc htr hW hbW hcW
  obtain ⟨E, C, hE0, hEv, hEsv, hE1, hE2, hCc, hC, hid⟩ := exists_torusSwap hε
  have hinjE : ∀ p q, IsLatticeVector (E q - E p) → IsLatticeVector (q - p) := fun p q h => by
    have := hEsv (E p) _ h
    rwa [add_sub_cancel, E.symm_apply_apply, E.symm_apply_apply] at this
  have hinjEs : ∀ p q, IsLatticeVector (E.symm q - E.symm p) → IsLatticeVector (q - p) :=
    fun p q h => by
      have := hEv (E.symm p) _ h
      rwa [add_sub_cancel, E.apply_symm_apply, E.apply_symm_apply] at this
  have hcr : ∀ p, E p ∈ cross ε ↔ p ∈ cross ε := mem_cross_iff_map hinjE hC hid
  obtain ⟨f, hf, hfΨ, hfoff⟩ := exists_implant hper hloc hinj E.contMDiff.contDiff hEv hinjE hCc
    hC hid
  obtain ⟨g, hg, hgΨ, hgoff⟩ := exists_implant hper hloc hinj E.symm.contMDiff.contDiff hEsv
    hinjEs (C := E '' C) (E.toHomeomorph.isClosed_image.2 hCc)
    (fun _ ⟨p, hp, h⟩ => h ▸ (hcr p).2 (hC hp)) fun p hp => by
      have h : E.symm p ∉ C := fun h => hp ⟨_, h, E.apply_symm_apply p⟩
      have := (hid _ h).neg
      rwa [E.apply_symm_apply, neg_sub] at this
  have hcrs : ∀ p, E.symm p ∈ cross ε ↔ p ∈ cross ε := fun p => by
    rw [← hcr, E.apply_symm_apply]
  let e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
    { toFun := f, invFun := g
      left_inv := fun y => by
        by_cases h : y ∈ Ψ '' cross ε
        · obtain ⟨p, hp, rfl⟩ := h
          rw [hfΨ p hp, hgΨ _ ((hcr p).2 hp), E.symm_apply_apply]
        · rw [(hfoff y h).self_of_nhds, id, (hgoff y h).self_of_nhds, id]
      right_inv := fun y => by
        by_cases h : y ∈ Ψ '' cross ε
        · obtain ⟨p, hp, rfl⟩ := h
          rw [hgΨ p hp, hfΨ _ ((hcrs p).2 hp), E.apply_symm_apply]
        · rw [(hgoff y h).self_of_nhds, id, (hfoff y h).self_of_nhds, id]
      contMDiff_toFun := hf, contMDiff_invFun := hg }
  have he : ∀ y, e y = f y := fun _ => rfl
  have hout : ∀ y ∈ W, y ∉ Ψ '' cross ε := fun y hy ⟨p, hp, h⟩ => hΨW p hp (h ▸ hy)
  have hmem : ∀ {p : ℝ × ℝ}, (p.1 = 0 ∨ p.2 = 0) → p ∈ cross ε := fun h =>
    h.imp (fun h => by simp [h, hε]) fun h => by simp [h, hε]
  have hrow : ∀ (q : ℝ × ℝ) (n : ℤ), q.2 = n * (2 * π) → Ψ q = Ψ (q.1, 0) := fun q n h => by
    rw [← hper (q.1, 0) ((0 : ℝ), n * (2 * π)) ⟨0, n, by simp⟩]
    congr 1
    exact Prod.ext (by simp) (by simp [h])
  have hcol : ∀ (q : ℝ × ℝ) (m : ℤ), q.1 = m * (2 * π) → Ψ q = Ψ (0, q.2) := fun q m h => by
    rw [← hper (0, q.2) ((m : ℝ) * (2 * π), (0 : ℝ)) ⟨m, 0, by simp⟩]
    congr 1
    exact Prod.ext (by simp [h]) (by simp)
  refine ⟨e, fun y => ?_, fun y hy => (hfoff y (hout y hy)).self_of_nhds, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hWn
    exact det_mfderiv_pos_of_eventuallyEq_id (hfoff w (hout w hw)) y
  · have h0 : x = Ψ 0 := (hbc.subset (show Ψ 0 ∈ range b ∩ range c from
      ⟨hΨb ▸ ⟨0, rfl⟩, hΨc ▸ ⟨0, rfl⟩⟩)).symm
    rw [h0, he, hfΨ 0 (hmem (Or.inl rfl)), hE0]
  · rw [hΨb, hΨc]
    refine Subset.antisymm ?_ fun _ ⟨u, hu⟩ => ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨m, hm⟩ := (hE1 (u, 0)).2 ⟨0, by simp⟩
      exact ⟨(E (u, 0)).2, by rw [he, hfΨ _ (hmem (Or.inr rfl)), hcol _ m hm]⟩
    · obtain ⟨n, hn⟩ := (hE1 (E.symm (0, u))).1 ⟨0, by simp⟩
      refine ⟨_, ⟨(E.symm (0, u)).1, (hrow _ n hn).symm⟩, ?_⟩
      rw [he, hfΨ _ ((hcrs _).2 (hmem (Or.inl rfl))), E.apply_symm_apply, ← hu]
  · rw [hΨb, hΨc]
    refine Subset.antisymm ?_ fun _ ⟨u, hu⟩ => ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨n, hn⟩ := (hE2 (0, u)).2 ⟨0, by simp⟩
      exact ⟨(E (0, u)).1, by rw [he, hfΨ _ (hmem (Or.inl rfl)), hrow _ n hn]⟩
    · obtain ⟨m, hm⟩ := (hE2 (E.symm (u, 0))).1 ⟨0, by simp⟩
      refine ⟨_, ⟨(E.symm (u, 0)).2, (hcol _ m hm).symm⟩, ?_⟩
      rw [he, hfΨ _ ((hcrs _).2 (hmem (Or.inr rfl))), E.apply_symm_apply, ← hu]

end FloerTheory.AbsoluteGrading
