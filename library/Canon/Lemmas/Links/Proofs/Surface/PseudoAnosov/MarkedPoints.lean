import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.Pieces
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.PlaneIsotopy
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.Transport
import Canon.Lemmas.Surface.InteriorDiscs
import Canon.Lemmas.Surface.MarkedCutOff

/-!
# Marked points and punctures

A diffeomorphism of a surface that fixes the boundary and finitely many marked points is isotopic to
the identity relative to both if its restriction to the complement of the marked points is isotopic
to the identity relative to the boundary. The isotopy of the complement need not extend over the
marked points. So it is first cut off near them, which leaves a diffeomorphism supported in small
discs about the marked points, and in each disc a theorem of Smale applies.

## Main results

* `Published.Links.PseudoAnosov.smoothIsotopicThrough_one_of_disc`: the case of a disc.
* `Published.Links.PseudoAnosov.smoothIsotopicThrough_one_of_opens`: the general case.
-/

noncomputable section

open Set Function Topology TopologicalSpace Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S}

omit [T2Space S] in
/-- A diffeomorphism that preserves the marked points preserves their complement. -/
theorem mem_iff_of_mem_diffeoGroup {M : Opens S} (hM : (M : Set S) = Pᶜ) {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) (x : S) : x ∈ M ↔ f x ∈ M := by
  have hf' : f '' P = P := hf.2
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, hM, mem_compl_iff, mem_compl_iff, not_iff_not]
  conv_rhs => rw [← hf']
  exact f.injective.mem_set_image.symm

omit [T2Space S] in
/-- A diffeomorphism that maps an open piece onto itself restricts to a diffeomorphism of the
piece. -/
theorem subtype_mem_diffeoGroup {M : Opens S} {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (hM : ∀ x, x ∈ M ↔ f x ∈ M) :
    f.subtype hM ∈ diffeoGroup (o.restrictOpens M) (∅ : Set M) := by
  have hι : IsLocalDiffeomorph I I ∞ (Subtype.val : M → S) :=
    Manifold.isLocalDiffeomorph_subtype_val M
  have hs : ContMDiff I I ∞ (f.subtype hM) := (hι.contMDiff_comp_iff_left
    (f.subtype hM).continuous).1 ((contMDiff_of_mem_diffeoGroup hf).comp hι.contMDiff)
  exact ⟨⟨⟨hs, (hι.contMDiff_comp_iff_left (f.subtype hM).symm.continuous).1
      ((contMDiff_symm_of_mem_diffeoGroup hf).comp hι.contMDiff),
    Manifold.Orientation.preserves_restrictOpens_of_comp (fun _ => rfl)
      (fun v => hs.mdifferentiable (by simp) v)
      (fun x _ => hf.1.1.1.mdifferentiable (by simp) x) fun x _ => hf.1.1.2.2 x⟩,
    fun x hx => Subtype.ext (hf.1.2 x (((hι x).isBoundaryPoint_iff (by simp)).1 hx))⟩,
    image_empty _⟩

/-- A diffeomorphism supported in a disc with one marked point, which it fixes, is isotopic to the
identity through diffeomorphisms that fix the boundary and preserve the marked points. -/
theorem smoothIsotopicThrough_one_of_disc {e : ℂ → S} (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ e)
    (hei : Injective e) (hP : ∀ z, e z ∈ P → z = 0) {k : S ≃ₜ S}
    (hk : k ∈ orientationPreserving o ⊓ Homeomorph.preserving P) {K : Set ℂ} (hK : IsCompact K)
    (hkK : ∀ x ∉ e '' K, k x = x) (h0 : k (e 0) = e 0) :
    SmoothIsotopicThrough I (diffeoGroup o P) k 1 := by
  have heo : IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap he.contMDiff.continuous hei he.isOpenMap
  have hksK : ∀ x ∉ e '' K, k.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hkK x hx]
  have hmem : ∀ g : S ≃ₜ S, (∀ x ∉ e '' K, g x = x) → ∀ z, g (e z) ∈ range e := fun g hg z => by
    by_contra h
    exact h ⟨z, (g.injective (hg (g (e z)) fun h' => h (image_subset_range _ _ h'))).symm⟩
  have hread : ∀ g : S ≃ₜ S, ContMDiff I I ∞ g → (∀ x ∉ e '' K, g x = x) →
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ (∀ z, e (f z) = g (e z)) := fun g hg hgK => by
    choose f hf using hmem g hgK
    refine ⟨f, contMDiff_iff_contDiff.1 fun z => ?_, hf⟩
    have hfc : Continuous f := heo.isEmbedding.continuous_iff.2 (by
      rw [show e ∘ f = g ∘ e from funext hf]
      exact g.continuous.comp heo.continuous)
    refine ((he (f z)).contMDiffAt_comp_iff_left hfc.continuousAt).1 ?_
    rw [show e ∘ f = g ∘ e from funext hf]
    exact (hg _).comp z (he.contMDiff z)
  obtain ⟨f, hfs, hf⟩ := hread k hk.1.1 hkK
  obtain ⟨fi, hfis, hfi⟩ := hread k.symm hk.1.2.1 hksK
  obtain ⟨G, Gi, hG, hGi, hGl, hGr, hG0, hG1, hGz, L, hL, hGL⟩ :=
    exists_isotopy_fixing_zero hfs hfis
      (fun z => hei (by rw [hfi, hf, Homeomorph.symm_apply_apply])) hK
      (fun z hz => hei (by rw [hf, hkK _ fun h => hz (hei.mem_set_image.1 h)]))
      (hei (by rw [hf, h0]))
  have hGiL : ∀ t, ∀ z ∉ L, Gi t z = z := fun t z hz => by
    conv_lhs => rw [← hGL t z hz]
    exact hGl t z
  have hmd : ∀ {F : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => F p.1 p.2 := fun h => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 h
  have hs := FurtherProofs.CurveIsotopy.contMDiff_extend he hei (hmd hG) hL hGL
  have hsi := FurtherProofs.CurveIsotopy.contMDiff_extend he hei (hmd hGi) hL hGiL
  have hinv : ∀ {α β : ℂ → ℂ}, LeftInverse α β →
      LeftInverse (extend e (e ∘ α) id) (extend e (e ∘ β) id) := fun h y => by
    by_cases hr : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hei.extend_apply, comp_apply, hei.extend_apply, comp_apply, h]
    · rw [extend_apply' _ _ _ hr, id, extend_apply' _ _ _ hr, id]
  let Ψ : ℝ → S ≃ₘ⟮I, I⟯ S := fun t =>
    { toFun := extend e (e ∘ G t) id
      invFun := extend e (e ∘ Gi t) id
      left_inv := hinv (hGl t)
      right_inv := hinv (hGr t)
      contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsi.comp (contMDiff_const.prodMk contMDiff_id) }
  have hΨ0 : Ψ 0 = Diffeomorph.refl I S ∞ := Diffeomorph.ext fun y => by
    show extend e (e ∘ G 0) id y = y
    by_cases hr : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hei.extend_apply, comp_apply, hG0]
    · exact extend_apply' _ _ _ hr
  have hΨP : ∀ t, ∀ p ∈ P, Ψ t p = p := fun t p hp => by
    show extend e (e ∘ G t) id p = p
    by_cases hr : ∃ x, e x = p
    · obtain ⟨x, rfl⟩ := hr
      rw [hei.extend_apply, comp_apply, hP x hp, hGz]
    · exact extend_apply' _ _ _ hr
  refine SmoothIsotopicThrough.symm ⟨fun t => (Ψ t).toHomeomorph, fun t =>
    ⟨⟨⟨(Ψ t).contMDiff, (Ψ t).symm.contMDiff, o.preserves_of_diffeomorph_family Ψ hs hΨ0 t⟩,
      fun x hx => extend_apply' _ _ _ ?_⟩, (image_congr (hΨP t)).trans (image_id P)⟩, hs, ?_,
    Homeomorph.ext fun y => ?_⟩
  · rintro ⟨z, rfl⟩
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((he z).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) hx
  · show (Ψ 0).toHomeomorph = 1
    rw [hΨ0]
    rfl
  · show extend e (e ∘ G 1) id y = k y
    by_cases hr : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hei.extend_apply, comp_apply, hG1, hf]
    · rw [extend_apply' _ _ _ hr, id, hkK y fun h => hr (image_subset_range _ _ h)]

/-- **Marked points and punctures.**  A diffeomorphism of a surface that fixes the boundary and
finitely many marked points is isotopic to the identity, relative to the boundary and the marked
points, if its restriction to an open part that contains all other points is. -/
theorem smoothIsotopicThrough_one_of_opens [SigmaCompactSpace S] (hP : P.Finite)
    (hPi : P ⊆ I.interior S) {M : Opens S} (hM : ∀ x ∉ P, x ∈ M) {Q : Set M}
    (hQ : Subtype.val ⁻¹' P = Q) {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P) (hfP : ∀ p ∈ P, f p = p)
    {k : M ≃ₜ M} (hk : ∀ x, (k x : S) = f x)
    (h : SmoothIsotopicThrough I (diffeoGroup (o.restrictOpens M) Q) k 1) :
    SmoothIsotopicThrough I (diffeoGroup o P) f 1 := by
  subst hQ
  have := hP.fintype
  obtain ⟨e, he, hei, he0, -, hd⟩ := exists_discs_interior hP hPi (U := univ) fun _ _ =>
    Filter.univ_mem
  have heo : ∀ p, IsOpenEmbedding (e p) := fun p =>
    .of_continuous_injective_isOpenMap (he p).contMDiff.continuous (hei p) (he p).isOpenMap
  -- first the map is made the identity off the discs
  let U : Set S := ⋃ p, e p '' Metric.ball 0 1
  have hPU : P ⊆ U := fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, 0, by simp, he0 ⟨p, hp⟩⟩
  obtain ⟨u, hu, huP, huk⟩ := exists_smoothIsotopicThrough_eqOn_compl hP.isCompact hPi hM h
    (isOpen_iUnion fun p => (heo p).isOpenMap _ Metric.isOpen_ball) hPU
  have hfix : ∀ p ∈ P, (u⁻¹ * f) p = p := fun p hp =>
    u.symm_apply_eq.2 ((hfP p hp).trans (huP p hp).symm)
  -- then the parts in the discs are undone
  have h1 := smoothIsotopicThrough_one_of_pieces (o := o) (P := P) (G := diffeoGroup o P)
    (s := Finset.univ) (V := fun p => range (e p)) (C := fun p => e p '' Metric.closedBall 0 1)
    (g := u⁻¹ * f) (fun p => (heo p).isOpen_range)
    (fun p => isPreconnected_range (heo p).continuous) hd
    (fun p => ((isCompact_closedBall 0 1).image (heo p).continuous).isClosed)
    (fun p => image_subset_range _ _) (mul_mem (inv_mem hu.mem_left.1.1) hf.1.1) hfix
    (fun x hx => ?_) (fun p => ⟨p, ⟨0, he0 p⟩, hfix p p.2⟩) fun p _ k' hk' hk'V hk'C =>
      smoothIsotopicThrough_one_of_disc (he p) (hei p) (fun z hz => ?_) hk'
        (isCompact_closedBall 0 1) hk'C ?_
  · have h2 := hu.mul h1
    rwa [mul_inv_cancel_left, one_mul] at h2
  · have hxU : x ∉ U := fun h => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact hx p (Finset.mem_univ p) (image_mono Metric.ball_subset_closedBall hp)
    exact u.symm_apply_eq.2 ((huk ⟨x, hM x fun h => hxU (hPU h)⟩ hxU).trans (hk _)).symm
  · by_contra hz0
    by_cases hp : p = ⟨e p z, hz⟩
    · exact hz0 (hei p (by rw [he0]; exact (congrArg Subtype.val hp).symm))
    · exact disjoint_left.1 (hd hp) (mem_range_self z) ⟨0, he0 ⟨e p z, hz⟩⟩
  · rw [hk'V _ (mem_range_self 0), he0]
    exact hfix p p.2

end Published.Links.PseudoAnosov
