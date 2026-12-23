/-
A small circle through the point over infinity.
-/
import Canon.Lemmas.Clasper.RoundTube
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Lift
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined

/-!
# The point over infinity

Of the manifold glued from a link, space less the link misses the new cores and the point over
infinity.  This point lies on the core of a small tube.

## Main results

* `HandleCalculus.mem_exteriorImage_of`, `HandleCalculus.exists_small_circle`
* `HandleCalculus.areReadRelated_shrink`
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m : ℕ} {T T' : Fin m → ℝ × ℂ → Y.carrier}

/-- A point which is neither on a new core nor over infinity lies over space less the link. -/
theorem mem_exteriorImage_of (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) {y : Y.carrier}
    (hP : y ≠ ψ SphereThree.northPole) (hσ : ∀ a t, y ≠ σ a (t, 0)) : y ∈ exteriorImage F ψ := by
  by_contra h
  obtain ⟨l, t, rfl⟩ := mem_iUnion.1 ((Detour.isOpen_exterior g).2 h)
  cases l with
  | none => exact hP rfl
  | some a => exact hσ a t rfl

/-- The point over infinity does not lie over space less the link. -/
theorem northPole_notMem_exteriorImage (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) :
    ψ SphereThree.northPole ∉ exteriorImage F ψ := fun ⟨x, hx, e⟩ => by
  have hN : SphereThree.northPole ∉ range toSphereThree := by
    rw [Canon.range_toSphereThree]
    exact fun h => h rfl
  refine hN ⟨x, g.exterior_injective (fun h => hx (Canon.toSphereThree_injective.mem_set_image.1 h))
    (fun h => hN (image_subset_range _ _ h)) e⟩

/-- A point of a closed manifold off a closed set lies on the core of a tube in a compact set
off it. -/
theorem exists_small_circle (y : Y.carrier) {A : Set Y.carrier} (hA : IsClosed A) (hy : y ∉ A) :
    ∃ (K : ℝ × ℂ → Y.carrier) (B : Set Y.carrier), IsTubes (fun _ : Fin 1 => K) ∧ K (0, 0) = y ∧
      IsCompact B ∧ range K ⊆ B ∧ Disjoint B A := by
  set e := chartAt E3 y
  obtain ⟨ε, hε, hεW⟩ := nhds_basis_closedBall.mem_iff.1
    ((e.isOpen_inter_preimage_symm hA.isOpen_compl).mem_nhds
      (⟨e.map_source (mem_chart_source E3 y), by
        show e.symm (e y) ∈ Aᶜ
        rw [e.left_inv (mem_chart_source E3 y)]; exact hy⟩ : e y ∈ e.target ∩ e.symm ⁻¹' Aᶜ))
  let L : (ℝ × ℂ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])
  set δ : ℝ := ε / (‖(L : ℝ × ℂ →L[ℝ] E3)‖ * 5 + 1)
  have hδ : 0 < δ := by positivity
  set v : ℂ → ℂ := squeezeMix 0 (1 / 2)
  have hv : ContDiff ℝ ∞ v :=
    contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 / 2 : ℝ)))).prodMk contDiff_id)
  have hv1 : ∀ w, ‖v w‖ < 1 := fun w =>
    (norm_squeezeMix_zero_lt (by norm_num) w).trans_eq (by norm_num)
  have hv0 : v 0 = 0 := by simp [v, squeezeMix]
  set Λ : ℝ × ℂ → E3 := fun p =>
    e y + δ • L (Clasper.roundTube (p.1, v p.2) - Clasper.roundTube (0, 0))
  have hbig : ∀ q : ℝ × ℂ, ‖q.2‖ < 1 → ‖Clasper.roundTube q‖ ≤ 3 := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_re_le_norm q.2).trans_lt hq)
    rw [Clasper.roundTube, Prod.norm_def, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · linarith [Complex.abs_im_le_norm q.2]
    · rw [abs_of_pos (by linarith)]
      linarith
  have hΛmem : ∀ p, Λ p ∈ closedBall (e y) ε := fun p => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ]
    have h0 : ‖Clasper.roundTube (0, 0)‖ ≤ 2 := by simp [Clasper.roundTube, Prod.norm_def]
    have h1 : ‖Clasper.roundTube (p.1, v p.2) - Clasper.roundTube (0, 0)‖ ≤ 5 :=
      (norm_sub_le _ _).trans (by linarith [hbig (p.1, v p.2) (hv1 _)])
    refine (mul_le_mul_of_nonneg_left ((L : ℝ × ℂ →L[ℝ] E3).le_opNorm _) hδ.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hδ.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hΛ : ContDiff ℝ ∞ Λ := contDiff_const.add ((L.contDiff.comp
    ((Clasper.contDiff_roundTube.comp (contDiff_fst.prodMk (hv.comp contDiff_snd))).sub
      contDiff_const)).const_smul δ)
  have hper : ∀ t w, Λ (t + 2 * π, w) = Λ (t, w) := fun t w => by
    simp only [Λ, Clasper.roundTube]
    push_cast
    rw [add_mul (t : ℂ), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hbij : ∀ p, Bijective (fderiv ℝ Λ p) := fun p => by
    set ν : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, v p.2)
    have hν : ContDiff ℝ ∞ ν := contDiff_fst.prodMk (hv.comp contDiff_snd)
    have hd := (((L : ℝ × ℂ →L[ℝ] E3).hasFDerivAt.comp p
      (((Clasper.contDiff_roundTube.differentiable (by simp) (ν p)).hasFDerivAt.comp p
        (hν.differentiable (by simp) p).hasFDerivAt).sub_const (Clasper.roundTube (0, 0)))).const_smul
          δ).const_add (e y)
    rw [show fderiv ℝ Λ p = _ from hd.fderiv]
    have hR : Bijective (fderiv ℝ Clasper.roundTube (ν p)) := by
      have hdet : LinearMap.det (fderiv ℝ Clasper.roundTube (ν p)).toLinearMap ≠ 0 :=
        (Clasper.det_fderiv_roundTube (ν p)).trans_ne (by
          have := (abs_lt.1 ((Complex.abs_re_le_norm (v p.2)).trans_lt (hv1 p.2))).1
          simp only [ν]; linarith)
      exact (LinearMap.equivOfDetNeZero _ hdet).bijective
    have hν' : Bijective (fderiv ℝ ν p) :=
      bijective_fderiv_normal hv (injective_fderiv_squeezeMix le_rfl (by norm_num) (by norm_num)) p
    exact (MulAction.bijective (Units.mk0 δ hδ.ne')).comp (L.bijective.comp (hR.comp hν'))
  refine ⟨fun p => e.symm (Λ p), e.symm '' closedBall (e y) ε, ⟨fun _ => ?_, fun _ t w => ?_,
    fun _ p => ?_, fun i j s t w w' h => ⟨Subsingleton.elim _ _, ?_⟩⟩, ?_,
    (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono fun x hx => (hεW hx).1),
    fun _ ⟨p, hp⟩ => ⟨Λ p, hΛmem p, hp⟩,
    disjoint_left.2 fun _ ⟨x, hx, hx'⟩ ha => (hεW hx).2 (by rwa [← hx'] at ha)⟩
  · exact (contMDiffOn_chart_symm (I := 𝓡 3) (x := y) (n := ∞)).comp_contMDiff
      (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hΛ.contMDiff)
      fun p => (hεW (hΛmem p)).1
  · show e.symm (Λ _) = e.symm (Λ _)
    rw [hper]
  · have hs := (mdifferentiable_chart (I := 𝓡 3) y).symm.mfderiv_bijective (hεW (hΛmem p)).1
    have hΛd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Λ p := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hΛ.differentiable (by simp) p).mdifferentiableAt
    have hΛb : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Λ p) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact hbij p
    show Bijective (mfderiv _ _ (e.symm ∘ Λ) p)
    rw [mfderiv_comp p ((mdifferentiable_chart (I := 𝓡 3) y).mdifferentiableAt_symm
      (hεW (hΛmem p)).1) hΛd]
    exact hs.comp hΛb
  · have h' := (Clasper.roundTube_eq_iff ((hv1 w).trans one_lt_two) ((hv1 w').trans one_lt_two)).1
      (sub_left_injective (L.injective (smul_right_injective E3 hδ.ne'
        (add_left_cancel (e.symm.injOn (hεW (hΛmem (s, w))).1 (hεW (hΛmem (t, w'))).1 h)))))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'.2
    refine ⟨injective_squeezeMix le_rfl (by norm_num) (by norm_num) h'.1, n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  · simp only [Λ, hv0, sub_self, map_zero, smul_zero, add_zero]
    exact e.left_inv (mem_chart_source E3 y)

/-- Shrinking readable tubes keeps the diagram read up to isotopy. -/
theorem areReadRelated_shrink (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) (hT : IsTubes T)
    {r : ℝ} (hr : 0 < r) : AreReadRelated g T (shrink r T) := fun h0 h1 => by
  set c : ℝ → ℝ := fun u => 1 - smoothTransition u
  set d : ℝ → ℝ := fun u => smoothTransition u * r
  set H : ℝ → Fin m → ℝ × ℂ → Y.carrier := fun u i p => T i (p.1, squeezeMix (c u) (d u) p.2)
  have hH : ∀ u, IsTubes (H u) := fun u => by
    have hc : 0 ≤ c u := sub_nonneg.2 (smoothTransition.le_one u)
    have hd : 0 ≤ d u := mul_nonneg (smoothTransition.nonneg u) hr.le
    refine isTubes_squeezeMix hT.contMDiff hT.periodic (S := univ)
      (fun i s w _ => hT.mfderiv_bijective i (s, w))
      (fun i j s t w _ w' _ => hT.injective i j s t w w') hc hd ?_ fun _ => mem_univ _
    rcases eq_or_lt_of_le hc with h | h
    · have h' : smoothTransition u = 1 := by simp only [c] at h; linarith
      show 0 < c u + smoothTransition u * r
      rw [← h, h']; linarith
    · linarith
  have e0 : H 0 = T := by
    funext i p
    simp [H, c, d, squeezeMix, smoothTransition.zero]
  have e1 : H 1 = shrink r T := by
    funext i p
    simp [H, c, d, shrink, smoothTransition.one]
  have := areReadRelated_of_family g (H := H)
    (fun i => contMDiff_mix (K := fun _ => T) (fun i => (hT.contMDiff i).comp contMDiff_snd)
      contDiff_id (contDiff_const.sub smoothTransition.contDiff)
      (smoothTransition.contDiff.mul contDiff_const) i)
    fun u => ⟨(hH u).isCores, fun i s => by simpa [H, squeezeMix] using h0.mem i s⟩
  rw [e0, e1] at this
  exact this h0 h1

end HandleCalculus

end
