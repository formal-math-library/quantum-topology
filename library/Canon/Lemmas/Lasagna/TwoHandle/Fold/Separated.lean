/-
A generic filling with its folds over different positions of the cocore.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Generic

/-!
# Separating the folds over a segment

A filling in general position over a segment has only finitely many points there at which it is
not transverse to the discs `w = const`.  Translations along the segment by different small
amounts, each supported near one of these points, keep general position and make the positions
of these points pairwise different.

## Main results

* `Lasagna.HandleChart.exists_separated`: the filling with separated folds.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]

namespace HandleChart

variable {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m}
  {a b : ℂ}

/-- In a patch, transversality at a point is surjectivity of the first coordinate. -/
theorem IsPatch.transversePoint_iff {S : Surface (𝓡∂ 4) W} {O : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℂ × ℂ} (h : H.IsPatch i S O f) {p : ℝ × ℝ} (hp : p ∈ O) :
    H.TransversePoint i (f p) S.frames ↔ Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1 := by
  obtain ⟨Q, hQ, hQp⟩ := S.exists_mem_frames (h.apply_mem hp)
  exact ⟨fun ht => (h.span_sup_eq_top_iff hQ hp hQp).1 (ht Q hQ hQp),
    fun hs Q hQ hQp => (h.span_sup_eq_top_iff hQ hp hQp).2 hs⟩

/-- **Separated folds.**  A filling in general position over a segment is transversely isotopic,
for all charts with cocores at either end, to one with the same balls in general position over
the segment which over no position has two points where it is not transverse. -/
theorem exists_separated (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hab : a ≠ b)
    (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (hball : ∀ j, ∀ x ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i x ∉ (F.ball j).image)
    (ha : H.TransverseAt i a F.surface.frames) (hb : H.TransverseAt i b F.surface.frames)
    (hgen : H.IsGenericOver i a b F.surface) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls,
      (∀ j, EqOn (F'.ball j).toFun (F.ball j).toFun (closedBall 0 1)) ∧
      H.TransverseAt i a F'.surface.frames ∧ H.TransverseAt i b F'.surface.frames ∧
      (∀ (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ j w, 1 ≤ ‖w‖ → A j w = w),
        A i 0 = a ∨ A i 0 = b →
        (H.shift A hA).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
        (H.shift A hA).TransverseIsotopic F F') ∧
      H.IsGenericOver i a b F'.surface ∧
      ∀ w ∈ segment ℝ a b, ∀ z z' : ℂ, ‖z‖ < 1 → ‖z'‖ < 1 →
        ¬H.TransversePoint i (w, z) F'.surface.frames →
        ¬H.TransversePoint i (w, z') F'.surface.frames → z = z' := by
  classical
  set K : Set (ℂ × ℂ) :=
    segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier with hKdef
  have hK : IsCompact K := isCompact_segment_handlePart hg F i ha1 hb1
  -- the points which are not transverse, and cut-offs about them
  have hfin := finite_not_transversePoint hg hab ha1 hb1 hgen
  set Bad := hfin.toFinset with hBad
  have hBK : ∀ x ∈ Bad, x ∈ K := fun x hx => (hfin.mem_toFinset.1 hx).1
  obtain ⟨V, hV, hVd⟩ := hfin.t2_separation
  set B : Set W := ⋃ j, (F.ball j).image
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => (F.ball j).isCompact_image.isClosed
  set U₀ : Set (ℂ × ℂ) := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∩ H i ⁻¹' Bᶜ
  have hU₀ : IsOpen U₀ := ((H.contMDiffOn_apply i).continuousOn.mono
    ball_prod_subset).isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hB.isOpen_compl
  have hKU₀ : K ⊆ U₀ := fun x hx => ⟨segment_prod_subset ha1 hb1 hx.1,
    fun h => (mem_iUnion.1 h).elim fun j => hball j x hx.1⟩
  have hcut : ∀ x : ℂ × ℂ, ∃ (χ : ℂ × ℂ → ℝ) (C : Set (ℂ × ℂ)), x ∈ Bad →
      ContDiff ℝ ∞ χ ∧ (∀ᶠ y in 𝓝 x, χ y = 1) ∧ IsCompact C ∧ C ⊆ V x ∩ U₀ ∧
        ∀ y ∉ C, χ y = 0 := fun x => by
    by_cases hx : x ∈ Bad
    · obtain ⟨χ, hχ, -, hχ1, C, hC, hCV, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
        (isCompact_singleton (x := x)) ((hV x).2.inter hU₀)
        (singleton_subset_iff.2 ⟨(hV x).1, hKU₀ (hBK x hx)⟩)
      rw [nhdsSet_singleton] at hχ1
      exact ⟨χ, C, fun _ => ⟨hχ, hχ1, hC, hCV, hχ0⟩⟩
    · exact ⟨0, ∅, fun h => absurd h hx⟩
  choose χ C hχ using hcut
  obtain ⟨c, hc⟩ : ∃ c : ℂ × ℂ → ℝ, InjOn c Bad := by
    refine ⟨fun y => if hy : y ∈ Bad then ((Bad.equivFin ⟨y, hy⟩ : ℕ) : ℝ) else 0,
      fun x hx y hy e => ?_⟩
    simp only [Finset.mem_coe] at hx hy
    simp only [dif_pos hx, dif_pos hy, Nat.cast_inj] at e
    exact congrArg Subtype.val (Bad.equivFin.injective (Fin.ext e))
  let G : ℝ → ℂ × ℂ → ℂ × ℂ := fun ε y => (ε * ∑ x ∈ Bad, c x * χ x y) • ((b - a, 0) : ℂ × ℂ)
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    (contDiff_fst.mul (ContDiff.sum fun x hx =>
      contDiff_const.mul ((hχ x hx).1.comp contDiff_snd))).smul contDiff_const
  have hG0 : ∀ y, G 0 y = 0 := fun y => by simp [G]
  have hCsupp : IsCompact (⋃ x ∈ Bad, C x) :=
    Bad.finite_toSet.isCompact_biUnion fun x hx => (hχ x hx).2.2.1
  have hGC : ∀ ε, ∀ y ∉ (⋃ x ∈ Bad, C x), G ε y = 0 := fun ε y hy => by
    simp only [G]
    rw [Finset.sum_eq_zero fun x hx => by
      rw [(hχ x hx).2.2.2.2 y fun h => hy (mem_iUnion₂.2 ⟨x, hx, h⟩), mul_zero], mul_zero,
      zero_smul]
  have htrl : ∀ x ∈ Bad, ∀ᶠ y in 𝓝 x, ∀ ε, G ε y = (ε * c x) • ((b - a, 0) : ℂ × ℂ) :=
    fun x hx => by
    filter_upwards [(hχ x hx).2.1, (hV x).2.mem_nhds (hV x).1] with y hy1 hyV ε
    have hsum : ∑ x' ∈ Bad, c x' * χ x' y = c x := by
      rw [Finset.sum_eq_single_of_mem x hx fun x' hx' hne => by
        rw [(hχ x' hx').2.2.2.2 y fun h => Set.disjoint_left.1
          (hVd (hfin.mem_toFinset.1 hx') (hfin.mem_toFinset.1 hx) hne)
          ((hχ x' hx').2.2.2.1 h).1 hyV, mul_zero], hy1, mul_one]
    simp only [G, hsum]
  -- the patches
  have hpatch : ∀ x : K, ∃ (O : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℂ × ℂ) (p : ℝ × ℝ),
      H.IsPatch i F.surface O f ∧ p ∈ O ∧ f p = x ∧ IsNondegenerateAt a b f p := fun x =>
    hgen x x.2.1 x.2.2.2
  choose O f p hf hp hfp hnd using hpatch
  obtain ⟨t, r, N', hN'o, hKN', hr, hcover⟩ := exists_patch_cover hK hf hp hfp
    (N := fun x => ((Bad : Set (ℂ × ℂ)) \ {(x : ℂ × ℂ)})ᶜ) fun x =>
      (Bad.finite_toSet.sdiff.isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨δ, hδ, hmove⟩ := exists_perturbation ha1 hb1 ha hb hf (fun x => (hr x).2.1) hN'o hKN'
    hcover hG hG0 hCsupp
    (iUnion₂_subset fun x hx => (hχ x hx).2.2.2.1.trans inter_subset_right) hGC
  -- for small amounts the only points not transverse are the translated ones
  have hkey : ∀ x : K, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p' ∈ closedBall (p x) (r x),
      (f x p' + G ε (f x p')).1 ∈ segment ℝ a b →
        (Surjective fun v : ℝ × ℝ => (fderiv ℝ (fun q => f x q + G ε (f x q)) p' v).1) ∨
          (x : ℂ × ℂ) ∈ Bad ∧ p' = p x := by
    intro x
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun p' hp' => ?_
    have hpO : p' ∈ O x := (hr x).2.1 hp'
    have hOn : O x ∈ 𝓝 p' := (hf x).isOpen.mem_nhds hpO
    have hcf : ContinuousAt (fun z : ℝ × ℝ × ℝ => f x z.2) (0, p') :=
      ((hf x).contDiffOn.continuousOn.continuousAt hOn).comp continuousAt_snd
    by_cases hps : (f x p').1 ∈ segment ℝ a b
    swap
    · refine Eventually.mono (((continuous_snd.add hG.continuous).continuousAt.comp
        (continuousAt_fst.prodMk hcf)).preimage_mem_nhds
          (((isClosed_segment_disc a b).isOpen_compl.preimage continuous_fst).mem_nhds
            (x := f x p' + G 0 (f x p')) ?_)) fun z hz h => absurd h hz
      simpa [hG0] using hps
    by_cases hpB : f x p' ∈ Bad
    · -- at a point to be translated
      have hx : (x : ℂ × ℂ) = f x p' := by
        by_contra hne
        exact (hr x).2.2 hp' ⟨hpB, fun e => hne (mem_singleton_iff.1 e).symm⟩
      obtain rfl : p' = p x := (hf x).injOn hpO (hp x) (by rw [hfp x, hx])
      have hxB : (x : ℂ × ℂ) ∈ Bad := by rw [hx]; exact hpB
      have hns : ¬Surjective fun v : ℝ × ℝ => (fderiv ℝ (f x) (p x) v).1 := fun hs => by
        have := ((hf x).transversePoint_iff hpO).2 hs
        exact (hfin.mem_toFinset.1 hpB).2 this
      have h1 := eventually_not_critical hab (hf x).isOpen (hf x).contDiffOn hpO (hnd x) hps hns
      rw [eventually_nhdsWithin_iff] at h1
      have h2 : ∀ᶠ q in 𝓝 (p x), ∀ᶠ q' in 𝓝 q, ∀ ε, G ε (f x q') =
          (ε * c x) • ((b - a, 0) : ℂ × ℂ) :=
        (((hf x).contDiffOn.continuousOn.continuousAt hOn).eventually
          (by rw [hfp x]; exact htrl x hxB)).eventually_nhds
      filter_upwards [continuousAt_snd.eventually h1, continuousAt_snd.eventually h2,
        continuousAt_snd.eventually ((hf x).isOpen.eventually_mem hpO)] with ⟨ε, q⟩ hq1 hq2 hqO hs
      by_cases hq : q = p x
      · exact Or.inr ⟨hxB, hq⟩
      refine Or.inl ?_
      have he : (fun q' => f x q' + G ε (f x q')) =ᶠ[𝓝 q]
          fun q' => f x q' + (ε * c x) • ((b - a, 0) : ℂ × ℂ) :=
        hq2.mono fun q' hq' => by simp only [hq' ε]
      rw [he.fderiv_eq, fderiv_add_const]
      refine hq1 hq ?_
      have h3 := segCoord_im_eq_zero hab hs
      rw [show (f x q + G ε (f x q)).1 = (f x q).1 + (ε * c x) • (b - a) by
        rw [he.eq_of_nhds]; rfl, segCoord_add_smul hab] at h3
      simpa using h3
    · -- at a transverse point
      have hmem : f x p' ∈ K :=
        ⟨⟨hps, ((hf x).mapsTo hpO).2⟩, (hf x).mapsTo hpO, (hf x).apply_mem hpO⟩
      have hs : Surjective fun v : ℝ × ℝ => (fderiv ℝ (f x) p' v).1 := by
        refine ((hf x).transversePoint_iff hpO).1 ?_
        by_contra hn
        exact hpB (hfin.mem_toFinset.2 ⟨hmem, hn⟩)
      have hcd : ContinuousAt (fun z : ℝ × ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
          (fderiv ℝ (fun q => f x q + G z.1 (f x q)) z.2)) (0, p') := by
        have hd : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
            f x z.2 + G z.1.1 (f x z.2)) ((0, p'), p') := by
          have h1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ × ℝ) × ℝ × ℝ => f x z.2) ((0, p'), p') :=
            (((hf x).contDiffOn.contDiffAt hOn).of_le (by simp)).comp _ contDiffAt_snd
          exact h1.add (((hG.of_le (by simp)).contDiffAt).comp _
            ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk h1))
        exact continuousAt_const.clm_comp (ContDiffAt.fderiv (f := fun (z : ℝ × ℝ × ℝ) q =>
          f x q + G z.1 (f x q)) (g := fun z : ℝ × ℝ × ℝ => z.2) (m := 0) (n := 1) hd
          contDiffAt_snd (by norm_num)).continuousAt
      refine Eventually.mono (hcd.eventually (eventually_surjective_of_surjective ?_))
        fun z hz _ => Or.inl hz
      simp only [hG0, add_zero]
      exact hs
  -- an amount which separates
  have hsep : ∀ x ∈ Bad, ∀ x' ∈ Bad, x ≠ x' →
      ∀ᶠ ε in 𝓝[≠] (0 : ℝ), x.1 + (ε * c x) • (b - a) ≠ x'.1 + (ε * c x') • (b - a) := by
    intro x hx x' hx' hne
    rcases eq_or_ne x.1 x'.1 with e | e
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0) h
      rw [e, add_left_cancel_iff] at h
      exact hne (hc hx hx' (mul_left_cancel₀ hε (smul_left_injective ℝ (sub_ne_zero.2 hab.symm) h)))
    · refine (Continuous.tendsto' ?_ (0 : ℝ) (x.1 - x'.1) (by simp)).eventually
        (isOpen_ne.eventually_mem (sub_ne_zero.2 e)) |>.filter_mono nhdsWithin_le_nhds |>.mono
        fun ε h h' => h (sub_eq_zero.2 h')
      fun_prop
  obtain ⟨ε, hεs, hεk, hεδ⟩ : ∃ ε : ℝ,
      (∀ x ∈ Bad, ∀ x' ∈ Bad, x ≠ x' →
        x.1 + (ε * c x) • (b - a) ≠ x'.1 + (ε * c x') • (b - a)) ∧
      (∀ x ∈ t, ∀ p' ∈ closedBall (p x) (r x), (f x p' + G ε (f x p')).1 ∈ segment ℝ a b →
        (Surjective fun v : ℝ × ℝ => (fderiv ℝ (fun q => f x q + G ε (f x q)) p' v).1) ∨
          (x : ℂ × ℂ) ∈ Bad ∧ p' = p x) ∧ ‖ε‖ < δ := by
    refine (Eventually.and ?_ (Eventually.and ?_ ?_)).exists (f := 𝓝[≠] (0 : ℝ))
    · exact Bad.finite_toSet.eventually_all.2 fun x hx => Bad.finite_toSet.eventually_all.2
        fun x' hx' => eventually_imp_distrib_left.2 (hsep x hx x' hx')
    · exact (t.finite_toSet.eventually_all.2 fun x _ => hkey x).filter_mono nhdsWithin_le_nhds
    · exact (Metric.eventually_nhds_iff.2
        ⟨δ, hδ, fun y hy => by rwa [dist_zero_right] at hy⟩).filter_mono nhdsWithin_le_nhds
  obtain ⟨F', hball', ha', hb', hiso, hpts⟩ := hmove ε hεδ
  -- every point over the segment is transverse or a translated one
  have hcases : ∀ y ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i y ∈ F'.surface.carrier →
      ∃ O' f' p', H.IsPatch i F'.surface O' f' ∧ p' ∈ O' ∧ f' p' = y ∧
        IsNondegenerateAt a b f' p' ∧ (H.TransversePoint i y F'.surface.frames ∨
          ∃ x ∈ Bad, y = x + (ε * c x) • ((b - a, 0) : ℂ × ℂ)) := by
    intro y hy hyc
    obtain ⟨x, hx, p', hp', he, hP⟩ := hpts y hy hyc
    refine ⟨_, _, p', hP, hp', he, ?_⟩
    rcases hεk x hx p' (ball_subset_closedBall hp') (he ▸ hy.1) with hs | ⟨hxB, rfl⟩
    · exact ⟨isNondegenerateAt_of_surjective hab isOpen_ball hP.contDiffOn hp' hs,
        Or.inl (he ▸ (hP.transversePoint_iff hp').2 hs)⟩
    · have hOn : O x ∈ 𝓝 (p x) := (hf x).isOpen.mem_nhds (hp x)
      have htr : ∀ᶠ q in 𝓝 (p x), ∀ ε, G ε (f x q) = (ε * c x) • ((b - a, 0) : ℂ × ℂ) :=
        ((hf x).contDiffOn.continuousOn.continuousAt hOn).eventually
          (by rw [hfp x]; exact htrl x hxB)
      refine ⟨isNondegenerateAt_of_translate hab (hf x).isOpen (hf x).contDiffOn (hp x)
        (r := ε * c x) (htr.mono fun q hq => by simp only [hq ε]) (hnd x),
        Or.inr ⟨x, hxB, ?_⟩⟩
      rw [← he, htr.self_of_nhds ε, hfp x]
  refine ⟨F', hball', ha', hb', hiso, fun y hy hyc => ?_, fun w hw z z' hz hz' h h' => ?_⟩
  · obtain ⟨O', f', p', h1, h2, h3, h4, -⟩ := hcases y hy hyc
    exact ⟨O', f', p', h1, h2, h3, h4⟩
  · have hbad : ∀ u : ℂ, ‖u‖ < 1 → ¬H.TransversePoint i (w, u) F'.surface.frames →
        ∃ x ∈ Bad, (w, u) = x + (ε * c x) • ((b - a, 0) : ℂ × ℂ) := fun u hu hn => by
      obtain ⟨Q, hQ, hQp⟩ : ∃ Q ∈ F'.surface.frames, Q.1.proj = H i (w, u) := by
        simp only [TransversePoint, not_forall] at hn
        obtain ⟨Q, hQ, hQp, -⟩ := hn
        exact ⟨Q, hQ, hQp⟩
      obtain ⟨-, -, -, -, -, -, -, hor⟩ := hcases (w, u) ⟨hw, mem_ball_zero_iff.2 hu⟩
        (hQp ▸ (F'.surface.proj_mem_carrier_of_mem_frames hQ).1)
      exact hor.resolve_left hn
    obtain ⟨x, hx, e⟩ := hbad z hz h
    obtain ⟨x', hx', e'⟩ := hbad z' hz' h'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨e1', e2'⟩ := Prod.ext_iff.1 e'
    by_cases hxx : x = x'
    · subst hxx
      exact e2.trans e2'.symm
    · exact absurd ((e1.symm.trans e1' :) ) (by simpa using hεs x hx x' hx' hxx)

end HandleChart

end Lasagna

end
