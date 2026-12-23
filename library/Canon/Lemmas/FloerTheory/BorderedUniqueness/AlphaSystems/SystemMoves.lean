/-
Systems of α-curves with the circles or all curves moved.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Capped
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential

/-!
# Moved systems and their lower bodies

An isotopy fixing a neighbourhood of the puncture moves a system to a system, and circles off the
arcs which together with them do not cut the surface give one with the same arcs.  A system has
the lower body of another one when its circles and those of a system with that body kill each
other and the values along its arcs are those along the arcs of the latter.

## Main results

* `FloerTheory.BorderedUniqueness.exists_alphaSystem_of_diffeomorph`,
  `FloerTheory.BorderedUniqueness.exists_alphaSystem_of_isotopy`: the moved system.
* `FloerTheory.BorderedUniqueness.exists_alphaSystem_of_circles`: further circles, the same arcs.
* `FloerTheory.BorderedUniqueness.HaveSameLower.of_values`: the lower body is passed on.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves IsLocalCocycle
  Sutured.Slides HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A neighbourhood of the puncture holds one of the discs at it. -/
theorem exists_endDisc_subset {N : Set H.Surface} (hN : N ∈ 𝓝 H.puncture) :
    ∃ r ∈ Ioc (0 : ℝ) 1, endDisc H r ⊆ N := by
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  have h : H.endChart.symm ⁻¹' N ∈ 𝓝 (0 : ℂ) := by
    refine (H.endChart.continuousAt_symm (by simp [htgt])).preimage_mem_nhds ?_
    rwa [← hp0, H.endChart.left_inv hp]
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hεN (ball_subset_ball (min_le_left _ _) hz)

/-- A diffeomorphism fixing a neighbourhood of the puncture carries the curves of a system to
those of a system. -/
theorem exists_alphaSystem_of_diffeomorph (A : AlphaSystem H) {N : Set H.Surface}
    (hN : N ∈ 𝓝 H.puncture) (e : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface)
    (hfix : ∀ x ∈ N, e x = x) :
    ∃ A' : AlphaSystem H, (∀ i, A'.2.alpha i = e ∘ A.2.alpha i) ∧
      ∀ i, A'.2.arc i = e ∘ A.2.arc i := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hp : e H.puncture = H.puncture := hfix _ (mem_of_mem_nhds hN)
  obtain ⟨ε, hε, hεN⟩ := exists_endDisc_subset hN
  set r : ℝ := min ε A.1
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε.1 A.1.2.1, (min_le_right _ _).trans A.1.2.2⟩
  set A₀ := A.2.shrink hr.1 (min_le_right _ _)
  have hfixD : ∀ x ∈ endDisc H r, e x = x := fun x hx =>
    hfix x (hεN (endDisc_mono (min_le_left _ _) hx))
  let A' : AlphaCurves H r :=
    { alpha := fun i => e ∘ A.2.alpha i
      arc := fun i => e ∘ A.2.arc i
      circle_spec := by
        refine ⟨fun i => ⟨(A.2.circle_spec.1 i).1.diffeomorph_comp e,
          disjoint_left.2 fun x ⟨u, hx⟩ hxd => ?_⟩, fun i j hij => ?_⟩
        · have h : A.2.alpha i u = x := e.injective (hx.trans (hfixD x hxd).symm)
          exact disjoint_left.1 (A₀.circle_spec.1 i).2 ⟨u, h⟩ hxd
        · simp only [range_comp]
          exact disjoint_image_of_injective e.injective (A.2.circle_spec.2 hij)
      arc_spec := by
        refine ⟨fun i => ⟨e.toHomeomorph.isEmbedding.comp (A.2.arc_spec.1 i).1,
          (congrArg e (A.2.arc_spec.1 i).2.1).trans hp, fun s hs => ?_, fun i' => ?_⟩,
          fun i i' hne => ?_⟩
        · obtain ⟨hc, hv⟩ := (A.2.arc_spec.1 i).2.2.1 s hs
          have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := e.contMDiff
          refine ⟨he.contMDiffAt.comp s hc, ?_⟩
          have hc0 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A.2.arc i) (s * Circle.exp 0) := by simpa using hc
          have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
              (fun θ => A.2.arc i (s * Circle.exp θ)) 0 :=
            (hc0.comp 0 (contMDiff_const.mul contMDiff_circleExp).contMDiffAt).mdifferentiableAt
              (by simp)
          rw [MOV.velocity_eq_mfderiv (c := e ∘ A.2.arc i)
              ((he.mdifferentiable (by simp) _).comp 0 hd),
            show (fun θ : ℝ => (e ∘ A.2.arc i) (s * Circle.exp θ)) =
              e ∘ fun θ => A.2.arc i (s * Circle.exp θ) from rfl,
            mfderiv_comp 0 (he.mdifferentiable (by simp) _) hd]
          rw [MOV.velocity_eq_mfderiv hd] at hv
          exact fun h0 => hv (MOV.injective_mfderiv e _ (h0.trans (map_zero _).symm))
        · simp only [range_comp]
          exact disjoint_image_of_injective e.injective ((A.2.arc_spec.1 i).2.2.2 i')
        · simp only [range_comp]
          rw [← image_inter (f := ⇑e) e.injective, A.2.arc_spec.2 i i' hne, image_singleton, hp]
      arc_rays := fun i z hz => by
        have hzd : H.endChart.symm ((r : ℂ) * z) ∈ endDisc H r := by
          refine mem_image_of_mem _ ?_
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hz)
        rw [← A₀.arc_rays i z hz, range_comp]
        exact ⟨fun ⟨y, hy, hye⟩ => e.injective (hye.trans (hfixD _ hzd).symm) ▸ hy,
          fun h => ⟨_, h, hfixD _ hzd⟩⟩
      connected := by
        have hu : ({H.puncture} ∪ (⋃ i, range (e ∘ A.2.alpha i)) ∪ ⋃ i, range (e ∘ A.2.arc i)) =
            e '' A.2.points := by
          simp only [AlphaCurves.points, image_union, image_singleton, hp, image_iUnion, range_comp]
        rw [hu, ← image_compl_eq (f := ⇑e) e.bijective]
        exact A.2.connected.image _ e.continuous.continuousOn }
  exact ⟨AlphaSystem.mk' hr A', fun _ => rfl, fun _ => rfl⟩

/-- The curves of a system are carried along an isotopy fixing a neighbourhood of the puncture. -/
theorem exists_alphaSystem_of_isotopy (A : AlphaSystem H) {N : Set H.Surface}
    (hN : N ∈ 𝓝 H.puncture) (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N) :
    ∃ A' : AlphaSystem H, (∀ i, A'.2.alpha i = Ψ.map 1 ∘ A.2.alpha i) ∧
      ∀ i, A'.2.arc i = Ψ.map 1 ∘ A.2.arc i :=
  exists_alphaSystem_of_diffeomorph A hN (Ψ.map 1) (Ψ.map_eq_self 1)

/-- Disjoint circles off the puncture and the arcs, which with them do not cut the surface, give a
system with the same arcs. -/
theorem exists_alphaSystem_of_circles (A : AlphaSystem H)
    {δ : Fin H.alphaCount → Circle → H.Surface}
    (hδ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (hd : Pairwise fun i i' => Disjoint (range (δ i)) (range (δ i')))
    (hp : ∀ i, H.puncture ∉ range (δ i))
    (harc : ∀ i l, Disjoint (range (A.2.arc i)) (range (δ l)))
    (hc : IsConnected ({H.puncture} ∪ (⋃ i, range (δ i)) ∪ ⋃ i, range (A.2.arc i))ᶜ) :
    ∃ A' : AlphaSystem H, A'.2.alpha = δ ∧ A'.2.arc = A.2.arc := by
  obtain ⟨ε, hε, hεδ⟩ := exists_endDisc_subset ((isCompact_iUnion fun i =>
    isCompact_range (hδ i).isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
      (show H.puncture ∈ (⋃ i, range (δ i))ᶜ by simpa using hp))
  have hr : min ε A.1 ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min hε.1 A.1.2.1, (min_le_right _ _).trans A.1.2.2⟩
  exact ⟨AlphaSystem.mk' hr
    { alpha := δ
      arc := A.2.arc
      circle_spec := ⟨fun i => ⟨hδ i, disjoint_left.2 fun x hx hxd =>
        hεδ (endDisc_mono (min_le_left _ _) hxd) (mem_iUnion.2 ⟨i, hx⟩)⟩, hd⟩
      arc_spec := ⟨fun i => ⟨(A.2.arc_spec.1 i).1, (A.2.arc_spec.1 i).2.1,
        (A.2.arc_spec.1 i).2.2.1, harc i⟩, A.2.arc_spec.2⟩
      arc_rays := (A.2.shrink hr.1 (min_le_right _ _)).arc_rays
      connected := hc }, rfl, rfl⟩

/-- A run of an arc is continuous. -/
theorem continuous_arcRun (A : AlphaSystem H) (q : Fin (4 * k)) (s : ℝ) :
    Continuous (arcRun A q s) :=
  (A.2.arc_spec.1 _).1.continuous.comp (Circle.exp.continuous.comp (by fun_prop))

/-- A full run of an arc starts and ends at the puncture. -/
theorem arcRun_ends (A : AlphaSystem H) (q : Fin (4 * k)) {s : ℝ} (hs : |s| = 1) :
    arcRun A q s 0 = H.puncture ∧ arcRun A q s 1 = H.puncture := by
  have h : Circle.exp (2 * π * (s * 1)) = 1 := by
    rw [mul_one]
    rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · simp
    · simp [Circle.exp_neg]
  simp only [arcRun, mul_zero, Circle.exp_zero, h, (A.2.arc_spec.1 _).2.1, and_self]

/-- Systems whose arcs agree near the puncture start alike. -/
theorem StartsBy.congr {A B : AlphaSystem H} {q : Fin (4 * k)} {s : ℝ} (h : StartsBy B q s)
    (he : ∀ i, ∀ᶠ u in 𝓝 (1 : Circle), B.2.arc i u = A.2.arc i u) : StartsBy A q s := by
  refine ⟨h.1, ?_⟩
  have ht : Tendsto (fun t : ℝ => Circle.exp (2 * π * (s * t))) (𝓝[>] 0) (𝓝 1) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : Continuous fun t : ℝ => Circle.exp (2 * π * (s * t)) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [h.2, ht.eventually (he (Z.matching q))] with t ht he
  obtain ⟨u, hu, hq⟩ := ht
  exact ⟨u, hu, he.symm.trans hq⟩

/-- A set off the puncture has a potential in the surface exactly when it has one in the punctured
surface. -/
theorem killed_preimage_val_iff {G : Type*} [Group G] {φ : H.Surface → H.Surface → G}
    {S : Set H.Surface} (hS : H.puncture ∉ S) :
    Killed (fun a b : ({H.puncture}ᶜ : Set H.Surface) => φ a b) (Subtype.val ⁻¹' S) ↔
      Killed φ S := by
  classical
  refine ⟨fun ⟨u, hu⟩ => ?_, fun h => Killed.comap continuous_subtype_val
    (h.mono (image_preimage_subset _ _))⟩
  refine ⟨fun x => if hx : x ≠ H.puncture then u ⟨x, hx⟩ else 1, fun x hx => ?_⟩
  have hxp : x ≠ H.puncture := fun e => hS (e ▸ hx)
  have h := hu ⟨x, hxp⟩ hx
  rw [eventually_nhdsWithin_iff] at h
  rw [show 𝓝 (⟨x, hxp⟩ : ({H.puncture}ᶜ : Set H.Surface)) = comap Subtype.val (𝓝 x) from
    nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy hyS
  have hyp : y ≠ H.puncture := fun e => hS (e ▸ hyS)
  simp only [dif_pos hxp, dif_pos hyp]
  exact hy ⟨y, hyp⟩ rfl hyS

/-- The circles of a system lie off the puncture. -/
theorem AlphaSystem.puncture_notMem_range (A : AlphaSystem H) (i : Fin H.alphaCount) :
    H.puncture ∉ range (A.2.alpha i) := fun h =>
  A.puncture_notMem_circles (mem_iUnion.2 ⟨i, h⟩)

/-- A system has the lower body of `A'` when its circles and those of a system `A` with that body
kill each other and the values along its arcs are those along the arcs of `A`. -/
theorem HaveSameLower.of_values {A B A' : AlphaSystem H} (h : HaveSameLower A A')
    (hkA : ∀ i, Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' range (A.2.alpha j) : Set ({H.puncture}ᶜ : Set H.Surface)))
      (Subtype.val ⁻¹' range (B.2.alpha i)))
    (hkB : ∀ i, Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' range (B.2.alpha j) : Set ({H.puncture}ᶜ : Set H.Surface)))
      (Subtype.val ⁻¹' range (A.2.alpha i)))
    (hstart : ∀ q s, StartsBy B q s → StartsBy A q s)
    (hv : ∀ (G : Type) [Group G] (φ : H.Surface → H.Surface → G), IsLocalCocycle φ →
      (∀ i, Killed φ (range (A.2.alpha i))) → ∀ q s, |s| = 1 → ∀ ν μ : ℝ → G,
        Follows φ (arcRun A q s) ν → Follows φ (arcRun B q s) μ →
          ν 1 * (ν 0)⁻¹ = μ 1 * (μ 0)⁻¹) :
    HaveSameLower B A' := by
  refine ⟨fun i => (hkA i).trans fun j => h.1 j, fun j => (h.2.1 j).trans hkB, ?_⟩
  intro G _ φ hφ hB hA' q s s' hs hs' ν ν' hν hν'
  have hA : ∀ i, Killed φ (range (A.2.alpha i)) := fun i =>
    (killed_preimage_val_iff (A.puncture_notMem_range i)).1 <|
      hkB i G _ (isLocalCocycle_comap hφ continuous_subtype_val) fun j =>
        (killed_preimage_val_iff (B.puncture_notMem_range j)).2 (hB j)
  obtain ⟨μ, hμ⟩ := exists_follows_starConvex hφ (starConvex_univ (0 : ℝ))
    (f := fun t : (univ : Set ℝ) => arcRun A q s t)
    ((continuous_arcRun A q s).comp continuous_subtype_val)
  have hμ' := hμ.comp (f := fun t : ℝ => (⟨t, mem_univ t⟩ : (univ : Set ℝ))) (by fun_prop)
  rw [← hv G φ hφ hA q s hs.1 _ ν hμ' hν]
  exact h.2.2 G φ hφ hA hA' q s s' (hstart q s hs) hs' _ ν' hμ' hν'

end FloerTheory.BorderedUniqueness

end
