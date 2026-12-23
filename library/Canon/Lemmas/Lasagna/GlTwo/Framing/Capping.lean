/-
The linking numbers at the ends of a framed surface.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Separation

/-!
# Capped surfaces and their push-offs

The surface capped by flat cones and its push-off capped by lifted cones are cycles, so their
index vanishes.  The surfaces being apart from each other and from the cones, what remains is
the index of the cones of each collar: the signed sum over the ends of the linking numbers of the
boundary curves with their push-offs is zero.

## Main results

* `Lasagna.GlTwo.IsCapped.eventually_sum_linking_eq_zero`: the sum is zero.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

theorem HasBoundary.add {A A' : Current₂} {b b' : Current₁} (h : HasBoundary A b)
    (h' : HasBoundary A' b') : HasBoundary (A + A') (b + b') := by
  refine ⟨fun i j => ?_, fun g g' hg j => ?_⟩
  · simp only [Pi.add_apply, h.1 i j, h'.1 i j]
    abel
  · simp only [Pi.add_apply, add_apply, Finset.sum_add_distrib, h.2 g g' hg j, h'.2 g g' hg j]

theorem HasBoundary.smul {A : Current₂} {b : Current₁} (a : ℝ) (h : HasBoundary A b) :
    HasBoundary (a • A) (a • b) := by
  refine ⟨fun i j => ?_, fun g g' hg j => ?_⟩
  · simp only [Pi.smul_apply, h.1 i j]
    module
  · simp only [Pi.smul_apply, smul_apply, ← Finset.smul_sum, h.2 g g' hg j]

theorem HasBoundary.sum {α : Type*} (s : Finset α) {A : α → Current₂} {b : α → Current₁}
    (h : ∀ k, HasBoundary (A k) (b k)) : HasBoundary (∑ k ∈ s, A k) (∑ k ∈ s, b k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun i j => by rw [Finset.sum_empty]; exact (neg_zero (G := (R4 →ᵇ ℝ) →L[ℝ] ℝ)).symm,
      fun g g' _ j => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

theorem index_smul_left {δ : ℝ} (a : ℝ) (A B : Current₂) :
    index δ (a • A) B = a * index δ A B := by
  simp only [index, pairing, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

theorem index_smul_right {δ : ℝ} (a : ℝ) (A B : Current₂) :
    index δ A (a • B) = a * index δ A B := by
  have e : ∀ k l, conv ((a • B) k l) (uniformContinuous_kernel δ) =
      a • conv (B k l) (uniformContinuous_kernel δ) := fun k l =>
    BoundedContinuousFunction.ext fun z => rfl
  simp only [index, pairing, e, map_smul, smul_eq_mul]
  ring

theorem index_sum_left {δ : ℝ} {α : Type*} (s : Finset α) (A : α → Current₂) (B : Current₂) :
    index δ (∑ k ∈ s, A k) B = ∑ k ∈ s, index δ (A k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using index_smul_left (δ := δ) 0 (0 : Current₂) B
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, index_add_left, ih]

theorem index_sum_right {δ : ℝ} {α : Type*} (s : Finset α) (A : Current₂) (B : α → Current₂) :
    index δ A (∑ k ∈ s, B k) = ∑ k ∈ s, index δ A (B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using index_smul_right (δ := δ) 0 A (0 : Current₂)
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, index_add_right, ih]

/-- Currents on disjoint compact sets have index zero for small kernels. -/
theorem eventually_index_eq_zero {A B : Current₂} {P Q : Set R4} (hA : IsCarried₂ A P)
    (hB : IsCarried₂ B Q) (hP : IsCompact P) (hQ : IsCompact Q)
    (h : ∀ y ∈ P, ∀ z ∈ Q, y ≠ z) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), index δ A B = 0 := by
  rcases (P ×ˢ Q).eq_empty_or_nonempty with he | hne
  · refine Eventually.of_forall fun δ => index_eq_zero_of_separated hA hB fun y hy z hz => ?_
    exact absurd (he ▸ mk_mem_prod hy hz : (y, z) ∈ (∅ : Set (R4 × R4))) (notMem_empty _)
  obtain ⟨q, hq, hmin⟩ :=
    (hP.prod hQ).exists_isMinOn hne (f := fun q : R4 × R4 => dist q.1 q.2)
      continuous_dist.continuousOn
  filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 (h _ hq.1 _ hq.2))] with δ hδ
  exact index_eq_zero_of_separated hA hB fun y hy z hz =>
    hδ.2.le.trans (isMinOn_iff.1 hmin (y, z) ⟨hy, hz⟩)

/-- The points of a periodic square. -/
def squareRange (F : ℝ × ℝ → R4) : Set R4 := F '' (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi))

theorem IsSquare.isCompact_squareRange {F : ℝ × ℝ → R4} (h : IsSquare F) :
    IsCompact (squareRange F) :=
  (isCompact_Icc.prod isCompact_Icc).image h.contDiff.continuous

theorem IsSquare.isCarried_squareRange {F : ℝ × ℝ → R4} (h : IsSquare F) :
    IsCarried₂ (squareCurrent F) (squareRange F) :=
  isCarried_squareCurrent fun r hr θ => by
    obtain ⟨θ₀, hθ₀, e⟩ := exists_angle_eq h.periodic θ
    exact ⟨(r, θ₀), ⟨hr, hθ₀⟩, (e r).symm⟩

/-- A point of space off finitely many closed curves. -/
theorem exists_off_curves {m : ℕ} {x : Fin m → ℝ → Space3} (hc : ∀ k, Continuous (x k))
    (hp : ∀ k, Periodic (x k) (2 * Real.pi)) : ∃ c, ∀ k t, x k t ≠ c := by
  have hK : IsCompact (⋃ k, range (x k)) :=
    isCompact_iUnion fun k => (hp k).compact_of_continuous Real.two_pi_pos.ne' (hc k)
  obtain ⟨c, hc⟩ := (ne_univ_iff_exists_notMem _).1 hK.ne_univ
  exact ⟨c, fun k t e => hc (mem_iUnion.2 ⟨k, t, e⟩)⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {oS : Manifold.Orientation (𝓡∂ 2) S} {ι ν : S → R4} {E : Type} {m : ℕ} {p : Fin m → E}
  {Φ : E → R4 → R4} {η σ sgn : E → ℝ} {G : Fin m → ℝ → S} {x v : Fin m → ℝ → Space3}

namespace IsCapped

variable (hC : IsCapped oS ι ν p Φ η σ sgn G x v)
include hC

omit [T2Space S] [CompactSpace S] in
theorem contDiff_pushoff_loop (a : ℝ) (k : Fin m) :
    ContDiff ℝ ∞ fun t => pushoff ι ν a (G k t) := by
  have h1 : ContDiff ℝ ∞ fun t => ι (G k t) := by
    rw [funext fun t => (hC.apply_curve k t).symm]
    exact (hC.smooth_collar (p k)).comp_contDiff (contDiff_point4_zero (hC.smooth_curve k).1)
      fun t => hC.mem_slab_zero k _
  have h2 : ContDiff ℝ ∞ fun t => ν (G k t) := by
    rw [funext fun t => (hC.apply_field k t).symm]
    exact (((hC.smooth_collar (p k)).fderiv_of_isOpen (isOpen_slab _) (m := ∞)
      (by simp)).comp_contDiff
        (contDiff_point4_zero (hC.smooth_curve k).1) fun t => hC.mem_slab_zero k _).clm_apply
        (contDiff_point4_zero (hC.smooth_curve k).2)
  exact h1.add (h2.const_smul a)

omit [T2Space S] [CompactSpace S] in
theorem contDiff_pushedTop {a : ℝ} {k : Fin m}
    (h : ∀ t, pushoff ι ν a (G k t) ∈ Φ (p k) '' slab (η (p k))) :
    ContDiff ℝ ∞ fun t => pushedTop ι ν p Φ η G a k t :=
  (hC.isOpen_image (p k)).2.comp_contDiff (hC.contDiff_pushoff_loop a k) h

omit [T2Space S] [CompactSpace S] in
theorem periodic_pushedTop (a : ℝ) (k : Fin m) :
    Periodic (fun t => pushedTop ι ν p Φ η G a k t) (2 * Real.pi) := fun t => by
  simp only [pushedTop, hC.loops.periodic k t]

/-- **The signed linking numbers at the ends sum to zero.** -/
theorem eventually_sum_linking_eq_zero [DecidableEq E] :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∑ k, ∑ l, (if p k = p l then
      σ (p k) * (Knot.linkingIntegral (x k) (fun t => x l t + a • v l t) / (4 * Real.pi))
      else 0) = 0 := by
  obtain ⟨c, hc⟩ := exists_off_curves (fun k => (hC.smooth_curve k).1.continuous)
    fun k => (hC.periodic_curve k).1
  -- the cones of different collars are apart
  have hcones : ∀ k l, p k ≠ p l → ∀ᶠ a in 𝓝 (0 : ℝ),
      ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
        Φ (p k) (flatCone (-1 / 2) c (x k) y.1) ≠
          Φ (p l) (pushedCone ι ν p Φ η G c a l y.2) := by
    intro k l hkl
    refine ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun y _ => ?_
    obtain ⟨q, r, t⟩ := y
    have h1 : pushedCone ι ν p Φ η G c 0 l (r, t) = flatCone (-3 / 4) c (x l) (r, t) := by
      simp [pushedCone, liftedCone, flatCone, hC.pushedTop_zero, point4_zero]
    have hin : flatCone (-1 / 2) c (x k) q ∈ slab (η (p k)) :=
      flatCone_mem_slab (by norm_num) (by norm_num) (hC.pos _) c _ _
    have hin' : flatCone (-3 / 4) c (x l) (r, t) ∈ slab (η (p l)) :=
      flatCone_mem_slab (by norm_num) (by norm_num) (hC.pos _) c _ _
    have hr : Continuous fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => z.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hT : ContinuousAt (fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => pushedTop ι ν p Φ η G z.1 l z.2.2.2)
        (0, q, r, t) :=
      ContinuousAt.comp' (g := fun z : ℝ × ℝ => pushedTop ι ν p Φ η G z.1 l z.2)
        (f := fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.2.2)) (hC.continuousAt_pushedTop l t)
        (continuous_fst.prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
    have hl := (contDiff_lift.continuous.comp hr).continuousAt (x := (0, q, r, t))
    have hcone : ContinuousAt (fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ =>
        pushedCone ι ν p Φ η G c z.1 l z.2.2) (0, q, r, t) :=
      (contDiff_point4 (n := 0)).continuous.continuousAt.comp'
        (((continuousAt_const.mul (continuousAt_const.sub hl)).add
          (hl.mul ((continuous_coord 0).continuousAt.comp' hT))).prodMk
        (continuousAt_const.add ((contDiff_spread.continuous.comp hr).continuousAt.smul
          ((spatial.continuous.continuousAt.comp' hT).sub continuousAt_const))))
    have hΦl : ContinuousAt (Φ (p l)) (pushedCone ι ν p Φ η G c 0 l (r, t)) := by
      rw [h1]
      exact (hC.smooth_collar _).continuousOn.continuousAt ((isOpen_slab _).mem_nhds hin')
    have hflat : Continuous (flatCone (-1 / 2) c (x k)) :=
      (contDiff_flatCone (n := 1) (-1 / 2) c ((hC.smooth_curve k).1.of_le (by simp))).continuous
    have hΦk : ContinuousAt (Φ (p k)) (flatCone (-1 / 2) c (x k) q) :=
      (hC.smooth_collar (p k)).continuousOn.continuousAt ((isOpen_slab _).mem_nhds hin)
    have c1 : ContinuousAt (fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ =>
        Φ (p k) (flatCone (-1 / 2) c (x k) z.2.1)) (0, q, r, t) :=
      ContinuousAt.comp' (g := Φ (p k))
        (f := fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => flatCone (-1 / 2) c (x k) z.2.1) hΦk
        (hflat.comp (continuous_fst.comp continuous_snd)).continuousAt
    refine ((c1.sub (ContinuousAt.comp' (g := Φ (p l)) hΦl hcone)).eventually_ne
      (?_ : _ ≠ (0 : R4))).mono fun _ h e => h (sub_eq_zero.2 e)
    simp only [Pi.sub_apply, sub_ne_zero, h1]
    have hh : ∀ h : ℝ, -1 < h → h ≤ 0 → ∀ r : ℝ, h * (1 - lift r) ∈ Ioc (-1 : ℝ) 0 :=
      fun h h1 h2 r => by
        have := lift_mem_Icc r
        constructor <;> nlinarith [this.1, this.2]
    exact hC.disjoint k l hkl _ (hh _ (by norm_num) (by norm_num) q.1)
      _ (hh _ (by norm_num) (by norm_num) r) _ _
  -- everything that is needed of the parameter
  have hall : ∀ᶠ a in 𝓝 (0 : ℝ), (∀ k t, pushoff ι ν a (G k t) ∈ Φ (p k) '' slab (η (p k)) ∧
      |pushedTop ι ν p Φ η G a k t 0| < min (η (p k)) (1 / 4) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        (1 - u) • spatial (pushedTop ι ν p Φ η G a k t) + u • (x k t + a • v k t) ≠ c) ∧
      (a ≠ 0 → ∀ s s', ι s ≠ pushoff ι ν a s') ∧
      (∀ k, a ≠ 0 → ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
        ι s ≠ Φ (p k) (pushedCone ι ν p Φ η G c a k (r, t))) ∧
      (∀ k, a ≠ 0 → ∀ s, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
        pushoff ι ν a s ≠ Φ (p k) (flatCone (-1 / 2) c (x k) (r, t))) ∧
      (∀ k l, p k = p l → a ≠ 0 → ∀ s t, ∀ u ∈ Icc (0 : ℝ) 1,
        x k s ≠ (1 - u) • spatial (pushedTop ι ν p Φ η G a l t) + u • (x l t + a • v l t)) ∧
      ∀ k l, p k ≠ p l → ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)),
        Φ (p k) (flatCone (-1 / 2) c (x k) y.1) ≠
          Φ (p l) (pushedCone ι ν p Φ η G c a l y.2) := by
    refine (eventually_all.2 fun k => hC.eventually_top k (hc k)).and
      ((eventually_pushoff_ne hC.smooth hC.injective hC.smooth_field hC.immersion
        hC.transverse).and
      ((eventually_all.2 fun k => hC.eventually_surface_ne k).and
      ((eventually_all.2 fun k => hC.eventually_pushoff_ne_cone k).and
      ((eventually_all.2 fun k => eventually_all.2 fun l => ?_).and
        (eventually_all.2 fun k => eventually_all.2 fun l => ?_)))))
    · by_cases h : p k = p l
      · exact (hC.eventually_segment_ne k l h).mono fun _ ha _ => ha
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : p k = p l
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (hcones k l h).mono fun _ ha _ => ha
  filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin]
    with a ⟨htop, hA, hB, hB', hE, hD⟩ ha
  have ha0 : a ≠ 0 := ne_of_gt ha
  set P := fun k => fun q => Φ (p k) (flatCone (-1 / 2) c (x k) q)
  set Q := fun k => fun q => Φ (p k) (pushedCone ι ν p Φ η G c a k q)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have htopd : ∀ k, ContDiff ℝ 2 (fun t => pushedTop ι ν p Φ η G a k t 0) ∧
      ContDiff ℝ 2 (fun t => spatial (pushedTop ι ν p Φ η G a k t)) := fun k => by
    have h := (hC.contDiff_pushedTop fun t => (htop k t).1).of_le h2
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp h, spatial.contDiff.comp h⟩
  have hflat : ∀ k, IsSquare (flatCone (-1 / 2) c (x k)) := fun k =>
    isSquare_flatCone _ c ((hC.smooth_curve k).1.of_le h2) (hC.periodic_curve k).1
  have hlift : ∀ k, IsSquare (pushedCone ι ν p Φ η G c a k) := fun k =>
    isSquare_liftedCone _ c (htopd k).1 (htopd k).2
      (fun t => congrArg (fun z : R4 => z 0) (hC.periodic_pushedTop a k t))
      fun t => congrArg spatial (hC.periodic_pushedTop a k t)
  have hflatU : ∀ k q, flatCone (-1 / 2) c (x k) q ∈ slab (η (p k)) := fun k q =>
    flatCone_mem_slab (by norm_num) (by norm_num) (hC.pos _) c _ _
  have hliftU : ∀ k q, pushedCone ι ν p Φ η G c a k q ∈ slab (η (p k)) := fun k q =>
    liftedCone_mem_slab (by norm_num) (by norm_num) c _ _
      ((htop k q.2).2.1.trans_le (min_le_min le_rfl (by norm_num)))
  have hPs : ∀ k, IsSquare (P k) := fun k =>
    ⟨((hC.smooth_collar (p k)).of_le h2).comp_contDiff (hflat k).contDiff (hflatU k),
      fun r θ => congrArg (Φ (p k)) ((hflat k).periodic r θ)⟩
  have hQs : ∀ k, IsSquare (Q k) := fun k =>
    ⟨((hC.smooth_collar (p k)).of_le h2).comp_contDiff (hlift k).contDiff (hliftU k),
      fun r θ => congrArg (Φ (p k)) ((hlift k).periodic r θ)⟩
  have hPb : ∀ k, HasBoundary (squareCurrent (P k)) (loopCurrent fun t => ι (G k t)) := fun k => by
    have e1 : (fun θ => P k (1, θ)) = fun t => ι (G k t) := funext fun t => by
      simp only [P, flatCone_one, hC.apply_curve]
    have e0 : (fun θ => P k (0, θ)) = fun _ => Φ (p k) (point4 (-1 / 2) c) := funext fun t => by
      simp only [P, flatCone_zero]
    have h := (hPs k).hasBoundary
    rw [squareEdges, e1, e0, loopCurrent_const] at h
    convert h using 1
    funext j
    ext g
    simp
  have hQb : ∀ k, HasBoundary (squareCurrent (Q k))
      (loopCurrent fun t => pushoff ι ν a (G k t)) := fun k => by
    have e1 : (fun θ => Q k (1, θ)) = fun t => pushoff ι ν a (G k t) := funext fun t => by
      simp only [Q, pushedCone, liftedCone_one, point4_spatial]
      exact invFunOn_eq (htop k t).1
    have e0 : (fun θ => Q k (0, θ)) = fun _ => Φ (p k) (point4 (-3 / 4) c) := funext fun t => by
      simp only [Q, pushedCone, liftedCone_zero]
    have h := (hQs k).hasBoundary
    rw [squareEdges, e1, e0, loopCurrent_const] at h
    convert h using 1
    funext j
    ext g
    simp
  have hFa := contMDiff_pushoff hC.smooth hC.smooth_field a
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hA₀ := hasBoundary_surfaceCurrent oS hC.smooth hC.loops fun k => by
    simpa only [pushoff_zero] using (hC.contDiff_pushoff_loop 0 k).of_le h1le
  have hA₁ := hasBoundary_surfaceCurrent oS hFa hC.loops fun k =>
    (hC.contDiff_pushoff_loop a k).of_le h1le
  have hcycle : ∀ (A : Current₂) (R : Fin m → Current₂) (b : Fin m → Current₁),
      HasBoundary A (∑ k, sgn (p k) • b k) → (∀ k, HasBoundary (R k) (b k)) →
      HasBoundary (A + (-1 : ℝ) • ∑ k, sgn (p k) • R k) 0 := by
    intro A R b hA hR
    have h := hA.add ((HasBoundary.sum Finset.univ fun k => (hR k).smul (sgn (p k))).smul (-1))
    rwa [show (∑ k, sgn (p k) • b k) + (-1 : ℝ) • ∑ k, sgn (p k) • b k = 0 by module] at h
  have h0 := hcycle _ _ _ hA₀ hPb
  have h1 := hcycle _ _ _ hA₁ hQb
  -- choose a small kernel
  have hιc : IsCompact (range ι) := isCompact_range hC.smooth.continuous
  have hFc : IsCompact (range (pushoff ι ν a)) := isCompact_range hFa.continuous
  have e00 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      index δ (surfaceCurrent oS ι) (surfaceCurrent oS (pushoff ι ν a)) = 0 :=
    eventually_index_eq_zero (isCarried_surfaceCurrent oS _) (isCarried_surfaceCurrent oS _) hιc hFc
      (by rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩; exact hA ha0 s s')
  have e01 : ∀ l, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      index δ (surfaceCurrent oS ι) (squareCurrent (Q l)) = 0 := fun l =>
    eventually_index_eq_zero (isCarried_surfaceCurrent oS _) (hQs l).isCarried_squareRange hιc
      (hQs l).isCompact_squareRange
      (by rintro _ ⟨s, rfl⟩ _ ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩; exact hB l ha0 s r hr t)
  have e10 : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      index δ (squareCurrent (P k)) (surfaceCurrent oS (pushoff ι ν a)) = 0 := fun k =>
    eventually_index_eq_zero (hPs k).isCarried_squareRange (isCarried_surfaceCurrent oS _)
      (hPs k).isCompact_squareRange hFc
      (by rintro _ ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩ _ ⟨s, rfl⟩; exact (hB' k ha0 s r hr t).symm)
  have e11 : ∀ k l, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      index δ (squareCurrent (P k)) (squareCurrent (Q l)) = if p k = p l then
        σ (p k) * (Knot.linkingIntegral (x k) (fun t => x l t + a • v l t) / (4 * Real.pi))
      else 0 := by
    intro k l
    by_cases hkl : p k = p l
    swap
    · simp only [if_neg hkl]
      refine eventually_index_eq_zero (hPs k).isCarried_squareRange (hQs l).isCarried_squareRange
        (hPs k).isCompact_squareRange (hQs l).isCompact_squareRange ?_
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
      exact hD k l hkl (q, q') ⟨hq, hq'⟩
    simp only [if_pos hkl]
    have hk4 : ∀ t, |pushedTop ι ν p Φ η G a l t 0| < 1 / 4 := fun t =>
      (htop l t).2.1.trans_le (min_le_right _ _)
    have hsp : ∀ t, spatial (pushedTop ι ν p Φ η G a l t) ≠ c := fun t => by
      simpa using (htop l t).2.2 0 (left_mem_Icc.2 zero_le_one)
    have hap : EdgesApart (flatCone (-1 / 2) c (x k)) (pushedCone ι ν p Φ η G c a l) :=
      edgesApart_liftedCone (fun s t => by
        simpa using hE k l hkl ha0 s t 0 (left_mem_Icc.2 zero_le_one)) hsp hk4
    have hline : ContDiff ℝ 2 fun t => x l t + a • v l t :=
      ((hC.smooth_curve l).1.of_le h2).add (((hC.smooth_curve l).2.of_le h2).const_smul a)
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_index_map_eq (hflat k) (hlift l) hap (isOpen_slab (η (p k)))
      (convex_slab _) (hflatU k) (fun q => hkl ▸ hliftU l q)
      ((hC.smooth_collar (p k)).of_le h2) (hC.injective_collar _) (hC.sign_collar _) (hC.det_pos _)
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_index_liftedCone_eq (c := c)
      ((hC.smooth_curve k).1.of_le h2) (htopd l).2 hline (htopd l).1 (hC.periodic_curve k).1
      (fun t => congrArg spatial (hC.periodic_pushedTop a l t))
      (fun t => by simp only [(hC.periodic_curve l).1 t, (hC.periodic_curve l).2 t])
      (fun t => congrArg (fun z : R4 => z 0) (hC.periodic_pushedTop a l t)) hk4
      fun u hu s t => ⟨hE k l hkl ha0 s t u hu, (htop l t).2.2 u hu⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₁, Ioo_mem_nhdsGT hδ₂] with δ hd1 hd2
    have e : Q l = fun q => Φ (p k) (pushedCone ι ν p Φ η G c a l q) := by rw [hkl]
    rw [e, h₁ δ hd1.2]
    exact congrArg (σ (p k) * ·) (h₂ δ hd2.1 hd2.2)
  obtain ⟨δ, d00, d01, d10, d11⟩ := (e00.and ((eventually_all.2 e01).and
    ((eventually_all.2 e10).and (eventually_all.2 fun k => eventually_all.2 (e11 k))))).exists
  have hz := index_eq_zero_of_cycles (δ := δ) h0 h1
  simp only [index_add_left, index_add_right, index_smul_left, index_smul_right, index_sum_left,
    index_sum_right, d00, d01, d10, d11, mul_zero, Finset.sum_const_zero, zero_add, add_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
    ((by rw [Finset.sum_comm]; simpa [Finset.mul_sum] using hz) :
      ∑ k, ∑ l, sgn (p l) * (sgn (p k) * if p k = p l then
        σ (p k) * (Knot.linkingIntegral (x k) (fun t => x l t + a • v l t) / (4 * Real.pi))
      else 0) = 0)
  by_cases hkl : p k = p l
  · simp only [← hkl, ← mul_assoc]
    rcases hC.loops.sign_cases k with h | h <;> simp [h]
  · simp [if_neg hkl]

end IsCapped

end Lasagna.GlTwo

end
