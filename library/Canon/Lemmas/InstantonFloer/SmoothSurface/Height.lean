/-
Smooth heights near the surface of a collar.
-/
import Canon.Lemmas.InstantonFloer.SmoothSurface.AxisChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Heights near the surface of a collar

A closed set of a closed 3-manifold consists of lines in a topological collar of a surface, and it
is a smooth curve near the surface.  Then the collar has a smooth height: it separates the two ends
of the collar, and on each line of the curve it takes every small value once, with nonzero
derivative.

## Main results

* `InstantonFloer.exists_crossingCoordinate`: the height near a crossing.
* `InstantonFloer.exists_height`: the height.
-/

open Function Manifold Set Topology
open scoped ContDiff

namespace InstantonFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {S : Type} [TopologicalSpace S] {F : Finset S} {c : S × ℝ → Y} {K : Set Y}
  {φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))}

/-- The first basis vector. -/
private noncomputable abbrev e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- A point of the curve is a point of the axis. -/
private theorem eq_smul (hφ : IsAxisChart K φ) {y : Y} (hy : y ∈ φ.source) (hyK : y ∈ K) :
    φ y = φ y 0 • e₀ := by
  have h1 := (hφ.2 y hy).1 hyK
  ext i
  fin_cases i <;> simp [h1]

/-- Where a line of a collar lies in a curve, the coordinate of the curve is monotone along it. -/
private theorem exists_monotone [T1Space S] (hc : IsOpenEmbedding c)
    (hK : c ⁻¹' K = (F : Set S) ×ˢ univ) (hφ : IsAxisChart K φ) {x : S} (hx : x ∈ F)
    (hxφ : c (x, 0) ∈ φ.source) {s₀ : ℝ} (hs₀ : φ (c (x, 0)) = s₀ • e₀) :
    ∃ r σ : ℝ, 0 < r ∧ σ ^ 2 = 1 ∧ ∀ s ∈ Ioo (s₀ - r) (s₀ + r), s • e₀ ∈ φ.target ∧
      ∃ t ∈ Ioo (-1 : ℝ) 1, φ.symm (s • e₀) = c (x, t) ∧ (0 < t ↔ 0 < σ * (s - s₀)) ∧
        (t < 0 ↔ σ * (s - s₀) < 0) := by
  classical
  let κ (s : ℝ) : Y := φ.symm (s • e₀)
  have hκ0 : κ s₀ = c (x, 0) := by simp only [κ, ← hs₀, φ.left_inv hxφ]
  have hv : Continuous fun s : ℝ => s • e₀ := by fun_prop
  have hs₀t : s₀ • e₀ ∈ φ.target := hs₀ ▸ φ.map_source hxφ
  have hO : c '' (((F.erase x : Finset S) : Set S)ᶜ ×ˢ Ioo (-1) 1) ∈ 𝓝 (κ s₀) :=
    (hc.isOpenMap _ ((F.erase x).finite_toSet.isClosed.isOpen_compl.prod isOpen_Ioo)).mem_nhds
      (hκ0 ▸ ⟨_, ⟨by simp, by simp⟩, rfl⟩)
  obtain ⟨r, hr, hrO⟩ := Metric.eventually_nhds_iff_ball.1
    ((hv.continuousAt.eventually (φ.open_target.mem_nhds hs₀t)).and
      ((ContinuousAt.comp (f := fun s : ℝ => s • e₀) (φ.continuousAt_symm hs₀t)
        hv.continuousAt).eventually hO))
  rw [Real.ball_eq_Ioo] at hrO
  have hI : ∀ s ∈ Ioo (s₀ - r) (s₀ + r), ∃ t ∈ Ioo (-1 : ℝ) 1, κ s = c (x, t) := fun s hs => by
    obtain ⟨h1, ⟨y, t⟩, ⟨hy, ht⟩, hyt⟩ := hrO s hs
    have hyF : y ∈ F := by
      have h2 : (y, t) ∈ c ⁻¹' K := by
        rw [mem_preimage, hyt]
        exact (hφ.2 _ (φ.map_target h1)).2 (by simp [φ.right_inv h1])
      rw [hK] at h2
      exact h2.1
    obtain rfl : y = x := by
      by_contra h
      exact hy (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hyF⟩))
    exact ⟨t, ht, hyt.symm⟩
  have hinj : InjOn κ (Ioo (s₀ - r) (s₀ + r)) := fun s hs t ht h => by
    simpa using congrArg (· 0) (φ.symm.injOn (hrO s hs).1 (hrO t ht).1 h)
  choose! η hη hκη using hI
  have hcx : IsEmbedding fun t : ℝ => c (x, t) := hc.isEmbedding.comp (isEmbedding_prodMkRight x)
  have hs₀I : s₀ ∈ Ioo (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have hη0 : η s₀ = 0 := hcx.injective ((hκη s₀ hs₀I).symm.trans hκ0)
  have hηc : ContinuousOn η (Ioo (s₀ - r) (s₀ + r)) := hcx.isInducing.continuousOn_iff.2
    ((φ.continuousOn_symm.comp hv.continuousOn fun s hs => (hrO s hs).1).congr
      fun s hs => (hκη s hs).symm)
  have hηi : InjOn η (Ioo (s₀ - r) (s₀ + r)) := fun s hs t ht h => hinj hs ht (by
    rw [hκη s hs, hκη t ht, h])
  rcases hηc.strictMonoOn_of_injOn_Ioo (by linarith) hηi with hm | hm
  · refine ⟨r, 1, hr, by norm_num, fun s hs => ⟨(hrO s hs).1, η s, hη s hs, hκη s hs, ?_, ?_⟩⟩
    · rw [one_mul, sub_pos, ← hm.lt_iff_lt hs₀I hs, hη0]
    · rw [one_mul, sub_neg, ← hm.lt_iff_lt hs hs₀I, hη0]
  · refine ⟨r, -1, hr, by norm_num, fun s hs => ⟨(hrO s hs).1, η s, hη s hs, hκη s hs, ?_, ?_⟩⟩
    · rw [neg_one_mul, neg_pos, sub_neg, ← hm.lt_iff_gt hs₀I hs, hη0]
    · rw [neg_one_mul, neg_lt_zero, sub_pos, ← hm.lt_iff_gt hs hs₀I, hη0]

variable [IsManifold (𝓡 3) ∞ Y]

/-- **The coordinate at a crossing.**  Near a point in which the surface of a collar meets a curve
there is a smooth function that is negative below and positive above the surface along the curve,
and is there a parameter of the curve. -/
theorem exists_crossingCoordinate [T1Space S] (hc : IsOpenEmbedding c)
    (hK : c ⁻¹' K = (F : Set S) ×ˢ univ) (hφ : IsAxisChart K φ) {x : S} (hx : x ∈ F)
    (hxφ : c (x, 0) ∈ φ.source) :
    ∃ (D : Set Y) (l : Y → ℝ), IsOpen D ∧ c (x, 0) ∈ D ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ l D ∧
      (∀ y ∈ D ∩ K, ∃ t ∈ Ioo (-1 : ℝ) 1, y = c (x, t) ∧ (0 < t ↔ 0 < l y) ∧ (t < 0 ↔ l y < 0)) ∧
      InjOn l (D ∩ K) ∧ (∀ N ∈ 𝓝 (c (x, 0)), ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ y ∈ N ∩ K, l y = θ) ∧
      ∀ γ : ℝ → Y, IsImmersion 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ → (∀ t, γ t ∈ K) → ∀ t, γ t ∈ D →
        ∃ σ : ℝ, σ ≠ 0 ∧ HasDerivAt (fun t => l (γ t)) σ t := by
  have hxK : c (x, 0) ∈ K := by
    have h1 : (x, (0 : ℝ)) ∈ c ⁻¹' K := hK ▸ ⟨hx, mem_univ _⟩
    exact h1
  obtain ⟨r, σ, hr, hσ, h⟩ := exists_monotone hc hK hφ hx hxφ (eq_smul hφ hxφ hxK)
  set s₀ := φ (c (x, 0)) 0
  have hσ0 : σ ≠ 0 := fun h0 => by norm_num [h0] at hσ
  have hp : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hD : ∀ y ∈ φ.source ∩ φ ⁻¹' {q | q 0 ∈ Ioo (s₀ - r) (s₀ + r)}, y ∈ K →
      y = φ.symm (φ y 0 • e₀) := fun y hy hyK => by rw [← eq_smul hφ hy.1 hyK, φ.left_inv hy.1]
  refine ⟨φ.source ∩ φ ⁻¹' {q | q 0 ∈ Ioo (s₀ - r) (s₀ + r)}, fun y => σ * (φ y 0 - s₀),
    φ.isOpen_inter_preimage (isOpen_Ioo.preimage hp), ⟨hxφ, by simp [s₀, hr]⟩, ?_, fun y hy => ?_,
    fun y hy y' hy' h1 => ?_, fun N hN => ?_, fun γ hγ hγK t ht => ?_⟩
  · exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hφ.1).mono inter_subset_left))
  · obtain ⟨-, t, ht, h1⟩ := h _ hy.1.2
    exact ⟨t, ht, (hD y hy.1 hy.2).trans h1.1, h1.2⟩
  · rw [hD y hy.1 hy.2, hD y' hy'.1 hy'.2, sub_left_injective (mul_left_cancel₀ hσ0 h1)]
  · have h1 : Continuous fun θ : ℝ => s₀ + σ * θ := by fun_prop
    have h2 : Continuous fun θ : ℝ => (s₀ + σ * θ) • e₀ := by fun_prop
    have h3 : (s₀ + σ * 0) • e₀ = φ (c (x, 0)) := by
      rw [mul_zero, add_zero, ← eq_smul hφ hxφ hxK]
    filter_upwards [h1.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show s₀ + σ * 0 ∈ Ioo (s₀ - r) (s₀ + r) by simp [hr])),
      (ContinuousAt.comp (f := fun θ : ℝ => (s₀ + σ * θ) • e₀) (x := 0)
        (φ.continuousAt_symm (h3 ▸ φ.map_source hxφ)) h2.continuousAt).eventually (show N ∈ _ by
          rwa [comp_apply, h3, φ.left_inv hxφ])] with θ h4 h5
    have h6 := (h _ h4).1
    exact ⟨_, ⟨h5, (hφ.2 _ (φ.map_target h6)).2 (by simp [φ.right_inv h6])⟩, by
      simp [φ.right_inv h6, ← mul_assoc, ← sq, hσ]⟩
  · obtain ⟨τ, hτ, h1⟩ := hφ.exists_hasDerivAt ht.1 (hγ.contMDiff.mdifferentiableAt (by simp))
      (hγ.injective_mfderiv (by simp) t) (.of_forall hγK)
    exact ⟨σ * τ, mul_ne_zero hσ0 hτ, (h1.sub_const s₀).const_mul σ⟩

variable [T2Space Y] [CompactSpace Y]

/-- **The height in a collar.**  A smooth function is at most `-1` at the lower end of the collar
and at least `1` at the upper one.  In the collar it takes each small value in as many points of the
curve as there are lines, with nonzero derivative along the curve. -/
theorem exists_height [CompactSpace S] [T2Space S] (hc : IsOpenEmbedding c) (hKc : IsClosed K)
    (hK : c ⁻¹' K = (F : Set S) ×ˢ univ)
    (hφ : ∀ x ∈ F, ∃ φ, IsAxisChart K φ ∧ c (x, 0) ∈ φ.source) :
    ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, 1 ≤ g (c (x, 1)) ∧ g (c (x, -1)) ≤ -1) ∧
      ∀ᶠ θ in 𝓝 (0 : ℝ),
        {y ∈ K | g y = θ ∧ y ∈ c '' (univ ×ˢ Icc (-1) 1)}.encard = F.card ∧
          ∀ γ : ℝ → Y, IsImmersion 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ → (∀ t, γ t ∈ K) → ∀ t,
            γ t ∈ c '' (univ ×ˢ Icc (-1) 1) → g (γ t) = θ →
              ∃ σ : ℝ, σ ≠ 0 ∧ HasDerivAt (fun t => g (γ t)) σ t := by
  classical
  choose! D l hD hxD hl hDK hli hln hld using fun x (hx : x ∈ F) =>
    (hφ x hx).elim fun φ h => exists_crossingCoordinate hc hK h.1 hx h.2
  set O : Set Y := c '' (univ ×ˢ Ioo (-1) 1)
  have hO : IsOpen O := hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  set C : Set Y := c '' (univ ×ˢ Icc (-1) 1)
  have hC : IsCompact C := (isCompact_univ.prod isCompact_Icc).image hc.continuous
  let z : S → Y := fun x => c (x, 0)
  have hz : Injective z := fun x y h => congrArg Prod.fst (hc.injective h)
  obtain ⟨A, hA, hAd⟩ := (F.finite_toSet.image z).t2_separation
  have hEo : ∀ x ∈ F, IsOpen (D x ∩ A (z x) ∩ O) := fun x hx =>
    ((hD x hx).inter (hA _).2).inter hO
  have hE : ∀ x ∈ F, D x ∩ A (z x) ∩ O ∈ 𝓝 (z x) := fun x hx => (hEo x hx).mem_nhds
    ⟨⟨hxD x hx, (hA _).1⟩, ⟨(x, 0), ⟨mem_univ _, by simp⟩, rfl⟩⟩
  choose! N hN hNc hNE using fun x (hx : x ∈ F) => exists_mem_nhds_isClosed_subset (hE x hx)
  have hNd : ∀ x ∈ F, ∀ y ∈ D x ∩ A (z x) ∩ O, ∀ x' ∈ F, y ∈ N x' → x' = x :=
    fun x hx y hy x' hx' hy' => by
      by_contra hne
      exact disjoint_left.1 (hAd ⟨x', hx', rfl⟩ ⟨x, hx, rfl⟩ (hz.ne hne)) (hNE x' hx' hy').1.2
        hy.1.2
  -- a point of the curve on the surface is one of the given points
  have hF : ∀ q : S × ℝ, c q ∈ K → q.1 ∈ F := fun q hq => by
    have h1 : q ∈ c ⁻¹' K := hq
    rw [hK] at h1
    exact h1.1
  let T : Y → Set ℝ := fun y => {v | (∀ q : S × ℝ, c q = y → (q.2 = 1 → v ∈ Ici (1 : ℝ)) ∧
    (q.2 = -1 → v ∈ Iic (-1 : ℝ)) ∧ (y ∈ K → |q.2| ≤ 1 →
      (0 < q.2 → v ∈ Ioi (0 : ℝ)) ∧ (q.2 < 0 → v ∈ Iio (0 : ℝ)))) ∧ ∀ x ∈ F, y ∈ N x → v = l x y}
  obtain ⟨g, hg⟩ : ∃ g : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯, ∀ y, g y ∈ T y := by
    refine exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞)) (F := ℝ)
      (fun y v hv w hw a b ha hb hab => ⟨fun q hq => ?_, fun x hx hy => by
        rw [hv.2 x hx hy, hw.2 x hx hy, ← add_smul, hab, one_smul]⟩) fun y => ?_
    · obtain ⟨h1, h2, h3⟩ := hv.1 q hq
      obtain ⟨h4, h5, h6⟩ := hw.1 q hq
      exact ⟨fun h => convex_Ici _ (h1 h) (h4 h) ha hb hab,
        fun h => convex_Iic _ (h2 h) (h5 h) ha hb hab, fun h h' =>
          ⟨fun h0 => convex_Ioi _ ((h3 h h').1 h0) ((h6 h h').1 h0) ha hb hab,
            fun h0 => convex_Iio _ ((h3 h h').2 h0) ((h6 h h').2 h0) ha hb hab⟩⟩
    · by_cases hyN : ∃ x ∈ F, y ∈ N x
      · obtain ⟨x, hx, hy⟩ := hyN
        refine ⟨_, (hEo x hx).mem_nhds (hNE x hx hy), l x,
          (hl x hx).mono fun y hy => hy.1.1, fun w hw => ⟨fun q hq => ?_, fun x' hx' hw' => by
            rw [hNd x hx w hw x' hx' hw']⟩⟩
        obtain ⟨q', hq', rfl⟩ := hw.2
        obtain rfl := hc.injective hq
        refine ⟨fun h => absurd h hq'.2.2.ne, fun h => absurd h hq'.2.1.ne', fun h _ => ?_⟩
        obtain ⟨t, ht, h1, h2, h3⟩ := hDK x hx _ ⟨hw.1.1, h⟩
        obtain rfl := hc.injective h1
        exact ⟨h2.1, h3.1⟩
      · have h1 : ∀ᶠ w in 𝓝 y, ∀ x ∈ F, w ∉ N x := (Filter.eventually_all_finset F).2 fun x hx =>
          (hNc x hx).isOpen_compl.mem_nhds fun hy => hyN ⟨x, hx, hy⟩
        suffices h : ∃ v : ℝ, ∀ᶠ w in 𝓝 y, v ∈ T w from
          ⟨_, h.choose_spec, fun _ => h.choose, contMDiffOn_const, fun _ => id⟩
        by_cases hy : y ∈ C
        · obtain ⟨q₀, hq₀, rfl⟩ := hy
          rcases lt_trichotomy q₀.2 0 with h0 | h0 | h0
          · refine ⟨-1, ?_⟩
            filter_upwards [h1, hc.isOpenMap.image_mem_nhds
              ((isOpen_Iio.preimage continuous_snd).mem_nhds h0)] with w hw hw0
            obtain ⟨q', hq', rfl⟩ := hw0
            refine ⟨fun q hq => ?_, fun x hx h => absurd h (hw x hx)⟩
            obtain rfl := hc.injective hq
            have h2 : q.2 < 0 := hq'
            exact ⟨fun h => by linarith, fun _ => mem_Iic.2 le_rfl, fun _ _ =>
              ⟨fun h => by linarith, fun _ => mem_Iio.2 neg_one_lt_zero⟩⟩
          · refine ⟨0, ?_⟩
            have h2 : c q₀ ∉ K := fun h => hyN ⟨q₀.1, hF _ h, by
              have := mem_of_mem_nhds (hN q₀.1 (hF _ h))
              rwa [show z q₀.1 = c q₀ from congrArg c (Prod.ext rfl h0.symm)] at this⟩
            filter_upwards [h1, hKc.isOpen_compl.mem_nhds h2,
              hO.mem_nhds ⟨q₀, ⟨mem_univ _, by simp [h0]⟩, rfl⟩] with w hw hwK hwO
            obtain ⟨q', hq', rfl⟩ := hwO
            refine ⟨fun q hq => ?_, fun x hx h => absurd h (hw x hx)⟩
            obtain rfl := hc.injective hq
            exact ⟨fun h => absurd h hq'.2.2.ne, fun h => absurd h hq'.2.1.ne',
              fun h => absurd h hwK⟩
          · refine ⟨1, ?_⟩
            filter_upwards [h1, hc.isOpenMap.image_mem_nhds
              ((isOpen_Ioi.preimage continuous_snd).mem_nhds h0)] with w hw hw0
            obtain ⟨q', hq', rfl⟩ := hw0
            refine ⟨fun q hq => ?_, fun x hx h => absurd h (hw x hx)⟩
            obtain rfl := hc.injective hq
            have h2 : 0 < q.2 := hq'
            exact ⟨fun _ => mem_Ici.2 le_rfl, fun h => by linarith, fun _ _ =>
              ⟨fun _ => mem_Ioi.2 one_pos, fun h => by linarith⟩⟩
        · refine ⟨0, ?_⟩
          filter_upwards [h1, hC.isClosed.isOpen_compl.mem_nhds hy] with w hw hwC
          refine ⟨?_, fun x hx h => absurd h (hw x hx)⟩
          rintro q rfl
          have h2 : ¬|q.2| ≤ 1 := fun h => hwC ⟨q, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩
          exact ⟨fun h => absurd (by simp [h]) h2, fun h => absurd (by simp [h]) h2,
            fun _ h => absurd h h2⟩
  refine ⟨g, g.contMDiff, fun x =>
    ⟨((hg _).1 (x, 1) rfl).1 rfl, ((hg _).1 (x, -1) rfl).2.1 rfl⟩, ?_⟩
  -- away from the crossings the function has no small values on the curve
  have hM : IsCompact ((K ∩ C) \ ⋃ x ∈ F, interior (N x)) :=
    (hC.inter_left hKc).diff (isOpen_biUnion fun _ _ => isOpen_interior)
  have hM0 : (0 : ℝ) ∉ g '' ((K ∩ C) \ ⋃ x ∈ F, interior (N x)) := by
    rintro ⟨_, ⟨⟨hyK, q, hq, rfl⟩, hyN⟩, h0⟩
    obtain ⟨h1, h2⟩ := ((hg _).1 q rfl).2.2 hyK (abs_le.2 hq.2)
    rcases lt_trichotomy q.2 0 with h3 | h3 | h3
    · exact (h2 h3).ne h0
    · refine hyN (mem_biUnion (hF q hyK) (mem_interior_iff_mem_nhds.2 ?_))
      have := hN q.1 (hF q hyK)
      rwa [show z q.1 = c q from congrArg c (Prod.ext rfl h3.symm)] at this
    · exact (h1 h3).ne' h0
  filter_upwards [(hM.image g.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hM0,
    (Filter.eventually_all_finset F).2 fun x hx =>
      hln x hx _ (interior_mem_nhds.2 (hN x hx))] with θ h1 h2
  have h2' (x) : ∃ y, x ∈ F → y ∈ interior (N x) ∩ K ∧ l x y = θ := by
    by_cases hx : x ∈ F
    · exact (h2 x hx).imp fun y hy _ => hy
    · exact ⟨z x, fun h => absurd h hx⟩
  choose p hp' using h2'
  have hp : ∀ x ∈ F, p x ∈ interior (N x) ∩ K := fun x hx => (hp' x hx).1
  have hpl : ∀ x ∈ F, l x (p x) = θ := fun x hx => (hp' x hx).2
  have hx : ∀ y ∈ K, y ∈ C → g y = θ → ∃ x ∈ F, y ∈ interior (N x) :=
    fun y hyK hyC hy => by
      by_contra h
      exact h1 ⟨y, ⟨⟨hyK, hyC⟩, by simpa using h⟩, hy⟩
  have hNE' : ∀ x ∈ F, interior (N x) ⊆ D x ∩ A (z x) ∩ O := fun x hx =>
    interior_subset.trans (hNE x hx)
  refine ⟨?_, fun γ hγ hγK t hC hθ => ?_⟩
  · have h3 : {y ∈ K | g y = θ ∧ y ∈ C} = p '' (F : Set S) := by
      ext y
      constructor
      · rintro ⟨hyK, hy, hyC⟩
        obtain ⟨x, hxF, hyN⟩ := hx y hyK hyC hy
        refine ⟨x, hxF, hli x hxF ⟨(hNE' x hxF (hp x hxF).1).1.1, (hp x hxF).2⟩
          ⟨(hNE' x hxF hyN).1.1, hyK⟩ ?_⟩
        rw [hpl x hxF, ← hy, (hg y).2 x hxF (interior_subset hyN)]
      · rintro ⟨x, hxF, rfl⟩
        refine ⟨(hp x hxF).2, ?_, image_mono (prod_mono_right Ioo_subset_Icc_self)
          (hNE' x hxF (hp x hxF).1).2⟩
        rw [(hg _).2 x hxF (interior_subset (hp x hxF).1), hpl x hxF]
    have h4 : InjOn p F := fun x hxF x' hxF' h => (hNd x hxF _ (hNE' x hxF (hp x hxF).1) x' hxF'
      (interior_subset (h ▸ (hp x' hxF').1))).symm
    rw [h3, h4.encard_image, encard_coe_eq_coe_finsetCard]
  · obtain ⟨x, hxF, hxN⟩ := hx _ (hγK t) hC hθ
    obtain ⟨σ, hσ, h3⟩ := hld x hxF γ hγ hγK t (hNE' x hxF hxN).1.1
    refine ⟨σ, hσ, h3.congr_of_eventuallyEq ?_⟩
    filter_upwards [hγ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hxN)] with u hu
    exact (hg _).2 x hxF (interior_subset hu)

end InstantonFloer
