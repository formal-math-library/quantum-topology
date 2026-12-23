/-
The pull-back of a disc by a diffeomorphism near the identity has its classes.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CoordinateMap
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Limits

/-!
# The classes of pulled back discs

A diffeomorphism of space near the identity carries one knot to another.  Discs on the cone over the
second knot are pulled back to discs on the cone over the first one by the cotangent lift.  As it
hardly turns the covectors, the frames over a disc can be kept.  The coordinates of the two tori
correspond to each other, so the boundary arcs keep their classes.

## Main results

* `KnotContact.LinkCoordinates.exists_pullBack`: the pull-back of a disc has its classes.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- Coordinates depend only on the unit covector. -/
theorem hasCoordinates_unitCovector_iff {x : Phase} (hx : x.2 ≠ 0) {g : sphere (0 : ℍ[ℝ]) 1}
    {v : Fin 3 → ℝ} : S.HasCoordinates (unitCovector x) g v ↔ S.HasCoordinates x g v := by
  have h : unitCovector (unitCovector x) = unitCovector x :=
    unitCovector_scaleFibre (inv_pos.2 (norm_pos_iff.2 hx)) x
  rw [HasCoordinates, h]
  rfl

/-- Points with coordinates are on the torus or on the fibre. -/
theorem HasCoordinates.mem_conormalCone {x : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ}
    (h : S.HasCoordinates x g v) (hx : x.2 ≠ 0) (hp : x.1 ≠ p) : x ∈ conormalCone K := by
  obtain ⟨h, -⟩ | ⟨h, -⟩ := h
  · exact absurd h hp
  · refine ⟨hx, v 0, (Prod.mk.inj h).1, ?_⟩
    have h1 : ⟪direction x, deriv (K 0) (v 0)⟫ = 0 := by
      rw [show direction x = _ from (Prod.mk.inj h).2.symm]
      exact S.isSeifertNormal.inner_torusPoint _ _
    rw [direction, real_inner_smul_left] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hx))

variable (S) in
/-- There are framed chords. -/
theorem nonempty_framedChord : Nonempty S.FramedChord := by
  have h1 : ‖(torusPoint K S.normal 0 0).2‖ = 1 :=
    norm_tangent (isUnitPair_unitTangent S.isSeifertNormal 0) _
  have h2 : S.HasCoordinates (torusPoint K S.normal 0 0) (S.frameAt 0) 0 :=
    hasCoordinates_of_eq (by
      rw [unitCovector, h1, inv_one, one_smul]
      rfl) rfl
  exact ⟨fun _ => torusPoint K S.normal 0 0, continuousOn_const, fun _ _ => h1, S.frameAt 0,
    fun _ _ h => adPair_ne_neg (S.frameAt 0) (h.trans (by rw [adPair_frameAt]; rfl)), 0, h2, 0, h2⟩

theorem FramedChord.eq_of_eq {e e' : S.FramedChord} (h₁ : e.curve = e'.curve)
    (h₂ : e.frame = e'.frame) (h₃ : e.right = e'.right) (h₄ : e.left = e'.left) : e = e' := by
  cases e
  cases e'
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  rfl

variable {K₀ K₁ : SpaceKnot} {φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {p₀ p₁ : Space}
  {S₀ : LinkCoordinates K₀ p₀} {S₁ : LinkCoordinates K₁ p₁}

/-- Frames near a covector are not opposite to its image. -/
theorem one_le_norm_add (hφ : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4)
    {x : Phase} (hx : x.2 ≠ 0) {g : sphere (0 : ℍ[ℝ]) 1}
    (hg : dist (adPair g).1 (imQuat (direction x)) ≤ 1 / 4) :
    1 ≤ ‖(adPair g).1 + imQuat (direction (cotangentLift φ.symm x))‖ := by
  have h1 := two_lt_norm_imQuat_add (norm_direction hx)
    (norm_direction (cotangentLift_snd_ne_zero φ.symm hx)) (le_inner_direction_cotangentLift hφ hx)
  have h2 := norm_sub_norm_le (imQuat (direction (cotangentLift φ.symm x)) + imQuat (direction x))
    ((adPair g).1 + imQuat (direction (cotangentLift φ.symm x)))
  rw [add_comm (adPair g).1, add_sub_add_left_eq_sub, ← dist_eq_norm, dist_comm] at h2
  rw [add_comm (adPair g).1]
  nlinarith [norm_nonneg (imQuat (direction (cotangentLift φ.symm x)) + imQuat (direction x))]

variable (S₀ S₁) in
/-- **The pull-back of a disc has its classes.** -/
theorem exists_pullBack (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s) (hp : φ p₀ = p₁)
    (hφ : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) :
    ∃ τ : S₁.FramedChord → S₀.FramedChord,
      (∀ e, e.IsExact → ∀ U, e.IsOver U → (τ e).IsOver fun w => cotangentLift φ.symm (U w)) ∧
      (∀ e, e.IsExact → τ e.reverse = (τ e).reverse) ∧
      ∀ {k : ℕ} {u : ℂ → Phase} {x : Fin k → ℝ} {e : Fin k → S₁.FramedChord} {c : S₁.FramedChord}
        {A : Fin (k + 1) → Fin 3 → ℤ}, (∀ i, (e i).IsExact) → c.IsExact →
        S₁.IsFramedDisc u x e c → S₁.HasClasses u x e c A →
          S₀.HasClasses (fun z => cotangentLift φ.symm (u z)) x (fun i => τ (e i)) (τ c) A := by
  classical
  obtain ⟨g, hg, hgt, hgc⟩ := exists_coordinateMap S₀ S₁ hK hφ
  obtain ⟨d⟩ := S₀.nonempty_framedChord
  have hp' : ∀ {x : Phase}, (cotangentLift φ.symm x).1 = p₀ ↔ x.1 = p₁ := fun {x} => by
    rw [← hp]
    exact φ.toEquiv.symm_apply_eq
  -- coordinates of exact frames
  let r : Phase → (Fin 3 → ℝ) → Fin 3 → ℝ := fun x v => if x.1 = p₁ then 0 else g v
  have hr : ∀ {x q v}, x.2 ≠ 0 → (adPair q).1 = imQuat (direction x) → S₁.HasCoordinates x q v →
      S₀.HasCoordinates (cotangentLift φ.symm x) q (r x v) := fun {x q v} hx hq h => by
    by_cases h1 : x.1 = p₁
    · exact .inl ⟨hp'.2 h1, if_pos h1⟩
    · rw [show r x v = g v from if_neg h1]
      exact hgc x q v (h.mem_conormalCone hx h1) hq h
  -- the framed chords
  have hτ : ∀ e : S₁.FramedChord, ∃ e' : S₀.FramedChord, e.IsExact →
      e'.curve = (fun t => unitCovector (cotangentLift φ.symm (e.curve t))) ∧
        e'.frame = e.frame ∧ e'.right = r (e.curve 0) e.right ∧
          e'.left = r (e.curve Real.pi) e.left := fun e => by
    by_cases he : e.IsExact
    · have h1 : ∀ t ∈ Icc 0 Real.pi, (e.curve t).2 ≠ 0 ∧
          (adPair e.frame).1 = imQuat (direction (e.curve t)) := fun t ht => by
        have h2 := e.norm_eq_one t ht
        refine ⟨norm_ne_zero_iff.1 (by rw [h2]; exact one_ne_zero), (he t ht).trans ?_⟩
        rw [direction, h2, inv_one, one_smul]
      have h2 : ∀ t ∈ Icc 0 Real.pi, (cotangentLift φ.symm (e.curve t)).2 ≠ 0 := fun t ht =>
        cotangentLift_snd_ne_zero φ.symm (h1 t ht).1
      refine ⟨⟨fun t => unitCovector (cotangentLift φ.symm (e.curve t)), fun t ht => ?_,
        fun t ht => norm_direction (h2 t ht), e.frame, fun t ht h3 => ?_, r (e.curve 0) e.right, ?_,
        r (e.curve Real.pi) e.left, ?_⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      · exact (continuousAt_unitCovector (h2 t ht)).comp_continuousWithinAt
          (f := fun t => cotangentLift φ.symm (e.curve t))
          ((contDiff_cotangentLift φ.symm).continuous.comp_continuousOn e.continuousOn t ht)
      · have h4 := one_le_norm_add hφ (h1 t ht).1 (g := e.frame) (by
          rw [(h1 t ht).2, dist_self]
          norm_num)
        rw [h3, show (unitCovector _).2 = direction _ from rfl, neg_add_cancel, norm_zero] at h4
        linarith
      · have h4 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
        exact (hasCoordinates_unitCovector_iff (h2 0 h4)).2
          (hr (h1 0 h4).1 (h1 0 h4).2 e.right_mem)
      · have h4 : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
        exact (hasCoordinates_unitCovector_iff (h2 _ h4)).2
          (hr (h1 _ h4).1 (h1 _ h4).2 e.left_mem)
    · exact ⟨d, fun h => absurd h he⟩
  choose τ hτ using hτ
  refine ⟨τ, fun e he U hU w hw => ?_, fun e he => ?_, fun {k u x e c A} he hc hu hA => ?_⟩
  · obtain ⟨h1, h2⟩ := hU w hw
    refine ⟨cotangentLift_snd_ne_zero φ.symm h1, ?_⟩
    simp only [(hτ e he).1, ← h2, unitCovector_cotangentLift h1]
  · obtain ⟨h1, h2, h3, h4⟩ := hτ e he
    obtain ⟨h1', h2', h3', h4'⟩ := hτ e.reverse fun t ht => he _ ⟨by linarith [ht.2], by
      linarith [ht.1]⟩
    refine FramedChord.eq_of_eq (h1'.trans ?_) (h2'.trans h2.symm) (h3'.trans (Eq.trans ?_ h4.symm))
      (h4'.trans (Eq.trans ?_ h3.symm))
    · show _ = fun t => (τ e).curve (Real.pi - t)
      rw [h1]
      rfl
    · show r (e.curve (Real.pi - 0)) e.left = _
      rw [sub_zero]
    · show r (e.curve (Real.pi - Real.pi)) e.right = _
      rw [sub_self]
  obtain ⟨η, hη, hnear⟩ := S₀.exists_hasCoordinates_near one_pos one_half_pos
  obtain ⟨G, lift, hG, hGu, hGc, hGe, hlift, hbot, htop, hlr⟩ :=
    hA.exists_near hu he hc (lt_min hη (by norm_num : (0 : ℝ) < 1 / 4))
  have hcone : ∀ {y}, y ∈ conormalCone K₁ ∪ fibreCone p₁ →
      cotangentLift φ.symm y ∈ conormalCone K₀ ∪ fibreCone p₀ := fun {y} hy => by
    obtain ⟨hy, s, hs, ho⟩ | ⟨h, hy⟩ := hy
    · refine .inl ⟨cotangentLift_snd_ne_zero φ.symm hy, s, ?_⟩
      obtain ⟨y₁, y₂⟩ := y
      obtain rfl : K₁ 0 s = y₁ := hs
      rw [← hK, cotangentLift_symm_apply]
      exact ⟨rfl, by rwa [ContinuousLinearMap.adjoint_inner_left, ← deriv_eq_fderiv hK]⟩
    · exact .inr ⟨hp'.2 h, cotangentLift_snd_ne_zero φ.symm hy⟩
  have hx : ∀ {t : ℝ}, (∀ i, t ≠ x i) → ∀ i, (t : ℂ) ≠ x i := fun ht i h =>
    ht i (Complex.ofReal_injective h)
  have hut : ∀ {t : ℝ}, (∀ i, t ≠ x i) → (u t).2 ≠ 0 := fun {t} ht =>
    hu.fibre_ne_zero t (by simp [upperHalf]) (hx ht)
  -- the new coordinates
  have hlift' : ∀ t : ℝ, ∃ v, (∀ i, t ≠ x i) →
      S₀.HasCoordinates (cotangentLift φ.symm (u t)) (G t) v ∧
        ((u t).1 ≠ p₁ → dist v (g (lift t)) ≤ 1 / 2) := fun t => by
    by_cases ht : ∀ i, t ≠ x i
    swap
    · exact ⟨0, fun h => absurd h ht⟩
    by_cases hf : (u t).1 = p₁
    · exact ⟨0, fun _ => ⟨.inl ⟨hp'.2 hf, rfl⟩, fun h => absurd hf h⟩⟩
    have h0 := hut ht
    have h1 := hGu t (by simp [upperHalf]) (hx ht)
    have h2 : (adPair (G t)).1 ≠ -imQuat (direction (u t)) := fun h => by
      rw [h, dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul,
        norm_eq_one_of_mul_self (mul_self_imQuat_direction h0)] at h1
      norm_num at h1
    obtain ⟨q, hq⟩ : ∃ q, q = nearestFrame (imQuat (direction (u t))) (G t) := ⟨_, rfl⟩
    have h3 : (adPair q).1 = imQuat (direction (u t)) :=
      hq ▸ adPair_nearestFrame (mul_self_imQuat_direction h0) h2
    have h4 := (hlift t ht).2.nearestFrame_smul zero_le_one
    rw [one_smul, ← hq] at h4
    have h5 := dist_le_dist_adPair ((eq_nearestFrame_iff (T := q) (g := G t) (by rwa [h3])).1
      (by rwa [h3]))
    rw [h3] at h5
    obtain ⟨v, hv, hv'⟩ := hnear _ (cotangentLift φ.symm (u t)) q (G t) _
      (hgc _ _ _ (h4.mem_conormalCone h0 hf) h3 h4) (hcone (hu.boundary t ht))
      (one_le_norm_add hφ h0 (by rw [h3, dist_self]; norm_num)) (by rw [dist_self]; exact hη.le)
      (h5.trans (h1.trans (min_le_left _ _)))
    exact ⟨v, fun _ => ⟨hv, fun _ => hv'⟩⟩
  choose lift' hlift' using hlift'
  have hfst : ∀ {F : Filter ℝ} {y : Phase}, (∀ᶠ t in F, ∀ i, t ≠ x i) →
      Tendsto (fun t : ℝ => unitCovector (u t)) F (𝓝 (unitCovector y)) →
        ∀ᶠ t : ℝ in F, ((u t).1 = p₁ ↔ y.1 = p₁) := fun {F y} hF hFu => by
    filter_upwards [hF, hFu.fst_nhds.eventually (S₁.eventually_iff y.1)] with t ht h
    exact h _ (hu.boundary t ht) rfl
  -- their limits
  have core : ∀ {F : Filter ℝ} {y : Phase} {q : sphere (0 : ℍ[ℝ]) 1} {w v : Fin 3 → ℝ}
      {n : Fin 3 → ℤ}, y.2 ≠ 0 → dist (adPair q).1 (imQuat (direction y)) ≤ 1 / 4 →
      S₀.HasCoordinates (cotangentLift φ.symm y) q v → (y.1 = p₁ → turns n = 0) →
      (y.1 ≠ p₁ → dist (g w) (v + turns n) ≤ 1 / 2) → (∀ᶠ t in F, ∀ i, t ≠ x i) →
      Tendsto (fun t : ℝ => unitCovector (u t)) F (𝓝 (unitCovector y)) →
      Tendsto (fun t : ℝ => G t) F (𝓝 q) → Tendsto lift F (𝓝 w) →
        Tendsto lift' F (𝓝 (v + turns n)) := by
    intro F y q w v n hy hq hv hn hw hF hFu hFG hFl
    refine hv.tendsto_add_turns (x := fun t : ℝ => cotangentLift φ.symm (u t)) (fun h => ?_)
      (hF.mono fun t ht => hcone (hu.boundary t ht)) ?_ ?_ hFG
    · have := one_le_norm_add hφ hy hq
      rw [h, neg_add_cancel, norm_zero] at this
      linarith
    · filter_upwards [hF, hfst hF hFu,
        Metric.tendsto_nhds.1 ((hg.tendsto w).comp hFl) (1 / 2) one_half_pos] with t ht h1 h2
      refine ⟨(hlift' t ht).1, ?_⟩
      by_cases hyp : y.1 = p₁
      · rw [(hlift' t ht).1.eq_zero (hp'.2 (h1.2 hyp)), hv.eq_zero (hp'.2 hyp), hn hyp, add_zero,
          dist_self]
        exact zero_le_two
      · linarith [dist_triangle4 (lift' t) (g (lift t)) (g w) (v + turns n),
          (hlift' t ht).2 fun h => hyp (h1.1 h), hw hyp,
          show dist (g (lift t)) (g w) < 1 / 2 from h2]
    · have h1 : (unitCovector y).2 ≠ 0 := norm_ne_zero_iff.1 (by
        rw [show (unitCovector y).2 = direction y from rfl, norm_direction hy]
        exact one_ne_zero)
      have h2 := (continuousAt_unitCovector (cotangentLift_snd_ne_zero φ.symm h1)).tendsto.comp
        (((contDiff_cotangentLift φ.symm).continuous.tendsto _).comp hFu)
      rw [unitCovector_cotangentLift hy] at h2
      exact h2.congr' (hF.mono fun t ht => unitCovector_cotangentLift (hut ht))
  have hend : ∀ {F : Filter ℝ} [F.NeBot] {b : S₁.FramedChord} {θ : ℝ} {w : Fin 3 → ℝ}
      {n : Fin 3 → ℤ}, b.IsExact → θ ∈ Icc 0 Real.pi → S₁.HasCoordinates (b.curve θ) b.frame w →
      (∀ᶠ t in F, ∀ i, t ≠ x i) → Tendsto (fun t : ℝ => unitCovector (u t)) F (𝓝 (b.curve θ)) →
      (∀ᶠ t : ℝ in F, G t = b.frame) → Tendsto lift F (𝓝 (w + turns n)) →
        Tendsto lift' F (𝓝 (r (b.curve θ) w + turns n)) := by
    intro F _ b θ w n hb hθ hw hF hFu hFG hFl
    have h1 := b.norm_eq_one θ hθ
    have hy : (b.curve θ).2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    have h2 : unitCovector (b.curve θ) = b.curve θ := by rw [unitCovector, h1, inv_one, one_smul]
    have h3 : (adPair b.frame).1 = imQuat (direction (b.curve θ)) :=
      (hb θ hθ).trans (congrArg (fun z : Phase => imQuat z.2) h2.symm)
    rw [← h2] at hFu
    refine core hy (by rw [h3, dist_self]; norm_num) (hr hy h3 hw) (fun h => ?_) (fun h => ?_) hF
      hFu (tendsto_const_nhds.congr' (hFG.mono fun t ht => ht.symm)) hFl
    · have h4 : Tendsto lift F (𝓝 0) := tendsto_const_nhds.congr' (by
        filter_upwards [hF, hfst hF hFu] with t ht h4
        exact ((hlift t ht).2.eq_zero (h4.2 h)).symm)
      have h5 := tendsto_nhds_unique hFl h4
      rwa [hw.eq_zero h, zero_add] at h5
    · rw [hgt, show r (b.curve θ) w = g w from if_neg h, dist_self]
      exact one_half_pos.le
  have hi : ∀ i, ∀ᶠ t : ℝ in 𝓝 (x i), G t = (e i).frame := fun i =>
    (Complex.continuous_ofReal.tendsto _).eventually (hGe i)
  refine ⟨G, lift', hG, fun z hz hzx h => ?_, ?_, fun i => ?_, fun t ht => ⟨?_, (hlift' t ht).1⟩,
    ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · have h1 := one_le_norm_add hφ (hu.fibre_ne_zero z hz hzx) ((hGu z hz hzx).trans
      (min_le_right _ _))
    rw [h, neg_add_cancel, norm_zero] at h1
    linarith
  · rwa [(hτ c hc).2.1]
  · rw [(hτ _ (he i)).2.1]
    exact hGe i
  · have h1 : ∀ᶠ s in 𝓝 t, ∀ i, s ≠ x i := eventually_all.2 fun i => eventually_ne_nhds (ht i)
    have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 t) (𝓝[{z | z ∈ upperHalf ∧ ∀ i, z ≠ x i}] t) :=
      tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto t,
        h1.mono fun s hs => ⟨by simp [upperHalf], hx hs⟩⟩
    have h3 := core (n := 0) (hut ht)
      ((hGu t (by simp [upperHalf]) (hx ht)).trans (min_le_right _ _)) (hlift' t ht).1
      (fun _ => turns_zero)
      (fun h => by rw [turns_zero, add_zero, dist_comm]; exact (hlift' t ht).2 h) h1
      ((continuousAt_unitCovector (hut ht)).tendsto.comp
        ((hu.continuousOn t ⟨by simp [upperHalf], hx ht⟩).tendsto.comp h2))
      (hG.comp Complex.continuous_ofReal).continuousAt (hlift t ht).1
    rwa [turns_zero, add_zero] at h3
  · rw [(hτ c hc).2.2.2, ← add_zero (r _ _), ← turns_zero]
    exact hend hc ⟨Real.pi_pos.le, le_rfl⟩ c.left_mem
      (eventually_all.2 fun i => eventually_ne_atBot (x i)) hu.tendsto_atBot_atTop.1
      ((tendsto_ofReal_farEnd.2.mono_right inf_le_left).eventually hGc)
      (by rwa [turns_zero, add_zero])
  · rw [(hτ c hc).2.2.1]
    exact hend hc ⟨le_rfl, Real.pi_pos.le⟩ c.right_mem
      (eventually_all.2 fun i => eventually_ne_atTop (x i)) hu.tendsto_atBot_atTop.2
      ((tendsto_ofReal_farEnd.1.mono_right inf_le_left).eventually hGc) htop
  · rw [(hτ _ (he i)).2.2.2]
    exact hend (he i) ⟨Real.pi_pos.le, le_rfl⟩ (e i).left_mem
      ((eventually_forall_ne x (x i)).filter_mono (nhdsLT_le_nhdsNE _)) (hu.tendsto_left_right i).1
      ((hi i).filter_mono nhdsWithin_le_nhds) (hlr i).1
  · rw [(hτ _ (he i)).2.2.1, ← add_zero (r _ _), ← turns_zero]
    exact hend (he i) ⟨le_rfl, Real.pi_pos.le⟩ (e i).right_mem
      ((eventually_forall_ne x (x i)).filter_mono (nhdsGT_le_nhdsNE _)) (hu.tendsto_left_right i).2
      ((hi i).filter_mono nhdsWithin_le_nhds) (by rw [turns_zero, add_zero]; exact (hlr i).2)

end LinkCoordinates

end KnotContact
