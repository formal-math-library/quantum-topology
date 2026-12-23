/-
The rotation of the band of a sum at two balls.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.FreeAction
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.ChartTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.SamePolar

/-!
# The rotation of the band of a sum at two balls

The band of a sum at two balls is a pair of pants times the circle.  The circle acts on it, turning
the discs across the old and the new link about their cores.

## Main results

* `FurtherProofs.InstantonKnot.exists_isBandRotation`: the rotation of the band, and a tube of the
  new link whose discs it turns, perhaps backwards.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Knot SeibergWitten.TorsionSide SeibergWitten.TorsionSide.BallCut

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The plane shrunk to a small disc. -/
private theorem isLocalDiffeomorph_smul_discShrink {ε : ℝ} (hε : ε ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun w => ε • Clasper.discShrink w := fun w => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall (Clasper.contDiff_discShrink.const_smul ε).contMDiff) ?_
  have hi : Function.Injective ⇑(ε • fderiv ℝ Clasper.discShrink w) := fun a b h =>
    Clasper.injective_fderiv_discShrink w (smul_right_injective ℂ hε h)
  have hd : fderiv ℝ (fun w => ε • Clasper.discShrink w) w = ε • fderiv ℝ Clasper.discShrink w :=
    ((Clasper.contDiff_discShrink.differentiable (by simp) w).hasFDerivAt.const_smul ε).fderiv
  rw [mfderiv_eq_fderiv]
  show Function.Bijective ⇑(fderiv ℝ (fun w => ε • Clasper.discShrink w) w)
  rw [hd]
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (ε • fderiv ℝ Clasper.discShrink w).toLinearMap)).1 hi⟩

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A neighbourhood of the core contains a thinner solid torus. -/
private theorem exists_radius_core {V : Circle × ℂ → Y} {η : ℝ} (hη : 0 < η)
    (hV : ∀ p, ‖p.2‖ < η → ContinuousAt V p) {U : Set Y} (hU : IsOpen U)
    (hcore : ∀ a, V (a, 0) ∈ U) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∀ p, ‖p.2‖ < ε → V p ∈ U := by
  have hO : IsOpen ({p : Circle × ℂ | ‖p.2‖ < η} ∩ V ⁻¹' U) :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hV p hp).continuousWithinAt)
      (isOpen_lt continuous_snd.norm continuous_const) hU
  obtain ⟨U', W, -, hW, hU', hW0, hUW⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) isCompact_singleton hO
    (show univ ×ˢ ({0} : Set ℂ) ⊆ _ by
      rintro ⟨a, w⟩ ⟨-, rfl⟩
      exact ⟨by simpa using hη, hcore a⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW 0 (hW0 rfl)
  exact ⟨min δ η, lt_min hδ hη, min_le_right _ _, fun p hp =>
    (@hUW (p.1, p.2) ⟨hU' (mem_univ _),
      hball (mem_ball_zero_iff.2 (hp.trans_le (min_le_left _ _)))⟩).2⟩

omit [T2Space M] [CompactSpace M] [T2Space Y] in
/-- A new component which is not kept lies over the solid tori of the two points. -/
theorem range_subset_of_notMem_kept (S : BallSum T o L' oY)
    {kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m}
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) {j : Fin m} (hj : j ∉ range kept) :
    range (L' j) ⊆
      S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨x, hx, e⟩ := S.surjOn (mem_univ (L' j t))
  have hxB : x ∉ S.openBalls := fun h => by
    obtain ⟨k, X, hX, rfl⟩ := mem_iUnion.1 h
    fin_cases k
    · exact hx (Or.inl ⟨X, (show sizeSq X < 1 from hX).le, rfl⟩)
    · exact hx (Or.inr ⟨X, hX, rfl⟩)
  have hxc := (S.mem_carrier_iff x (S.notMem_halfBalls hxB)).1 (e ▸ mem_iUnion.2 ⟨j, t, rfl⟩)
  refine ⟨x, ⟨⟨?_, hxc⟩, hxB⟩, e⟩
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxc
  by_contra h
  have hi : ∀ k, S.comp k ≠ i := fun k hk => h (mem_iUnion.2 ⟨k, (u, 0), by rw [hk, T.core]⟩)
  rw [hkept ⟨i, hi⟩] at e
  exact hj ⟨⟨i, hi⟩, (L'.injective e).1⟩

/-- **A tube whose discs are turned by a rotation.**  Let the circle turn the discs of charts about
disjoint circles which cover the new components that are not kept.  Then there is a thin tube of the
new link whose discs about these components it turns, perhaps backwards. -/
theorem exists_tube_of_rotation (S : BallSum T o L' oY) (Tn : Tube L')
    (hTn : Tn.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) {rot : Circle → Y → Y} {ι : Type}
    [Finite ι] {V : ι → Circle × ℂ → Y} {η : ℝ} (hη : 0 < η)
    (hV : ∀ e p, ‖p.2‖ < η → IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V e) p)
    (hVi : ∀ e, InjOn (V e) {p | ‖p.2‖ < η})
    (hrot : ∀ e (c a : Circle) (w : ℂ), w ≠ 0 → ‖w‖ < η → rot c (V e (a, w)) = V e (a, c * w))
    (hcover : S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
      ⋃ e, range fun a => V e (a, 0))
    (hdisj : Pairwise (Disjoint on fun e => range fun a => V e (a, 0))) :
    ∃ (T₁ : Tube L') (flip : Fin m → Bool), T₁.PreservesOrientation oY ∧
      (∀ i, range (T₁ i) ⊆ range (Tn i)) ∧
      (∀ i, range (T₁ (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1))) ∧
      (∀ j ∉ range kept, range (T₁ j) ⊆
        (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ) ∧
      ∀ j ∉ range kept, ∀ (c : Circle) (t : ℝ) (w : ℂ), w ≠ 0 →
        rot c (T₁ j (t, w)) = T₁ j (t, ((if flip j then c⁻¹ else c : Circle) : ℂ) * w) := by
  classical
  obtain ⟨Tc, -, hTcn, hTck, hTcf⟩ := S.exists_thinTube Tn hTn kept hkept
  have hVc : ∀ e p, ‖p.2‖ < η → ContinuousAt (V e) p := fun e p hp =>
    (hV e p hp).contMDiffAt.continuousAt
  have hcorec : ∀ e, Continuous fun a => V e (a, 0) := fun e =>
    continuous_iff_continuousAt.2 fun a => ContinuousAt.comp (f := fun a : Circle => (a, (0 : ℂ)))
      (hVc e (a, 0) (by simpa using hη)) (continuous_id.prodMk continuous_const).continuousAt
  -- each component lies on one circle
  have hone : ∀ j ∉ range kept, ∃ e, range (L' j) ⊆ range fun a => V e (a, 0) := fun j hj => by
    have hsub := (range_subset_of_notMem_kept S hkept hj).trans hcover
    obtain ⟨e, he⟩ := mem_iUnion.1 (hsub ⟨0, rfl⟩)
    refine ⟨e, ((isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range (L'.contMDiff j).continuous)) _
      (⋃ e' : {e' // e' ≠ e}, range fun a => V e'.1 (a, 0)) (isCompact_range (hcorec e)).isClosed
      (isClosed_iUnion_of_finite fun e' => (isCompact_range (hcorec e'.1)).isClosed)
      (fun z hz => ?_) ?_).resolve_right fun h => ?_⟩
    · obtain ⟨e', he'⟩ := mem_iUnion.1 (hsub hz)
      by_cases h : e' = e
      · exact Or.inl (h ▸ he')
      · exact Or.inr (mem_iUnion.2 ⟨⟨e', h⟩, he'⟩)
    · refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨e', he'⟩ := mem_iUnion.1 hz.2.2
      exact disjoint_left.1 (hdisj e'.2) he' hz.2.1
    · obtain ⟨e', he'⟩ := mem_iUnion.1 (h ⟨0, rfl⟩)
      exact disjoint_left.1 (hdisj e'.2) he' he
  -- the charts
  have hchart : ∀ j, ∃ P : Circle × ℂ → Y,
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ P ∧ Function.Injective P ∧
      range P ⊆ range (Tc j) ∧ (range (L' j) ⊆ range fun a => P (a, 0)) ∧
      (j ∉ range kept → ∀ (c a : Circle) (w : ℂ), w ≠ 0 → rot c (P (a, w)) = P (a, c * w)) := by
    intro j
    by_cases hj : j ∈ range kept
    · refine ⟨tubeMap Tc j 0, isLocalDiffeomorph_tubeMap Tc j 0,
        fun p q h => ((tubeMap_eq_iff Tc).1 h).2, (range_tubeMap Tc j 0).le, ?_,
        fun h => absurd hj h⟩
      rintro _ ⟨t, rfl⟩
      exact ⟨Circle.exp t, show tubeMap Tc j 0 (Circle.exp t, 0) = L' j t by
        rw [tubeMap_exp, zero_add, Tc.core]⟩
    obtain ⟨e, hsub⟩ := hone j hj
    have hD : ∀ {ε : ℝ}, 0 < ε → ε ≤ η →
        IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
          (fun p : Circle × ℂ => V e (p.1, ε • Clasper.discShrink p.2)) ∧
        Function.Injective (fun p : Circle × ℂ => V e (p.1, ε • Clasper.discShrink p.2)) ∧
        ∀ w, ‖ε • Clasper.discShrink w‖ < ε := by
      intro ε hε hεη
      have hnorm : ∀ w, ‖ε • Clasper.discShrink w‖ < ε := fun w => by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_lt_of_lt_one_right hε (Clasper.norm_discShrink_lt_one w)
      refine ⟨fun p => IsLocalDiffeomorphAt.comp (𝓡 3) Y
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap
          (isLocalDiffeomorph_smul_discShrink hε.ne') p)
        (hV e _ ((hnorm p.2).trans_le hεη)), fun p q h => ?_, hnorm⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (hVi e ((hnorm p.2).trans_le hεη) ((hnorm q.2).trans_le hεη) h)
      exact Prod.ext h1 (Clasper.discShrink_injective (smul_right_injective ℂ hε.ne' h2))
    -- the whole circle is the component
    have hU : ∀ a, V e (a, 0) ∈ range (Tc j) := fun a => by
      obtain ⟨hl, hi, -⟩ := hD hη le_rfl
      obtain ⟨β, hβ⟩ := exists_circleDiffeo hl hi (i := j) (hsub.trans (range_subset_iff.2
        fun a => ⟨a, show V e (a, η • Clasper.discShrink 0) = V e (a, 0) by
          rw [Clasper.discShrink_zero, smul_zero]⟩))
      obtain ⟨t, ht⟩ := Circle.exp_surjective (β.symm a)
      refine ⟨(t, 0), (Tc.core j t).trans ((hβ t).trans ?_)⟩
      show V e (β (Circle.exp t), η • Clasper.discShrink 0) = _
      rw [ht, β.apply_symm_apply, Clasper.discShrink_zero, smul_zero]
    obtain ⟨ε, hε, hεη, hεU⟩ := exists_radius_core hη (hVc e) (Tc.isOpenMap j).isOpen_range hU
    obtain ⟨hl, hi, hnorm⟩ := hD hε hεη
    refine ⟨_, hl, hi, range_subset_iff.2 fun p => hεU _ (hnorm p.2), ?_, fun _ c a w hw => ?_⟩
    · rintro _ h
      obtain ⟨a, rfl⟩ := hsub h
      exact ⟨a, show V e (a, ε • Clasper.discShrink 0) = V e (a, 0) by
        rw [Clasper.discShrink_zero, smul_zero]⟩
    have hk : ∀ w, ε • Clasper.discShrink w = ((ε * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w := fun w => by
      rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, smul_smul,
        Complex.real_smul]
    have hk0 : ε • Clasper.discShrink w ≠ 0 := by
      rw [hk]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hw
    show rot c (V e (a, ε • Clasper.discShrink w)) = V e (a, ε • Clasper.discShrink (c * w))
    rw [hrot e c a _ hk0 ((hnorm w).trans_le hεη), hk, hk, norm_mul, Circle.norm_coe, one_mul,
      mul_left_comm]
  choose P hPd hPi hPr hPc hPf using hchart
  obtain ⟨T₁, hT₁, hT₁P, hT₁f⟩ := exists_chartTube oY P hPd (fun i j p q h => by
    obtain ⟨⟨s, v⟩, hv⟩ := hPr i ⟨p, rfl⟩
    obtain ⟨⟨t, v'⟩, hv'⟩ := hPr j ⟨q, rfl⟩
    obtain rfl := (Tc.injective (hv.trans (h.trans hv'.symm))).1
    exact ⟨rfl, hPi i h⟩) hPc
  have hT₁c : ∀ i, range (T₁ i) ⊆ range (Tc i) := fun i => (hT₁P i).trans (hPr i)
  choose β flip hβ using hT₁f
  refine ⟨T₁, flip, hT₁, fun i => (hT₁c i).trans (hTcn i), fun i => (hT₁c _).trans (hTck i),
    fun j hj => (hT₁c j).trans (hTcf j hj), fun j hj c t w hw => ?_⟩
  rw [hβ, hβ]
  cases flip j
  · exact hPf j hj c _ w hw
  · refine (hPf j hj c _ _ ((map_ne_zero (starRingEnd ℂ)).2 hw)).trans ?_
    show P j (_, (c : ℂ) * _) = P j (_, (starRingEnd ℂ) ((c⁻¹ : Circle) * w))
    rw [map_mul, ← Circle.coe_inv_eq_conj, inv_inv]

/-- A rotation of the band of a sum at two balls, and a tube whose discs it turns. -/
structure IsBandRotation (S : BallSum T o L' oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (T₁ : Tube L') (rot : Circle → Y → Y) (flip : Fin m → Bool) : Prop where
  free : IsFreeCircleAction rot (S.toFun '' S.band)
  seam : ∀ (k : Fin 2) (c : Circle) (t : ℝ) (w : ℂ), 1 ≤ ‖w‖ →
    rot c (S.toFun (T (S.comp k) (t, w))) = S.toFun (T (S.comp k) (t, c * w))
  core : ∀ j ∉ range kept, ∀ (c : Circle) (t : ℝ) (w : ℂ), w ≠ 0 →
    rot c (T₁ j (t, w)) = T₁ j (t, ((if flip j then c⁻¹ else c : Circle) : ℂ) * w)

/-- **The rotation of the band from polar coordinates.** -/
private theorem exists_bandRotation_of_polar (S : BallSum T o L' oY) (Tn : Tube L')
    (hTn : Tn.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) {Φ : Circle × ℂ → Y}
    (hΦ : ∀ p : Circle × ℂ, p.2 ≠ 0 → p.2 ≠ 1 →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ p)
    (hinj : InjOn Φ {p | p.2 ≠ 0 ∧ p.2 ≠ 1})
    (himg : Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = S.toFun '' S.band)
    (hseam : ∀ (k : Fin 2) (a : Circle), ∃ z : ℝ → ℂ, ∀ w : ℂ, 1 ≤ ‖w‖ →
      S.toFun (tubeMap T (S.comp k) 0 (a, w)) = Φ (Pants.direction w, z ‖w‖) ∧
        z ‖w‖ ≠ 0 ∧ z ‖w‖ ≠ 1)
    {ι : Type} [Finite ι] {V : ι → Circle × ℂ → Y} {η : ℝ} (hη : 0 < η)
    (hV : ∀ e p, ‖p.2‖ < η → IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V e) p)
    (hVi : ∀ e, InjOn (V e) {p | ‖p.2‖ < η})
    (hVΦ : ∀ (e : ι) (a : Circle), ∃ z : ℝ → ℂ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < η →
      V e (a, w) = Φ (Pants.direction w, z ‖w‖) ∧ z ‖w‖ ≠ 0 ∧ z ‖w‖ ≠ 1)
    (hcover : S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
      ⋃ e, range fun a => V e (a, 0))
    (hdisj : Pairwise (Disjoint on fun e => range fun a => V e (a, 0))) :
    ∃ (T₁ : Tube L') (rot : Circle → Y → Y) (flip : Fin m → Bool), T₁.PreservesOrientation oY ∧
      (∀ i, range (T₁ i) ⊆ range (Tn i)) ∧
      (∀ i, range (T₁ (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1))) ∧
      (∀ j ∉ range kept, range (T₁ j) ⊆
        (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ) ∧
      IsBandRotation S kept T₁ rot flip := by
  obtain ⟨rot, hfree, hrot⟩ := exists_isFreeCircleAction_image (J := (𝓡 1).prod 𝓘(ℝ, ℂ)) (f := Φ)
    (φ := fun c p => (c * p.1, p.2)) (U := {p : Circle × ℂ | p.2 ≠ 0 ∧ p.2 ≠ 1})
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)) ⟨(1, 2), by norm_num⟩ (fun _ _ hp => hp)
    (fun p _ => Prod.ext (one_mul _) rfl) (fun b c p _ => Prod.ext (mul_assoc b c p.1) rfl)
    (fun c p _ h => mul_eq_right.1 (congrArg Prod.fst h))
    ((contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)).contMDiffOn (fun p hp => hΦ p hp.1 hp.2) hinj
  have hdir : ∀ (c : Circle) {w : ℂ}, w ≠ 0 →
      Pants.direction (c * w) = c * Pants.direction w := fun c w hw => by
    rw [Pants.direction_mul (Circle.coe_ne_zero c) hw,
      show Pants.direction (c : ℂ) = c by simpa using Pants.direction_smul one_pos c]
  obtain ⟨T₁, flip, h1, h2, h3, h4, h5⟩ := exists_tube_of_rotation S Tn hTn kept hkept
    (rot := rot) hη hV hVi (fun e c a w hw hwη => by
      obtain ⟨z, hz⟩ := hVΦ e a
      have hn : ‖(c : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
      obtain ⟨h, h0⟩ := hz w hw hwη
      obtain ⟨h', -⟩ := hz (c * w) (mul_ne_zero (Circle.coe_ne_zero c) hw) (hn.trans_lt hwη)
      rw [h, h', hn, hdir c hw, hrot c _ h0]) hcover hdisj
  refine ⟨T₁, rot, flip, h1, h2, h3, h4, himg ▸ hfree, fun k c t w hw => ?_, h5⟩
  obtain ⟨z, hz⟩ := hseam k (Circle.exp t)
  have hn : ‖(c : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  obtain ⟨h, h0⟩ := hz w hw
  obtain ⟨h', -⟩ := hz (c * w) (hw.trans_eq hn.symm)
  rw [tubeMap_exp, zero_add] at h h'
  rw [h, h', hn, hdir c (norm_pos_iff.1 (one_pos.trans_le hw)), hrot c _ h0]

/-- A small or large circle about `0`, or a small one about `1`, misses both. -/
private theorem add_smul_ne {e : Bool} {r : ℝ} (hr : 0 < r)
    (h : (e = true → r < 1 / 4) ∧ (e = false → r < 1 / 2 ∨ 2 < r)) (u : Circle) :
    (if e then 1 else 0 : ℂ) + r • (u : ℂ) ≠ 0 ∧ (if e then 1 else 0 : ℂ) + r • (u : ℂ) ≠ 1 := by
  have hn : ‖r • (u : ℂ)‖ = r := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  cases e
  · have h' := h.2 rfl
    rw [if_neg Bool.false_ne_true, zero_add]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, norm_zero] at hn
      exact hr.ne hn
    · rw [h, norm_one] at hn
      subst hn
      norm_num at h'
  · have h' := h.1 rfl
    rw [if_pos rfl]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [show r • (u : ℂ) = -1 by linear_combination h, norm_neg, norm_one] at hn
      linarith
    · rw [show r • (u : ℂ) = 0 by linear_combination h, norm_zero] at hn
      exact hr.ne hn

/-- **The rotation of the band of a sum at two balls.** -/
theorem exists_isBandRotation (S : BallSum T o L' oY) (Tn : Tube L')
    (hTn : Tn.PreservesOrientation oY) (kept : {i // ∀ k, S.comp k ≠ i} ↪ Fin m)
    (hkept : ∀ i t, S.toFun (L₀ i.1 t) = L' (kept i) t) :
    ∃ (T₁ : Tube L') (rot : Circle → Y → Y) (flip : Fin m → Bool), T₁.PreservesOrientation oY ∧
      (∀ i, range (T₁ i) ⊆ range (Tn i)) ∧
      (∀ i, range (T₁ (kept i)) ⊆ S.toFun '' (S.outside ∩ range (T i.1))) ∧
      (∀ j ∉ range kept, range (T₁ j) ⊆
        (S.toFun '' (⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ) ∧
      IsBandRotation S kept T₁ rot flip := by
  by_cases hne : S.comp 0 = S.comp 1
  · obtain ⟨Φ, γ, ρ, V, η, hη, hΦ, hinj, himg, hseam, hV, hcover, hdisj⟩ := S.exists_samePolar hne
    refine exists_bandRotation_of_polar S Tn hTn kept hkept hΦ hinj himg (fun k a => ?_)
      (ι := Bool) (V := fun e => V (if e then 2 else 1)) hη
      (fun e => (hV _ (by cases e <;> simp)).1)
      (fun e => (hV _ (by cases e <;> simp)).2.1) (fun e a => ?_)
      (hcover.trans (union_subset (subset_iUnion_of_subset false Subset.rfl)
        (subset_iUnion_of_subset true Subset.rfl))) ?_
    · refine ⟨fun r => 1 + ρ 0 r • (γ 0 a : ℂ), fun w hw => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hseam a w hw
      have hk : S.comp k = S.comp 1 := by fin_cases k <;> [exact hne; rfl]
      rw [hk]
      exact ⟨h1, by simpa using add_smul_ne (e := true) h2 ⟨fun _ => h3, by simp⟩ (γ 0 a)⟩
    · refine ⟨fun r => 0 + ρ (if e then 2 else 1) r • (γ (if e then 2 else 1) a : ℂ),
        fun w hw hwη => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := (hV (if e then 2 else 1) (by cases e <;> simp)).2.2.2 a w hw hwη
      refine ⟨h1, add_smul_ne (e := false) h2 ⟨by simp, fun _ => ?_⟩ _⟩
      cases e
      · exact Or.inl (h3 rfl)
      · exact Or.inr (h4 rfl)
    · rintro (_ | _) (_ | _) h
      · exact absurd rfl h
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl h
  · obtain ⟨Φ, γ, ρ, V, η, hη, hΦ, hinj, himg, hseam₀, hseam₁, hV, hVi, -, hVΦ, hcover⟩ :=
      S.exists_distinctPolar hne
    refine exists_bandRotation_of_polar S Tn hTn kept hkept hΦ hinj himg (fun k a => ?_)
      (ι := Unit) (V := fun _ => V) hη (fun _ => hV) (fun _ => hVi) (fun _ a => ?_)
      (hcover.trans (subset_iUnion_of_subset () Subset.rfl)) fun e e' h => absurd rfl h
    · fin_cases k
      · refine ⟨fun r => 1 + ρ 0 r • (γ 0 a : ℂ), fun w hw => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hseam₀ a w hw
        exact ⟨h1, by simpa using add_smul_ne (e := true) h2 ⟨fun _ => h3, by simp⟩ (γ 0 a)⟩
      · refine ⟨fun r => 0 + ρ 1 r • (γ 1 a : ℂ), fun w hw => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hseam₁ a w hw
        exact ⟨h1, add_smul_ne (e := false) h2 ⟨by simp, fun _ => Or.inl h3⟩ (γ 1 a)⟩
    · refine ⟨fun r => 0 + ρ 2 r • (γ 2 a : ℂ), fun w hw hwη => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hVΦ a w hw hwη
      exact ⟨h1, add_smul_ne (e := false) h2 ⟨by simp, fun _ => Or.inr h3⟩ (γ 2 a)⟩

end FurtherProofs.InstantonKnot
