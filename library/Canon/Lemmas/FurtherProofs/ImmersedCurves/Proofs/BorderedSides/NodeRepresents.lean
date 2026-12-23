/-
A diagram which is the middle level of a height represents the bordism, capped over the disc at
its puncture.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CoreRims
import Canon.Lemmas.BorderedFloer.Gluing.Conjugation
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.ShadowMap
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Upper
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.AlphaBody

/-!
# The diagram of a middle level

Let the surface of a diagram be the middle level of a height with one maximum, its α-circles and
β-circles what comes from the saddles below and goes to those above, and let a parametrisation of
the start be, on the disc, the chart at the puncture seen on the start and, on the cores, the
arcs.  Then the diagram represents the bordism with that parametrisation: the punctured level is
pushed down to the marked circle by the cap.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedSides.Proofs.NodeRepresents`, over fewer
files.

## Main results

* `FloerTheory.BorderedSides.represents_middle`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric BorderedFloer Canon
open FurtherProofs.ImmersedCurves FloerTheory.BorderedSides

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {δ c : ℝ} {Θ : ℝ → W.carrier → W.carrier}
  {ψ ψ₁ : Z.Surface ≃ₜ M.carrier}

/-- Off the disc of radius five eighths the top of the finger is the middle value. -/
theorem fingerTop_eq_of_notMem (hc : 0 ≤ c) {x : M.carrier}
    (hx : x ∉ fingerSet ψ (ball 0 (5 / 8))) : fingerTop c ψ x = c := by
  obtain ⟨z, hz, hzx⟩ := exists_planePoint_eq (ψ.symm x)
  have hx' : x = ψ (Z.planePoint z) := by rw [hzx, ψ.apply_symm_apply]
  rw [hx', fingerTop_planePoint c ψ hz, floorHeight_of_le hc]
  exact not_lt.1 fun hlt => hx ⟨z, mem_ball_zero_iff.2 hlt, hx'.symm⟩

/-- Parametrisations which agree on the disc of radius three quarters have the same finger. -/
theorem fingerSet_congr (h : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ₁ (Z.planePoint z) = ψ (Z.planePoint z))
    {s : Set ℂ} (hs : s ⊆ closedBall 0 (3 / 4)) : fingerSet ψ₁ s = fingerSet ψ s :=
  image_congr fun z hz => h z (mem_closedBall_zero_iff.1 (hs hz))

/-- And the same top. -/
theorem fingerTop_congr (hc : 0 ≤ c)
    (h : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ₁ (Z.planePoint z) = ψ (Z.planePoint z)) :
    fingerTop c ψ₁ = fingerTop c ψ := by
  funext x
  by_cases hx : x ∈ fingerSet ψ (ball 0 (5 / 8))
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [mem_ball_zero_iff] at hz
    show fingerTop c ψ₁ (ψ (Z.planePoint z)) = fingerTop c ψ (ψ (Z.planePoint z))
    conv_lhs => rw [show ψ (Z.planePoint z) = ψ₁ (Z.planePoint z) from (h z (by linarith)).symm]
    rw [fingerTop_planePoint c ψ₁ (by linarith), fingerTop_planePoint c ψ (by linarith)]
  · rw [fingerTop_eq_of_notMem hc hx, fingerTop_eq_of_notMem hc]
    rwa [fingerSet_congr h
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))]

variable {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {low high : ℝ} {top : W.carrier}
  [IsEmpty N.carrier] {H : AnalyticBorderedDiagram Z} {e : H.Surface → W.carrier}
  {sh : H.Surface → M.carrier}

/-- **The middle level represents.** -/
theorem represents_middle (F : IsMiddleFlow W f v δ low high top c v' Θ)
    (hsh : IsShadow H W f δ low c Θ e sh)
    (he : Topology.IsEmbedding e) (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e)
    (hr : range e = {q | f q = c})
    (hframe : ∀ x, Sutured.IsPositiveFrame W.orientation (e x)
      ![v (e x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x Complex.I])
    (ha : (e '' ⋃ i, range (H.alpha i)) = {q | f q = c ∧
      ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 p)})
    (hb : (e '' ⋃ j, range (H.beta j)) = {q | f q = c ∧
      ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = high ∧
        Tendsto (fun t => Θ t q) atTop (𝓝 p)})
    (hang : ∀ q, H.angle q = -PointedMatchedCircle.midAngle q)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (h : IsLanded W f v δ low high c Θ ψ₁)
    (hagree : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ₁ (Z.planePoint z) = ψ (Z.planePoint z))
    (hψ : ∀ z : ℂ, ‖z‖ ≤ 9 / 10 →
      ψ (Z.planePoint z) = sh (H.endChart.symm ((ε : ℂ) * conj z)))
    (hψcore : ∀ i, ψ '' PointedMatchedCircle.Surface.handleCore Z i =
      sh '' range (H.arc i) \ sh '' (H.endChart.symm '' ball 0 (ε / 2)))
    (hcore : ∀ i : Fin (2 * k), ∃ D : closedBall (0 : ℂ) 1 → W.carrier, Topology.IsEmbedding D ∧
      range D ⊆ lowerPart W f δ c Θ ψ ∧
      (∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
        column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
      D '' {z | ‖(z : ℂ)‖ = 1} =
        (fun x => column W f δ c Θ (fingerTop c ψ x) x) ''
            (ψ '' PointedMatchedCircle.Surface.handleCore Z i) ∪
          column W f δ c Θ 0 '' (ψ '' PointedMatchedCircle.Surface.handleCore Z i))
    (hφ : IsBorderedManifold Z W.orientation fun x => column W f δ c Θ 0 (ψ x)) :
    H.Represents W.orientation fun x => column W f δ c Θ 0 (ψ x) := by
  have hc := F.middle_pos
  obtain ⟨_, _, E, S⟩ := h.exists_isMiddleSurface F
  have := F.compactSpace_middleLevel
  -- the surface is the level
  have hmem : ∀ x, e x ∈ middleLevel W f c := fun x =>
    have hx : f (e x) = c := hr.le (mem_range_self x)
    ⟨F.middle_mem_interior hx, hx⟩
  let ρ : H.Surface ≃ₜ middleLevel W f c :=
    (he.continuous.subtype_mk hmem).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun x => (⟨e x, hmem x⟩ : middleLevel W f c))
        ⟨fun a b hab => he.injective (congrArg Subtype.val hab), fun z => by
          obtain ⟨x, hx⟩ := hr.ge z.2.2
          exact ⟨x, Subtype.ext hx⟩⟩)
  have hρs : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ρ x := fun x => by
    refine contMDiffAt_iff_target.2 ⟨ρ.continuous.continuousAt, ?_⟩
    obtain ⟨g, hg, hgc⟩ := S.coordinate (ρ x)
    refine (hg.comp x (hes x)).congr_of_eventuallyEq ?_
    filter_upwards [ρ.continuous.continuousAt hgc] with y hy
    simpa using (show g (e y) = chartAt ℂ (ρ x) (ρ y) from hy).symm
  have hval : (Subtype.val : middleLevel W f c → W.carrier) ∘ ρ = e := rfl
  have hdet : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x : ℂ →L[ℝ] ℂ).det := fun x => by
    refine (Sutured.isPositiveFrame_map_iff (S.positive (ρ x)) _).1 ?_
    have h1 := hframe x
    rw [← hval, mfderiv_comp x (S.contMDiff.mdifferentiableAt (by simp))
      ((hρs x).mdifferentiableAt (by simp))] at h1
    exact h1
  set ε' : ℝ := ε * (11 / 16)
  have hε' : 0 < ε' := by have := hε.1; positivity
  have hε'1 : ε' < 1 := by
    show ε * (11 / 16) < 1
    linarith [hε.2]
  have hsmall : ∀ {w : ℂ}, ‖w‖ < 1 → H.endChart.symm w ∈ H.endChart.source := fun {w} hw =>
    H.endChart.map_target (H.endChart_spec.2.2.1.symm ▸ mem_ball_zero_iff.2 hw)
  have hoff : ∀ {w : ℂ}, ‖w‖ < 1 → H.endChart.symm w ∉ ⋃ i, range (H.alpha i) := fun {w} hw hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi (hsmall hw)
  have hscale : ∀ {u : ℂ}, ‖u‖ ≤ 1 → ‖(ε' : ℂ) * u‖ < 1 := fun {u} hu => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε'.le]
    nlinarith [norm_nonneg u]
  -- the landed disc is the chart at the puncture
  have hdisc : ∀ {v : ℂ}, ‖v‖ ≤ 3 / 4 →
      ψ₁ (Z.planePoint (conj v)) = sh (H.endChart.symm ((ε : ℂ) * v)) := fun {v} hv => by
    rw [hagree _ (by rwa [Complex.norm_conj]), hψ _ (by rw [Complex.norm_conj]; linarith),
      Complex.conj_conj]
  have hlevel : ∀ {u : ℂ}, ‖u‖ ≤ 1 →
      levelDisc W f δ c Θ ψ₁ u = e (H.endChart.symm ((ε' : ℂ) * u)) := fun {u} hu => by
    have hn : ‖(11 / 16 : ℝ) • u‖ ≤ 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hu]
    rw [levelDisc, landedPoint, hdisc hn, show (ε : ℂ) * ((11 / 16 : ℝ) • u) = (ε' : ℂ) * u by
      simp [ε', Complex.real_smul]; ring]
    exact (hsh _ (hoff (hscale hu))).2
  have hcen : ρ H.puncture = E.symm 0 := Subtype.ext <| by
    rw [S.eq_levelDisc 0 (mem_ball_self one_pos), smul_zero, hlevel (by simp), mul_zero,
      ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
    rfl
  have hne : ∀ {x}, x ≠ H.puncture → ρ x ≠ E.symm 0 := fun hx h0 =>
    hx (ρ.injective (h0.trans hcen.symm))
  set piece : H.Surface → W.carrier := fun x => capMap W f δ c Θ ψ₁ (e x)
  have hpiece : ∀ {x}, x ∉ H.endChart.symm '' ball 0 ε' → piece x = e x := fun {x} hx => by
    refine IsLanded.capMap_eq_self ?_
    rintro ⟨u, hu, hux⟩
    rw [mem_closedBall_zero_iff] at hu
    rw [hlevel (by linarith)] at hux
    refine hx ⟨_, mem_ball_zero_iff.2 ?_, he.injective hux⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε'.le]
    nlinarith
  have hpieceDisc : ∀ {u : ℂ}, ‖u‖ < 1 →
      piece (H.endChart.symm ((ε' : ℂ) * u)) = capPoint W f δ c Θ ψ₁ u := fun {u} hu => by
    show capMap W f δ c Θ ψ₁ (e _) = _
    rw [← hlevel hu.le, h.capMap_levelDisc F (mem_ball_zero_iff.2 hu)]
  have hderiv : ∀ {x} (_ : x ≠ H.puncture),
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ piece x ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) piece x =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z : middleLevel W f c => capMap W f δ c Θ ψ₁ z) (ρ x)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x) := fun {x} hx => by
    have h1 := (S.contMDiffAt_capMap F h (hne hx)).1
    exact ⟨h1.comp x (hρs x), mfderiv_comp x (h1.mdifferentiableAt (by simp))
      ((hρs x).mdifferentiableAt (by simp))⟩
  -- the parametrisations have the same finger
  have hball : ∀ {r : ℝ}, r ≤ 3 / 4 →
      fingerSet ψ₁ (ball 0 r) = fingerSet ψ (ball 0 r) ∧
      fingerSet ψ₁ (closedBall 0 r) = fingerSet ψ (closedBall 0 r) := fun hr' =>
    ⟨fingerSet_congr hagree (ball_subset_closedBall.trans (closedBall_subset_closedBall hr')),
      fingerSet_congr hagree (closedBall_subset_closedBall hr')⟩
  have hann : fingerSet ψ₁ (closedBall 0 (5 / 8) \ ball 0 (1 / 2)) =
      fingerSet ψ (closedBall 0 (5 / 8) \ ball 0 (1 / 2)) :=
    fingerSet_congr hagree (sdiff_subset.trans (closedBall_subset_closedBall (by norm_num)))
  have htop := fingerTop_congr hc.le hagree
  have hlow : lowerPart W f δ c Θ ψ₁ = lowerPart W f δ c Θ ψ := by
    simp only [BorderedFloer.lowerPart, htop, (hball (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)).1,
      (hball (show (5 / 8 : ℝ) ≤ 3 / 4 by norm_num)).2]
  have hsurf : fingerSurface W f δ c Θ ψ₁ = fingerSurface W f δ c Θ ψ := by
    simp only [fingerSurface, htop, hann, (hball (show (5 / 8 : ℝ) ≤ 3 / 4 by norm_num)).1]
  -- the bodies
  obtain ⟨n, sl, b, hs⟩ := F.exists_isUpperSlabs
  obtain ⟨m, a, hn, hai, had, hau, hbody, hlowdisc, -⟩ := F.exists_alphaBody h hs
  have hgenus : n = k + H.alphaCount := by
    obtain ⟨η⟩ := H.genus_spec
    have h1 : Surface.IsOfType {q | f q = c} (k + H.alphaCount) 0 0 :=
      (Manifold3.isOfType_frontier_handlebody _).of_homeomorph
        (η.symm.trans (he.toHomeomorph.trans (Homeomorph.setCongr hr)))
    exact (F.isOfType_middle hs).genus_unique h1
  have hm : m = H.alphaCount := by omega
  have hbd : range (fun x => column W f δ c Θ 0 (ψ x)) = (𝓡∂ 3).boundary W.carrier :=
    hφ.isEmbedding_boundary.2
  refine ⟨hφ, piece, lowerPart W f δ c Θ ψ₁, upperPart W f δ c Θ ψ₁,
    fun t => -(2 * Real.pi * t), ?_⟩
  intro S' disc outside
  have hdisc' : disc = column W f δ c Θ 0 '' fingerSet ψ₁ (closedBall 0 (1 / 2)) :=
    image_markedDisc.trans (by rw [(hball (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)).2])
  have houtside : outside = column W f δ c Θ 0 '' (fingerSet ψ₁ (ball 0 (1 / 2)))ᶜ :=
    image_markedComplement.trans (by rw [(hball (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)).1])
  have hcircle : ∀ t, ψ₁ (PointedMatchedCircle.Surface.markedCircle Z t) =
      ψ (PointedMatchedCircle.Surface.markedCircle Z t) := fun t => by
    rw [PointedMatchedCircle.Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩]
    refine hagree _ ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  have hS' : S' = fingerSurface W f δ c Θ ψ₁ := by
    rw [← S.image_capMap F h]
    show piece '' {H.puncture}ᶜ ∪ _ = _
    congr 1
    · rw [← hcen, ← image_singleton, ← ρ.image_compl, image_image]
      rfl
    · exact congrArg range (funext fun t => congrArg (column W f δ c Θ 0) (hcircle t).symm)
  rw [hS', hdisc', houtside]
  refine ⟨fun x hx => ⟨(F.height.isInteriorPoint_iff _).2 (S.f_capMap_pos F h (hne hx)),
      (hderiv hx).1, ?_⟩, ?_, ?_, ?_,
    (union_comm _ _).trans F.upperPart_union_lowerPart,
    (inter_comm _ _).trans (F.upperPart_inter_lowerPart h),
    ⟨by rw [hbd]; exact F.lowerPart_inter_boundary h,
      by rw [hbd]; exact F.upperPart_inter_boundary h⟩,
    ?_, ?_, fun j => ?_, fun i => ?_, fun i => ?_, fun x hx => ?_⟩
  · rw [(hderiv hx).2]
    refine Sutured.injective_of_isPositiveFrame (o := W.orientation) (u := v _) ?_
    exact (Sutured.isPositiveFrame_map_iff (S.contMDiffAt_capMap F h (hne hx)).2 _).2 (hdet x)
  · exact (S.isEmbedding_capMap F h).comp
      (ρ.subtype (p := fun x => x ∈ ({H.puncture}ᶜ : Set H.Surface))
        (q := fun z => z ∈ ({E.symm 0}ᶜ : Set (middleLevel W f c)))
        fun x => by simp [← hcen, ρ.injective.eq_iff]).isEmbedding
  · refine ⟨(continuous_const.mul continuous_id).neg.continuousOn, fun s _ t _ hst => ?_, by simp,
      by simp, fun q => ?_⟩
    · exact neg_lt_neg (mul_lt_mul_of_pos_left hst Real.two_pi_pos)
    · show -(2 * Real.pi * (((q : ℝ) + 1 / 2) / ((4 * k : ℕ) : ℝ))) = H.angle q
      rw [hang q, PointedMatchedCircle.midAngle, ← mul_div_assoc]
      push_cast
      rfl
  · -- the ends: near the centre the cap, elsewhere continuity off the puncture
    set κ : ℝ := ε' * (31 / 32)
    have hκ : 0 < κ := by positivity
    set dir : ℝ → ℂ := fun t => Complex.exp (((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I)
    have hdir : ∀ t, ‖dir t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
    intro a ha'
    rcases ha'.2.1.eq_or_lt with h0 | hpos
    · have hK : ContinuousOn (fun p : ℝ × ℝ => ((p.1, p.2 / κ) : ℝ × ℝ))
          (Icc 0 1 ×ˢ Ico 0 κ) := by fun_prop
      have h1 := ((S.continuousOn_capMap_polar F h).comp hK fun p hp =>
        ⟨hp.1, ⟨div_nonneg hp.2.1 hκ.le, (div_lt_one hκ).2 hp.2.2⟩⟩) a
        ⟨ha'.1, h0.le, h0 ▸ hκ⟩
      have hnear : Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) κ ∈ 𝓝[Icc 0 1 ×ˢ Ico 0 1] a :=
        mem_of_superset (inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_snd).mem_nhds
          (show a.2 < κ from h0 ▸ hκ))) fun p hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩
      refine (h1.mono_of_mem_nhdsWithin hnear).congr_of_eventuallyEq_of_mem ?_ ha'
      filter_upwards [hnear] with p hp
      simp only [comp_apply]
      by_cases hp0 : p.2 = 0
      · rw [if_pos hp0, if_pos (by rw [hp0, zero_div]), hcircle]
      · have hq : p.2 / κ < 1 := (div_lt_one hκ).2 hp.2.2
        have hq0 : 0 ≤ p.2 / κ := div_nonneg hp.2.1 hκ.le
        have hn : ‖((p.2 / κ : ℝ) : ℂ) * dir p.1‖ < 1 := by
          rwa [norm_mul, hdir, mul_one, Complex.norm_of_nonneg hq0]
        rw [if_neg hp0, if_neg (div_ne_zero hp0 hκ.ne'), S.eq_levelDisc _ (mem_ball_zero_iff.2 hn),
          hlevel (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)]
        refine congrArg (fun w => capMap W f δ c Θ ψ₁ (e (H.endChart.symm w))) ?_
        simp only [Complex.real_smul, κ]
        push_cast
        have : (ε' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε'.ne'
        field_simp
        simp [dir]
    · have hn : ‖(a.2 : ℂ) * dir a.1‖ < 1 := by
        rw [norm_mul, hdir, mul_one, Complex.norm_of_nonneg hpos.le]
        exact ha'.2.2
      have hx : H.endChart.symm ((a.2 : ℂ) * dir a.1) ≠ H.puncture := fun h0 => by
        have := congrArg H.endChart h0
        rw [H.endChart.right_inv (H.endChart_spec.2.2.1.symm ▸ mem_ball_zero_iff.2 hn),
          H.endChart_spec.2.1] at this
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Complex.exp_ne_zero _) this
      have hpol : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * dir p.1) a := by
        apply Continuous.continuousAt
        fun_prop
      refine ((ContinuousAt.comp (g := piece) (f := fun p : ℝ × ℝ =>
        H.endChart.symm ((p.2 : ℂ) * dir p.1)) (hderiv hx).1.continuousAt
        (ContinuousAt.comp (g := H.endChart.symm) (H.endChart.continuousAt_symm
          (H.endChart_spec.2.2.1.symm ▸ mem_ball_zero_iff.2 hn)) hpol)).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with p hp
      rw [if_neg (ne_of_gt hp)]
      rfl
  · have hup := F.exists_homeomorph_upperPart hs h
    rw [hgenus] at hup
    exact hup
  · show ∃ Φ : lowerPart W f δ c Θ ψ₁ ≃ₜ Manifold3.handlebody (k + H.alphaCount + k),
      ∀ x : lowerPart W f δ c Θ ψ₁, (x : W.carrier) ∈ fingerSurface W f δ c Θ ψ₁ ∪
          column W f δ c Θ 0 '' (fingerSet ψ₁ (ball 0 (1 / 2)))ᶜ ↔
        (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (k + H.alphaCount + k))
    rw [show k + H.alphaCount + k = m + 2 * k by omega]
    exact hbody
  · -- the discs above
    have hbemb : ∀ l, Topology.IsEmbedding (b l) := fun l =>
      ((hs.contMDiff_circle l).continuous.isClosedEmbedding (hs.injective_circle l)).isEmbedding
    obtain ⟨l, hl⟩ := FarFloer.Sutured.SmallIsotopy.exists_range_eq_of_circleSet_eq
      (a := b) (a' := fun j => e ∘ H.beta j) hbemb
      (fun j => he.comp (H.circle_spec.1 j).1.isEmbedding)
      (fun l l' hll => by
        show Disjoint (range (b l)) (range (b l'))
        rw [hs.range_circle, hs.range_circle]
        exact (hs.slabsInBody.disjoint hll).mono (image_subset_range _ _)
          (image_subset_range _ _))
      (FarFloer.Sutured.SmallIsotopy.pairwise_disjoint_comp he.injective H.circle_spec.2.2.1)
      (by
        simp only [Manifold3.circleSet, range_comp, ← image_iUnion]
        exact hb.trans hs.iUnion_range_circle.symm) j
    obtain ⟨D, hD, hDs, hDb, hDr⟩ := F.exists_upperDiscs hs h (fun _ => Homeomorph.refl _)
      continuous_snd (fun _ => rfl) (fun _ _ _ => rfl) l
    refine ⟨D, hD, hDs, hDb, hDr.trans ?_⟩
    have hid : (Homeomorph.refl {q | f q = c}) '' (Subtype.val ⁻¹' range (b l)) =
        Subtype.val ⁻¹' range (b l) := image_id _
    have hsub : range (b l) ⊆ {q | f q = c} := fun q hq =>
      (hs.iUnion_range_circle.le (mem_iUnion.2 ⟨l, hq⟩)).1
    rw [hid, Subtype.image_preimage_coe, inter_eq_right.2 hsub, ← hl, range_comp]
    refine image_congr fun y hy => (hpiece ?_).symm
    rintro ⟨w, hw, rfl⟩
    exact disjoint_left.1 (H.circle_spec.1 j).2 hy (hsmall ((mem_ball_zero_iff.1 hw).trans hε'1))
  · -- the discs below
    have haemb : ∀ l, Topology.IsEmbedding (a l) := fun l =>
      ((hai l).1.continuous.isClosedEmbedding (hai l).2.1).isEmbedding
    obtain ⟨l, hl⟩ := FarFloer.Sutured.SmallIsotopy.exists_range_eq_of_circleSet_eq
      (a := a) (a' := fun i => e ∘ H.alpha i) haemb
      (fun i => he.comp (H.circle_spec.2.1 i).1.isEmbedding) had
      (FarFloer.Sutured.SmallIsotopy.pairwise_disjoint_comp he.injective H.circle_spec.2.2.2)
      (by
        simp only [Manifold3.circleSet, range_comp, ← image_iUnion]
        exact ha.trans hau.symm) i
    obtain ⟨D, hD, hDs, hDb, hDr⟩ := hlowdisc l
    refine ⟨D, hD, hDs, hDb, hDr.trans ?_⟩
    rw [← hl, range_comp]
    refine image_congr fun y hy => (hpiece ?_).symm
    rintro ⟨w, hw, rfl⟩
    exact hoff ((mem_ball_zero_iff.1 hw).trans hε'1) (mem_iUnion.2 ⟨i, hy⟩)
  · -- the strips over the cores
    obtain ⟨D, hD, hDs, hDb, hDr⟩ := hcore i
    rw [← hlow] at hDs
    rw [← hsurf, ← (hball (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)).1] at hDb
    refine ⟨D, hD, hDs, hDb, hDr.trans ?_⟩
    have hray : ∀ {w : ℂ} {t : ℝ}, 0 ≤ t → ‖w‖ < 1 → ‖(t : ℂ) * w‖ < 1 →
        H.endChart.symm w ∈ range (H.arc i) → H.endChart.symm ((t : ℂ) * w) ∈ range (H.arc i) := by
      intro w t ht hw htw hm
      rw [H.arc_rays _ _ (mem_ball_zero_iff.2 hw)] at hm
      rw [H.arc_rays _ _ (mem_ball_zero_iff.2 htw)]
      rcases hm with h0 | ⟨q, hq, hwq⟩
      · exact .inl (by rw [h0, mul_zero])
      · refine .inr ⟨q, hq, ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.ofReal_mul, mul_assoc,
          ← hwq]
    have harcA : ∀ {y}, y ∈ range (H.arc i) → y ∉ ⋃ l, range (H.alpha l) := fun {y} hy hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 l) hy hl
    have hinj := hsh.injOn he.injective
    have hball' : ∀ {w : ℂ}, ‖w‖ < 1 → ε / 2 ≤ ‖w‖ → H.endChart.symm w ∈ range (H.arc i) →
        sh (H.endChart.symm w) ∈ ψ '' PointedMatchedCircle.Surface.handleCore Z i := by
      intro w hw hge hm
      refine (hψcore i).ge ⟨mem_image_of_mem sh hm, ?_⟩
      rintro ⟨_, ⟨w', hw', rfl⟩, he'⟩
      have hw1 : ‖w'‖ < 1 := (mem_ball_zero_iff.1 hw').trans (by linarith [hε.2])
      have := congrArg H.endChart (hinj (hoff hw1) (hoff hw) he')
      rw [H.endChart.right_inv (H.endChart_spec.2.2.1.symm ▸ mem_ball_zero_iff.2 hw1),
        H.endChart.right_inv (H.endChart_spec.2.2.1.symm ▸ mem_ball_zero_iff.2 hw)] at this
      rw [this, mem_ball_zero_iff] at hw'
      linarith
    ext q
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, ⟨s, hs', rfl⟩, rfl⟩)
      swap
      · exact .inr ⟨s, hs', rfl⟩
      obtain ⟨hx1, hx2⟩ := (hψcore i).le hx
      obtain ⟨y, hy, rfl⟩ := hx1
      by_cases hyd : y ∈ H.endChart.symm '' ball 0 ε'
      · obtain ⟨w, hw, rfl⟩ := hyd
        rw [mem_ball_zero_iff] at hw
        have hw1 := hw.trans hε'1
        have hge : ε / 2 ≤ ‖w‖ := not_lt.1 fun hlt =>
          hx2 ⟨_, ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩, rfl⟩
        set z : ℂ := w / (ε : ℂ)
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
        have hzw : (ε : ℂ) * z = w := mul_div_cancel₀ _ hεc
        have hzn : ‖z‖ = ‖w‖ / ε := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        have hzl : ‖z‖ < 11 / 16 := by
          rw [hzn, div_lt_iff₀ hε.1, mul_comm]
          exact hw
        have hz2 : 1 / 2 ≤ ‖z‖ := by
          rw [hzn, le_div_iff₀ hε.1]
          linarith
        have hxz : sh (H.endChart.symm w) = ψ₁ (Z.planePoint (conj z)) := by
          rw [hdisc (by linarith), hzw]
        have htopz : fingerTop c ψ (sh (H.endChart.symm w)) = floorHeight c ‖z‖ := by
          rw [← htop, hxz, fingerTop_planePoint c ψ₁ (by rw [Complex.norm_conj]; linarith),
            Complex.norm_conj]
        rcases hz2.eq_or_lt with heq | hlt
        · obtain ⟨s, hs', hss⟩ := hx
          refine .inr ⟨s, hs', ?_⟩
          simp only
          rw [hss, htopz, floorHeight_of_le_half hc heq.ge]
        · obtain ⟨u, ⟨hu, hu0⟩, hpu, hru⟩ := exists_capPolar_eq (w := z) ⟨hlt, hzl⟩
          rw [mem_ball_zero_iff] at hu
          have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.2 hu0
          refine .inl ⟨H.endChart.symm ((ε' : ℂ) * u), ⟨?_, fun h0 => ?_⟩, ?_⟩
          · have hue : (ε' : ℂ) * u = ((11 / 16 * (‖u‖ / capRadius ‖u‖) : ℝ) : ℂ) * w := by
              have hcr : (capRadius ‖u‖ : ℂ) ≠ 0 := by
                rw [hru]
                exact Complex.ofReal_ne_zero.2 (by linarith)
              have hu' : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hun.ne'
              rw [← hzw, ← hpu, capPolar, Complex.real_smul]
              push_cast [ε']
              field_simp
            have hcr' : 0 ≤ capRadius ‖u‖ := by rw [hru]; exact norm_nonneg _
            rw [hue]
            exact hray (by positivity) hw1 (hue ▸ hscale hu.le) hy
          · have h1 := congrArg H.endChart h0
            rw [H.endChart.right_inv
              (H.endChart_spec.2.2.1.symm ▸ mem_ball_zero_iff.2 (hscale hu.le)),
              H.endChart_spec.2.1] at h1
            exact mul_ne_zero (Complex.ofReal_ne_zero.2 hε'.ne') hu0 h1
          · show piece _ = column W f δ c Θ (fingerTop c ψ (sh (H.endChart.symm w))) _
            rw [hpieceDisc hu, htopz, hxz, capPoint, hpu, hru, landedPoint,
              floorHeight_of_half_lt hc hlt]
      · refine .inl ⟨y, ⟨hy, fun h0 => hyd ?_⟩, ?_⟩
        · rw [h0]
          exact ⟨0, mem_ball_self hε', by rw [← H.endChart_spec.2.1,
            H.endChart.left_inv H.endChart_spec.1]⟩
        · show piece y = column W f δ c Θ (fingerTop c ψ (sh y)) (sh y)
          rw [hpiece hyd, fingerTop_eq_of_notMem hc.le ?_, (hsh y (harcA hy)).2]
          rintro ⟨z, hz, hzy⟩
          rw [mem_ball_zero_iff] at hz
          simp only [hψ z (by linarith)] at hzy
          have hn : ‖(ε : ℂ) * conj z‖ < ε' := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le, Complex.norm_conj]
            show ε * ‖z‖ < ε * (11 / 16)
            exact mul_lt_mul_of_pos_left (by linarith) hε.1
          exact hyd ⟨_, mem_ball_zero_iff.2 hn,
            hinj (hoff (hn.trans hε'1)) (harcA hy) hzy⟩
    · rintro (⟨y, ⟨hy, hy0⟩, rfl⟩ | ⟨s, hs', rfl⟩)
      swap
      · exact .inr ⟨ψ s, mem_image_of_mem ψ hs', rfl⟩
      rw [mem_singleton_iff] at hy0
      by_cases hyd : y ∈ H.endChart.symm '' ball 0 ε'
      · obtain ⟨w, hw, rfl⟩ := hyd
        rw [mem_ball_zero_iff] at hw
        set u : ℂ := w / (ε' : ℂ)
        have hεc : (ε' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε'.ne'
        have huw : (ε' : ℂ) * u = w := mul_div_cancel₀ _ hεc
        have hu : ‖u‖ < 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε'.le, div_lt_one hε']
          exact hw
        have hu0 : u ≠ 0 := fun h0 => hy0 (by
          rw [← huw, h0, mul_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1])
        have hr' := capRadius_mem ⟨norm_pos_iff.2 hu0, hu⟩
        have hn := norm_capPolar hu0
        have hn1 : ‖(ε : ℂ) * capPolar u‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le, hn]
          nlinarith [hr'.1, hr'.2, hε.1, hε.2]
        refine .inl ⟨sh (H.endChart.symm ((ε : ℂ) * capPolar u)), ?_, ?_⟩
        · refine hball' hn1 ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le, hn]
            nlinarith [hr'.1, hε.1]
          · have hue : (ε : ℂ) * capPolar u =
                ((capRadius ‖u‖ / ‖u‖ * (16 / 11) : ℝ) : ℂ) * w := by
              have hu' : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hu0).ne'
              rw [← huw, capPolar, Complex.real_smul]
              push_cast [ε']
              field_simp
            have hcr' : 0 ≤ capRadius ‖u‖ := by linarith [hr'.1]
            rw [hue]
            exact hray (by positivity) (hw.trans hε'1) (hue ▸ hn1) hy
        · show column W f δ c Θ (fingerTop c ψ _) _ = piece (H.endChart.symm w)
          rw [← hdisc (v := capPolar u) (by rw [hn]; linarith [hr'.2]), ← htop,
            fingerTop_planePoint c ψ₁ (by rw [Complex.norm_conj, hn]; linarith [hr'.2]),
            Complex.norm_conj, hn, ← huw, hpieceDisc hu, floorHeight_of_half_lt hc hr'.1]
          rfl
      · refine .inl ⟨sh y, (hψcore i).ge ⟨mem_image_of_mem sh hy, ?_⟩, ?_⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, hwy⟩
          rw [mem_ball_zero_iff] at hw
          have hw' : ‖w‖ < ε' := by
            show ‖w‖ < ε * (11 / 16)
            linarith [hε.1]
          exact hyd ⟨w, mem_ball_zero_iff.2 hw', hinj (hoff (hw'.trans hε'1)) (harcA hy) hwy⟩
        · show column W f δ c Θ (fingerTop c ψ (sh y)) (sh y) = piece y
          rw [hpiece hyd, fingerTop_eq_of_notMem hc.le ?_, (hsh y (harcA hy)).2]
          rintro ⟨z, hz, hzy⟩
          rw [mem_ball_zero_iff] at hz
          simp only [hψ z (by linarith)] at hzy
          have hn : ‖(ε : ℂ) * conj z‖ < ε' := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le, Complex.norm_conj]
            show ε * ‖z‖ < ε * (11 / 16)
            exact mul_lt_mul_of_pos_left (by linarith) hε.1
          exact hyd ⟨_, mem_ball_zero_iff.2 hn,
            hinj (hoff (hn.trans hε'1)) (harcA hy) hzy⟩
  · obtain ⟨γ, hγ0, hγev, hγd, hγf⟩ := S.exists_coorientation F h (hne hx)
    have cyc : ∀ {q : W.carrier} {u x y : TangentSpace (𝓡∂ 3) q},
        Sutured.IsPositiveFrame W.orientation q ![u, x, y] →
          Sutured.IsPositiveFrame W.orientation q ![x, y, u] := fun {q u x y} hu => by
      have h' := isPositiveFrame_rotate hu one_pos
      rwa [show (1 : ℝ) • u = u from one_smul ℝ u] at h'
    have h2 := cyc ((Sutured.isPositiveFrame_map_iff (cyc (cyc hγf))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x)).2 (hdet x))
    obtain ⟨B, hB, hBo⟩ := h2
    refine ⟨γ, B, hγ0, hγev, hγd, hB _, (hB _).trans ?_, (hB _).trans ?_, hBo⟩
    · exact (DFunLike.congr_fun (hderiv hx).2 (1 : ℂ)).symm
    · exact (DFunLike.congr_fun (hderiv hx).2 Complex.I).symm

end FloerTheory.BorderedSides

end FurtherProofs.ImmersedCurves
