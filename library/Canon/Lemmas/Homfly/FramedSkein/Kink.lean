/-
The circle relation beside a component, from a kink.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.Curl.OrientedSmoothing
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.Curl.Mirror
import Canon.Lemmas.Skein.FlatChart

/-!
# The circle relation beside a component, from a kink

The crossing relation and the framing relation of the framed HOMFLYPT skein determine the value
of a trivial circle beside a component of a link: a kink of either sign is `a^{±1}` times the
strand, the two kinks differ by a change of the crossing, and the oriented smoothing of the kink
is the strand with a circle beside it.  So `z [b ⊔ O] = (a - a⁻¹) [b]`.

## Main statements

* `Skein.StripSurgery.runsAlong_surgery`: centre lines of surgeries which follow each other.
* `Skein.StripSurgery.isFramedSkeinTriple_surgery_curl`: the triple of the kink.
* `Skein.StripSurgery.isFramingTwistAt_surgery_turnAngle`: one more turn of a strip twists a
  component.
* `Homfly.exists_smul_circle_beside_eq`: the relation.
* `Homfly.FramedSkein.exists_smul_mk_circle_eq`: in the skein.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Skein.StripSurgery

variable {n m m' : ℕ} {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ}

/-- On the window the core of the replaced band is the image of the core of the strip. -/
theorem surgery_core_apply (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    surgery b φ i₀ t₀ c e S ℓ (Fin.castAdd m i₀) (t₀ + c * t, 0) = φ (S (t, 0)) := by
  have := surgery_strip_apply h hS (ℓ := ℓ) ht (s := 0) ⟨by norm_num, by norm_num⟩
  rwa [mul_zero] at this

/-- Centre lines of two surgeries follow each other outside `φ '' T` as soon as the cores of the
strips and loops do outside `T`, in the direction of increasing parameters. -/
theorem runsAlong_surgery (h : IsWide I o b φ i₀ t₀ c e) (hc : 0 < c)
    {S S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ' : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0])
    (hS' : ∀ t s, 2 ≤ |t| → S' (t, s) = !₂[t, s / 4, 0]) {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hstrip : ∀ t, |t| ≤ 2 → S (t, 0) ∉ T → ∃ (δ : ℝ) (g : ℝ → ℝ), 0 < δ ∧
      StrictMonoOn g (Ioo (t - δ) (t + δ)) ∧
      ((∀ w ∈ Ioo (t - δ) (t + δ), g w ∈ Icc (-3 : ℝ) 3 ∧ S' (g w, 0) = S (w, 0)) ∨
        ∃ j, ∀ w ∈ Ioo (t - δ) (t + δ), ℓ' j (g w, 0) = S (w, 0)))
    (hloop : ∀ j τ, ℓ j (τ, 0) ∉ T → ∃ (δ : ℝ) (g : ℝ → ℝ), 0 < δ ∧
      StrictMonoOn g (Ioo (τ - δ) (τ + δ)) ∧
      ((∀ w ∈ Ioo (τ - δ) (τ + δ), g w ∈ Icc (-3 : ℝ) 3 ∧ S' (g w, 0) = ℓ j (w, 0)) ∨
        ∃ j', ∀ w ∈ Ioo (τ - δ) (τ + δ), ℓ' j' (g w, 0) = ℓ j (w, 0))) :
    Homfly.RunsAlong (φ '' T) (surgery b φ i₀ t₀ c e S ℓ) (surgery b φ i₀ t₀ c e S' ℓ') := by
  intro i τ hτ
  induction i using Fin.addCases with
  | left i =>
    by_cases hi : i = i₀
    · subst hi
      by_cases ht : |coord t₀ c τ| ≤ 2
      · have hval : ∀ u, |coord t₀ c u| ≤ 3 →
            surgery b φ i t₀ c e S ℓ (Fin.castAdd m i) (u, 0) = φ (S (coord t₀ c u, 0)) :=
          fun u hu => by
            rw [surgery_castAdd, strip_eq_of_le h hS hu (by simp), mul_zero]
        rw [hval τ (by linarith)] at hτ
        obtain ⟨δ, g, hδ, hg, hcase⟩ := hstrip _ ht fun hmem => hτ (mem_image_of_mem φ hmem)
        set k := round (τ - t₀)
        have hLτ : (τ - t₀ - k) / c = coord t₀ c τ := rfl
        have hev : ∀ᶠ u in 𝓝 τ, |coord t₀ c u| ≤ 3 ∧ coord t₀ c u = (u - t₀ - k) / c ∧
            (u - t₀ - k) / c ∈ Ioo (coord t₀ c τ - δ) (coord t₀ c τ + δ) := by
          refine ((continuous_abs_coord t₀).continuousAt.eventually
            (eventually_le_nhds (by linarith : |coord t₀ c τ| < 3))).and
            ((eventually_coord_eq h (by linarith)).and ?_)
          have hL : ContinuousAt (fun u : ℝ => (u - t₀ - k) / c) τ := by fun_prop
          exact hL (Ioo_mem_nhds (by dsimp only; rw [hLτ]; linarith)
            (by dsimp only; rw [hLτ]; linarith))
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
        rw [Real.ball_eq_Ioo] at hball
        have hmono : StrictMonoOn (fun u : ℝ => g ((u - t₀ - k) / c)) (Ioo (τ - ε) (τ + ε)) :=
          fun x hx y hy hxy => hg (hball x hx).2.2 (hball y hy).2.2
            (div_lt_div_of_pos_right (by linarith) hc)
        rcases hcase with hw | ⟨j, hw⟩
        · refine ⟨Fin.castAdd m' i, ε, fun u => t₀ + c * g ((u - t₀ - k) / c), hε,
            fun x hx y hy hxy => ?_, fun u hu => ?_⟩
          · have := mul_lt_mul_of_pos_left (hmono hx hy hxy) hc
            dsimp only at this ⊢
            linarith
          · obtain ⟨h3, heq, hmem⟩ := hball u hu
            rw [surgery_core_apply h hS' (hw _ hmem).1, hval u h3, heq, (hw _ hmem).2]
        · refine ⟨Fin.natAdd n j, ε, _, hε, hmono, fun u hu => ?_⟩
          obtain ⟨h3, heq, hmem⟩ := hball u hu
          rw [surgery_natAdd, hval u h3, heq]
          exact congrArg φ (hw _ hmem)
      · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
          ((continuous_abs_coord t₀).continuousAt.eventually (lt_mem_nhds (not_le.1 ht)))
        rw [Real.ball_eq_Ioo] at hball
        refine ⟨Fin.castAdd m' i, ε, id, hε, strictMonoOn_id, fun u hu => ?_⟩
        rw [id, surgery_castAdd, surgery_castAdd, strip_eq_of_gt h hS' (hball u hu),
          strip_eq_of_gt h hS (hball u hu)]
    · refine ⟨Fin.castAdd m' i, 1, id, one_pos, strictMonoOn_id, fun u _ => ?_⟩
      rw [id, surgery_castAdd, surgery_castAdd, strip_eq_of_ne hi, strip_eq_of_ne hi]
  | right j =>
    rw [surgery_natAdd] at hτ
    obtain ⟨δ, g, hδ, hg, hw | ⟨j', hw⟩⟩ := hloop j τ fun hmem => hτ (mem_image_of_mem φ hmem)
    · refine ⟨Fin.castAdd m' i₀, δ, fun u => t₀ + c * g u, hδ, fun x hx y hy hxy => ?_,
        fun u hu => ?_⟩
      · have := mul_lt_mul_of_pos_left (hg hx hy hxy) hc
        dsimp only
        linarith
      · rw [surgery_core_apply h hS' (hw u hu).1, surgery_natAdd, (hw u hu).2]
    · refine ⟨Fin.natAdd n j', δ, g, hδ, hg, fun u hu => ?_⟩
      rw [surgery_natAdd, surgery_natAdd]
      exact congrArg φ (hw u hu)

/-- A point of the curl outside the cube of the crossing is in the plane of the walk. -/
theorem curl_two_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ stripSet Curl.curl (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)))
    (hout : p ∉ Curl.crossChart '' standardBall) : p 2 = 0 := by
  have hp' : p ∈ stripSet Curl.detour
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) := by
    have : p ∈ stripSet Curl.curl (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) \
        Curl.crossChart '' standardBall := ⟨hp, hout⟩
    rw [Curl.curl_diff_eq_detour_diff] at this
    exact this.1
  rcases hp' with ⟨q, -, rfl⟩ | hl
  · simp [Curl.detour, Curl.strip]
  · simp at hl

/-- **The triple of the kink**: the curl, the curl with the other strand on top and the bump with
the loop below the crossing, by surgery along a flat strip. -/
theorem isFramedSkeinTriple_surgery_curl (h : IsWide I o b φ i₀ t₀ c e) (hc : 0 < c) :
    Homfly.IsFramedSkeinTriple o (surgery b φ i₀ t₀ c e Curl.curl Fin.elim0)
      (surgery b φ i₀ t₀ c e Curl.curlMirror Fin.elim0)
      (surgery b φ i₀ t₀ c e Curl.bump fun _ : Fin 1 => Curl.squareLoop 1 0 0) := by
  set ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := Fin.elim0
  have hp := Curl.isStripOn_curl ℓ
  have hm := Curl.isStripOn_curlMirror ℓ
  have hz := Curl.isStripOn_bump_squareLoop_first
  have hsub := Curl.crossChart_image_subset
  have hcross : ∀ t₁ e₁ : ℝ, |e₁| = 1 → ∀ σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, t₁ + 1 / 80 * t ∈ Icc (-3 : ℝ) 3 ∧
        Curl.curl (t₁ + 1 / 80 * t, e₁ * s) = Curl.crossChart (σ (t, s))) →
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, t₁ + 1 / 80 * t ∈ Icc (-3 : ℝ) 3 ∧
        Curl.curlMirror (t₁ + 1 / 80 * t, e₁ * s) = Curl.crossChart (σ' (t, s))) →
      ∃ (i : Fin (n + 0)) (t₂ c₂ e₂ : ℝ), 0 < c₂ ∧ |e₂| = 1 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          surgery b φ i₀ t₀ c e Curl.curl ℓ i (t₂ + c₂ * t, e₂ * s) =
            φ (Curl.crossChart (σ (t, s))) ∧
          surgery b φ i₀ t₀ c e Curl.curlMirror ℓ i (t₂ + c₂ * t, e₂ * s) =
            φ (Curl.crossChart (σ' (t, s))) := by
    intro t₁ e₁ he₁ σ σ' hσ hσ'
    refine ⟨Fin.castAdd 0 i₀, t₀ + c * t₁, c * (1 / 80), e * e₁, by positivity, ?_,
      fun t ht s hs => ?_⟩
    · rw [abs_mul, h.abs_e, he₁, one_mul]
    · obtain ⟨hmem, heq⟩ := hσ t ht s hs
      have hes : e₁ * s ∈ Icc (-1 : ℝ) 1 := by
        apply abs_le.1
        rw [abs_mul, he₁, one_mul]
        exact abs_le.2 hs
      rw [← heq, ← (hσ' t ht s hs).2, ← surgery_strip_apply h hp.flat (ℓ := ℓ) hmem hes,
        ← surgery_strip_apply h hm.flat (ℓ := ℓ) hmem hes]
      constructor <;> ring_nf
  have himage : ∀ P : Set (EuclideanSpace ℝ (Fin 3)),
      φ '' (Curl.crossChart '' P) = (fun p => φ (Curl.crossChart p)) '' P :=
    fun P => image_image _ _ _
  refine ⟨fun p => φ (Curl.crossChart p),
    h.isOrientedBall.comp_euclidean Curl.isOrientedBall_crossChart hsub,
    isBandFamily_surgery h hp, isBandFamily_surgery h hm, isBandFamily_surgery h hz,
    hcross _ _ (abs_one) overStrip oppositeUnderStrip Curl.curl_over Curl.curlMirror_under,
    hcross _ _ (by norm_num) underStrip oppositeOverStrip Curl.curl_under Curl.curlMirror_over,
    ?_, fun i s t ht hout => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← himage, ← himage, bandSet_surgery_inter h hp hsub, Curl.curl_inter]
  · induction i using Fin.addCases with
    | left i =>
      simp only [surgery_castAdd] at hout ⊢
      by_cases hi : i = i₀ ∧ |coord t₀ c s| ≤ 3
      · obtain ⟨rfl, hs⟩ := hi
        rw [strip_eq_of_le h hp.flat hs ht] at hout ⊢
        rw [strip_eq_of_le h hm.flat hs ht, Curl.curlMirror_eq]
        have hmem : Curl.curl (coord t₀ c s, e * t) ∈ stripSet Curl.curl ℓ :=
          Or.inl (mem_image_of_mem _ ⟨abs_le.1 hs, abs_le.1 (by
            rwa [abs_mul, h.abs_e, one_mul])⟩)
        have h0 := curl_two_eq_zero hmem fun ⟨q, hq, hq'⟩ => hout ⟨q, hq, congrArg φ hq'⟩
        congr 1
        ext k
        fin_cases k <;> simp [Curl.reflect, h0]
      · by_cases hi' : i = i₀
        · subst hi'
          have hs := not_le.1 fun hs => hi ⟨rfl, hs⟩
          rw [(strip_eq_of_lt_abs h hp.flat hs ht).1, (strip_eq_of_lt_abs h hm.flat hs ht).1]
        · rw [strip_eq_of_ne hi', strip_eq_of_ne hi']
    | right j => exact j.elim0
  · rw [← himage, ← himage, bandSet_surgery_inter h hz hsub, Curl.stripSet_bump_squareLoop,
      Curl.bump_inter]
  · rw [← himage, bandSet_surgery_diff h hz hsub, bandSet_surgery_diff h hp hsub,
      Curl.stripSet_bump_squareLoop, Curl.curl_diff_eq_bump_diff]
  · rw [← himage]
    refine runsAlong_surgery h hc hp.flat hz.flat (fun t ht hout => ?_) fun j => j.elim0
    obtain ⟨δ, g, hδ, hg, hw | hw⟩ := Curl.curl_follows ht hout
    exacts [⟨δ, g, hδ, hg, Or.inl hw⟩, ⟨δ, g, hδ, hg, Or.inr ⟨0, hw⟩⟩]
  · rw [← himage]
    refine runsAlong_surgery h hc hz.flat hp.flat (fun t ht hout => ?_) fun j τ hout => ?_
    · obtain ⟨δ, g, hδ, hg, hw⟩ := Curl.bump_follows ht hout
      exact ⟨δ, g, hδ, hg, Or.inl hw⟩
    · obtain ⟨δ, g, hδ, hg, hw⟩ := Curl.squareLoop_follows hout
      exact ⟨δ, g, hδ, hg, Or.inl hw⟩

/-- Strips and loops joined by germs give isotopic numbered bands. -/
theorem isotopic_surgery_bands [T2Space M] (h : IsWide I o b φ i₀ t₀ c e)
    {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hiso : StripIsotopic S₀ ℓ₀ S₁ ℓ₁)
    (h0 : IsStripOn 1 S₀ ℓ₀) (h1 : IsStripOn 1 S₁ ℓ₁) :
    OrientedLinkClass.mk (surgery b φ i₀ t₀ c e S₀ ℓ₀) (isBandFamily_surgery h h0) =
      OrientedLinkClass.mk (surgery b φ i₀ t₀ c e S₁ ℓ₁) (isBandFamily_surgery h h1) := by
  obtain ⟨S, ℓ, hS, hend, hℓ, hgerm, rfl, rfl, rfl, rfl⟩ := hiso
  exact Quotient.sound (OrientedFramedLink.isotopic_of_isBandGerm_family
    (contMDiff_surgery h hS hend hℓ) (fun u hu => isBandGerm_surgery h (hgerm u hu))
    (isBandFamily_surgery h h0) (isBandFamily_surgery h h1))

/-- One more turn of the model strip is a positive twist of the framing of the component which
runs through the strip. -/
theorem isFramingTwistAt_surgery_turnAngle [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) (k : ℤ) :
    Function.update (surgery b φ i₀ t₀ c e (angleStrip (turnAngle k)) Fin.elim0)
        (Fin.castAdd 0 i₀)
        (surgery b φ i₀ t₀ c e (angleStrip (turnAngleSucc k)) Fin.elim0 (Fin.castAdd 0 i₀)) =
      surgery b φ i₀ t₀ c e (angleStrip (turnAngleSucc k)) Fin.elim0 ∧
    IsFramingTwistAt o (surgery b φ i₀ t₀ c e (angleStrip (turnAngle k)) Fin.elim0)
      (Fin.castAdd 0 i₀)
      (surgery b φ i₀ t₀ c e (angleStrip (turnAngleSucc k)) Fin.elim0 (Fin.castAdd 0 i₀)) := by
  have hA := isStripOn_turnAngle k Fin.elim0
  have hB := isStripOn_turnAngleSucc k Fin.elim0
  have hupd : Function.update (surgery b φ i₀ t₀ c e (angleStrip (turnAngle k)) Fin.elim0)
      (Fin.castAdd 0 i₀)
      (surgery b φ i₀ t₀ c e (angleStrip (turnAngleSucc k)) Fin.elim0 (Fin.castAdd 0 i₀)) =
      surgery b φ i₀ t₀ c e (angleStrip (turnAngleSucc k)) Fin.elim0 := by
    rw [Function.update_eq_iff]
    refine ⟨rfl, fun i hi => ?_⟩
    induction i using Fin.addCases with
    | left i =>
      have hi' : i ≠ i₀ := fun h' => hi (h' ▸ rfl)
      funext p
      rw [surgery_castAdd, surgery_castAdd, strip_eq_of_ne hi', strip_eq_of_ne hi']
    | right j => exact j.elim0
  refine ⟨hupd, isBandFamily_surgery h hA, hupd.symm ▸ isBandFamily_surgery h hB,
    ⟨id, strictMono_id, fun s => ?_⟩, surgeryLink h hA, surgeryLink h hB, rfl, ?_,
    isFramingTwist_turnAngleSucc h Fin.elim0 k⟩
  · simp only [id, surgery_castAdd]
    by_cases hs : |coord t₀ c s| ≤ 3
    · rw [strip_eq_of_le h hA.flat hs (by simp), strip_eq_of_le h hB.flat hs (by simp)]
      simp [angleStrip]
    · rw [(strip_eq_of_lt_abs h hA.flat (not_le.1 hs) (by simp)).1,
        (strip_eq_of_lt_abs h hB.flat (not_le.1 hs) (by simp)).1]
  · rw [hupd]
    rfl

/-- The surgery along the flat strip does not change the link. -/
theorem mk_surgery_flat (h : IsWide I o b φ i₀ t₀ c e) :
    OrientedLinkClass.mk (surgery b φ i₀ t₀ c e (angleStrip (turnAngle 0)) Fin.elim0)
        (isBandFamily_surgery h (isStripOn_turnAngle 0 Fin.elim0)) =
      OrientedLinkClass.mk b h.isBandFamily := by
  refine Quotient.sound (OrientedFramedLink.isotopic_of_eqOn_strip h.isBandFamily
    (isBandFamily_surgery h (isStripOn_turnAngle 0 Fin.elim0)) fun i s t ht => ?_).symm
  refine (surgery_castAdd (ℓ := Fin.elim0) i ▸ ?_ :
    surgery b φ i₀ t₀ c e (angleStrip (turnAngle 0)) Fin.elim0 (Fin.castAdd 0 i) (s, t) =
      b i (s, t))
  rcases strip_cases h (isStripOn_turnAngle 0 Fin.elim0).flat i s ht with
    ⟨rfl, hs, heq⟩ | ⟨heq, -, -⟩
  · rw [heq, h.apply_eq hs ht]
    simp [angleStrip, turnAngle]
  · exact heq

end Skein.StripSurgery

namespace Homfly

open Skein StripSurgery

variable {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {P : Type*} [AddCommGroup P]
  [Module R P]

/-- **The circle beside a component.**  A function of the isotopy classes of framed oriented links
of an oriented three-manifold with the crossing relation at `z` and the framing relation at the
unit `a` satisfies, for every link with a component `i₀`, the relation
`z f (b₁ ⊔ O) = (a - a⁻¹) f b` for some link `b₁` isotopic to `b` and a small circle `O` in a
ball which misses `b₁`. -/
theorem exists_smul_circle_beside_eq [T2Space M] (hE : Module.finrank ℝ E = 3) {a : Rˣ} {z : R}
    (f : OrientedLinkClass I M → P)
    (htriple : ∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        z • f (OrientedLinkClass.mk bz hz))
    (htwist : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) =
        (a : R) • f (OrientedLinkClass.mk b hb))
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i₀ : Fin n) :
    ∃ (b₁ : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (hb₁ : IsBandFamily I b₁)
      (hb₂ : IsBandFamily I (Fin.append b₁ (circleBand φ))),
      OrientedLinkClass.mk b₁ hb₁ = OrientedLinkClass.mk b hb ∧ IsOrientedBall o φ ∧
      Disjoint (φ '' standardBall) (bandSet b₁) ∧
      z • f (OrientedLinkClass.mk (Fin.append b₁ (circleBand φ)) hb₂) =
        ((a : R) - ↑a⁻¹) • f (OrientedLinkClass.mk b hb) := by
  -- a flat strip on a thinner band
  obtain ⟨c, hc, w₀, hw₀, hW⟩ := exists_isWide_thinBand_at o hE hb.isBandGerm i₀ 0
  obtain ⟨φ, h⟩ := hW (min w₀ 1) (lt_min hw₀ one_pos) (min_le_left _ _)
  have hclass : OrientedLinkClass.mk (thinBand (min w₀ 1) b) h.isBandFamily =
      OrientedLinkClass.mk b hb :=
    Quotient.sound (OrientedFramedLink.isotopic_thinBand hb (lt_min hw₀ one_pos)
      (min_le_right _ _)).symm
  set b' := thinBand (min w₀ 1) b
  set ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := Fin.elim0 with hℓ
  have hflat : angleStrip (turnAngle 0) =
      fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
    funext q
    simp [angleStrip, turnAngle]
  have hbase := (mk_surgery_flat h).trans hclass
  -- the twist
  have htw : ∀ k : ℤ,
      f (OrientedLinkClass.mk (surgery b' φ i₀ 0 c 1 (angleStrip (turnAngleSucc k)) ℓ)
          (isBandFamily_surgery h (isStripOn_turnAngleSucc k ℓ))) =
        (a : R) • f (OrientedLinkClass.mk (surgery b' φ i₀ 0 c 1 (angleStrip (turnAngle k)) ℓ)
          (isBandFamily_surgery h (isStripOn_turnAngle k ℓ))) := fun k => by
    obtain ⟨hupd, hat⟩ := isFramingTwistAt_surgery_turnAngle h k
    have key := htwist _ _ _ _ hat.1 hat.2.1 hat
    simp only [hupd] at key
    exact key
  -- the two kinks
  have hK : f (OrientedLinkClass.mk (surgery b' φ i₀ 0 c 1 Curl.curl ℓ)
      (isBandFamily_surgery h (Curl.isStripOn_curl ℓ))) =
      (a : R) • f (OrientedLinkClass.mk b hb) := by
    have hiso : StripIsotopic Curl.curl ℓ (angleStrip (turnAngleSucc 0)) ℓ :=
      (Curl.stripIsotopic_curl ℓ).trans (stripIsotopic_angleStrip (k := 1) contDiff_twistAngle
        (contDiff_turnAngleSucc 0) (fun t ht => twistAngle_of_le (by linarith))
        (fun t ht => by rw [twistAngle_of_ge (by linarith)]; push_cast; ring)
        (fun t ht => by rw [turnAngleSucc_of_le 0 (by linarith), turnAngle_of_le 0 ht])
        (fun t ht => turnAngleSucc_of_ge 0 (by linarith)) ℓ)
    rw [isotopic_surgery_bands h hiso (Curl.isStripOn_curl ℓ) (isStripOn_turnAngleSucc 0 ℓ),
      htw 0, hbase]
  have hKm : f (OrientedLinkClass.mk (surgery b' φ i₀ 0 c 1 Curl.curlMirror ℓ)
      (isBandFamily_surgery h (Curl.isStripOn_curlMirror ℓ))) =
      ((a⁻¹ : Rˣ) : R) • f (OrientedLinkClass.mk b hb) := by
    have hiso : StripIsotopic Curl.curlMirror ℓ (angleStrip (turnAngle (-1))) ℓ :=
      (Curl.stripIsotopic_curlMirror ℓ).trans (stripIsotopic_angleStrip (k := -1)
        contDiff_twistAngle.neg (contDiff_turnAngle (-1))
        (fun t ht => by rw [twistAngle_of_le (by linarith), neg_zero])
        (fun t ht => by rw [twistAngle_of_ge (by linarith)]; push_cast; ring)
        (fun t ht => turnAngle_of_le (-1) ht)
        (fun t ht => turnAngle_of_nonneg (-1) (by linarith)) ℓ)
    have hiso' : StripIsotopic (angleStrip (turnAngleSucc (-1))) ℓ (angleStrip (turnAngle 0)) ℓ :=
      stripIsotopic_angleStrip (k := 0) (contDiff_turnAngleSucc (-1)) (contDiff_turnAngle 0)
        (fun t ht => by rw [turnAngleSucc_of_le (-1) (by linarith), turnAngle_of_le (-1) ht])
        (fun t ht => by rw [turnAngleSucc_of_ge (-1) (by linarith)]; push_cast; ring)
        (fun t ht => turnAngle_of_le 0 ht) (fun t ht => turnAngle_of_nonneg 0 (by linarith)) ℓ
    have key := htw (-1)
    rw [isotopic_surgery_bands h hiso' (isStripOn_turnAngleSucc (-1) ℓ) (isStripOn_turnAngle 0 ℓ),
      hbase] at key
    rw [isotopic_surgery_bands h hiso (Curl.isStripOn_curlMirror ℓ) (isStripOn_turnAngle (-1) ℓ),
      key, smul_smul, Units.inv_mul, one_smul]
  have hrel := htriple _ _ _ _ _ (isBandFamily_surgery h (Curl.isStripOn_curl ℓ))
    (isBandFamily_surgery h (Curl.isStripOn_curlMirror ℓ))
    (isBandFamily_surgery h Curl.isStripOn_bump_squareLoop_first)
    (isFramedSkeinTriple_surgery_curl h hc)
  rw [hK, hKm, ← sub_smul, isotopic_surgery_bands h Curl.stripIsotopic_squareLoop
    Curl.isStripOn_bump_squareLoop_first Curl.isStripOn_bump_squareLoop_last] at hrel
  -- the bump and the standard circle
  set ψ : EuclideanSpace ℝ (Fin 3) → M := fun p => φ (Curl.circleChart p)
  have hsub : Curl.circleChart '' standardBall ⊆ standardBall := fun p hp =>
    (Curl.circleChart_image hp).2
  have hbump : surgery b' φ i₀ 0 c 1 Curl.bump ℓ = strip b' φ i₀ 0 c 1 Curl.bump :=
    funext fun i => surgery_castAdd (ℓ := ℓ) i
  have hlast : surgery b' φ i₀ 0 c 1 Curl.bump (fun _ : Fin 1 => Curl.squareLoop 0 0 1) =
      Fin.append (strip b' φ i₀ 0 c 1 Curl.bump) (circleBand ψ) := by
    unfold surgery
    congr 1
    funext j p
    exact congrArg φ (Curl.squareLoop_last p.1 p.2)
  have hb₁ : IsBandFamily I (strip b' φ i₀ 0 c 1 Curl.bump) :=
    hbump ▸ isBandFamily_surgery h (Curl.isStripOn_bump ℓ)
  refine ⟨_, ψ, hb₁, hlast ▸ isBandFamily_surgery h Curl.isStripOn_bump_squareLoop_last, ?_,
    h.isOrientedBall.comp_euclidean Curl.isOrientedBall_circleChart hsub, ?_, ?_⟩
  · have hiso : StripIsotopic Curl.bump ℓ (angleStrip (turnAngle 0)) ℓ := by
      rw [hflat]
      exact Curl.stripIsotopic_bump ℓ
    have key := (isotopic_surgery_bands h hiso (Curl.isStripOn_bump ℓ)
      (isStripOn_turnAngle 0 ℓ)).trans hbase
    simp only [hbump] at key
    exact key
  · rw [← hbump, bandSet_surgery h (Curl.isStripOn_bump ℓ), Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ (⟨-, hout⟩ | ⟨x, hx, hxq⟩)
    · exact hout ⟨_, hsub ⟨q, hq, rfl⟩, rfl⟩
    · have e := h.isOrientedBall.2.2 ((Curl.isStripOn_bump ℓ).stripSet_subset hx)
        (hsub ⟨q, hq, rfl⟩) hxq
      exact Set.disjoint_left.1 (Curl.disjoint_circleChart ℓ) ⟨q, hq, rfl⟩ (e ▸ hx)
  · simp only [hlast] at hrel
    exact hrel.symm

namespace FramedSkein

/-- In the skein a trivial circle beside a component has `z` times the value `a - a⁻¹`: at the
parameters of the sources, `z δ = a - a⁻¹`, the circle relation for such a circle follows from
the other two. -/
theorem exists_smul_mk_circle_eq [T2Space M] (hE : Module.finrank ℝ E = 3) {a : Rˣ} {z δ : R}
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i₀ : Fin n) :
    ∃ (b₁ : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (hb₁ : IsBandFamily I b₁)
      (hb₂ : IsBandFamily I (Fin.append b₁ (circleBand φ))),
      mk o (a : R) z δ b₁ hb₁ = mk o (a : R) z δ b hb ∧ IsOrientedBall o φ ∧
      Disjoint (φ '' standardBall) (bandSet b₁) ∧
      z • mk o (a : R) z δ (Fin.append b₁ (circleBand φ)) hb₂ =
        ((a : R) - ↑a⁻¹) • mk o (a : R) z δ b hb := by
  obtain ⟨b₁, φ, hb₁, hb₂, hcl, hφ, hd, h⟩ := exists_smul_circle_beside_eq (o := o) hE (a := a)
    (z := z) (fun L => (Submodule.Quotient.mk (Finsupp.single L 1) : FramedSkein o (a : R) z δ))
    (fun n m bp bm bz hp hm hz ht => mk_triple hp hm hz ht)
    (fun n b k c hb hc ht => mk_twist hb hc ht) hb i₀
  exact ⟨b₁, φ, hb₁, hb₂, mk_congr o _ z δ hcl, hφ, hd, h⟩

end FramedSkein

end Homfly
