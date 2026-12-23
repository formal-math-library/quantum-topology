import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Links2.Proofs.ThinPosition.Width
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Basic
import Canon.Published2.ThinPosition.LevelDisc
import Mathlib.Analysis.Convex.Gauge

/-!
# Level discs of knots in the three-sphere

A level disc of a knot is a half disc with an arc of the knot and an arc in a level on its rim. The
thickening of the disc is a diffeomorphism in the official version; in the proofs it is a
topological embedding of the whole space.

## Main results

* `Published2.Links.ThinPosition.exists_squeeze`: a space squeezed around a convex body.
* `Published2.Links.ThinPosition.isLevelDisc_iff`
-/

open scoped Manifold ContDiff Topology
open Set Function Metric
open Published2.ThinPosition

noncomputable section

namespace Published2.Links.ThinPosition

section Shrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {c : E} {ε : ℝ}

/-- A finite-dimensional space can be squeezed into any neighbourhood of a convex body that stays
fixed. -/
theorem exists_squeeze (hC : Convex ℝ C) (hCc : IsCompact C) (hc : c ∈ interior C) (hε : 0 < ε) :
    ∃ f : E → E, Continuous f ∧ Injective f ∧ (∀ x ∈ C, f x = x) ∧
      ∀ x, ∃ y ∈ C, dist (f x) y < ε := by
  -- the body moved to the origin, and its gauge
  let D : Set E := (· + c) ⁻¹' C
  have hD : Convex ℝ D := hC.translate_preimage_left c
  have hD0 : D ∈ 𝓝 0 := (continuous_add_const c).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.1 hc)
  have hDc : IsClosed D := hCc.isClosed.preimage (continuous_add_const c)
  have hg : Continuous (gauge D) := continuous_gauge hD hD0
  have hle (v : E) : gauge D v ≤ 1 ↔ v + c ∈ C := by
    rw [gauge_le_one_iff_mem_closure hD hD0, hDc.closure_eq]; rfl
  obtain ⟨R, hR, hRC⟩ := hCc.isBounded.subset_closedBall_lt 0 c
  let κ (s : ℝ) : ℝ := (1 + ε / (2 * R) * (1 - (max 1 s)⁻¹)) * (max 1 s)⁻¹
  have hη : 0 < ε / (2 * R) := by positivity
  have hκ1 {s : ℝ} (hs : s ≤ 1) : κ s = 1 := by simp [κ, hs]
  have hinv {s : ℝ} (hs : 1 < s) : 0 < s⁻¹ ∧ s⁻¹ < 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ hs⟩
  have hκ {s : ℝ} (hs : 1 < s) : κ s * s = 1 + ε / (2 * R) * (1 - s⁻¹) := by
    simp only [κ, max_eq_right hs.le]
    field_simp
  have hκ0 (s : ℝ) : 0 < κ s := by
    rcases le_or_gt s 1 with hs | hs
    · rw [hκ1 hs]; exact one_pos
    · have := hinv hs
      exact (pos_iff_pos_of_mul_pos (by rw [hκ hs]; nlinarith)).2 (by linarith)
  have hmono {s t : ℝ} (hst : s < t) : κ s * s < κ t * t := by
    rcases le_or_gt t 1 with ht | ht
    · rwa [hκ1 ht, hκ1 (hst.le.trans ht), one_mul, one_mul]
    · have h1 := hinv ht
      rw [hκ ht]
      rcases le_or_gt s 1 with hs | hs
      · rw [hκ1 hs]; nlinarith
      · rw [hκ hs]
        have := inv_strictAnti₀ (by linarith) hst
        nlinarith
  have hκc : Continuous κ := by
    have h : Continuous fun s : ℝ => (max 1 s)⁻¹ :=
      (continuous_const.max continuous_id).inv₀ fun s => (lt_max_of_lt_left one_pos).ne'
    exact (continuous_const.add (continuous_const.mul (continuous_const.sub h))).mul h
  refine ⟨fun x => κ (gauge D (x - c)) • (x - c) + c, by fun_prop, fun x y hxy => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · have h := add_right_cancel hxy
    have hG := congrArg (gauge D) h
    rw [gauge_smul_of_nonneg (hκ0 _).le, gauge_smul_of_nonneg (hκ0 _).le] at hG
    have he : gauge D (x - c) = gauge D (y - c) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [(hmono h).ne hG, (hmono h).ne' hG]
    rw [he, smul_right_inj (hκ0 _).ne'] at h
    exact sub_left_injective h
  · have h1 : gauge D (x - c) ≤ 1 := (hle _).2 (by simpa using hx)
    simp [hκ1 h1]
  · rcases le_or_gt (gauge D (x - c)) 1 with h1 | h1
    · exact ⟨x, by simpa using (hle _).1 h1, by simpa [hκ1 h1] using hε⟩
    · set s := gauge D (x - c) with hs
      have hy : s⁻¹ • (x - c) + c ∈ C := (hle _).1 (by
        rw [gauge_smul_of_nonneg (hinv h1).1.le, smul_eq_mul, ← hs, inv_mul_cancel₀ (by linarith)])
      refine ⟨_, hy, ?_⟩
      have hd : ‖s⁻¹ • (x - c)‖ ≤ R := by simpa using hRC hy
      have he : κ s • (x - c) = (1 + ε / (2 * R) * (1 - s⁻¹)) • s⁻¹ • (x - c) := by
        rw [← hκ h1, smul_smul, mul_assoc, mul_inv_cancel₀ (by linarith), mul_one]
      rw [dist_add_right, he, dist_eq_norm, ← one_smul ℝ (s⁻¹ • (x - c)), smul_smul, mul_one,
        ← sub_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (mul_nonneg hη.le (sub_nonneg.2 (hinv h1).2.le))]
      calc ε / (2 * R) * (1 - s⁻¹) * ‖s⁻¹ • (x - c)‖ ≤ ε / (2 * R) * 1 * R := by
            have := (hinv h1).1
            gcongr
            linarith
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

end Shrink

open Canon.ThinPosition (halfDisc halfCircle)

/-- The half disc is half of the disc. -/
theorem halfDisc_eq : halfDisc = closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} := by
  ext z
  simp [halfDisc]

/-- The half disc is compact. -/
theorem isCompact_halfDisc : IsCompact halfDisc := by
  rw [halfDisc_eq]
  exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const Complex.continuous_im)

/-- The half disc is convex. -/
theorem convex_halfDisc : Convex ℝ halfDisc := by
  rw [halfDisc_eq]
  exact (convex_closedBall 0 1).inter (convex_halfSpace_im_ge 0)

/-- A point inside the half disc. -/
theorem mem_interior_halfDisc : (Complex.I / 2 : ℂ) ∈ interior halfDisc :=
  mem_interior.2 ⟨ball 0 1 ∩ {z | 0 < z.im}, fun _ hz =>
    ⟨(mem_ball_zero_iff.1 hz.1).le, le_of_lt hz.2⟩,
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im), by norm_num⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A thickening of the half disc agrees there with an open embedding of the whole space. -/
theorem exists_isOpenEmbedding {φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) M ∞}
    (h : ∀ z ∈ halfDisc, (z, (0 : ℝ)) ∈ φ.source) :
    ∃ T : ℂ × ℝ → M, Topology.IsOpenEmbedding T ∧ ∀ z ∈ halfDisc, T (z, 0) = φ (z, 0) := by
  obtain ⟨ε, hε, hεφ⟩ := (isCompact_halfDisc.prod (isCompact_singleton (x := (0 : ℝ)))
    ).exists_thickening_subset_open φ.open_source (by rintro ⟨z, t⟩ ⟨hz, rfl⟩; exact h z hz)
  obtain ⟨f, hf, hfi, hfC, hfε⟩ := exists_squeeze convex_halfDisc isCompact_halfDisc
    mem_interior_halfDisc hε
  let Θ (p : ℂ × ℝ) : ℂ × ℝ := (f p.1, ε / Real.pi * Real.arctan p.2)
  have hc : Continuous Θ := by fun_prop
  have hη : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have hi : Injective Θ := fun p q hpq => Prod.ext (hfi (congrArg Prod.fst hpq))
    (Real.arctan_injective (mul_left_cancel₀ hη.ne' (congrArg Prod.snd hpq)))
  have hs (p : ℂ × ℝ) : Θ p ∈ φ.source := by
    obtain ⟨y, hy, hd⟩ := hfε p.1
    refine hεφ (mem_thickening_iff.2 ⟨(y, 0), ⟨hy, rfl⟩, max_lt hd ?_⟩)
    have h1 := Real.arctan_lt_pi_div_two p.2
    have h2 := Real.neg_pi_div_two_lt_arctan p.2
    have h3 : |Real.arctan p.2| < Real.pi := abs_lt.2 ⟨by linarith, by linarith⟩
    show dist (ε / Real.pi * Real.arctan p.2) 0 < ε
    rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hη.le, Real.norm_eq_abs]
    calc ε / Real.pi * |Real.arctan p.2| < ε / Real.pi * Real.pi := by gcongr
      _ = ε := div_mul_cancel₀ _ Real.pi_ne_zero
  refine ⟨φ ∘ Θ, .of_continuous_injective_isOpenMap
    (φ.contMDiffOn.continuousOn.comp_continuous hc hs)
    (fun p q hpq => hi (φ.injOn (hs p) (hs q) hpq)) fun U hU => ?_, fun z hz => ?_⟩
  · rw [image_comp]
    exact φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (by simpa using Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hc.continuousOn hi.injOn)
      (image_subset_iff.2 fun p _ => hs p)
  · simp [Θ, hfC z hz]

/-- A smooth thickening of the half disc whose diameter avoids the pole gives a smooth arc in
space. -/
theorem exists_arc {φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ((x : ℂ), (0 : ℝ)) ∈ φ.source)
    (hp : ∀ x ∈ Icc (-1 : ℝ) 1, φ ((x : ℂ), 0) ≠ Knot.spherePole) :
    ∃ a : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ a ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, Canon.toSphereThree (a x) = φ ((x : ℂ), 0) := by
  let i : ℝ → ℂ × ℝ := fun x => ((x : ℂ), 0)
  have hi : ContDiff ℝ ∞ i := Complex.ofRealCLM.contDiff.prodMk contDiff_const
  let U : Set ℝ := i ⁻¹' (φ.source ∩ φ ⁻¹' {Knot.spherePole}ᶜ)
  have hU : IsOpen U := (φ.toOpenPartialHomeomorph.isOpen_inter_preimage
    isOpen_compl_singleton).preimage hi.continuous
  have hF : ContDiffOn ℝ ∞ (fun x => Knot.stereoProj (φ (i x))) U :=
    contMDiffOn_iff_contDiffOn.1 ((Knot.contMDiffOn_stereoProj_coe.comp (φ.contMDiffOn.mono
      inter_subset_left) fun p hp => hp.2).comp hi.contMDiff.contMDiffOn fun x hx => hx)
  obtain ⟨a, ha, haF⟩ := FieldTheoryResults.Orbifold.Germs.exists_extension hU hF isCompact_Icc
    fun x hx => ⟨h x hx, hp x hx⟩
  refine ⟨a, ha, fun x hx => ?_⟩
  rw [haF.self_of_nhdsSet x hx, Knot.toSphereThree_eq_stereoInv]
  exact Knot.stereoInv_stereoProj_of_ne_spherePole (hp x hx)

/-- **Level discs.** A half disc in the three-sphere thickened by a diffeomorphism is an official
level disc of a knot exactly when it is the half disc of a level disc of the proofs, whose
thickening need not be smooth. -/
theorem isLevelDisc_iff (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ}
    {φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞} :
    IsLevelDisc k.toSphere sphereHeight r φ ↔ (∀ z ∈ halfDisc, (z, (0 : ℝ)) ∈ φ.source) ∧
      ∃ D : Canon.ThinPosition.LevelDisc k.toPeriodOneKnot r,
        ∀ z ∈ halfDisc, D.thick (z, 0) = φ (z, 0) := by
  have hk : k.toPeriodOneKnot.1.sphereImage = k.toSphere.carrier :=
    Knot.Link.sphereImage_toPeriodOne k
  have hreal {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (x : ℂ) ∈ halfDisc :=
    ⟨by simpa [abs_le] using hx, by simp⟩
  constructor
  · intro h
    have hs : ∀ z ∈ halfDisc, (z, (0 : ℝ)) ∈ φ.source := fun z hz => (h z hz.1 hz.2).1
    have hr {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (φ ((x : ℂ), 0)).1 3 = r :=
      (h x (hreal hx).1 (hreal hx).2).2.2 (Complex.ofReal_im x)
    -- the diameter does not pass through the pole, which is a level of its own
    have hp : ∀ x ∈ Icc (-1 : ℝ) 1, φ ((x : ℂ), 0) ≠ Knot.spherePole := fun x hx he => by
      have h1 : r = 1 := by rw [← hr hx, he]; simp [Knot.spherePole]
      have hpole {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : φ ((y : ℂ), 0) = Knot.spherePole := by
        by_contra hne
        exact Knot.apply_three_ne_one_of_ne_spherePole hne ((hr hy).trans h1)
      have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have hu : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have he := φ.injOn (hs _ (hreal hl)) (hs _ (hreal hu)) ((hpole hl).trans (hpole hu).symm)
      have := Complex.ofReal_injective (congrArg Prod.fst he)
      norm_num at this
    obtain ⟨T, hT, hTφ⟩ := exists_isOpenEmbedding hs
    obtain ⟨a, ha, haφ⟩ := exists_arc (fun x hx => hs _ (hreal hx)) hp
    have haT {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : Canon.toSphereThree (a x) = T ((x : ℂ), 0) :=
      (haφ x hx).trans (hTφ _ (hreal hx)).symm
    refine ⟨hs, ⟨T, a, hT, ?_, fun x hx => ?_, ha, fun x hx y hy hxy => ?_, ?_, ?_, ?_⟩, hTφ⟩
    · rw [hk]
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        exact ⟨z, ⟨(h z hz.1 hz.2).2.1.1 (by simpa [hTφ z hz] using hy), hz.2⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hz' : z ∈ halfDisc := ⟨hz.1.le, hz.2⟩
        exact ⟨⟨z, hz', rfl⟩, by simpa [hTφ z hz'] using (h z hz'.1 hz'.2).2.1.2 hz.1⟩
    · rw [hTφ _ (hreal hx), hr hx]
    · have he := hT.injective ((haT hx).symm.trans ((congrArg _ hxy).trans (haT hy)))
      exact Complex.ofReal_injective (congrArg Prod.fst he)
    · rw [image_image]
      exact image_congr fun x hx => haT hx
    · simpa using haT (x := -1) (by norm_num)
    · simpa using haT (x := 1) (by norm_num)
  · rintro ⟨hs, D, hD⟩ z hz hz'
    have hz0 : z ∈ halfDisc := ⟨hz, hz'⟩
    refine ⟨hs z hz0, ?_, fun h0 => ?_⟩
    · rw [← hk, ← hD z hz0]
      refine ⟨fun h => ?_, fun h => (D.inter_knot.superset ⟨z, ⟨h, hz'⟩, rfl⟩).2⟩
      obtain ⟨w, hw, he⟩ := D.inter_knot.subset ⟨⟨z, hz0, rfl⟩, h⟩
      have hwz : w = z := congrArg Prod.fst (D.isOpenEmbedding.injective he)
      exact hwz ▸ hw.1
    · have hre : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
      rw [← hD z hz0, hre]
      exact D.height_diameter z.re (abs_le.1 ((Complex.abs_re_le_norm z).trans hz))

end Published2.Links.ThinPosition
