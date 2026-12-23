/-
Dual loops of a second open book are threaded through a first one, and those in the skeleton of its
page rest.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.LoopPosition
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageVelocity
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.CentreLegs
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ForwardLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopRays
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopsThreaded
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.RestingPosition

/-!
# Threaded loops beside the skeleton of a page

Two open books support one contact structure, and some of the dual loops of the second one run
through the skeleton of a page of the first one.  An isotopy that fixes these loops carries all
others to loops that are threaded through the first open book and avoid the middles of the bands of
its page.

## Main results

* `FurtherProofs.ContactClass.isClosed_image_cocores`: the middles of the bands.
* `FurtherProofs.ContactClass.IsBookPage.exists_isThreadedLoops_rest`: the isotopy.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open FarFloer.Contact FloerTheory.AbsoluteGrading FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n n' d d' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'} {π π' : M → ℂ} {δ' : ℝ}
  {F' : Fin d' → ℝ × ℝ → M} {g : Fin d' → ℝ → M} {w : M}
  {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [CompactSpace P]
  {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- The middles of the bands of a page are a closed set that meets the binding in finitely many
points. -/
theorem isClosed_image_cocores [T2Space Y] (h : IsBookPage o π T H j B lam φ) :
    IsClosed (j '' (φ ⁻¹' B.cocores)) ∧ (j '' (φ ⁻¹' B.cocores) ∩ ⋃ i, range (L i)).Finite := by
  have hband : ∀ (i : Fin d), ∀ x ∈ Icc (-(Real.pi / (4 * d))) (Real.pi / (4 * d)),
      (x : ℂ) ∈ band d := fun i x hx => by
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Fin.pos i)
    refine ⟨?_, by simp⟩
    rw [Complex.ofReal_re]
    refine (abs_le.2 hx).trans_lt ?_
    gcongr
    norm_num
  constructor
  · have h1 : φ ⁻¹' B.cocores = φ ⁻¹' ⋃ i, (fun x : ℝ => B.strip i x) ''
        Icc (-(Real.pi / (4 * d))) (Real.pi / (4 * d)) := by
      ext p
      have h0 : 0 ≤ B.height (φ p) := h.range_coord.subset ⟨p, rfl⟩
      simp only [BandedPlane.cocores, mem_preimage, mem_iUnion]
      refine exists_congr fun i => ⟨?_, ?_⟩
      · rintro ⟨z, ⟨hz, hz0⟩, he⟩
        have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Fin.pos i)
        rw [← he, B.height_strip i z hz, FarFloer.Contact.BandedDisc.bandProfile, hz0] at h0
        refine ⟨z.re, abs_le.1 ?_, ?_⟩
        · by_contra! h2
          refine (Real.cos_neg_of_pi_div_two_lt_of_lt (x := |2 * d * z.re|) ?_ ?_).not_ge ?_
          · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
            rw [div_lt_iff₀ (by positivity)] at h2
            linarith
          · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
            have h3 := hz.1
            rw [lt_div_iff₀ (by positivity), mul_comm] at h3
            exact lt_add_of_lt_of_nonneg h3 (div_nonneg Real.pi_pos.le zero_le_two)
          · rw [Real.cos_abs]
            simpa using h0
        · rw [← he]
          exact congrArg (B.strip i) (Complex.ext rfl hz0.symm)
      · rintro ⟨x, hx, he⟩
        exact ⟨x, ⟨hband i x hx, rfl⟩, he⟩
    have h2 : IsClosed (φ ⁻¹' B.cocores) := by
      rw [h1]
      refine (isClosed_iUnion_of_finite fun i => (isCompact_Icc.image_of_continuousOn fun x hx =>
        ContinuousAt.continuousWithinAt ?_).isClosed).preimage h.contMDiff_coord.continuous
      exact (B.isLocalDiffeomorphAt_strip i x (hband i x hx)).contMDiffAt.continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    exact (h2.isCompact.image h.contMDiff_page.continuous).isClosed
  · refine (((finite_setOf_height_eq_zero B).preimage h.injective_coord.injOn).image j).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, hL⟩
    refine ⟨p, ⟨(h.height_eq_zero_iff p).2 hL, ?_⟩, rfl⟩
    rintro ⟨y, v, h1, h2⟩
    exact h1.notMem_skeleton h2 (Or.inr hp)


/-- A curve that leaves the centre between the radii of the skeleton does not meet the skeleton near
it. -/
theorem eventually_notMem_skeleton {q : ℝ → Y}
    (hq : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) 1 q 0) (hq0 : q 0 = B.disc 0)
    (hdir : (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) q 0 (1 : ℝ)) ≠ 0 ∧
      ∀ (i : Fin (2 * d)) (r : ℝ), 0 < r →
        (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) q 0 (1 : ℝ)) ≠
          r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
            (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I)))) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), q u ∉ B.skeleton := by
  obtain ⟨y, hy, h⟩ := exists_direction hq hq0 hdir
  obtain ⟨V, hV₁, hV₂⟩ := B.exists_growth
  filter_upwards [h _ ((finite_range fun i : Fin (2 * d) =>
    ((Real.pi * i / d : ℝ) : Real.Angle)).isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨i, hi⟩
      exact hy i hi.symm))] with u ⟨ζ, hζ0, hζ1, hζO, hqu⟩ hm
  have hζ5 : Complex.normSq ζ < 5 := hζ1.trans_le (by norm_num)
  rw [hqu] at hm
  obtain ⟨i, hi⟩ := (eq_zero_or_exists_of_discGrowth_nonpos hζ5
    (hV₁ ζ hζ5 ▸ (B.growth_eq_zero hV₁ hV₂ hm).le)).resolve_left hζ0
  refine hζO ⟨i, ?_⟩
  rw [hi, Complex.arg_real_mul _ (norm_pos_iff.2 hζ0), Complex.arg_exp_mul_I]
  exact (Real.Angle.coe_toIocMod _ _).symm

/-- **Dual loops of a second open book are threaded through a first one, and those that run
through the skeleton of its page rest.** -/
theorem IsBookPage.exists_isThreadedLoops_rest [CompactSpace M] [T2Space Y] [Nonempty P]
    (h : IsBookPage o π T H j B lam φ) {C : ℝ}
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}
      (fun x => seamAngle (-Complex.I) (π x)) (pageCoord π H j φ (-Complex.I)))
    (hskel : ∀ p, φ p ∈ B.skeleton → j p ∉ T.closedTube) (hw : ∃ p, j p = w ∧ φ p = B.disc 0)
    (hB' : IsStripBook o T' π' δ' F') (hg : IsDualLoops π' L' F' w g)
    (hβ : IsContactForm o β)
    (hβ' : IsSupportingOpenBook.IsAdapted o L' π' β)
    (hαβ : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x, β x ![v] = r * α x ![v])
    (hgβ : ∀ i, IsLegendrianCurve β (g i)) (hβw : ∀ v, dC π' w v = 0 → β w ![v] = 0)
    {S : Set (Fin d')} (hS : ∀ i ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ∃ p, j p = g i u ∧ φ p ∈ B.skeleton)
    (hS' : ∀ p, φ p ∈ B.skeleton → j p = w ∨ ∃ i ∈ S, ∃ u ∈ Icc (0 : ℝ) 1, g i u = j p) :
    ∃ (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (V N : (x : M) → TangentSpace (𝓡 3) x)
      (a b : ↥Sᶜ → ℝ) (θ : M → ℝ) (Z : Finset ℤ) (c : ℤ → ℝ → M) (τ : ℤ → ℝ),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ψ t w = w) ∧
      (∀ i ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g i u) = g i u) ∧ IsTurningField L.carrier π V ∧
      IsThreadedLoops L.carrier π V w (fun i : ↥Sᶜ => ψ 1 ∘ g i) a b θ Z c τ ∧
      IsForward o L.carrier π (⋃ i : ↥Sᶜ, ψ 1 ∘ g i '' Icc 0 1) θ N ∧
      (∀ i ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (conj (π (g i u)) * dC π (g i u) (N (g i u))).im) ∧
      (∀ i, ∀ x ∈ ψ 1 ∘ g i '' Icc 0 1, 0 < rate (fun y => -((π' ∘ (ψ 1).symm) y).im) x (N x)) ∧
      ∀ i ∉ S, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, j p = ψ 1 (g i u) → φ p ∉ B.cocores := by
  by_contra hG
  obtain ⟨p₀, hp₀, hpB⟩ := id hw
  have hgα : ∀ i, IsLegendrianCurve α (g i) := fun i => ⟨(hgβ i).contMDiff, fun u => by
    obtain ⟨r, hr, h1⟩ := hαβ (g i u)
    exact (mul_eq_zero.1 ((h1 _).symm.trans ((hgβ i).apply_eq_zero u))).resolve_left hr.ne',
    (hgβ i).mfderiv_ne_zero⟩
  have hW' := h.isSlabChart_turn hW (c := 0) (by norm_num)
  rw [show H 0 = id from funext h.turn_zero, Manifold.pullback_id'] at hW'
  obtain ⟨ψ₁, hψ₁c, hψ₁w, hψ₁S, hψ₁g, η, hη, hsys⟩ :=
    IsBookPage.exists_isGenericSystem_rest h hα hα' hpos hrot hW hskel hw hg hgα hS hS'
  have hψ₁ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ₁ := ⟨hψ₁c.contMDiff,
    Diffeomorph.ext hψ₁c.zero_apply, univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩
  -- the loops are near the page
  have hpage : ∀ {p}, φ p ∈ B.skeleton →
      j p ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π (j p))| < 1 / 4 :=
    fun {p} hp => by
    have h1 : j p ∉ (T.scale (1 / 2) (by norm_num)).closedTube := fun h1 => hskel p hp
      ((Knot.Tube.closedTube_eq _).ge <| .inl <|
        Knot.Tube.closedTube_scale_subset_openTube _ _ (by norm_num [abs_of_pos]) h1)
    refine ⟨h1, ?_⟩
    rw [(h.range_page.subset ⟨p, rfl⟩).resolve_left (notMem_binding h1)]
    simp [seamAngle]
  have hslab : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ψ₁ 1 (g i u) ∉
      (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π (ψ₁ 1 (g i u)))| < 1 / 4 :=
    fun i u hu => by
    by_cases hi : i ∈ S
    · obtain ⟨p, hp, hps⟩ := hS i hi u hu
      rw [hψ₁S i hi u hu, ← hp]
      exact hpage hps
    · exact hψ₁g i hi u hu
  have hB0 : B.disc 0 ∈ B.skeleton := Or.inl ⟨0, by simp, rfl⟩
  have hwW := hpage (p := p₀) (hpB ▸ hB0)
  rw [hp₀] at hwW
  have hwT := hwW.1
  have hπw : π w = -1 :=
    hp₀ ▸ (h.range_page.subset ⟨p₀, rfl⟩).resolve_left (hp₀ ▸ notMem_binding hwT)
  have hqw : pageCoord π H j φ (-1) w = B.disc 0 := by
    rw [← hp₀, pageCoord_page h (hp₀ ▸ notMem_binding hwT), hpB]
  -- the angle of the second book increases along the turning field of the first one
  obtain ⟨V, hV, hHV, hVα⟩ := exists_isTurningField_of_isBookPage h
  have hinv : ∀ x, (mfderiv (𝓡 3) (𝓡 3) (ψ₁ 1) x).IsInvertible := fun x =>
    ⟨(ψ₁ 1).mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
  let V₀ := VectorField.mpullback (𝓡 3) (𝓡 3) (ψ₁ 1) V
  have hV₀ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V₀ x⟩ : TangentBundle (𝓡 3) M) :=
    hV.contMDiff.mpullback_vectorField (ψ₁ 1).contMDiff hinv (by simp)
  have hV₀ψ : ∀ x, mfderiv (𝓡 3) (𝓡 3) (ψ₁ 1) x (V₀ x) = V (ψ₁ 1 x) := fun x =>
    (hinv x).self_apply_inverse _
  have hβV : ∀ x, ψ₁ 1 x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π (ψ₁ 1 x))| < 1 / 4 → 0 < β x ![V₀ x] := fun x hx => by
    obtain ⟨r, hr, h1⟩ := hψ₁c.exists_pos 1 x
    obtain ⟨r', hr', h2⟩ := hαβ x
    have h3 := hVα α C _ hW' (ψ₁ 1 x) hx
    rw [← hV₀ψ, h1] at h3
    exact (mul_pos hr' ((mul_pos_iff_of_pos_left hr).1 h3)).trans_eq (h2 (V₀ x)).symm
  obtain ⟨ψ₂, hψ₂, hψ₂w, hψ₂g, hψ₂V⟩ : ∃ ψ₂ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ₂ ∧ (∀ t, ψ₂ t w = w) ∧
      (∀ t, ∀ x ∈ ⋃ i, g i '' Icc 0 1, ψ₂ t x = x) ∧ ∀ x ∈ ⋃ i, g i '' Icc 0 1,
        0 < rate (fun y => -(π' ((ψ₂ 1).symm y)).im) x (V₀ x) := by
    rcases isEmpty_or_nonempty (Fin d') with h0 | ⟨⟨i₀⟩⟩
    · exact ⟨fun _ => Diffeomorph.refl _ _ _, ⟨contMDiff_snd, rfl, univ, isCompact_univ,
        fun t x hx => rfl⟩, fun _ => rfl, by simp, by simp⟩
    · obtain ⟨ψ₂, hψ₂, hψ₂g, hψ₂V⟩ := hg.exists_isotopy_of_isLegendrianCurve hB'.isOpenBook hβ
        hβ' hgβ hβw hV₀ fun x hx => by
          obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
          exact hβV _ (hslab i u hu)
      exact ⟨ψ₂, hψ₂, fun t => hψ₂g t w (mem_iUnion.2 ⟨i₀, 0, by simp, hg.apply_zero i₀⟩), hψ₂g,
        hψ₂V⟩
  have hg₁ := hg.mapDiffeo (ψ₁ 1)
  rw [hψ₁w 1] at hg₁
  have hgα₁ : ∀ i, IsLegendrianCurve α (ψ₁ 1 ∘ g i) := fun i =>
    (hgα i).comp (hψ₁c.exists_pos 1)
  -- free legs at the centre
  have hdir : ∀ k : ↥Sᶜ, ∀ u : ℝ, u = 0 ∨ u = 1 → ∀ (i : Fin (2 * d)) (r : ℝ),
      (show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (pageCoord π H j φ (-1) ∘ (ψ₁ 1 ∘ g k)) u (1 : ℝ)) ≠
          r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
            (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I))) := fun k u hu i r =>
    IsBookPage.mfderiv_ne_smul_ray h hα hW' hw hwT hg₁ hgα₁ (S := S) (fun p hp =>
      (hS' p hp).imp_right fun ⟨i, hi, u, hu, h1⟩ => ⟨i, hi, u, hu, by
        rw [comp_apply, hψ₁S i hi u hu, h1]⟩) k.2 hu i r
  have hqd : ∀ (k : ↥Sᶜ) (u : ℝ), u = 0 ∨ u = 1 → ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞
      (pageCoord π H j φ (-1) ∘ (ψ₁ 1 ∘ g k)) u ∧
        (pageCoord π H j φ (-1) ∘ (ψ₁ 1 ∘ g k)) u = B.disc 0 ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (pageCoord π H j φ (-1) ∘ (ψ₁ 1 ∘ g k)) u (1 : ℝ) ≠
          (0 : EuclideanSpace ℝ (Fin 2)) := fun k u hu => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
    have h1 := hslab k u hu'
    refine ⟨(hW'.contMDiffOn_snd.contMDiffAt (hW'.isOpen.mem_nhds h1)).comp u
      ((hgα₁ k).contMDiff u), ?_, (mfderiv_comp_ne_zero hW' h.isLiouville hα (hgα₁ k) h1).2⟩
    rw [← hqw]
    refine congrArg (pageCoord π H j φ (-1)) ?_
    rcases hu with rfl | rfl
    · exact hg₁.apply_zero k
    · exact hg₁.apply_one k
  let q : ↥Sᶜ × Bool → ℝ → Y := fun k u =>
    (pageCoord π H j φ (-1) ∘ (ψ₁ 1 ∘ g k.1)) (if k.2 then 1 - u else u)
  have hq : ∀ k, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) 1 (q k) 0 ∧ q k 0 = B.disc 0 ∧
      (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q k) 0 (1 : ℝ)) ≠ 0 ∧
      ∀ (i : Fin (2 * d)) (r : ℝ), 0 < r →
        (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q k) 0 (1 : ℝ)) ≠
          r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
            (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I))) := by
    rintro ⟨k, b⟩
    cases b
    · obtain ⟨h1, h2, h3⟩ := hqd k 0 (Or.inl rfl)
      exact ⟨h1.of_le (by simp), h2, h3, fun i r _ => hdir k 0 (Or.inl rfl) i r⟩
    · obtain ⟨h1, h2, h3⟩ := hqd k (1 - 0) (Or.inr (sub_zero 1))
      have h4 := mfderiv_const_sub (a := 1) (u := 0) (h1.mdifferentiableAt (by simp))
      refine ⟨(h1.of_le (by simp)).comp (0 : ℝ)
        (contDiff_const.sub contDiff_id).contMDiff.contMDiffAt, h2, fun h5 => h3 (neg_eq_zero.1
          (h4.symm.trans h5)), fun i r _ h5 => hdir k (1 - 0) (Or.inr (sub_zero 1)) i (-r) ?_⟩
      rw [neg_smul]
      exact neg_eq_iff_eq_neg.1 (h4.symm.trans h5)
  obtain ⟨hE, hEL⟩ := isClosed_image_cocores h
  obtain ⟨ρ, hρ, hρ1, V', Φ, N, r, c, hΦ, U, C', hC', hCE, hUC, hU⟩ :=
    exists_isLegFlow_of_centre h hpB (hp₀ ▸ hwT) (fun k => (hq k).1) (fun k => (hq k).2.1)
      (fun k => (hq k).2.2) hE fun p ⟨p', hp', h1⟩ => h.injective_page h1 ▸ hp'
  -- threaded loops; the isotopy `ψ₂` moves the angle of the second book, not the loops
  have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g i u ∈ ⋃ i, g i '' Icc 0 1 := fun i u hu =>
    mem_iUnion.2 ⟨i, u, hu, rfl⟩
  have hψ₂s : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, (ψ₂ 1).symm (g i u) = g i u := fun i u hu =>
    (ψ₂ 1).toEquiv.symm_apply_eq.2 (hψ₂g 1 _ (hmem i u hu)).symm
  have hf₀ : ∀ x, (ψ₂ 1).symm x ∉ ⋃ i, range (L' i) →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => -(π' ((ψ₂ 1).symm y)).im) x := fun x hx =>
    (Complex.imCLM.contDiff.neg.contMDiff (n := ∞)).contMDiffAt.comp x
      ((hB'.isOpenBook.1 _ hx).1.comp x (ψ₂ 1).symm.contMDiff.contMDiffAt)
  have hβ₀ := hβV w (by rwa [hψ₁w])
  have hπ'w : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π' w := by
    by_contra h0
    exact hβ₀.ne' (hβw _ (by rw [dC, mfderiv_zero_of_not_mdifferentiableAt h0]; rfl))
  have hVw : dC (π' ∘ (ψ₁ 1).symm) w (V w) ≠ 0 := fun h0 => by
    have h1 := mfderiv_comp_apply w (g := π' ∘ (ψ₁ 1).symm) (I'' := 𝓘(ℝ, ℂ))
      (MDifferentiableAt.comp (g := π') (ψ₁ 1 w) (by rwa [(ψ₁ 1).symm_apply_apply])
        ((ψ₁ 1).symm.contMDiff.mdifferentiable (by simp) _))
      ((ψ₁ 1).contMDiff.mdifferentiable (by simp) w) (V₀ w)
    rw [show (π' ∘ (ψ₁ 1).symm) ∘ ψ₁ 1 = π' from
      funext fun y => congrArg π' ((ψ₁ 1).symm_apply_apply y), hV₀ψ, hψ₁w] at h1
    exact hβ₀.ne' (hβw (V₀ w) (h1.trans h0))
  obtain ⟨ψ₃, a, b, θ, Z, c', τ, X, hψ₃, hψ₃w, hψ₃S, hthr, hfor, hfX, hroot, hbind⟩ :=
    exists_isThreadedLoops_of_isLegFlow h hg₁ (f := (Subtype.val : ↥Sᶜ → Fin d'))
      Subtype.val_injective hπw hW'.pos hη (fun i u hu => hslab i u hu) hsys (fun k hk u hu => by
        have hk' : k ∈ S := by simpa using hk
        rw [comp_apply, hψ₁S k hk' u hu]
        exact (hS k hk' u hu).elim fun p hp => ⟨hp.1 ▸ hskel p hp.2, p, hp⟩)
      hρ hρ1 hΦ hE hEL hC' hCE hUC (fun i => by
        filter_upwards [hU (i, false), hU (i, true)] with u h1 h2 p h3
        exact h3.elim (h1 p) (h2 p)) (fun i _ _ => by
        filter_upwards [eventually_notMem_skeleton (hq (i, false)).1 (hq (i, false)).2.1
          (hq (i, false)).2.2, eventually_notMem_skeleton (hq (i, true)).1 (hq (i, true)).2.1
          (hq (i, true)).2.2] with u h1 h2
        exact ⟨h1, h2⟩) hV hHV hVw (m := (fun y => -(π' ((ψ₂ 1).symm y)).im) ∘ (ψ₁ 1).symm) (by
        have h1 : IsOpen {x | (ψ₂ 1).symm ((ψ₁ 1).symm x) ∉ ⋃ i, range (L' i)} :=
          L'.isClosed_carrier.isOpen_compl.preimage
            ((ψ₂ 1).symm.continuous.comp (ψ₁ 1).symm.continuous)
        refine Eventually.mono (h1.mem_nhdsSet.2 fun x hx => ?_) fun x hx =>
          (hf₀ _ hx).comp x (ψ₁ 1).symm.contMDiff.contMDiffAt
        obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
        show (ψ₂ 1).symm ((ψ₁ 1).symm (ψ₁ 1 (g i u))) ∉ _
        rw [(ψ₁ 1).symm_apply_apply, hψ₂s i u hu]
        exact (hg.mem_page i u).2) (fun x hx => by
        obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
        show 0 < rate _ (ψ₁ 1 (g i u)) (V (ψ₁ 1 (g i u)))
        rw [← hV₀ψ, rate_comp_symm]
        · exact hψ₂V _ (hmem i u hu)
        · exact (hf₀ _ (by
            rw [hψ₂s i u hu]
            exact (hg.mem_page i u).2)).mdifferentiableAt (by simp))
  have hψg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ψ₃ 1 (ψ₁ 1 (ψ₂ 1 (g i u))) = ψ₃ 1 (ψ₁ 1 (g i u)) :=
    fun i u hu => by rw [hψ₂g 1 _ (hmem i u hu)]
  let ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t => (ψ₂ t).trans ((ψ₁ t).trans (ψ₃ t))
  have hg₂ := hg.mapDiffeo (ψ 1)
  have hΓ : ⋃ i : ↥Sᶜ, ψ 1 ∘ g i '' Icc 0 1 =
      ⋃ i : ↥Sᶜ, (fun u => ψ₃ 1 ((ψ₁ 1 ∘ g i) u)) '' Icc 0 1 :=
    iUnion_congr fun i => image_congr (hψg i)
  have hS₃ : ∀ i ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ψ₃ 1 (g i u) = g i u ∧ X (g i u) = V (g i u) :=
    fun i hi u hu => by
    have h1 := hψ₃S i (by simpa using hi) u hu
    rwa [comp_apply, hψ₁S i hi u hu] at h1
  have hthr' : IsThreadedLoops L.carrier π V w (fun i : ↥Sᶜ => ψ 1 ∘ g i) a b θ Z c' τ :=
    hthr.congr (fun i => hg₂.contMDiff i)
      (fun i u _ h0 => hg₂.mfderiv_ne_zero i u (by rw [h0]; rfl)) fun i => hψg i
  refine hG ⟨ψ, V, X, a, b, θ, Z, c', τ, isotopy_trans hψ₂ (isotopy_trans hψ₁ hψ₃),
    fun t => (congrArg (fun x => ψ₃ t (ψ₁ t x)) (hψ₂w t)).trans ((congrArg (ψ₃ t) (hψ₁w t)).trans
      (hψ₃w t)), fun i hi u hu => (hψg i u hu).trans (by rw [hψ₁S i hi u hu, (hS₃ i hi u hu).1]),
    hV, hthr', hΓ ▸ hfor, fun i hi u hu => ?_, fun i x hx => ?_, fun i hi u hu p hp hc => ?_⟩
  · obtain ⟨p, hp, hps⟩ := hS i hi u hu
    have h1 := notMem_binding (hpage hps).1
    have h2 : dC π (j p) (V (j p)) = _ := hV.mfderiv_eq _ h1
    rw [(hS₃ i hi u hu).2, ← hp, h2, (h.range_page.subset ⟨p, rfl⟩).resolve_left h1]
    simp
  · obtain ⟨u, hu, rfl⟩ := hx
    exact hfX _ (mem_iUnion.2 ⟨i, u, hu, (hψg i u hu).symm⟩)
  · refine disjoint_left.1 (hthr'.disjoint (A := j '' (φ ⁻¹' B.cocores)) ?_ (fun i u hu => ?_)
      (fun i u hu hL => ?_) ⟨i, hi⟩) ⟨u, hu, rfl⟩ ⟨p, hc, hp⟩
    · rintro _ ⟨p, -, rfl⟩
      exact h.range_page.subset ⟨p, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hthr.lt i
      have hu' : u ∈ Icc (0 : ℝ) 1 :=
        hu.elim (fun h => ⟨h.1, h.2.trans (h2.le.trans h3.le)⟩) fun h =>
            ⟨(h1.le.trans h2.le).trans h.1, h.2⟩
      exact fun hm => hroot i u hu (hψg i u hu' ▸ hm)
    · exact fun hm => hbind i u hu (hψg i u hu ▸ hL) (hψg i u hu ▸ hm)

end FurtherProofs.ContactClass
