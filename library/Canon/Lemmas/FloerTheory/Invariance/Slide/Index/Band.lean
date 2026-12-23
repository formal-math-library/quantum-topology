/-
Lemmas only: periodic domains of index zero in the bands of a thin slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCrossings
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerApplications.Signs.Triangle.FreeJumps

/-!
# The null domains of a thin slide in a band

In the narrowed band of height `√η` about a circle off the pants the thin circle is a wave over
the middle line, so a class from any common point of the tori to itself winds round the two of
them with index zero and is zero outside that band.  The middle line is the circle before the
slide up to its parametrisation, so the jump across that circle is one up to sign.

## Main results

* `FloerTheory.Slide.isBand_narrow`: a narrowed band.
* `FloerTheory.Slide.hasJump_of_velocity`: jumps in two parametrisations.
* `FloerTheory.Slide.exists_velocity_eq_of_middle`: velocities on the middle line.
* `FloerTheory.Slide.exists_isNullDomain_thinBand`: the domain.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open FarFloer.Signs
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.Slide

/-- A band of less height is a band. -/
theorem isBand_narrow {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsBand fun p : ℝ × ℝ => G (p.1, r * p.2) := by
  have hlt : ∀ {y : ℝ}, |y| < 1 → |r * y| < 1 := fun {y} hy => by
    rw [abs_mul, abs_of_pos hr]
    nlinarith [abs_nonneg y]
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, r * p.2) with hA
  have hAd : ∀ p, HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (r • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul r)
  have hAs : ContDiff ℝ ∞ A := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  exact
    { contMDiff := hG.contMDiff.comp hAs.contMDiff
      periodic := fun s u => hG.periodic s (r * u)
      isLocalDiffeomorphAt := fun p hp => IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
        (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (f := A) (by simp)
          BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hAs.contMDiff y)
          (by
            rw [mfderiv_eq_fderiv, (hAd p).fderiv]
            exact (show Bijective fun q : ℝ × ℝ => (q.1, r • q.2) from
              bijective_id.prodMap ⟨fun y y' h => mul_left_cancel₀ hr.ne' h,
                fun y => ⟨y / r, mul_div_cancel₀ _ hr.ne'⟩⟩)))
        (hG.isLocalDiffeomorphAt (A p) (hlt hp))
      injective := fun p q hp hq h => by
        obtain ⟨h1, k, hk⟩ := hG.injective (A p) (A q) (hlt hp) (hlt hq) h
        exact ⟨mul_left_cancel₀ hr.ne' h1, k, hk⟩ }

/-- **Jumps in two parametrisations**: where two circles have one point and their velocities
differ by a factor, the jumps differ by its sign. -/
theorem hasJump_of_velocity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : S → ℤ}
    {c c' : Circle → S} {s t : ℝ} {n : ℤ} {u : ℝ} (hu : u ≠ 0)
    (hpt : c (Circle.exp t) = c' (Circle.exp s))
    (hv : velocity c (Circle.exp t) = (u : ℂ) * velocity c' (Circle.exp s))
    (h : HasJump f c' s n) : HasJump f c t (if 0 < u then n else -n) := by
  have hside : ∀ ε, sidePoint c t ε = sidePoint c' s (u * ε) := fun ε => by
    unfold sidePoint
    rw [hpt, hv]
    congr 2
    push_cast
    ring
  unfold HasJump at h ⊢
  rcases lt_or_gt_of_ne hu with hu | hu
  · have ht : Tendsto (fun ε => -u * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε => ?_⟩
      · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · exact mul_pos (neg_pos.2 hu) hε
    rw [if_neg hu.not_gt]
    filter_upwards [ht.eventually h] with ε hε
    rw [hside, hside, ← hε, mul_neg, neg_mul]
    simp [neg_neg]
  · have ht : Tendsto (fun ε => u * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε => ?_⟩
      · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · exact mul_pos hu hε
    rw [if_pos hu]
    filter_upwards [ht.eventually h] with ε hε
    rw [hside, hside, ← hε, mul_neg]

/-- A loop passes every angle of one circle equally often. -/
theorem crossCount_eq_of_exp_eq {s t : ℝ} (h : Circle.exp t = Circle.exp s) :
    ∃ m : ℤ, ∀ θ, crossCount θ s t = m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  refine ⟨m, fun θ => ?_⟩
  rw [crossCount, hm, show (s + m * (2 * π) - θ) / (2 * π) = (s - θ) / (2 * π) + m by
    field_simp; ring, Int.floor_add_intCast]
  ring

/-- **A circle on the middle line of a band** has a real multiple of the velocity of the line,
as its height in the band is zero near each of its angles. -/
theorem exists_velocity_eq_of_middle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) {c c' : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hc' : ∀ θ : ℝ, c' (Circle.exp θ) = G (θ, 0)) (hr : range c ⊆ range c') {s t : ℝ}
    (hst : c (Circle.exp t) = c' (Circle.exp s)) (hv : velocity c (Circle.exp t) ≠ 0) :
    ∃ w : ℝ, w ≠ 0 ∧ velocity c (Circle.exp t) = (w : ℂ) * velocity c' (Circle.exp s) := by
  obtain ⟨p, hp, hps, hcp, hheight⟩ := hG.exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl) hc
    (σ := t) (q := (s, 0)) (by simp) (by rw [← hc', hst])
  have hzero : (fun θ => (p θ).2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hheight.mono fun θ hθ => by
    obtain ⟨z, hz⟩ := hr (mem_range_self (Circle.exp θ))
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
    simp only at hθ
    rw [← hz, hc', hG.shiftThrough_apply (fun _ => rfl) (by simp)] at hθ
    simpa using hθ.symm
  have hdp := (hp.differentiableAt (by simp)).hasDerivAt
  have hdown : (deriv p t).2 = 0 := (hasFDerivAt_snd.comp_hasDerivAt t hdp).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ) := by
    simp only [hc']
    exact (hG.contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)).of_le (by simp)
  have e : velocity c (Circle.exp t) = ((deriv p t).1 : ℂ) * velocity c' (Circle.exp s) := by
    rw [← RegionIndex.curveVelocity_comp_exp (hc.of_le (by simp)) t,
      ← RegionIndex.curveVelocity_comp_exp hline s, hG.curveVelocity_eq hdp hcp, hps,
      hG.curveVelocity_eq (q := fun θ : ℝ => (θ, (0 : ℝ)))
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0)) (Eventually.of_forall hc'),
      ← Complex.real_smul, ← map_smul]
    exact congrArg (bandDeriv G (s, 0)) (Prod.ext (by simp) (by simp [hdown]))
  exact ⟨_, fun h => hv (by rw [e, h, Complex.ofReal_zero, zero_mul]), e⟩

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {ν η : ℝ}
  (P : IsThinParam B ν η) (hcore : IsDiagramFamily D B.coreCurve)
  (hthin : IsDiagramFamily D (thinFamily B ν η))
include P hcore hthin

/-- **A null domain in a band.**  It jumps by one up to sign across the circle before the slide
and by minus one across the thin one, and vanishes at points off the narrowed band. -/
theorem exists_isNullDomain_thinBand {l : Fin D.d} (hl : ¬(l = B.slid ∨ l = B.kept))
    {θ : SymmetricProductSpace D.Surface D.d} (hθb : θ ∈ torus (range ∘ B.coreCurve))
    (hθc : θ ∈ torus (range ∘ thinFamily B ν η)) {O : Set D.Surface}
    (hO : O ⊆ offCurves (range ∘ B.coreCurve) (range ∘ thinFamily B ν η))
    (hOband : ∀ y ∈ O, ∀ q : ℝ × ℝ, |q.2| < √η → B.shell l q ≠ y) :
    ∃ (f : D.Surface → ℤ) (a : ℤ), (a = 1 ∨ a = -1) ∧
      IsNullDomain B.coreCurve (thinFamily B ν η) O θ f (Pi.single l a) (Pi.single l (-1)) := by
  classical
  have hη := P.η_pos
  obtain ⟨hs, hk⟩ := not_or.1 hl
  have hx := crosses_core_thinFamily P
  have hb : IsCurveFamily B.coreCurve := (withCircles hcore hthin hx).isCurveFamily_lower
  have hc : IsCurveFamily (thinFamily B ν η) := (withCircles hcore hthin hx).isCurveFamily_upper
  set r := √η with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hη
  have hr1 : r < 1 := by rw [hr, Real.sqrt_lt' one_pos]; simpa using P.η_lt
  have hrr : r * r = η := Real.mul_self_sqrt hη.le
  set G : Unit → ℝ × ℝ → D.Surface := fun _ p => B.shell l (p.1, r * p.2) with hGdef
  have hlt : ∀ {y : ℝ}, |y| < 1 → |r * y| < r := fun {y} hy => by
    rw [abs_mul, abs_of_pos hr0]
    nlinarith [abs_nonneg y]
  have hG : IsBandFamily K G :=
    ⟨fun _ => isBand_narrow (B.isBandFamily_shell.isBand l) hr0 hr1.le,
      fun i j _ _ _ _ _ => Subsingleton.elim i j,
      fun _ p hp => B.isBandFamily_shell.notMem l _ ((hlt hp).trans hr1)⟩
  -- the middle line in place of the circle before the slide
  have hwave : ∀ u : ℝ, bandCurve G (u, 0) () = bandCurve B.shell (r * u, 0) l := fun u => by
    refine congrArg Manifold.circleDescent (funext fun t => ?_)
    simp [waveGraph, hGdef, wave, mul_assoc]
  set a' : Fin D.d → Circle → D.Surface :=
    Function.update B.coreCurve l (bandCurve B.shell (0, 0) l) with ha'
  have hrange : range ∘ a' = range ∘ B.coreCurve := funext fun k => by
    by_cases h : k = l
    · subst h
      simp only [ha', comp_apply, update_self]
      exact range_bandCurve_shell_zero k
    · simp [ha', update_of_ne h]
  have hrk : ∀ k, range (a' k) = range (B.coreCurve k) := congrFun hrange
  have hw0 := B.isBandFamily_shell.isCircleSystem_waveGraph (v := ((0 : ℝ), (0 : ℝ))) (by simp)
  have hwη := B.isBandFamily_shell.isCircleSystem_waveGraph (v := (η, (0 : ℝ)))
    (by simp [abs_of_pos hη, P.η_lt])
  have hemb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' k) := fun k => by
    by_cases h : k = l
    · subst h
      rw [ha', update_self]
      exact hw0.isSmoothEmbedding_circleDescent k
    · rw [ha', update_of_ne h]
      exact B.isSmoothEmbedding_coreCurve k
  have ha : IsCurveFamily a' := Diag.isCurveFamily_of_isSmoothEmbedding hemb fun i j hij => by
    simpa only [hrk, onFun, comp_apply] using hb.disjoint hij
  have hab : Crosses a' (thinFamily B ν η) := fun i j s t hst => by
    by_cases h : i = l
    · subst h
      obtain rfl : i = j := eq_of_mem_thinFamily P
        (p := a' i s) (hrk i ▸ mem_range_self s) (hst ▸ mem_range_self t)
      rw [ha', update_self, thinFamily_other B ν η hs hk] at hst ⊢
      exact (B.isBandFamily_shell.isTransverse_waveGraph (v := ((0 : ℝ), (0 : ℝ))) (v' := (η, 0))
        (by simp) (by simp [abs_of_pos hη, P.η_lt])
        fun e => hη.ne' (congrArg Prod.fst e).symm).velocity_circleDescent hw0 hwη i i s t hst
    · simp only [ha', update_of_ne h] at hst ⊢
      exact hx i j s t hst
  have hband := (range_subset_pants P (l := l)).2 hl
  have hoff : ∀ k ∉ range (fun _ : Unit => l), ∀ (i : Unit) (q : ℝ × ℝ), |q.2| < 1 →
      G i q ∉ range (a' k) ∪ range (thinFamily B ν η k) := by
    intro k hkl i q hq
    have hkl : k ≠ l := fun e => hkl ⟨(), e.symm⟩
    have hmem : B.shell l (q.1, r * q.2) ∈ B.shell l '' bandStrip :=
      mem_image_of_mem _ ⟨mem_univ _, abs_lt.1 ((hlt hq).trans hr1)⟩
    have hdis : Disjoint (B.shell l '' bandStrip) (range (a' k) ∪ range (thinFamily B ν η k)) := by
      rw [hrk]
      refine disjoint_left.2 fun y hy hy' => ?_
      by_cases hkp : k = B.slid ∨ k = B.kept
      · obtain ⟨h1, h2⟩ := (range_subset_pants P).1 hkp
        exact disjoint_left.1 hband.2 hy (hy'.elim (fun h => h1 h) fun h => h2 h)
      · obtain ⟨⟨h1, h2⟩, -⟩ := (range_subset_pants P (l := k)).2 hkp
        obtain ⟨q', hq', e⟩ := hy'.elim (fun h => h1 h) fun h => h2 h
        obtain ⟨q₀, hq₀, e₀⟩ := hy
        exact hkl (B.isBandFamily_shell.isBandSystem.eq_of_apply_eq k l q' q₀ hq' hq₀
          (e.trans e₀.symm)).1
    exact disjoint_left.1 hdis hmem
  have hθa : θ ∈ torus (range ∘ a') := by rwa [hrange]
  obtain ⟨c, f, hf, hμ, hzero, hja, hjb⟩ := hG.exists_periodicClass_of_bands
    (v := ((0 : ℝ), (0 : ℝ))) (v' := (r, 0)) (by simp) (by simp [abs_of_pos hr0, hr1]) ha hc hab
    (e := fun _ : Unit => l) (fun i j _ => Subsingleton.elim i j)
    (fun _ => by rw [ha', update_self, hwave, mul_zero])
    (fun _ => by rw [thinFamily_other B ν η hs hk, hwave, hrr]) hoff hθa hθc
    (Pi.single l (1 : ℤ)) fun k hk' => Pi.single_eq_of_ne (fun e => hk' ⟨(), e.symm⟩) _
  -- the same class on the circles before the slide
  obtain ⟨c', hf', hμ'⟩ : ∃ c' : WhitneyClass (torus (range ∘ B.coreCurve))
      (torus (range ∘ thinFamily B ν η)) θ θ,
      IsDomain (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) c' f ∧
      IsMaslovIndex (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) c' 0 := by
    revert c
    rw [hrange]
    exact fun c hf hμ => ⟨c, hf, hμ⟩
  obtain ⟨s, t, -, -, hs0, ht0, -, -, hjump, -⟩ := exists_boundary_jumps hb hc hf'
  -- the jumps across the circles before the slide do not depend on the angle
  have hexp : ∀ k, Circle.exp (t k) = Circle.exp (s k) := by
    intro k
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hs0.trans ht0.symm)
    have hk := congrFun hσ k
    simp only [comp_apply] at hk
    by_cases h : σ k = k
    · rw [h] at hk
      exact hb.injective k hk
    · exact absurd hk fun h' => disjoint_left.1 (hb.disjoint h) ⟨_, h'.symm⟩ ⟨_, rfl⟩
  choose N hN using fun k => crossCount_eq_of_exp_eq (hexp k)
  -- compare at a point of each circle off the thin family
  have hNval : ∀ k, N k = (Pi.single l (1 : ℤ) : Fin D.d → ℤ) k ∨
      N k = -(Pi.single l (1 : ℤ) : Fin D.d → ℤ) k := by
    intro k
    obtain ⟨t₀, ht₀, -⟩ := exists_angle_notMem_two hc hb hc hx hx k
    have hjk := hjump k t₀ ht₀
    rw [hN] at hjk
    obtain ⟨u, hu⟩ : B.coreCurve k (Circle.exp t₀) ∈ range (a' k) :=
      (hrk k).symm ▸ mem_range_self _
    obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u
    obtain ⟨w, hw, hwv⟩ : ∃ w : ℝ, w ≠ 0 ∧
        velocity (B.coreCurve k) (Circle.exp t₀) = (w : ℂ) * velocity (a' k) (Circle.exp s₀) := by
      by_cases h : k = l
      · subst h
        exact exists_velocity_eq_of_middle (B.isBandFamily_shell.isBand k)
          ((B.isSmoothEmbedding_coreCurve k).contMDiff.comp contMDiff_circleExp)
          (fun θ => by rw [ha', update_self,
            B.isBandFamily_shell.bandCurve_exp (by simp)]; simp [wave])
          (hrk k).symm.subset hu.symm (hb.velocity_ne_zero k _)
      · refine ⟨1, one_ne_zero, ?_⟩
        have e : a' k = B.coreCurve k := update_of_ne h _ _
        rw [e] at hu
        rw [e, hb.injective k hu, Complex.ofReal_one, one_mul]
    have hja' := hasJump_of_velocity hw hu.symm hwv
      (hja k s₀ fun j h => ht₀ j (hu ▸ h))
    have e := hjk.unique hja'
    split_ifs at e with h
    exacts [Or.inl e, Or.inr e]
  have hf0 : ∀ y ∈ O, f y = 0 := fun y hy => hzero y (hrange.symm ▸ hO hy) fun i q hq =>
    hOband y hy (q.1, r * q.2) (hlt hq)
  refine ⟨f, N l, by simpa using hNval l, ⟨?_, ?_, fun k t₀ h => ?_, fun k t₀ h => ?_⟩⟩
  · exact hf'.isPeriodicDomain (fun k => hb.isClosed_range k) (fun k => hc.isClosed_range k) hf0
  · have e := PointedDiagram.maslovIndex_eq_measures (D := withCircles hcore hthin hx)
      ⟨θ, hθb, hθc⟩ ⟨θ, hθb, hθc⟩ hμ' hf'
    rw [Int.cast_zero] at e
    rw [two_mul, ← add_assoc]
    exact e.symm
  · have h' := hjump k t₀ h
    rw [hN] at h'
    by_cases hkl : k = l
    · subst hkl; simpa using h'
    · have := hNval k
      simp only [Pi.single_eq_of_ne hkl, neg_zero, or_self] at this
      rw [this] at h'
      rwa [Pi.single_eq_of_ne hkl]
  · have h' := hjb k t₀ fun j => by rw [hrk]; exact h j
    by_cases hkl : k = l
    · subst hkl; simpa using h'
    · simpa [Pi.single_eq_of_ne hkl] using h'

end FloerTheory.Slide

end
