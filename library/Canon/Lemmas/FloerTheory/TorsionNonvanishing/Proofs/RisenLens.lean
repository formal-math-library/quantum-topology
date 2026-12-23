/-
Triangles without negative multiplicities between the two translates near their idle crossing.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SideTests
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaTriple
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains

/-!
# The lenses at the idle crossing

The two translates of a circle other than that of the index taken out cross at the distinguished
point and at one further angle, and there no triangle through the distinguished point has a corner.
So its jump across the first translate is the same on the two sides of that crossing, while the
lens between the translates is above it on one side and below it on the other.  If the
multiplicities are not negative and vanish outside the lenses, they vanish in them, and the jump
across the second translate is zero beside the crossing.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.hasJump_third_zero`: that jump.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)

/-- **A sheared band**: the middle of a band about a graph, made a band. -/
private theorem isBand_shear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hper : Periodic v (2 * π)) {c : ℝ}
    (hc : 0 < c) (hvc : ∀ s, |v s| + c ≤ 1) : IsBand fun p : ℝ × ℝ => G (p.1, v p.1 + c * p.2) := by
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |v p.1 + c * p.2| < 1 := fun p hp => by
    refine ((abs_add_le _ _).trans_lt ?_).trans_le (hvc p.1)
    rw [abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hp hc
    linarith
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk
    ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rw [show v (s + 2 * π) = v s from hper s]
    exact hG.periodic s _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun q => (q.1, v q.1 + c * q.2)
        invFun := fun q => (q.1, c⁻¹ * (q.2 - v q.1))
        left_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_const.mul (contDiff_snd.sub (hv.comp contDiff_fst)))).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) (hsmall p hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    refine ⟨?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, (hper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ hc.ne' (add_left_cancel h2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

/-- **No jump beside the idle crossing.** -/
theorem hasJump_third_zero (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
    (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
    (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)
    {g : (hs.triple hd hA hA').Generator 0 1} {θ : (hs.triple hd hA hA').Generator 1 2}
    {g' : (hs.triple hd hA hA').Generator 0 2}
    (hθ : θ.1 = F.thetaPoint A j n h ψ)
    (e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)))
      (g.1 : SymmetricProductSpace X d) θ.1 g'.1) {f : X → ℤ}
    (hf : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e f)
    (hpos : ∀ w, (∀ l, w ∉ range (F.lower l)) → (∀ l, w ∉ range (F.family A n h l)) →
      (∀ l, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l)) → 0 ≤ f w)
    {q : Fin d} (hq : q ≠ F.idx j) {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hρ : |η| < ρ)
    (hρ1 : ∀ s, |h q s| + ρ < 1)
    (hoff : ∀ s ∈ Icc (F.thetaAngle A n ψ q + π - δ) (F.thetaAngle A n ψ q + π + δ),
      ∀ r ∈ Icc (-1 : ℝ) 1, F.windBand A n q (s, h q s + ρ * r) ∉ circleSet F.lower)
    (hout : ∀ s r, (s = F.thetaAngle A n ψ q + π - δ ∨ s = F.thetaAngle A n ψ q + π + δ) →
      (r = -1 ∨ r = 1) → f (F.windBand A n q (s, h q s + ρ * r)) = 0) :
    HasJump f (F.family (A.erase j) n (F.shiftHeights j h η ψ) q)
      (F.thetaAngle A n ψ q + π + δ) 0 := by
  classical
  have hh := hs.small
  have ha := F.isCurveFamily_lower
  have hb := hh.isCurveFamily A
  have hc := hs.small_shift.isCurveFamily (A.erase j)
  set T := F.thetaAngle A n ψ q with hT
  have hρ0 : 0 < ρ := (abs_nonneg η).trans_lt hρ
  -- the two translates in the band
  set G : ℝ × ℝ → X := fun p => F.windBand A n q (p.1, h q p.1 + ρ * p.2) with hG
  have hGb : IsBand G := isBand_shear (F.isBand_windBand A n q) (hh.contDiff q) (hh.periodic q)
    hρ0 fun s => (hρ1 s).le
  have hGlt : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → |h q p.1 + ρ * p.2| < 1 := fun p hp => by
    have := abs_add_le (h q p.1) (ρ * p.2)
    rw [abs_mul, abs_of_pos hρ0] at this
    nlinarith [hρ1 p.1]
  have hG0 : ∀ s, F.family A n h q (Circle.exp s) = G (s, 0) := fun s => by
    simp [G, F.family_exp A n (hh.periodic q)]
  set a : ℝ → ℝ := fun s => η * Real.sin (s - ψ) / ρ with ha'
  have ha1 : ∀ s, |a s| < 1 := fun s => by
    simp only [a, abs_div, abs_mul, abs_of_pos hρ0, div_lt_one hρ0]
    exact (mul_le_of_le_one_right (abs_nonneg η) (Real.abs_sin_le_one _)).trans_lt hρ
  have hfree : ∀ s ∈ Icc (T + π - δ) (T + π + δ), ∀ r ∈ Icc (-1 : ℝ) 1, r ≠ 0 → r ≠ a s →
      (∀ l, G (s, r) ∉ range (F.lower l)) ∧ (∀ l, G (s, r) ∉ range (F.family A n h l)) ∧
        ∀ l, G (s, r) ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l) := by
    intro s hs' r hr hr0 hra
    have hlt := hGlt (s, r) (abs_le.2 hr)
    refine ⟨fun l hl => hoff s hs' r hr (mem_iUnion.2 ⟨l, hl⟩), fun l ⟨u, hu⟩ => ?_,
      fun l ⟨u, hu⟩ => ?_⟩ <;> obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    · rw [F.family_exp A n (hh.periodic l)] at hu
      obtain rfl := F.windBand_disjoint A n (hh.abs_lt l t) hlt hu
      obtain ⟨e2, m, hm⟩ := (F.isBand_windBand A n l).injective (t, h l t) (s, _)
        (hh.abs_lt l t) hlt hu
      simp only at e2 hm
      rw [show t = s + m * (2 * π) by linarith, (hh.periodic l).int_mul] at e2
      exact hr0 ((mul_eq_zero.1 (by linarith : ρ * r = 0)).resolve_left hρ0.ne')
    · rcases eq_or_ne l (F.idx j) with rfl | hl
      · rw [hs.erase_idx_exp] at hu
        exact hq (F.eq_idx_of_windBand_eq_dual (q := (t, -3 / 4)) hlt (by norm_num) hu.symm)
      · have hlt' := hs.small_shift.abs_lt l t
        rw [F.shiftHeights_of_ne hl] at hlt'
        rw [hs.erase_exp hl] at hu
        obtain rfl := F.windBand_disjoint A n (p := (t, _)) hlt' hlt hu
        obtain ⟨e2, m, hm⟩ := (F.isBand_windBand A n l).injective (t, _) (s, _) hlt' hlt hu
        simp only at e2 hm
        rw [show t = s + m * (2 * π) by linarith, (hh.periodic l).int_mul,
          add_sub_right_comm, Real.sin_add_int_mul_two_pi] at e2
        refine hra ?_
        rw [eq_div_iff hρ0.ne']
        linarith
  -- the multiplicities are locally constant
  obtain ⟨N, hN, -, hiff⟩ := (hs.triple hd hA hA').exists_triangleDomain_of_class
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) e
  set C : Set X := ⋃ b, familySet (hs.triple hd hA hA').curve b with hC
  have hCiff : ∀ w, w ∉ C ↔ (∀ l, w ∉ range (F.lower l)) ∧ (∀ l, w ∉ range (F.family A n h l)) ∧
      ∀ l, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l) := fun w => by
    simp only [C, familySet, mem_iUnion, not_exists, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true]
    rfl
  have hfN : ∀ w ∉ C, f w = N w := fun w hw =>
    (hiff w hw (f w)).1 (hf w ((hCiff w).1 hw).1 ((hCiff w).1 hw).2.1 ((hCiff w).1 hw).2.2)
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun b =>
    isClosed_iUnion_of_finite fun l =>
      ((hs.triple hd hA hA').isCurveFamily_curve b).isClosed_range l
  have hloc : ∀ y ∉ C, ∀ᶠ z in 𝓝 y, f z = f y := fun y hy => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hy,
      (hN.continuousAt (hCc.isOpen_compl.mem_nhds hy)).preimage_mem_nhds
        ((isOpen_discrete {N y}).mem_nhds rfl)] with z hz hz'
    rw [hfN z hz, hfN y hy]
    exact hz'
  -- along the verticals
  have hvert : ∀ s ∈ Icc (T + π - δ) (T + π + δ), ∀ I : Set ℝ, IsPreconnected I →
      I ⊆ Icc (-1 : ℝ) 1 → (0 : ℝ) ∉ I → a s ∉ I → ∀ r ∈ I, ∀ r' ∈ I,
      f (G (s, r)) = f (G (s, r')) := by
    intro s hs' I hI hI1 h0 ha0 r hr r' hr'
    have hmem : ∀ r ∈ I, G (s, r) ∉ C := fun r hr => (hCiff _).2
      (hfree s hs' r (hI1 hr) (fun e => h0 (e ▸ hr)) fun e => ha0 (e ▸ hr))
    rw [hfN _ (hmem r hr), hfN _ (hmem r' hr')]
    exact hI.constant (f := fun r => N (G (s, r))) (hN.comp
      (hGb.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hmem)
      hr hr'
  -- the jump across the first translate is one on both sides
  induction e using Quot.ind with
  | mk u =>
  obtain ⟨V, hV⟩ := exists_isBoundaryLift hb fun t ht => HS.mem_torus_second u.2 ht
  set J : ℝ → ℤ := fun t => crossCount t (V q π) (V q (3 * π / 2))
  have hle : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  have hinj := (isClosedEmbedding_mk_curves hb).injective
  have hπ : SymmetricProductSpace.mk (fun l => F.family A n h l (Circle.exp (V l π))) =
      F.thetaPoint A j n h ψ := by
    rw [hV.2 π (left_mem_Icc.2 hle), Complex.exp_pi_mul_I, diskExtension, dif_pos (by simp),
      u.2.2.1 _ rfl]
    exact hθ
  have h32 : SymmetricProductSpace.mk
      (fun l => F.family A n h l (Circle.exp (V l (3 * π / 2)))) = g.1 := by
    rw [hV.2 _ (right_mem_Icc.2 hle), ModelDisk.exp_three_pi_div_two_mul_I, diskExtension,
      dif_pos (by simp), u.2.1 _ rfl]
  have hw : ∀ l, ∃ w, F.family A n h l w = if l = F.idx j
      then F.dual j (F.windAngle n h j (-3 / 4), -3 / 4)
      else F.windBand A n l (F.thetaAngle A n ψ l, h l (F.thetaAngle A n ψ l)) := fun l => by
    split_ifs with hl
    · subst hl
      exact (hh.dual_mem_family_iff hs.mem (p := (F.windAngle n h j (-3 / 4), -3 / 4))
        (by norm_num)).2 ⟨0, by simp⟩
    · exact ⟨_, F.family_exp A n (hh.periodic l) _⟩
  choose w hw using hw
  have hVT : Circle.exp (V q π) = Circle.exp T := by
    rw [congrFun (hinj (a₁ := fun l => Circle.exp (V l π)) (a₂ := w)
      (hπ.trans (congrArg _ (funext fun l => (hw l).symm)))) q]
    exact hb.injective q ((hw q).trans (by rw [if_neg hq, F.family_exp A n (hh.periodic q)]))
  have hVg : F.family A n h q (Circle.exp (V q (3 * π / 2))) ∈ circleSet F.lower :=
    mem_lower_of_mem_torus g.2.1 h32 q
  have hout₁ : ∀ r ∈ Ico (T + π - δ) (T + π + δ), Circle.exp r ≠ Circle.exp (V q π) := by
    intro r hr e
    rw [hVT] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have h1 : (0 : ℝ) < m * (2 * π) := by linarith [hr.1, Real.two_le_pi]
    have h2 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hr.2, Real.two_le_pi]
    have h1' : 0 < m := by exact_mod_cast pos_of_mul_pos_left h1 Real.two_pi_pos.le
    have h2' : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
    omega
  have hout₂ : ∀ r ∈ Ico (T + π - δ) (T + π + δ),
      Circle.exp r ≠ Circle.exp (V q (3 * π / 2)) := fun r hr e => by
    have := hoff r (Ico_subset_Icc_self hr) 0 (by simp)
    simp only [mul_zero, add_zero, ← F.family_exp A n (hh.periodic q), e] at this
    exact this hVg
  have hJ : J (T + π - δ) = J (T + π + δ) := by
    have := HS.crossCount_sub_crossCount (T + π - δ) (T + π + δ) (V q π) (V q (3 * π / 2))
    rw [windowCount_eq_zero_of_forall (by linarith) hout₁,
      windowCount_eq_zero_of_forall (by linarith) hout₂] at this
    simp only [J]
    omega
  obtain ⟨κ, -, hκ⟩ := exists_band_jump hGb (hb.injective q) (hb.contMDiff q)
    (hb.velocity_ne_zero q) hG0
  obtain ⟨σ, hσ, hsin⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t, Real.sin (T + π + t - ψ) = σ * Real.sin t := by
    rw [hT, thetaAngle]
    split_ifs
    · exact ⟨-1, by norm_num, fun t => by
        rw [show ψ + π + t - ψ = t + π by ring, Real.sin_add_pi]; ring⟩
    · exact ⟨1, one_ne_zero, fun t => by
        rw [show ψ + π + π + t - ψ = t + 2 * π by ring, Real.sin_add_two_pi]; ring⟩
  have hsinδ : Real.sin δ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.two_le_pi])).ne'
  have haneg : a (T + π - δ) = -a (T + π + δ) := by
    simp only [a, sub_eq_add_neg (T + π) δ, hsin, Real.sin_neg]
    ring
  have hane : a (T + π + δ) ≠ 0 := by
    simp only [a, hsin]
    exact div_ne_zero (mul_ne_zero hs.ne_zero (mul_ne_zero hσ hsinδ)) hρ0.ne'
  -- the lens carries the jump, with the sign of its side
  have hside : ∀ s, (s = T + π - δ ∨ s = T + π + δ) → a s ≠ 0 →
      (0 < a s → f (G (s, a s / 2)) = κ * J s) ∧ (a s < 0 → -f (G (s, a s / 2)) = κ * J s) := by
    intro s hs' ha0
    have hsI : s ∈ Icc (T + π - δ) (T + π + δ) := by
      rcases hs' with rfl | rfl <;> constructor <;> linarith
    have hnl : ∀ l, F.family A n h q (Circle.exp s) ∉ range (F.lower l) := fun l hl => by
      rw [F.family_exp A n (hh.periodic q)] at hl
      exact hoff s hsI 0 (by simp) (mem_iUnion.2 ⟨l, by simpa using hl⟩)
    have hnc : ∀ l, F.family A n h q (Circle.exp s) ∉
        range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l) := fun l hl => by
      obtain ⟨rfl, ⟨hqj, -⟩ | ⟨-, m, hm⟩⟩ := hs.eq_or_eq_of_mem (mem_range_self _) hl
      · exact hq hqj
      · rw [F.family_exp A n (hh.periodic l)] at hm
        obtain ⟨-, m', hm'⟩ := (F.isBand_windBand A n l).injective (s, h l s) (ψ + m * π, _)
          (hh.abs_lt l s) (hh.abs_lt l _) hm
        simp only at hm'
        refine ha0 ?_
        simp only [a]
        rw [show s - ψ = ((m + 2 * m' : ℤ) : ℝ) * π by push_cast; linarith,
          Real.sin_int_mul_pi, mul_zero, zero_div]
    have hjump : HasJump f (F.family A n h q) s (J s) :=
      HS.hasJump_second ha hb hc u.2 hV hf.hasWindingAt hnl hnc
    have hnhd : ∀ᶠ y in 𝓝 (F.family A n h q (Circle.exp s)),
        y ∉ range (F.family A n h q) → ∀ᶠ z in 𝓝 y, f z = f y := by
      set O : Set X := (⋃ l, range (F.lower l)) ∪
        ((⋃ l ∈ {l | l ≠ q}, range (F.family A n h l)) ∪
          ⋃ l, range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l))
      have hO : IsClosed O := (isClosed_iUnion_of_finite ha.isClosed_range).union
        (((toFinite _).isClosed_biUnion fun l _ => hb.isClosed_range l).union
          (isClosed_iUnion_of_finite hc.isClosed_range))
      filter_upwards [hO.isOpen_compl.mem_nhds (show F.family A n h q (Circle.exp s) ∈ Oᶜ by
        rintro (hm | hm | hm)
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hm; exact hnl l hl
        · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
          exact disjoint_left.1 (hb.disjoint hl) hm (mem_range_self _)
        · obtain ⟨l, hl⟩ := mem_iUnion.1 hm; exact hnc l hl)] with y hy hyq
      refine hloc y ((hCiff y).2 ⟨fun l hl => hy (Or.inl (mem_iUnion.2 ⟨l, hl⟩)), fun l hl => ?_,
        fun l hl => hy (Or.inr (Or.inr (mem_iUnion.2 ⟨l, hl⟩)))⟩)
      rcases eq_or_ne l q with rfl | hlq
      exacts [hyq hl, hy (Or.inr (Or.inl (mem_biUnion (show l ∈ {l | l ≠ q} from hlq) hl)))]
    obtain ⟨r, hr, hr0, hra⟩ := ((hκ f s (J s) hnhd hjump).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < |a s| / 2 by positivity))).exists
    have hv := hvert s hsI
    have has := abs_lt.1 (ha1 s)
    constructor <;> intro hsgn
    · rw [abs_of_pos hsgn] at hra
      rw [hv (Ioo 0 (a s)) isPreconnected_Ioo
          (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun h => h.1.false)
          (fun h => h.2.false) r ⟨hr0, by linarith⟩ (a s / 2) ⟨by linarith, by linarith⟩,
        hv (Ico (-1) 0) isPreconnected_Ico (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
          (fun h => h.2.false) (fun h => h.2.not_gt hsgn) (-r) ⟨by linarith, by linarith⟩ (-1)
          ⟨le_rfl, by norm_num⟩,
        hout s (-1) hs' (Or.inl rfl), sub_zero] at hr
      exact hr
    · rw [abs_of_neg hsgn] at hra
      rw [hv (Ioc 0 1) isPreconnected_Ioc (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
          (fun h => h.1.false) (fun h => h.1.not_gt hsgn) r ⟨hr0, by linarith⟩ 1
          ⟨one_pos, le_rfl⟩,
        hout s 1 hs' (Or.inr rfl),
        hv (Ioo (a s) 0) isPreconnected_Ioo
          (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun h => h.2.false)
          (fun h => h.1.false) (-r) ⟨by linarith, by linarith⟩ (a s / 2)
          ⟨by linarith, by linarith⟩, zero_sub] at hr
      exact hr
  set s₀ := T + π + δ with hs₀
  have hlens : f (G (s₀, a s₀ / 2)) = 0 := by
    have hnn : ∀ s, (s = T + π - δ ∨ s = T + π + δ) → a s ≠ 0 → 0 ≤ f (G (s, a s / 2)) :=
      fun s hs' ha0 => by
        have hsI : s ∈ Icc (T + π - δ) (T + π + δ) := by
          rcases hs' with rfl | rfl <;> constructor <;> linarith
        have h12 := abs_lt.1 (ha1 s)
        obtain ⟨h₁, h₂, h₃⟩ := hfree s hsI (a s / 2) ⟨by linarith, by linarith⟩
          (div_ne_zero ha0 two_ne_zero) fun e => ha0 (by linarith)
        exact hpos _ h₁ h₂ h₃
    have hn' : a (T + π - δ) ≠ 0 := by rw [haneg]; exact neg_ne_zero.2 hane
    have p₁ := hnn _ (Or.inl rfl) hn'
    have p₂ := hnn _ (Or.inr rfl) hane
    obtain ⟨m₁, m₁'⟩ := hside _ (Or.inl rfl) hn'
    obtain ⟨m₂, m₂'⟩ := hside _ (Or.inr rfl) hane
    rw [hJ] at m₁ m₁'
    rcases lt_or_gt_of_ne hane with hlt | hgt
    · have e₁ := m₁ (by rw [haneg]; linarith)
      have e₂ := m₂' hlt
      linarith
    · have e₁ := m₁' (by rw [haneg]; linarith)
      have e₂ := m₂ hgt
      linarith
  -- so all is zero on the vertical
  have hsI : s₀ ∈ Icc (T + π - δ) (T + π + δ) := right_mem_Icc.2 (by linarith)
  have has := abs_lt.1 (ha1 s₀)
  have hzero : ∀ r ∈ Icc (-1 : ℝ) 1, r ≠ 0 → r ≠ a s₀ → f (G (s₀, r)) = 0 := fun r hr h0 hra => by
    rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne hra with hra | hra
    · rw [hvert s₀ hsI (Ico (-1) (min 0 (a s₀))) isPreconnected_Ico
        (fun x hx => ⟨hx.1, by linarith [hx.2, min_le_left 0 (a s₀)]⟩)
        (fun h => (min_le_left _ _).not_gt h.2) (fun h => (min_le_right _ _).not_gt h.2) r
        ⟨hr.1, lt_min h0 hra⟩ (-1) ⟨le_rfl, lt_min (by norm_num) has.1⟩]
      exact hout s₀ (-1) (Or.inr rfl) (Or.inl rfl)
    · rw [hvert s₀ hsI (Ioo (a s₀) 0) isPreconnected_Ioo
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun h => h.2.false)
        (fun h => h.1.false) r ⟨hra, h0⟩ (a s₀ / 2) ⟨by linarith, by linarith⟩]
      exact hlens
    · rw [hvert s₀ hsI (Ioo 0 (a s₀)) isPreconnected_Ioo
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun h => h.1.false)
        (fun h => h.2.false) r ⟨h0, hra⟩ (a s₀ / 2) ⟨by linarith, by linarith⟩]
      exact hlens
    · rw [hvert s₀ hsI (Ioc (max 0 (a s₀)) 1) isPreconnected_Ioc
        (fun x hx => ⟨by linarith [hx.1, le_max_left 0 (a s₀)], hx.2⟩)
        (fun h => (le_max_left _ _).not_gt h.1) (fun h => (le_max_right _ _).not_gt h.1) r
        ⟨max_lt h0 hra, hr.2⟩ 1 ⟨max_lt one_pos has.2, le_rfl⟩]
      exact hout s₀ 1 (Or.inr rfl) (Or.inr rfl)
  -- the jump across the second translate
  set ρ' := ρ - |η| with hρ'
  have hρ'0 : 0 < ρ' := sub_pos.2 hρ
  have hsh := hs.small_shift
  have hG' : IsBand fun p : ℝ × ℝ => F.windBand A n q
      (p.1, (F.shiftHeights j h η ψ q p.1) + ρ' * p.2) :=
    isBand_shear (F.isBand_windBand A n q) (hsh.contDiff q) (hsh.periodic q) hρ'0 fun s => by
      rw [F.shiftHeights_of_ne hq]
      have := abs_add_le (h q s) (η * Real.sin (s - ψ))
      rw [abs_mul] at this
      nlinarith [hρ1 s, Real.abs_sin_le_one (s - ψ), abs_nonneg η]
  obtain ⟨κ', hκ', hk⟩ := exists_band_jump hG' (hc.injective q) (hc.contMDiff q)
    (hc.velocity_ne_zero q) fun s => by
      rw [hs.erase_exp hq, F.shiftHeights_of_ne hq]; simp
  set c := F.family (A.erase j) n (F.shiftHeights j h η ψ) q with hcq
  have hnl : ∀ l, c (Circle.exp s₀) ∉ range (F.lower l) := fun l hl => by
    refine hoff s₀ hsI (a s₀) (abs_le.1 (ha1 s₀).le) (mem_iUnion.2 ⟨l, ?_⟩)
    rw [hcq, hs.erase_exp hq] at hl
    rwa [show ρ * a s₀ = η * Real.sin (s₀ - ψ) by simp only [a]; field_simp]
  have hnb : ∀ l, c (Circle.exp s₀) ∉ range (F.family A n h l) := fun l hl => by
    obtain ⟨t, ht⟩ := hl
    obtain ⟨t, rfl⟩ := Circle.exp_surjective t
    rw [hcq, hs.erase_exp hq, F.family_exp A n (hh.periodic l)] at ht
    have hlt' := hsh.abs_lt q s₀
    rw [F.shiftHeights_of_ne hq] at hlt'
    obtain rfl := F.windBand_disjoint A n (p := (t, h l t)) (hh.abs_lt l t) hlt' ht
    obtain ⟨e2, m, hm⟩ := (F.isBand_windBand A n l).injective (t, h l t) (s₀, _)
      (hh.abs_lt l t) hlt' ht
    simp only at e2 hm
    rw [show t = s₀ + m * (2 * π) by linarith, (hh.periodic l).int_mul] at e2
    refine hane ?_
    simp only [a]
    rw [show η * Real.sin (s₀ - ψ) = 0 by linarith, zero_div]
  obtain ⟨m, hm⟩ := HS.exists_hasJump_third ha hb hc hf hnl hnb
  suffices m = 0 by rwa [this] at hm
  have hnhd : ∀ᶠ y in 𝓝 (c (Circle.exp s₀)), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y := by
    set O : Set X := (⋃ l, range (F.lower l)) ∪ ((⋃ l, range (F.family A n h l)) ∪
      ⋃ l ∈ {l | l ≠ q}, range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l))
    have hO : IsClosed O := (isClosed_iUnion_of_finite ha.isClosed_range).union
      ((isClosed_iUnion_of_finite hb.isClosed_range).union
        ((toFinite _).isClosed_biUnion fun l _ => hc.isClosed_range l))
    filter_upwards [hO.isOpen_compl.mem_nhds (show c (Circle.exp s₀) ∈ Oᶜ by
      rintro (hm | hm | hm)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hm; exact hnl l hl
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hm; exact hnb l hl
      · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (hc.disjoint hl) hm (mem_range_self _))] with y hy hyq
    refine hloc y ((hCiff y).2 ⟨fun l hl => hy (Or.inl (mem_iUnion.2 ⟨l, hl⟩)),
      fun l hl => hy (Or.inr (Or.inl (mem_iUnion.2 ⟨l, hl⟩))), fun l hl => ?_⟩)
    rcases eq_or_ne l q with rfl | hlq
    exacts [hyq hl, hy (Or.inr (Or.inr (mem_biUnion (show l ∈ {l | l ≠ q} from hlq) hl)))]
  have hlim : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → f (F.windBand A n q
      (s₀, F.shiftHeights j h η ψ q s₀ + ρ' * (ε * r))) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (|a s₀| * ρ / ρ') from
      lt_min one_pos (by positivity))] with r hr ε hε
    have hr1 : r < 1 := hr.2.trans_le (min_le_left _ _)
    have hr2 : ρ' * r < |a s₀| * ρ := by
      rw [mul_comm, ← lt_div_iff₀ hρ'0]
      exact hr.2.trans_le (min_le_right _ _)
    have hεr : |ε * r| = r := by rcases hε with rfl | rfl <;> simp [abs_of_pos hr.1]
    have e : F.windBand A n q (s₀, F.shiftHeights j h η ψ q s₀ + ρ' * (ε * r)) =
        G (s₀, a s₀ + ρ' * (ε * r) / ρ) := by
      rw [F.shiftHeights_of_ne hq]
      simp only [G, a]
      congr 2
      field_simp
      ring
    rw [e]
    have hsmall : |ρ' * (ε * r) / ρ| = ρ' * r / ρ := by
      rw [abs_div, abs_mul, hεr, abs_of_pos hρ'0, abs_of_pos hρ0]
    refine hzero _ (abs_le.1 ?_) ?_ ?_
    · refine (abs_add_le _ _).trans ?_
      rw [hsmall]
      have hη : |a s₀| ≤ |η| / ρ := by
        simp only [a, abs_div, abs_mul, abs_of_pos hρ0]
        exact (div_le_div_iff_of_pos_right hρ0).2
          (mul_le_of_le_one_right (abs_nonneg η) (Real.abs_sin_le_one _))
      have hmul : ρ' * r / ρ ≤ ρ' / ρ :=
        (div_le_div_iff_of_pos_right hρ0).2 (mul_le_of_le_one_right hρ'0.le hr1.le)
      have : |η| / ρ + ρ' / ρ = 1 := by rw [← add_div, hρ', add_sub_cancel, div_self hρ0.ne']
      linarith
    · intro h0
      have : |a s₀| = ρ' * r / ρ := by rw [← hsmall, eq_neg_of_add_eq_zero_left h0, abs_neg]
      rw [this, div_mul_cancel₀ _ hρ0.ne'] at hr2
      exact hr2.false
    · intro h0
      rw [add_eq_left, div_eq_zero_iff, or_iff_left hρ0.ne', mul_eq_zero,
        or_iff_right hρ'0.ne', mul_eq_zero, or_iff_left hr.1.ne'] at h0
      rcases hε with rfl | rfl <;> norm_num at h0
  obtain ⟨r, hr, hr'⟩ := ((hk f s₀ m hnhd hm).and hlim).exists
  have h₁ := hr' 1 (Or.inl rfl)
  have h₂ := hr' (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at h₁ h₂
  simp only [h₁, h₂, sub_zero] at hr
  exact (mul_eq_zero.1 hr.symm).resolve_left hκ'

end FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

end
