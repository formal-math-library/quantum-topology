/-
A zero-framed meridian of one component multiplies the coloured bracket of a framed link.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.FurtherNotions.PlumbingWRT.BandLinking
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Framing
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Reparam
import Canon.Lemmas.FurtherNotions.PlumbingWRT.TubeRing

/-!
# One more meridian

Let the last component of a link of space be a meridian of one of the others.  With all framings
zero and the components coloured by Chebyshev polynomials, the bracket is that of the link without
the meridian, times the factor of a ring around a strand.

## Main results

* `FurtherNotions.PlumbingWRT.isotopic_ofBands`: a component may be moved inside its meridian.
* `FurtherNotions.PlumbingWRT.bracket_thread_eq_ringValue_mul`: the bracket with one more meridian.
-/

open Set Function Polynomial LaurentPolynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Moving the core of the `j`-th solid torus to the strand inside the ring. -/
def slide (S : Knot.Tube K) (j i : Fin n) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  S i (t, if i = j then ((-(u * Real.exp (-2)) : ℝ) : ℂ) * Complex.I else 0)

/-- Moving the core is smooth. -/
theorem contDiff_slide (S : Knot.Tube K) (j i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => slide S j i p.1 p.2 := by
  refine contMDiff_iff_contDiff.1 ((S.contMDiff_self i).comp (ContDiff.contMDiff ?_))
  refine contDiff_snd.prodMk ?_
  split_ifs
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const).neg).mul
      contDiff_const
  · exact contDiff_const

/-- The curves of the motion are immersed. -/
theorem deriv_slide_ne_zero (S : Knot.Tube K) (j i : Fin n) (u t : ℝ) :
    deriv (slide S j i u) t ≠ 0 := by
  intro h0
  refine Knot.Tube.mfderiv_comp_ne_zero (S.contMDiff i) (hasDerivAt_id t)
    (hasDerivAt_const t (if i = j then ((-(u * Real.exp (-2)) : ℝ) : ℂ) * Complex.I else 0))
    (Or.inl one_ne_zero) (S.mfderiv_injective i _) ?_
  rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
  erw [h0]
  rw [ContinuousLinearMap.toSpanSingleton_zero]
  rfl

/-- The disc coordinate of the motion lies inside the ring. -/
theorem norm_slide_lt (j i : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(if i = j then ((-(u * Real.exp (-2)) : ℝ) : ℂ) * Complex.I else 0)‖ < 1 := by
  split_ifs
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (mul_nonneg hu.1 (Real.exp_pos _).le)]
    have h1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    nlinarith [hu.1, hu.2, Real.exp_pos (-2)]
  · simp

/-- **Moving a core inside its meridian.**  Let the last component of a link of space be the
meridian of another component in a tube of the others.  A family of bands whose cores are the last
component, the strand inside the ring and the other components has, up to isotopy, the given link as
cores. -/
theorem isotopic_ofBands {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {S : Knot.Tube (K.sublink Fin.castSuccEmb)} {j : Fin n}
    (hc : (K.component (Fin.last n)).carrier = (S.meridian j).carrier)
    {b : Fin (n + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily (𝓡 3) b)
    (hlast : ∀ s, b (Fin.last n) (s, 0) = K (Fin.last n) (2 * Real.pi * s))
    (hcast : ∀ i s, b (Fin.castSucc i) (s, 0) = slide S j i 1 (2 * Real.pi * s)) :
    K.IsotopicB (Knot.FramedLink.ofBands b hb).toLink := by
  have hpi := Real.two_pi_pos
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, slide S j i u s ≠ K (Fin.last n) t :=
    fun u hu i s t h => by
      have h1 : K (Fin.last n) t ∈ (S.meridian j).carrier := by
        rw [← hc]
        exact Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩
      obtain ⟨_, θ, hθ⟩ := Knot.Link.mem_carrier.1 h1
      have h2 := (S.injective (h.trans hθ.symm)).2.1
      have h3 := norm_slide_lt j i hu
      rw [h2, Complex.norm_exp_ofReal_mul_I] at h3
      exact lt_irrefl _ h3
  refine Knot.Link.isotopic_of_curveFamily _ _
    (fun u => Fin.lastCases (K (Fin.last n)) fun i => slide S j i u) (fun i => ?_)
    (fun u hu i => ?_) (fun u hu i t => ?_) (fun u hu i i' s t h => ?_) (fun i t => ?_)
    (fun i t => ?_)
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact (K.contDiff _).comp contDiff_snd
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact contDiff_slide S j i
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact K.periodic _
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact fun t => S.periodic i t _
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact K.deriv_ne_zero _ t
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact deriv_slide_ne_zero S j i u t
  · induction i using Fin.lastCases with
    | last =>
      induction i' using Fin.lastCases with
      | last => exact K.injective (by simpa using h)
      | cast i' => exact absurd (by simpa using h.symm) (hne u hu i' t s)
    | cast i =>
      induction i' using Fin.lastCases with
      | last => exact absurd (by simpa using h) (hne u hu i s t)
      | cast i' =>
        simp only [Fin.lastCases_castSucc] at h
        obtain ⟨h1, -, h2⟩ := S.injective h
        exact ⟨congrArg _ h1, h2⟩
  · induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]
    | cast i =>
      simp only [Fin.lastCases_castSucc, slide, zero_mul, neg_zero, Complex.ofReal_zero, ite_self]
      exact S.core i t
  · rw [Knot.FramedLink.ofBands_toFun]
    induction i using Fin.lastCases with
    | last => rw [hlast, mul_div_cancel₀ _ hpi.ne', Fin.lastCases_last]
    | cast i => rw [hcast, mul_div_cancel₀ _ hpi.ne', Fin.lastCases_castSucc]

/-- The cores of the strips of the tube are the components, the `j`-th one moved into the ring. -/
theorem tubeStrands_zero (S : Knot.Tube K) (j i : Fin n) (s : ℝ) :
    tubeStrands S j i (s, 0) = slide S j i 1 (2 * Real.pi * s) := by
  rw [tubeStrands, slide]
  by_cases hi : i = j
  · subst hi
    rw [update_self, if_pos rfl, tubeStrand, add_zero, one_mul]
    rw [Complex.mk_eq_add_mul_I, Complex.ofReal_zero, zero_add]
  · rw [update_of_ne hi, if_neg hi, Complex.ofReal_zero]

/-- **One more meridian.**  Let the last component of a link of space be a meridian of the component
`j`, in a tube of the others.  With all framings zero, and the components coloured by Chebyshev
polynomials, the bracket of the link is that of the others times the factor of a ring around a
strand. -/
theorem bracket_thread_eq_ringValue_mul {A₀ : ℤ[T;T⁻¹]ˣ}
    (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (S : Knot.Tube (K.sublink Fin.castSuccEmb))
    (hS : S.PreservesOrientation (Manifold.Orientation.euclidean 3)) (j : Fin n)
    (hc : (K.component (Fin.last n)).carrier = (S.meridian j).carrier)
    {F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (n + 1)} (hF : F.toLink.IsotopicB K)
    (hF0 : HasSelfLinking F 0) {F' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hF' : F'.toLink.IsotopicB (K.sublink Fin.castSuccEmb)) (hF'0 : HasSelfLinking F' 0)
    {w : ℝ} (hw : 0 < w) (hb : IsBandFamily (𝓡 3) (F.bandOfWidth w)) {w' : ℝ} (hw' : 0 < w')
    (hb' : IsBandFamily (𝓡 3) (F'.bandOfWidth w')) (c : Fin (n + 1) → ℕ) :
    SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)) (F.bandOfWidth w)) =
      ringValue A₀ (c j.castSucc) (c (Fin.last n)) *
        SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
          (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i.castSucc)) (F'.bandOfWidth w')) := by
  have hpi := Real.two_pi_pos
  -- the ring, read along the last component
  obtain ⟨θ, hθ, hsurj, hval⟩ := exists_band_reparam (isBandFamily_tubeRing (j := j) hS)
    (hc.trans (carrier_meridian S j))
  have hb₁ := isBandFamily_append_ring hS hθ
  have hb₂ := isBandFamily_tubeStrands (j := j) hS
  set b₁ := Fin.append (tubeStrands S j)
    fun (_ : Fin 1) (q : ℝ × ℝ) => tubeRing S j (θ q.1, q.2) with hb₁def
  have hleft : ∀ i : Fin n, b₁ (Fin.castSucc i) = tubeStrands S j i :=
    fun i => Fin.append_left _ _ i
  have hright : b₁ (Fin.last n) = fun q => tubeRing S j (θ q.1, q.2) := Fin.append_right _ _ 0
  have hiso : K.IsotopicB (Knot.FramedLink.ofBands b₁ hb₁).toLink := by
    refine isotopic_ofBands hc hb₁ (fun s => ?_) fun i s => ?_
    · rw [hright]
      exact (hval s).symm
    · rw [hleft, tubeStrands_zero]
  have hiso' : (K.sublink Fin.castSuccEmb).IsotopicB (Knot.FramedLink.ofBands _ hb₂).toLink := by
    have h := hiso.sublink Fin.castSuccEmb
    have e : (Knot.FramedLink.ofBands b₁ hb₁).toLink.sublink Fin.castSuccEmb =
        (Knot.FramedLink.ofBands _ hb₂).toLink := by
      refine Knot.Link.ext fun i t => ?_
      exact congrFun (hleft i) _
    rwa [e] at h
  -- the self-linking numbers
  choose g hg using fun i => hb₂.exists_int_gaussLinking_edgeCurve i i
  have hg₂ := hasSelfLinking_ofBands hb₂ hg
  have hg₁ : HasSelfLinking (Knot.FramedLink.ofBands b₁ hb₁) (Fin.snoc (α := fun _ => ℤ) g 0) := by
    refine hasSelfLinking_ofBands hb₁ fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Int.cast_zero, mul_zero, ← gaussLinking_ring hS hθ hsurj]
      unfold edgeCurve
      rw [hright]
    | cast i =>
      rw [Fin.snoc_castSucc, ← hg i]
      unfold edgeCurve
      rw [hleft]
  obtain ⟨v₁, hv₁, hf₁⟩ := (Knot.FramedLink.ofBands b₁ hb₁).exists_pos_isBandFamily
  obtain ⟨v₂, hv₂, hf₂⟩ := (Knot.FramedLink.ofBands _ hb₂).exists_pos_isBandFamily
  rw [bracket_thread_eq_prod_twistFactor_mul hA₀ (hF.trans hiso) hF0 hg₁ hw hb hv₁
      (hf₁ v₁ hv₁ le_rfl) c,
    bracket_thread_eq_prod_twistFactor_mul hA₀ (hF'.trans hiso') hF'0 hg₂ hw' hb' hv₂
      (hf₂ v₂ hv₂ le_rfl) _,
    Knot.FramedLink.thread_bandOfWidth_ofBands _ _ _ hb₁ hv₁ (hf₁ v₁ hv₁ le_rfl),
    Knot.FramedLink.thread_bandOfWidth_ofBands _ _ _ hb₂ hv₂ (hf₂ v₂ hv₂ le_rfl)]
  -- the ring in its own parameter
  have hb₀ : IsBandFamily (𝓡 3) (Fin.append (tubeStrands S j) fun _ : Fin 1 => tubeRing S j) :=
    isBandFamily_append_ring (θ := id) hS (isBandFamily_tubeRing hS)
  have hb₁₀ : b₁ = fun i q => Fin.append (tubeStrands S j) (fun _ : Fin 1 => tubeRing S j) i
      (Fin.lastCases (motive := fun _ => ℝ → ℝ) θ (fun _ => id) i q.1, q.2) := by
    funext i q
    induction i using Fin.lastCases with
    | last =>
      rw [hright, Fin.lastCases_last]
      exact (congrFun (Fin.append_right (tubeStrands S j) (fun _ : Fin 1 => tubeRing S j) 0)
        _).symm
    | cast i =>
      rw [hleft, Fin.lastCases_castSucc]
      exact (congrFun (Fin.append_left (tubeStrands S j) (fun _ : Fin 1 => tubeRing S j) i)
        _).symm
  have hth : threadFamily (Manifold.Orientation.euclidean 3) A₀
      (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)) b₁ = threadFamily (Manifold.Orientation.euclidean 3) A₀
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i))
          (Fin.append (tubeStrands S j) fun _ : Fin 1 => tubeRing S j) := by
    rw [hb₁₀]
    refine thread_reparam _ _ _ hb₀.2.1 fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using hsurj
    | cast i => exact fun u => ⟨u, 0, by simp⟩
  rw [hth, thread_append_tubeRing hS, map_smul, smul_eq_mul, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, sub_zero, zpow_zero, mul_one]
  ring

end FurtherNotions.PlumbingWRT
