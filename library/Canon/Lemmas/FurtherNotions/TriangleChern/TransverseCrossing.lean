/-
The pair increment of two paths that cross transversally counts their crossings.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns

/-!
# Transverse crossings of two paths

Two paths on a surface meet over a rectangle of parameters in finitely many points, none on its
edges, and cross transversally there.  Then the increment of their glued difference round the
rectangle is `-2 π i` times the number of the crossings, each counted with its sign.

## Main results

* `FurtherNotions.TriangleChern.rectIncrement_eq_sum_sign`: zeros with invertible derivatives.
* `FurtherNotions.TriangleChern.pairIncrement_eq_of_transverse`: the count of the crossings.
-/

noncomputable section

open Set Filter Complex FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment HeegaardFloer
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

/-- **The argument principle for zeros with invertible derivatives.**  Near each zero `p` the
function is the product of one with a limit other than zero and of one with an invertible
derivative, whose orientation is the sign with which `p` counts. -/
theorem rectIncrement_eq_sum_sign {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (Z : Finset ℂ)
    (hZ : ∀ p ∈ Z, p.re ∈ Ioo a b ∧ p.im ∈ Ioo c d)
    (h0 : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc c d → F (z.re, z.im) = 0 → z ∈ Z)
    {f s : ℂ → ℂ → ℂ} {κ : ℂ → ℂ} {L : ℂ → ℂ →L[ℝ] ℂ}
    (hs : ∀ p ∈ Z, κ p ≠ 0 ∧ Tendsto (s p) (𝓝[≠] p) (𝓝 (κ p)))
    (hf : ∀ p ∈ Z, f p p = 0 ∧ HasFDerivAt (f p) (L p) p ∧ (conj (L p 1) * L p I).im ≠ 0)
    (hFs : ∀ p ∈ Z, ∀ᶠ z in 𝓝[≠] p, F (z.re, z.im) = s p z * f p z) :
    rectIncrement F a b c d =
      ((∑ p ∈ Z, (SignType.sign (conj (L p 1) * L p I).im : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
  classical
  set sg : ℂ → ℤ := fun p => (SignType.sign (conj (L p 1) * L p I).im : ℤ)
  -- a positive factor makes every index one of a derivative
  set N := Z.filter fun p => sg p = -1 with hN
  set w : ℂ → ℝ := fun z => (∏ p ∈ N, normSq (z - p))⁻¹ with hw
  have hwpos : ∀ z ∉ Z, 0 < w z := fun z hz => inv_pos.2 (Finset.prod_pos fun p hp =>
    normSq_pos.2 (sub_ne_zero.2 fun e => hz (e ▸ (Finset.mem_filter.1 hp).1)))
  have hwc : ContinuousOn w (Z : Set ℂ)ᶜ :=
    (Continuous.continuousOn (by fun_prop)).inv₀ fun z hz => (inv_pos.1 (hwpos z hz)).ne'
  set pr : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
  set G : ℂ → ℂ := fun z => (w z : ℂ) * F (pr z) with hG
  have hmem : ∀ z ∈ Icc a b ×ℂ Icc c d, pr z ∈ Icc a b ×ˢ Icc c d := fun z hz =>
    ⟨(mem_reProdIm.1 hz).1, (mem_reProdIm.1 hz).2⟩
  have key : boundaryIncrement (fun q => G (ofPair q)) a b c d =
      (∑ p ∈ Z, sg p : ℤ) * (2 * π * I) := by
    refine boundaryIncrement_eq_sum_index hab hcd Z sg hZ ?_ (fun z hz => ?_) fun p hp => ?_
    · exact ((continuous_ofReal.comp_continuousOn hwc).mono fun z hz => hz.2).mul
        (hF.comp (f := pr) (by fun_prop) fun z hz => hmem z hz.1)
    · exact mul_ne_zero (ofReal_ne_zero.2 (hwpos z hz.2).ne') fun e =>
        hz.2 (h0 z (mem_reProdIm.1 hz.1).1 (mem_reProdIm.1 hz.1).2 e)
    · obtain ⟨hκ, hsp⟩ := hs p hp
      obtain ⟨hf0, hder, hL⟩ := hf p hp
      set w' : ℂ → ℂ := fun z => ((∏ o ∈ N.erase p, normSq (z - o) : ℝ) : ℂ)⁻¹
      have hw'0 : ((∏ o ∈ N.erase p, normSq (p - o) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun o ho =>
          (normSq_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase ho).symm)).ne')
      have hw'c : Tendsto w' (𝓝[≠] p) (𝓝 (w' p)) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact (((continuous_ofReal.comp (continuous_finsetProd _ fun o _ =>
          continuous_normSq.comp (continuous_id.sub continuous_const))).continuousAt (x := p)
          ).inv₀ hw'0).tendsto
      have hsw : κ p * w' p ≠ 0 := mul_ne_zero hκ (inv_ne_zero hw'0)
      rcases hL.lt_or_gt with h | h
      · -- index minus one
        have h1 : sg p = -1 := by
          simp only [sg, sign_neg h, SignType.coe_neg_one]
        have hpN : p ∈ N := Finset.mem_filter.2 ⟨hp, h1⟩
        obtain ⟨μ, θ, hθ, hev⟩ := exists_norm_sub_one_le_of_hasFDerivAt
          (conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hder) (by
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
              conjCLE_apply]
            simp only [mul_im, conj_re, conj_im] at h ⊢
            linarith)
        have hev' : ∀ᶠ z in 𝓝[≠] p, ‖conj μ * (f p z * (conj (z - p))⁻¹) - 1‖ ≤ θ := by
          filter_upwards [hev] with z hz
          simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply] at hz
          rw [← norm_conj]
          simp only [map_sub, map_mul, map_inv₀, conj_conj, map_one]
          rwa [hf0, map_zero, sub_zero] at hz
        obtain ⟨κ', θ', hθ', hev''⟩ := exists_norm_sub_one_le_mul hθ hev' hsw (hsp.mul hw'c)
        refine ⟨κ', θ', hθ', ?_⟩
        filter_upwards [hev'', hFs p hp, self_mem_nhdsWithin] with z hz hz' hne
        have hne' : z - p ≠ 0 := sub_ne_zero.2 hne
        have hcne : conj (z - p) ≠ 0 := (map_ne_zero _).2 hne'
        convert hz using 4
        have hsplit : (w z : ℂ) = ((z - p) * conj (z - p))⁻¹ * w' z := by
          simp only [hw, w', ← Finset.mul_prod_erase N _ hpN, ofReal_inv, mul_inv, ofReal_mul,
            normSq_eq_conj_mul_self]
          ring
        simp only [hG, h1, hsplit, show F (pr z) = _ from hz']
        rw [zpow_neg_one, inv_inv]
        field_simp
      · -- index one
        have h1 : sg p = 1 := by simp only [sg, sign_pos h, SignType.coe_one]
        have hpN : p ∉ N := fun h' => by
          have := (Finset.mem_filter.1 h').2
          omega
        obtain ⟨μ, θ, hθ, hev⟩ := exists_norm_sub_one_le_of_hasFDerivAt hder h
        have hev' : ∀ᶠ z in 𝓝[≠] p, ‖μ * (f p z * (z - p)⁻¹) - 1‖ ≤ θ := by
          filter_upwards [hev] with z hz
          rwa [hf0, sub_zero] at hz
        obtain ⟨κ', θ', hθ', hev''⟩ := exists_norm_sub_one_le_mul hθ hev' hsw (hsp.mul hw'c)
        refine ⟨κ', θ', hθ', ?_⟩
        filter_upwards [hev'', hFs p hp] with z hz hz'
        convert hz using 4
        simp only [hG, h1, hw, w', show F (pr z) = _ from hz', Finset.erase_eq_of_notMem hpN,
          ofReal_inv, zpow_one]
        ring
  -- the factor adds nothing
  have hedge : ∀ q ∈ rectEdges a b c d, ofPair q ∉ Z := by
    intro q hq hqZ
    obtain ⟨h1, h2⟩ := hZ _ hqZ
    have e1 : (ofPair q).re = q.1 := by simp [ofPair]
    have e2 : (ofPair q).im = q.2 := by simp [ofPair]
    rw [e1] at h1
    rw [e2] at h2
    rcases hq with ⟨-, h | h⟩ | ⟨h | h, -⟩ <;> (try simp only [mem_singleton_iff] at h)
    exacts [h2.1.ne' h, h2.2.ne h, h1.1.ne' h, h1.2.ne h]
  have hsub : rectEdges a b c d ⊆ Icc a b ×ˢ Icc c d := by
    simpa [uIcc_of_le hab, uIcc_of_le hcd] using
      rectEdges_subset (a := a) (b := b) (c := c) (d := d)
  have hwe : ContinuousOn (fun q : ℝ × ℝ => w (ofPair q)) (rectEdges a b c d) :=
    hwc.comp (by fun_prop : Continuous ofPair).continuousOn hedge
  have hGe : rectIncrement (fun q => G (ofPair q)) a b c d = rectIncrement F a b c d := by
    rw [show (fun q : ℝ × ℝ => G (ofPair q)) = fun q => (w (ofPair q) : ℂ) * F q from
        funext fun q => by simp [hG, pr],
      rectIncrement_mul (F := fun q : ℝ × ℝ => (w (ofPair q) : ℂ))
        (continuous_ofReal.comp_continuousOn hwe)
        (fun q hq => ofReal_ne_zero.2 (hwpos _ (hedge q hq)).ne') (hF.mono hsub)
        (fun q hq e => hedge q hq (h0 _ (by simpa using (hsub hq).1) (by simpa using (hsub hq).2)
          (by simpa using e))),
      rectIncrement_ofReal_pos hwe fun q hq => hwpos _ (hedge q hq), zero_add]
  rw [← hGe, rectIncrement_eq_boundaryIncrement hab hcd, key]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **Transverse paths count their crossings**: the pair increment is `-2 π i` times the number of
the crossings, with the signs of their velocities. -/
theorem pairIncrement_eq_of_transverse {γ δ : ℝ → S} (hγ : Continuous γ) (hδ : Continuous δ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (X : Finset (ℝ × ℝ))
    (hX : ∀ q ∈ X, q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo c d)
    (hmeet : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d, γ x = δ t → (x, t) ∈ X) {A B : ℝ × ℝ → ℂ}
    (hAB : ∀ q ∈ X, γ q.1 = δ q.2 ∧ HasDerivAt (fun x => chartAt ℂ (γ q.1) (γ x)) (A q) q.1 ∧
      HasDerivAt (fun t => chartAt ℂ (γ q.1) (δ t)) (B q) q.2 ∧ (conj (A q) * B q).im ≠ 0) :
    pairIncrement γ δ a b c d =
      -((∑ q ∈ X, (SignType.sign (conj (A q) * B q).im : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
  classical
  set R := cornerBound a b c d
  obtain ⟨hFc, hFg⟩ := pairFunction_spec hγ hδ R
  set F := pairFunction γ δ R
  have hR : Icc a b ×ˢ Icc c d ⊆ paramSquare R := by
    simpa [uIcc_of_le hab, uIcc_of_le hcd] using
      rect_subset_paramSquare (a := a) (b := b) (c := c) (d := d) (R := R) le_rfl
  set pr : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
  set Z : Finset ℂ := X.image ofPair with hZdef
  have hpr : ∀ q : ℝ × ℝ, pr (ofPair q) = q := fun q => by simp [pr, ofPair]
  have hinj : InjOn ofPair (X : Set (ℝ × ℝ)) := fun q _ q' _ e => by
    rw [← hpr q, ← hpr q', e]
  have hZX : ∀ p ∈ Z, pr p ∈ X := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rwa [hpr]
  set φ : ℂ → IsManifold.maximalAtlas 𝓘(ℂ) ω S := fun p =>
    ⟨chartAt ℂ (γ p.re), IsManifold.chart_mem_maximalAtlas (γ p.re)⟩
  obtain ⟨s, hs, -, hFs⟩ := id hFg
  have hdom : ∀ (p : ℂ) {z : ℂ}, γ z.re ∈ (φ p).1.source → δ z.im ∈ (φ p).1.source →
      pr z ∈ chartDomain (fun x => single (γ x.1)) (fun x => single (δ x.2)) (φ p) :=
    fun p z h h' => ⟨fun x hx => by rw [mem_points_single.1 hx]; exact h,
      fun x hx => by rw [mem_points_single.1 hx]; exact h'⟩
  have hsrc : ∀ p ∈ Z, ∀ᶠ z in 𝓝 p, γ z.re ∈ (φ p).1.source ∧ δ z.im ∈ (φ p).1.source ∧
      pr z ∈ paramSquare R := fun p hp => by
    have hq := hZX p hp
    refine ((hγ.comp continuous_re).continuousAt.eventually_mem
      ((φ p).1.open_source.mem_nhds (mem_chart_source ℂ _))).and
      (((hδ.comp continuous_im).continuousAt.eventually_mem
        ((φ p).1.open_source.mem_nhds ?_)).and ?_)
    · show δ p.im ∈ (chartAt ℂ (γ p.re)).source
      rw [← (hAB _ hq).1]
      exact mem_chart_source ℂ _
    · refine mem_of_superset (((isOpen_Ioo.preimage continuous_re).inter
        (isOpen_Ioo.preimage continuous_im)).mem_nhds (hX _ hq)) fun z hz => ?_
      exact hR ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  set L : ℝ × ℝ → ℂ →L[ℝ] ℂ := fun q => imCLM.smulRight (B q) - reCLM.smulRight (A q) with hLdef
  have hL : ∀ q, (conj (L q 1) * L q I).im = -(conj (A q) * B q).im := fun q => by
    simp [hLdef]
  have key := rectIncrement_eq_sum_sign hab hcd (hFc.mono hR) Z (fun p hp => hX _ (hZX p hp))
    (f := fun p z => (φ p).1 (δ z.im) - (φ p).1 (γ z.re)) (s := fun p z => s (φ p) (pr z))
    (κ := fun p => s (φ p) (pr p))
    (L := fun p => L (pr p))
    (fun z hre him h0 => ?_) (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
  · rw [pairIncrement, key, hZdef, Finset.sum_image hinj, ← Int.cast_neg, ← Finset.sum_neg_distrib]
    refine congrArg (fun n : ℤ => (n : ℂ) * _) (Finset.sum_congr rfl fun q _ => ?_)
    rw [hpr, hL, Left.sign_neg, SignType.coe_neg]
  · by_contra hz
    refine glued_pair_ne_zero hFg (hR ⟨hre, him⟩) (fun e => hz ?_) h0
    exact Finset.mem_image.2 ⟨_, hmeet _ hre _ him e, by simp [ofPair]⟩
  · obtain ⟨h1, h2, h3⟩ := (hsrc p hp).self_of_nhds
    obtain ⟨h4, h5⟩ := hs (φ p) _ h3 (hdom p h1 h2)
    refine ⟨h5, h4.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
    · exact ((by fun_prop : Continuous pr).tendsto p).mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (hsrc p hp)] with z hz using hz.2.2
  · obtain ⟨h1, h2, h3, h4⟩ := hAB _ (hZX p hp)
    refine ⟨?_, hasFDerivAt_difference h2 h3, ?_⟩
    · show (φ p).1 (δ p.im) - (φ p).1 (γ p.re) = 0
      rw [show δ p.im = γ p.re from h1.symm, sub_self]
    · rw [hL]
      exact neg_ne_zero.2 h4
  · filter_upwards [nhdsWithin_le_nhds (hsrc p hp)] with z hz
    rw [show F (z.re, z.im) = _ from hFs (φ p) _ hz.2.2 (hdom p hz.1 hz.2.1)]
    simp [pairLoc, single, resultant, pairProd_mk, pr]

end FurtherNotions.TriangleChern

end
