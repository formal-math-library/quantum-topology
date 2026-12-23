/-
The connected sum of knots respects concordance.
-/
import Canon.Knot.Concordance
import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Knot.ConcordanceOffPoint
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SumConcordance.Frame
import Canon.Lemmas.Knot.SumConcordance.Insert
import Canon.Lemmas.Knot.SumConcordance.SmallSummand
import Canon.Lemmas.Knot.SumConcordance.Tube

/-!
# The connected sum respects concordance

If the knots `K₁` and `K₁'` are concordant and `K₂` and `K₂'` are concordant, then any connected
sum of `K₁` and `K₂` is concordant to any connected sum of `K₁'` and `K₂'`.  So the connected sum
is an operation on concordance classes of knots.

## Main results

* `Knot.Concordant.exists_isConnectedSum`: for concordant knots `k₁`, `k₁'` of `ℝ³` and a knot
  `k₂` there are connected sums of `k₁`, `k₂` and of `k₁'`, `k₂` that are concordant.
* `Knot.IsSphereConnectedSum.concordant`: connected sums of pairwise concordant knots of the
  3-sphere are concordant.

## The proof

Let `F` be a concordance between right-capped representatives of `k₁` and `k₁'`; both run along
the unit circle near the parameter `0`.  A frame transverse to the annulus along the arc
`u ↦ F (0, u)` (`Knot.SumConcordance.exists_frame`) gives a thin tube around this arc
(`Knot.SumConcordance.exists_tube`), and a small left-capped representative of `k₂`, written in
the chart of the tube (`Knot.SumConcordance.exists_isotopic_chartForm`), is inserted into the
annulus inside the tube (`Knot.SumConcordance.isConcordance_insert`).  The new annulus joins the
two sums, which are in sum position by construction.
-/

open scoped ContDiff Manifold
open Metric

namespace Knot

namespace SumConcordance

/-- A map of the plane into a product `E × ℝ` whose differential for the product manifold
structures is injective has injective Fréchet derivative. -/
theorem injective_fderiv_of_injective_mfderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ × ℝ → E × ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p)
    (h : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) F p)) :
    Function.Injective (fderiv ℝ F p) := by
  have e1 : HasFDerivAt (fun q => (F q).1) ((ContinuousLinearMap.fst ℝ E ℝ).comp (fderiv ℝ F p))
      p := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  have e2 : HasFDerivAt (fun q => (F q).2) ((ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ F p))
      p := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  have m1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (fun q => (F q).1) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact e1.differentiableAt.mdifferentiableAt
  have m2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q => (F q).2) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact e2.differentiableAt.mdifferentiableAt
  have d1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (fun q => (F q).1) p =
      (ContinuousLinearMap.fst ℝ E ℝ).comp (fderiv ℝ F p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact e1.fderiv
  have d2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q => (F q).2) p =
      (ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ F p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact e2.fderiv
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) F p =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (fun q => (F q).1) p).prod
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q => (F q).2) p) :=
    mfderiv_prodMk m1 m2
  rw [h3, d1, d2] at h
  intro v w hvw
  apply h
  show ((fderiv ℝ F p v).1, (fderiv ℝ F p v).2) = ((fderiv ℝ F p w).1, (fderiv ℝ F p w).2)
  rw [hvw]

/-- **Concordant right-capped knots have concordant sums with any knot.**  Let `k₁` and `k₁'` be
right-capped knots of `ℝ³` joined by a concordance `F`, and let `K₂` be a knot.  Then `K₂` is
isotopic to a knot `k₂` for which the sum positions of `k₁`, `k₂` and of `k₁'`, `k₂` are
concordant knots. -/
theorem exists_concordant_of_isRightCapped
    {k₁ k₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsRightCapped (k₁ 0)) (h₁' : IsRightCapped (k₁' 0))
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hF : IsConcordance k₁ k₁' F)
    (K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ k₂ s s' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k₂.IsotopicB K₂ ∧ IsSumPosition (k₁ 0) (k₂ 0) (s 0) ∧ IsSumPosition (k₁' 0) (k₂ 0) (s' 0) ∧
        Concordant s s' := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, hi, hdF⟩ := hF
  obtain ⟨c₁, hc₁, hcap₁, -⟩ := id h₁
  obtain ⟨c₁', hc₁', hcap₁', -⟩ := id h₁'
  have hk₁ : ∀ t, 0 < Real.cos t → k₁ 0 t = unknotCurve t := fun t ht =>
    hcap₁ t (lt_trans hc₁ ht)
  have hk₁' : ∀ t, 0 < Real.cos t → k₁' 0 t = unknotCurve t := fun t ht =>
    hcap₁' t (lt_trans hc₁' ht)
  -- smoothness and the differential of `F` in the usual sense
  have hFc : ContDiff ℝ ∞ F :=
    (Link.contMDiff_prod_iff_contDiff.1 (contMDiff_fst.comp hs)).prodMk
      (Link.contMDiff_prod_iff_contDiff.1 (contMDiff_snd.comp hs))
  have himm : ∀ p, Function.Injective (fderiv ℝ F p) := fun p =>
    injective_fderiv_of_injective_mfderiv (hFc.differentiable (by simp) p) (hdF p)
  -- the two partial derivatives along the arc
  set ε : ℝ := min (min ε₀ ε₁) (1 / 3) with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hε0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 1 / 3 := min_le_right _ _
  have hdF' : ContDiff ℝ ∞ fun u : ℝ => fderiv ℝ F (0, u) :=
    (hFc.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have ha : ContDiff ℝ ∞ fun u : ℝ => fderiv ℝ F (0, u) (1, 0) := hdF'.clm_apply contDiff_const
  have hb : ContDiff ℝ ∞ fun u : ℝ => fderiv ℝ F (0, u) (0, 1) := hdF'.clm_apply contDiff_const
  have hind : ∀ u (x y : ℝ), x • fderiv ℝ F (0, u) (1, 0) + y • fderiv ℝ F (0, u) (0, 1) = 0 →
      x = 0 ∧ y = 0 := by
    intro u x y hxy
    have h2 : fderiv ℝ F (0, u) (x, y) = 0 := by
      rw [← hxy, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have h3 := himm (0, u) (h2.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have hmodel : ∀ u, HasFDerivAt (fun q : ℝ × ℝ => (unknotCurve q.1, q.2))
      ((((1 : ℝ →L[ℝ] ℝ).smulRight
        (!₂[-Real.sin 0, Real.cos 0, 0] : EuclideanSpace ℝ (Fin 3))).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, u) := by
    intro u
    have hA : HasFDerivAt (fun q : ℝ × ℝ => unknotCurve q.1)
        (((1 : ℝ →L[ℝ] ℝ).smulRight
          (!₂[-Real.sin 0, Real.cos 0, 0] : EuclideanSpace ℝ (Fin 3))).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) ((0 : ℝ), u) :=
      HasFDerivAt.comp (g := unknotCurve) (f := Prod.fst) ((0 : ℝ), u)
        (hasDerivAt_unknotCurve 0).hasFDerivAt hasFDerivAt_fst
    have hB : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), u) :=
      hasFDerivAt_snd
    exact hA.prodMk hB
  have hend : ∀ u, u < ε ∨ 1 - ε < u → fderiv ℝ F (0, u) (1, 0) = (!₂[0, 1, 0], 0) ∧
      fderiv ℝ F (0, u) (0, 1) = (0, 1) := by
    intro u hu
    have hopen1 : IsOpen {q : ℝ × ℝ | 0 < Real.cos q.1} :=
      isOpen_lt continuous_const (Real.continuous_cos.comp continuous_fst)
    have heq : F =ᶠ[nhds (0, u)] fun q : ℝ × ℝ => (unknotCurve q.1, q.2) := by
      rcases hu with hu | hu
      · have hopen2 : IsOpen {q : ℝ × ℝ | q.2 < ε} := isOpen_lt continuous_snd continuous_const
        filter_upwards [hopen1.mem_nhds (show ((0 : ℝ), u) ∈ {q : ℝ × ℝ | 0 < Real.cos q.1} by
          simp), hopen2.mem_nhds (show ((0 : ℝ), u) ∈ {q : ℝ × ℝ | q.2 < ε} from hu)] with q hq1 hq2
        rw [show q = (q.1, q.2) from rfl, h0 q.1 q.2 (lt_of_lt_of_le hq2 hε0), hk₁ q.1 hq1]
      · have hopen2 : IsOpen {q : ℝ × ℝ | 1 - ε < q.2} :=
          isOpen_lt continuous_const continuous_snd
        filter_upwards [hopen1.mem_nhds (show ((0 : ℝ), u) ∈ {q : ℝ × ℝ | 0 < Real.cos q.1} by
          simp), hopen2.mem_nhds (show ((0 : ℝ), u) ∈ {q : ℝ × ℝ | 1 - ε < q.2} from hu)]
          with q hq1 hq2
        rw [show q = (q.1, q.2) from rfl, h1 q.1 q.2 (by
          have : (1 : ℝ) - ε₁ ≤ 1 - ε := by linarith
          exact lt_of_le_of_lt this hq2), hk₁' q.1 hq1]
    rw [heq.fderiv_eq, (hmodel u).fderiv]
    constructor
    · refine Prod.ext ?_ (by simp)
      ext i
      fin_cases i <;> simp
    · refine Prod.ext ?_ (by simp)
      ext i
      fin_cases i <;> simp
  -- the frame and the tube
  obtain ⟨N₁, N₂, hN₁, hN₂, -, -, ⟨ε', hε', -, hN⟩, htr⟩ :=
    exists_frame ha hb hind hεpos (by linarith) hend
  set ε₂ : ℝ := min ε ε' with hε₂
  have hε₂pos : 0 < ε₂ := lt_min hεpos hε'
  have hbot : ∀ t u, u < ε₂ → F (t, u) = (k₁ 0 t, u) := fun t u hu =>
    h0 t u (lt_of_lt_of_le hu ((min_le_left _ _).trans hε0))
  have htop : ∀ t u, 1 - ε₂ < u → F (t, u) = (k₁' 0 t, u) := fun t u hu =>
    h1 t u (by
      have : ε₂ ≤ ε₁ := (min_le_left _ _).trans hε1
      linarith)
  have hN' : ∀ u, u < ε₂ ∨ 1 - ε₂ < u → N₁ u = (!₂[1, 0, 0], 0) ∧ N₂ u = (!₂[0, 0, 1], 0) := by
    intro u hu
    have : ε₂ ≤ ε' := min_le_right _ _
    exact hN u (hu.imp (fun h => lt_of_lt_of_le h this) fun h => by linarith)
  obtain ⟨δ, hδ, r, hr, htinj, htcore, htimm, hth⟩ :=
    exists_tube hFc hN₁ hN₂ hp hi hε₂pos
      (lt_of_le_of_lt ((min_le_left _ _).trans hε3) (by norm_num)) hbot htop hm hN' htr
  set δ' : ℝ := min δ 1 with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ one_pos
  have hδ'2 : δ' < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_gt_three])
  have hδ'δ : ∀ x : ℝ, |x| < δ' → |x| < δ := fun x hx => lt_of_lt_of_le hx (min_le_left _ _)
  -- the small summand and the two sums
  obtain ⟨k₂, σ, η, ζ, δ₀, hk₂K, hLC, hδ₀, hδ₀δ, hσ, hη, hζ, hσp, hηp, hζp, hk₂, hstd, hwin⟩ :=
    exists_isotopic_chartForm K₂ hδ'pos hδ'2 hr
  obtain ⟨s, hsf, hsum⟩ := exists_isSumPosition_of_capped k₁ k₂ h₁ hLC
  obtain ⟨s', hsf', hsum'⟩ := exists_isSumPosition_of_capped k₁' k₂ h₁' hLC
  refine ⟨k₂, s, s', hk₂K, hsum, hsum', _, isConcordance_insert hFc hN₁ hN₂ hp hi himm hε₂pos
    hbot htop hm hN' hδ'pos hδ'2
    (fun a u y z a' u' y' z' ha hy hz ha' hy' hz' =>
      htinj a u y z a' u' y' z' (hδ'δ a ha) hy hz (hδ'δ a' ha') hy' hz')
    (fun a u y z t u' ha hy hz => htcore a u y z t u' (hδ'δ a ha) hy hz)
    (fun a u y z ha hy hz => htimm a u y z (hδ'δ a ha) hy hz)
    (fun a u y z ha hy hz => hth a u y z (hδ'δ a ha) hy hz)
    hk₁ hk₁' hδ₀ hδ₀δ hσ hη hζ hσp hηp hζp hk₂ hstd hwin hsf hsf'⟩

end SumConcordance

/-- **The connected sum respects concordance, in `ℝ³`.**  If the knots `k₁` and `k₁'` of `ℝ³`
are concordant and `k₂` is any knot, then some connected sum of `k₁` and `k₂` is concordant to
some connected sum of `k₁'` and `k₂`. -/
theorem Concordant.exists_isConnectedSum
    {k₁ k₁' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : Concordant k₁ k₁')
    (k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ s s' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsConnectedSum k₁ k₂ s ∧ IsConnectedSum k₁' k₂ s' ∧ Concordant s s' := by
  obtain ⟨r₁, hr₁, hcap⟩ := exists_isotopic_isRightCapped k₁
  obtain ⟨r₁', hr₁', hcap'⟩ := exists_isotopic_isRightCapped k₁'
  obtain ⟨F, hF⟩ : Concordant r₁ r₁' := (hr₁.concordant.trans h).trans hr₁'.symm.concordant
  obtain ⟨a₂, s, s', ha₂, hs, hs', hc⟩ :=
    SumConcordance.exists_concordant_of_isRightCapped hcap hcap' hF k₂
  exact ⟨s, s', ⟨r₁, a₂, s, hr₁, ha₂, Link.IsotopicB.refl s, hs⟩,
    ⟨r₁', a₂, s', hr₁', ha₂, Link.IsotopicB.refl s', hs'⟩, hc⟩

/-- Connected sums of concordant first summands with a common second summand are concordant, in
the 3-sphere. -/
theorem IsSphereConnectedSum.concordant_left
    {K₁ K₁' K₂ K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₁ : Concordant K₁ K₁') (h : IsSphereConnectedSum K₁ K₂ K)
    (h' : IsSphereConnectedSum K₁' K₂ K') : Concordant K K' := by
  obtain ⟨k, k', iK, iK', hc⟩ := h₁.exists_concordant_toSphere
  obtain ⟨s, s', hs, hs', hss⟩ := hc.exists_isConnectedSum
    (Classical.choose K₂.exists_isotopic_toSphere)
  have i₂ := Classical.choose_spec K₂.exists_isotopic_toSphere
  -- uniqueness of the sum in the 3-sphere
  have huniq : ∀ {A B S a b c : _}, IsSphereConnectedSum A B S → A.IsotopicB (Link.toSphere a) →
      B.IsotopicB (Link.toSphere b) → IsConnectedSum a b c → S.IsotopicB (Link.toSphere c) := by
    rintro A B S a b c ⟨x₁, x₂, x, j₁, j₂, j, hx⟩ ia ib hab
    have hk : x.IsotopicB c := hx.isotopic_of_isotopic hab
      (Link.isotopic_toSphere_iff.1 (j₁.symm.trans ia))
      (Link.isotopic_toSphere_iff.1 (j₂.symm.trans ib))
    exact j.trans (Link.isotopic_toSphere_iff.2 hk)
  have e1 : K.IsotopicB s.toSphere := huniq h iK i₂ hs
  have e2 : K'.IsotopicB s'.toSphere := huniq h' iK' i₂ hs'
  exact (e1.concordant.trans hss.toSphere).trans e2.symm.concordant

/-- **The connected sum respects concordance.**  If the knots `K₁`, `K₁'` of the 3-sphere are
concordant and the knots `K₂`, `K₂'` are concordant, then every connected sum of `K₁` and `K₂` is
concordant to every connected sum of `K₁'` and `K₂'`. -/
theorem IsSphereConnectedSum.concordant
    {K₁ K₁' K₂ K₂' K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₁ : Concordant K₁ K₁') (h₂ : Concordant K₂ K₂') (h : IsSphereConnectedSum K₁ K₂ K)
    (h' : IsSphereConnectedSum K₁' K₂' K') : Concordant K K' := by
  -- a connected sum `M` of `K₁'` and `K₂`
  obtain ⟨a, ia⟩ := K₁'.exists_isotopic_toSphere
  obtain ⟨b, ib⟩ := K₂.exists_isotopic_toSphere
  obtain ⟨m, hm⟩ := exists_isConnectedSum a b
  have hM : IsSphereConnectedSum K₁' K₂ m.toSphere := ⟨a, b, m, ia, ib, Link.IsotopicB.refl _, hm⟩
  have hcomm : ∀ {A B S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      IsSphereConnectedSum A B S → IsSphereConnectedSum B A S := by
    rintro A B S ⟨x₁, x₂, x, j₁, j₂, j, hx⟩
    exact ⟨x₂, x₁, x, j₂, j₁, j, hx.comm⟩
  exact (IsSphereConnectedSum.concordant_left h₁ h hM).trans
    (IsSphereConnectedSum.concordant_left h₂ (hcomm hM) (hcomm h'))

end Knot
