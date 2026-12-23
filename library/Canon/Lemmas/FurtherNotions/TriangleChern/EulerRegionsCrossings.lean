/-
Defining functions and coordinates at the crossings of several families of circles.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.IND.RegionSection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The crossings of several families of circles

Several families of smooth circles on a compact Riemann surface cross one another, and no point
lies on three of them.  Each family has a defining function that is one near the crossings of the
others.  So near a crossing the product of the defining functions is that of the two families
through it, and their square roots are coordinates.

## Main results

* `FurtherNotions.TriangleChern.exists_crossing_coordinates`: the functions and the coordinates.
* `FurtherNotions.TriangleChern.sum_cornerCount`: the corners of a region, each of them counted for
  both families through it.
-/

noncomputable section

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.RegionIndex Manifold3
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ}

/-- **Defining functions** of a family of circles that are one near a closed set off them. -/
theorem exists_defining_one {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) {F : Set S}
    (hF : IsClosed F) (hFc : Disjoint F (circleSet c)) :
    ∃ (U : Set S) (T H : S → ℝ), IsOpen U ∧ circleSet c ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ T U ∧ (∀ x ∈ U, T x = 0 ↔ x ∈ circleSet c) ∧
      (∀ x ∈ U, chartGradient T x ≠ 0) ∧
      (∀ k s, (conj (chartGradient T (c k s)) * velocity (c k) s).re = 0) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, 0 ≤ H x) ∧ (∀ x, H x = 0 ↔ x ∈ circleSet c) ∧
      (∀ x ∈ U, H x = T x ^ 2) ∧ ∀ x ∈ F, ∀ᶠ y in 𝓝 x, H y = 1 := by
  obtain ⟨U, T, H, hU, hcU, hT, hzT, hgT, hvT, hH, hH0, hzH, hHT⟩ := exists_defining hc hs
  have hK : IsClosed (circleSet c) := isClosed_iUnion_of_finite hc.isClosed_range
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ) hK hF
    hFc.symm
  obtain ⟨O, hO, hcO, hO0⟩ := mem_nhdsSet_iff_exists.1 hβ0
  refine ⟨U ∩ O, T, fun x => β x + (1 - β x) * H x, hU.inter hO, subset_inter hcU hcO,
    hT.mono inter_subset_left, fun x hx => hzT x hx.1, fun x hx => hgT x hx.1, hvT,
    β.contMDiff.add ((contMDiff_const.sub β.contMDiff).mul hH), fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · exact add_nonneg (hβ x).1 (mul_nonneg (sub_nonneg.2 (hβ x).2) (hH0 x))
  · have h1 := mul_nonneg (sub_nonneg.2 (hβ x).2) (hH0 x)
    constructor
    · intro (h : β x + (1 - β x) * H x = 0)
      have h2 : β x = 0 := le_antisymm (by linarith) (hβ x).1
      rw [h2, zero_add, sub_zero, one_mul] at h
      exact (hzH x).1 h
    · intro h
      have h2 : β x = 0 := hO0 (hcO h)
      simp [h2, (hzH x).2 h]
  · have h2 : β x = 0 := hO0 hx.2
    simp [h2, hHT x hx.1]
  · filter_upwards [hβ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

variable {ι : Type*} [Finite ι] [Nonempty ι] {e : ι → Fin d → Circle → S}

/-- **Coordinates at the crossings.**  For families of circles that cross one another, no three of
them at one point, there are finitely many crossings; at each of them the defining functions of
its two families are coordinates, and those of the others are one. -/
theorem exists_crossing_coordinates (he : ∀ i, IsCurveFamily (e i))
    (hcross : ∀ i j, i ≠ j → Crosses (e i) (e j))
    (hs : ∀ i k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => e i k (Circle.exp θ))
    (h3 : ∀ x i j l, x ∈ circleSet (e i) → x ∈ circleSet (e j) → x ∈ circleSet (e l) →
      i = j ∨ i = l ∨ j = l) :
    ∃ (X : Finset S) (f g : S → ι) (U : ι → Set S) (T H : ι → S → ℝ)
      (w : S → OpenPartialHomeomorph S ℂ),
      (∀ x, x ∈ X ↔ ∃ i j, i ≠ j ∧ x ∈ circleSet (e i) ∧ x ∈ circleSet (e j)) ∧
      (∀ i, IsOpen (U i) ∧ circleSet (e i) ⊆ U i ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (T i) (U i) ∧
        (∀ x ∈ U i, T i x = 0 ↔ x ∈ circleSet (e i)) ∧ (∀ x ∈ U i, chartGradient (T i) x ≠ 0) ∧
        (∀ k s, (conj (chartGradient (T i) (e i k s)) * velocity (e i k) s).re = 0) ∧
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (H i) ∧ (∀ x, 0 ≤ H i x) ∧
        (∀ x, H i x = 0 ↔ x ∈ circleSet (e i)) ∧ ∀ x ∈ U i, H i x = T i x ^ 2) ∧
      ∀ c ∈ X, f c ≠ g c ∧ c ∈ circleSet (e (f c)) ∧ c ∈ circleSet (e (g c)) ∧
        w c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ c ∈ (w c).source ∧ w c c = 0 ∧
        ∀ x ∈ (w c).source, (w c x).re = T (f c) x ∧ (w c x).im = T (g c) x ∧ x ∈ U (f c) ∧
          x ∈ U (g c) ∧ ∀ l, l ≠ f c → l ≠ g c → H l x = 1 := by
  classical
  have hfin : {x | ∃ i j, i ≠ j ∧ x ∈ circleSet (e i) ∧ x ∈ circleSet (e j)}.Finite := by
    refine (finite_iUnion fun p : {p : ι × ι // p.1 ≠ p.2} =>
      finite_curves_inter (he p.1.1) (he p.1.2) (hcross _ _ p.2)).subset ?_
    rintro x ⟨i, j, hij, hi, hj⟩
    exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, hi, hj⟩
  have hpair : ∀ x, ∃ i j : ι, x ∈ hfin.toFinset →
      i ≠ j ∧ x ∈ circleSet (e i) ∧ x ∈ circleSet (e j) := fun x => by
    by_cases hx : x ∈ hfin.toFinset
    · obtain ⟨i, j, h⟩ := hfin.mem_toFinset.1 hx
      exact ⟨i, j, fun _ => h⟩
    · exact ⟨Classical.arbitrary ι, Classical.arbitrary ι, fun h => absurd h hx⟩
  choose f g hfg using hpair
  choose U T H hU hsub hT hzT hgT hvT hH hH0 hzH hHT hH1 using fun i =>
    exists_defining_one (he i) (hs i)
      (hfin.subset (t := {x | (∃ i j, i ≠ j ∧ x ∈ circleSet (e i) ∧ x ∈ circleSet (e j)) ∧
        x ∉ circleSet (e i)}) fun x hx => hx.1).isClosed
      (disjoint_left.2 fun x hx => hx.2)
  have hw : ∀ c, ∃ w : OpenPartialHomeomorph S ℂ, c ∈ hfin.toFinset →
      w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ c ∈ w.source ∧ w c = 0 ∧
      ∀ x ∈ w.source, (w x).re = T (f c) x ∧ (w x).im = T (g c) x ∧ x ∈ U (f c) ∧
        x ∈ U (g c) ∧ ∀ l, l ≠ f c → l ≠ g c → H l x = 1 := fun c => by
    by_cases hc : c ∈ hfin.toFinset
    swap
    · exact ⟨chartAt ℂ c, fun h => absurd h hc⟩
    obtain ⟨hne, hcf, hcg⟩ := hfg c hc
    have hone : ∀ᶠ x in 𝓝 c, ∀ l, l ≠ f c → l ≠ g c → H l x = 1 := by
      refine eventually_all.2 fun l => ?_
      by_cases hlf : l = f c
      · exact Eventually.of_forall fun x h => absurd hlf h
      by_cases hlg : l = g c
      · exact Eventually.of_forall fun x _ h => absurd hlg h
      refine (hH1 l c ⟨hfin.mem_toFinset.1 hc, fun hcl => ?_⟩).mono fun x hx _ _ => hx
      rcases h3 c _ _ _ hcf hcg hcl with h | h | h
      exacts [hne h, hlf h.symm, hlg h.symm]
    obtain ⟨V, hV, hVo, hcV⟩ := _root_.mem_nhds_iff.1 hone
    obtain ⟨i, s, hi⟩ := mem_iUnion.1 hcf
    obtain ⟨j, t, hj⟩ := mem_iUnion.1 hcg
    have hvi := hvT (f c) i s
    have hvj := hvT (g c) j t
    rw [hi] at hvi
    rw [hj] at hvj
    obtain ⟨w, hw, hcw, hwV, hwe⟩ := exists_coordinates (f := T (f c)) (g := T (g c))
      (((hU (f c)).inter (hU (g c))).inter hVo) ⟨⟨hsub _ hcf, hsub _ hcg⟩, hcV⟩
      ((hT (f c)).mono fun x hx => hx.1.1) ((hT (g c)).mono fun x hx => hx.1.2) fun z hzf hzg =>
        eq_zero_of_orthogonal (hgT _ _ (hsub _ hcf)) (hgT _ _ (hsub _ hcg))
          (hcross _ _ hne i j s t (hi.trans hj.symm)) hvi hvj hzf hzg
    refine ⟨w, fun _ => ⟨hw, hcw, ?_, fun x hx => ?_⟩⟩
    · rw [hwe c hcw, (hzT _ c (hsub _ hcf)).2 hcf, (hzT _ c (hsub _ hcg)).2 hcg]
      simp
    · rw [hwe x hx]
      exact ⟨by simp, by simp, (hwV hx).1.1, (hwV hx).1.2, hV (hwV hx).2⟩
  choose w hw using hw
  exact ⟨hfin.toFinset, f, g, U, T, H, w, fun x => hfin.mem_toFinset, fun i =>
    ⟨hU i, hsub i, hT i, hzT i, hgT i, hvT i, hH i, hH0 i, hzH i, hHT i⟩, fun c hc =>
    ⟨(hfg c hc).1, (hfg c hc).2.1, (hfg c hc).2.2, hw c hc⟩⟩

omit [RiemannSurface S] [CompactSpace S] [Finite ι] [Nonempty ι] in
open scoped Classical in
/-- **The corners of a region of several families.**  At every crossing let two of the families be
the axes of a chart that the others avoid.  Then the corners of a region at the crossings of each
family with all others are, taken together, twice the quarters whose middles lie in the region. -/
theorem sum_cornerCount [Fintype ι] {A B : ι → Fin d → Set S}
    (hB : ∀ i, curveUnion (B i) = ⋃ j ∈ {j | j ≠ i}, curveUnion (A j)) {X : Finset S}
    {f g : S → ι} {w : S → OpenPartialHomeomorph S ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hX : ∀ x, x ∈ X ↔ ∃ i j, i ≠ j ∧ x ∈ curveUnion (A i) ∧ x ∈ curveUnion (A j))
    (hw : ∀ c ∈ X, f c ≠ g c ∧ c ∈ (w c).source ∧ w c c = 0 ∧
      Metric.closedBall 0 ρ ⊆ (w c).target ∧ ∀ x ∈ (w c).source,
        (x ∈ curveUnion (A (f c)) ↔ (w c x).re = 0) ∧
        (x ∈ curveUnion (A (g c)) ↔ (w c x).im = 0) ∧
        ∀ l, l ≠ f c → l ≠ g c → x ∉ curveUnion (A l)) {R : Set S}
    (hR : R ∈ connectedComponentIn (⋃ i, curveUnion (A i))ᶜ '' (⋃ i, curveUnion (A i))ᶜ) :
    ∑ i, cornerCount (A i) (B i) R = 2 * ((X ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun x =>
      zeroPoint (w x.1) ρ x.2 ∈ R).card := by
  have hoff : ∀ i, offCurves (A i) (B i) = (⋃ i, curveUnion (A i))ᶜ := fun i => by
    rw [offCurves, hB]
    congr 1
    ext x
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun h => h.elim (fun h => ⟨i, h⟩) fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ?_⟩
    by_cases hj : j = i
    · exact Or.inl (hj ▸ h)
    · exact Or.inr ⟨j, hj, h⟩
  have hone : ∀ i, cornerCount (A i) (B i) R =
      (((X ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun x =>
        zeroPoint (w x.1) ρ x.2 ∈ R).filter fun x => x.1 ∈ curveUnion (A i)).card := by
    intro i
    have hchart : ∀ c ∈ X, c ∈ curveUnion (A i) →
        ∃ (c' : OpenPartialHomeomorph (univ : Set S) ℂ) (s : Equiv.Perm (ZMod 4)),
          IsCrossingChart univ (curveUnion (A i)) (curveUnion (B i)) c c' ∧
          ∀ j, quadrantPoint c' j = zeroPoint (w c) ρ (s j) := by
      intro c hc hci
      obtain ⟨hne, hcs, h0, hball, hax⟩ := hw c hc
      have hsub : Metric.ball (0 : ℂ) (ρ / 8) ⊆ (w c).target := fun z hz =>
        hball (mem_closedBall_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hz]))
      have hother : ∀ {l m}, (∀ x ∈ (w c).source, ∀ l', l' ≠ l → l' ≠ m →
          x ∉ curveUnion (A l')) → m ≠ l → ∀ x ∈ (w c).source,
          (x ∈ curveUnion (B l) ↔ x ∈ curveUnion (A m)) := by
        intro l m hl hml x hx
        rw [hB]
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
        refine ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨m, hml, h⟩⟩
        by_cases hjm : j = m
        · exact hjm ▸ h
        · exact absurd h (hl x hx j hj hjm)
      by_cases hig : i = g c
      · subst hig
        obtain ⟨c', hc', hq⟩ := exists_crossingChart_of_axes (A := curveUnion (A (g c)))
          (B := curveUnion (B (g c))) (w := w c) (p := c) (ρ := ρ / 8) (by linarith) hcs h0 hsub
          fun x hx => ⟨(hax x hx).2.1, (hother (fun x hx l h1 h2 => (hax x hx).2.2 l h2 h1) hne
            x hx).trans (hax x hx).1⟩
        exact ⟨c', Equiv.refl _, hc', hq⟩
      · have hif : i = f c := by
          by_contra hif
          exact (hax c hcs).2.2 i hif hig hci
        subst hif
        have happ : ∀ x, swapChart (w c) x = ⟨(w c x).im, (w c x).re⟩ := fun x =>
          swapEquiv_apply (w c x)
        have hsub' : Metric.ball (0 : ℂ) (ρ / 8) ⊆ (swapChart (w c)).target := fun z hz => by
          show swapEquiv.symm z ∈ (w c).target
          refine hsub (mem_ball_zero_iff.2 ?_)
          have hz' := mem_ball_zero_iff.1 hz
          rw [Complex.norm_def, Complex.normSq_apply] at hz'
          rw [swapEquiv_symm_apply, Complex.norm_def, Complex.normSq_apply, add_comm]
          exact hz'
        obtain ⟨c', hc', hq⟩ := exists_crossingChart_of_axes (A := curveUnion (A (f c)))
          (B := curveUnion (B (f c))) (w := swapChart (w c)) (p := c) (ρ := ρ / 8) (by linarith)
          hcs (by rw [happ, h0]; rfl) hsub' fun x hx => by
            rw [happ]
            exact ⟨(hax x hx).1, (hother (fun x hx => (hax x hx).2.2) hne.symm
              x hx).trans (hax x hx).2.1⟩
        refine ⟨c', Equiv.neg _, hc', fun j => (hq j).trans ?_⟩
        have := zeroPoint_swapChart (w c) ρ (-j)
        rw [neg_neg] at this
        exact this
    have hcr : ∀ x, IsCrossing (A i) (B i) x ↔ x ∈ X ∧ x ∈ curveUnion (A i) := by
      refine fun x => ⟨?_, fun h => ?_⟩
      · rintro ⟨c, hc⟩
        have h := hc.2.2 0 (Metric.mem_ball_self one_pos)
        rw [hc.2.1] at h
        have hxB := h.2.2 rfl
        rw [hB] at hxB
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxB
        exact ⟨(hX x).2 ⟨i, j, Ne.symm hj, h.1.2 rfl, hxj⟩, h.1.2 rfl⟩
      · obtain ⟨c', -, hc', -⟩ := hchart x h.1 h.2
        exact ⟨c', hc'⟩
    choose c' s hc' hq using fun p : {p : S // IsCrossing (A i) (B i) p} =>
      hchart p.1 ((hcr _).1 p.2).1 ((hcr _).1 p.2).2
    have hRi : R ∈ regions (A i) (B i) := by rwa [regions, hoff]
    rw [IND.cornerCount_eq_ncard hRi c' hc', ← ncard_image_of_injective
      (f := fun x : {p : S // IsCrossing (A i) (B i) p} × ZMod 4 => (x.1.1, s x.1 x.2)) _
      (fun x y hxy => ?_), ← ncard_coe_finset]
    · congr 1
      ext ⟨x, j⟩
      simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq, Finset.coe_filter, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨p, l⟩, hp, rfl, rfl⟩
        exact ⟨⟨((hcr _).1 p.2).1, hq p l ▸ hp⟩, ((hcr _).1 p.2).2⟩
      · rintro ⟨⟨hx, hxR⟩, hxi⟩
        refine ⟨(⟨x, (hcr x).2 ⟨hx, hxi⟩⟩, (s ⟨x, (hcr x).2 ⟨hx, hxi⟩⟩).symm j), ?_, rfl, by simp⟩
        rw [hq]
        simpa using hxR
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      have h3 : x.1 = y.1 := Subtype.ext h1
      exact Prod.ext h3 ((s y.1).injective (h3 ▸ h2))
  simp only [hone, Finset.card_filter _ (Finset.filter _ _)]
  rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => 2) fun x hx => ?_]
  · simp [mul_comm]
  · obtain ⟨hne, hcs, h0, -, hax⟩ := hw x.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
    rw [← Finset.card_filter, ← Finset.card_pair hne]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hn
      push Not at hn
      exact (hax _ hcs).2.2 i hn.1 hn.2 h
    · rintro (rfl | rfl)
      exacts [(hax _ hcs).1.2 (by simp [h0]), (hax _ hcs).2.1.2 (by simp [h0])]

end FurtherNotions.TriangleChern

end
