/-
A section of the fourth power of the tangent lines that counts the regions of several families.
-/
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerRegionsCrossings

/-!
# The quartic section of several families of circles

The product of the defining functions of several families of circles, no three of which meet, is
changed away from them into a height with finitely many quadratic critical points.  The fourth
power of its gradient over its square, repaired at the crossings and at the critical points, has
simple zeros.  In every region their signs sum to four times the Euler characteristic less the
number of corners, and along every circle the section is the fourth power of the velocity up to a
positive factor and a phase that is a function on the surface.

## Main results

* `FurtherNotions.TriangleChern.exists_familySection`: the section.
-/

noncomputable section

open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.RegionIndex Manifold3
open scoped Manifold ContDiff Topology ComplexConjugate Real

namespace FurtherNotions.TriangleChern

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {e : ι → Fin d → Circle → S}

open scoped Classical in
/-- **The quartic section of several families.** -/
theorem exists_familySection (he : ∀ i, IsCurveFamily (e i))
    (hcross : ∀ i j, i ≠ j → Crosses (e i) (e j))
    (hs : ∀ i k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => e i k (Circle.exp θ))
    (h3 : ∀ x i j l, x ∈ circleSet (e i) → x ∈ circleSet (e j) → x ∈ circleSet (e l) →
      i = j ∨ i = l ∨ j = l) {B : ι → Fin d → Set S}
    (hB : ∀ i, curveUnion (B i) = ⋃ j ∈ {j | j ≠ i}, circleSet (e j)) :
    ∃ (σ : S → ℂ) (Z : Finset S) (sgn : S → ℤ) (ψ : ι → S → ℝ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        ContinuousOn (IND.quarticComponent σ φ) φ.source) ∧
      (∀ p, σ p = 0 ↔ p ∈ Z) ∧
      (∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => IND.quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgn q * L.det) ∧
      (∀ i, Continuous (ψ i)) ∧
      (∀ i k t, ∃ r : ℝ, 0 < r ∧
        σ (e i k t) = r * velocity (e i k) t ^ 4 * Complex.exp (ψ i (e i k t) * Complex.I)) ∧
      ∀ R ∈ connectedComponentIn (⋃ i, circleSet (e i))ᶜ '' (⋃ i, circleSet (e i))ᶜ,
        2 * ∑ q ∈ Z with q ∈ R, sgn q = 8 * AlgebraicTopology.eulerCharacteristic ↥R -
          ∑ i, (cornerCount (range ∘ e i) (B i) R : ℤ) := by
  obtain ⟨k, hk⟩ := exists_conformalFactor (S := S)
  obtain ⟨X, f, g, U, T, H, w₀, hXmem, hdef, hw₀⟩ := exists_crossing_coordinates he hcross hs h3
  choose hU heU hT hzT hgT hvT hH hH0 hzH hHT using hdef
  set K : Set S := ⋃ i, circleSet (e i) with hK
  have hKi : ∀ i, IsClosed (circleSet (e i)) := fun i =>
    isClosed_iUnion_of_finite (he i).isClosed_range
  have hKc : IsClosed K := isClosed_iUnion_of_finite hKi
  have hsub : ∀ {i x}, x ∈ circleSet (e i) → x ∈ K := fun {i x} h => mem_iUnion.2 ⟨i, h⟩
  have hT1 : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (T i) (U i) := fun i => (hT i).of_le (by simp)
  -- the other defining functions
  set G : ι → S → ℝ := fun i x => ∏ j ∈ Finset.univ.erase i, H j x with hG
  have hG1 : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (G i) := fun i =>
    (contMDiff_finsetProd fun j _ => hH j).of_le (by simp)
  have hG0 : ∀ i x, G i x = 0 ↔ ∃ j, j ≠ i ∧ x ∈ circleSet (e j) := fun i x => by
    simp only [hG, Finset.prod_eq_zero_iff, Finset.mem_erase, Finset.mem_univ, and_true, hzH]
  have hGX : ∀ {i x}, x ∈ circleSet (e i) → x ∉ X → G i x ≠ 0 := fun {i x} hi hx h0 => by
    obtain ⟨j, hj, hxj⟩ := (hG0 i x).1 h0
    exact hx ((hXmem x).2 ⟨j, i, hj, hxj, hi⟩)
  -- the product
  set g₀ : S → ℝ := fun x => ∏ i, H i x with hg₀
  have hg₀G : ∀ i x, g₀ x = H i x * G i x := fun i x =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hg₀K : ∀ x, g₀ x = 0 ↔ x ∈ K := fun x => by
    simp only [hg₀, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, hzH, hK, mem_iUnion]
  -- at a crossing
  have hcoord : ∀ c ∈ X, ∀ x ∈ (w₀ c).source, ((w₀ c x).re = T (f c) x ∧ (w₀ c x).im = T (g c) x) ∧
      G (f c) x = T (g c) x ^ 2 ∧ G (g c) x = T (f c) x ^ 2 ∧
      (x ∈ circleSet (e (f c)) ↔ T (f c) x = 0) ∧ (x ∈ circleSet (e (g c)) ↔ T (g c) x = 0) ∧
      ∀ l, l ≠ f c → l ≠ g c → x ∉ circleSet (e l) := by
    intro c hc x hx
    obtain ⟨hne, -, -, -, -, -, hs'⟩ := hw₀ c hc
    obtain ⟨h1, h2, h3', h4, h5⟩ := hs' x hx
    refine ⟨⟨h1, h2⟩, ?_, ?_, (hzT _ x h3').symm, (hzT _ x h4).symm, fun l hl hl' hxl => ?_⟩
    · rw [← hHT _ x h4]
      refine Finset.prod_eq_single_of_mem (g c) (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)
        fun l hl hl' => h5 l (Finset.ne_of_mem_erase hl) hl'
    · rw [← hHT _ x h3']
      refine Finset.prod_eq_single_of_mem (f c) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
        fun l hl hl' => h5 l hl' (Finset.ne_of_mem_erase hl)
    · have := h5 l hl hl'
      rw [(hzH l x).2 hxl] at this
      exact zero_ne_one this
  have hg₀X : ∀ c ∈ X, ∀ x ∈ (w₀ c).source, g₀ x = T (f c) x ^ 2 * T (g c) x ^ 2 := by
    intro c hc x hx
    rw [hg₀G (f c), (hcoord c hc x hx).2.1, hHT _ x ((hw₀ c hc).2.2.2.2.2.2 x hx).2.2.1]
  -- where only one family comes near
  set V : ι → Set S := fun i => U i ∩ {x | ∃ j, j ≠ i ∧ x ∈ circleSet (e j)}ᶜ with hV
  have hVo : ∀ i, IsOpen (V i) := fun i => (hU i).inter (by
    have : {x | ∃ j, j ≠ i ∧ x ∈ circleSet (e j)} = G i ⁻¹' {0} := by
      ext x
      simp [hG0]
    rw [this]
    exact (isClosed_singleton.preimage (hG1 i).continuous).isOpen_compl)
  have hVG : ∀ {i x}, x ∈ V i → G i x ≠ 0 := fun {i x} hx h0 => hx.2 ((hG0 i x).1 h0)
  have hVX : ∀ {i x}, x ∈ circleSet (e i) → x ∉ X → x ∈ V i := fun {i x} hi hx =>
    ⟨heU i hi, fun ⟨j, hj, hxj⟩ => hx ((hXmem x).2 ⟨j, i, hj, hxj, hi⟩)⟩
  have hVK : ∀ {i x}, x ∈ V i → (x ∈ K ↔ T i x = 0) := fun {i x} hx => by
    rw [hzT i x hx.1]
    refine ⟨fun h => ?_, hsub⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd ⟨j, hji, hj⟩ hx.2
  have hVnX : ∀ {i x}, x ∈ V i → x ∉ X := fun {i x} hx hxX => by
    obtain ⟨j, l, hjl, hj, hl⟩ := (hXmem x).1 hxX
    by_cases hji : j = i
    · exact hx.2 ⟨l, fun h => hjl (hji.trans h.symm), hl⟩
    · exact hx.2 ⟨j, hji, hj⟩
  have hVg : ∀ {i x}, x ∈ V i → g₀ x = T i x ^ 2 * G i x := fun {i x} hx => by
    rw [hg₀G i, hHT i x hx.1]
  -- the height
  set N : Set S := interior {x | x ∈ K ∨ chartGradient g₀ x ≠ 0} with hN
  have hKN : K ⊆ N := by
    intro p hp
    rw [hN, mem_interior_iff_mem_nhds]
    show ∀ᶠ q in 𝓝 p, q ∈ K ∨ chartGradient g₀ q ≠ 0
    by_cases hpX : p ∈ X
    · obtain ⟨-, -, -, hwm, hps, -, -⟩ := hw₀ p hpX
      filter_upwards [(w₀ p).open_source.mem_nhds hps] with q hq
      by_cases h : q ∈ K
      · exact Or.inl h
      · obtain ⟨-, -, -, hqf, hqg, -⟩ := hcoord p hpX q hq
        exact Or.inr ((gradient_crossing hk hwm (fun x hx => (hcoord p hpX x hx).1) hq
          (by filter_upwards [(w₀ p).open_source.mem_nhds hq] with x hx using hg₀X p hpX x hx)).2.2
            (fun h0 => h (hsub (hqf.2 h0))) fun h0 => h (hsub (hqg.2 h0)))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      have hpV := hVX hi hpX
      filter_upwards [eventually_gradient_edge (h := g₀) hk (hVo i) ((hT1 i).mono inter_subset_left)
        (hG1 i).contMDiffOn (fun q hq => hVg hq) hpV ((hVK hpV).1 hp) (hVG hpV)
        (hgT i p (heU i hi)), (hVo i).mem_nhds hpV] with q hq hqV
      by_cases h : q ∈ K
      · exact Or.inl h
      · exact Or.inr (hq fun h0 => h ((hVK hqV).2 h0))
  obtain ⟨W, h, C, ψC, ε₁, ε₂, hW, hKW, hh, hhg, hh0, hhK, hCK, hcrit, hquad⟩ :=
    exists_height (g := g₀) (contMDiff_finsetProd fun i _ => hH i)
      (fun x => Finset.prod_nonneg fun i _ => hH0 i x) hg₀K isOpen_interior hKN
      fun x hx hxK => (interior_subset hx).resolve_left hxK
  -- the centres
  set n : S → ℤ := fun p => if ε₁ p * ε₂ p = 1 then 1 else -1 with hn
  have hn1 : ∀ p, n p = 1 ∨ n p = -1 := fun p => by
    simp only [hn]
    split_ifs <;> simp
  have hnε : ∀ p ∈ C, (n p : ℝ) = ε₁ p * ε₂ p := by
    intro p hp
    rcases (hquad p hp).2.2.2.1 with e | e | e <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e <;>
      simp only [hn, e1, e2] <;> norm_num
  have hXK : ∀ c ∈ X, c ∈ K := fun c hc => hsub (hw₀ c hc).2.1
  have hCX : ∀ c ∈ C, c ∉ X := fun c hc hcX => hCK c hc (hXK c hcX)
  obtain ⟨O, hO, hOdisj⟩ := Set.Finite.t2_separation (X ∪ C).finite_toSet
  set w : S → OpenPartialHomeomorph S ℂ := fun c => if c ∈ X then w₀ c else ψC c with hw
  set Ω : S → Set S := fun c => if c ∈ X then O c ∩ W else O c ∩ Kᶜ with hΩ
  have hwmem : ∀ c ∈ X ∪ C, c ∈ (w c).source ∧ w c c = 0 ∧ Ω c ∈ 𝓝 c := by
    intro c hc
    rcases Finset.mem_union.1 hc with hcX | hcC
    · obtain ⟨-, -, -, -, hcs, hc0, -⟩ := hw₀ c hcX
      simp only [hw, hΩ, if_pos hcX]
      exact ⟨hcs, hc0, ((hO c).2.inter hW).mem_nhds ⟨(hO c).1, hKW (hXK c hcX)⟩⟩
    · simp only [hw, hΩ, if_neg (hCX c hcC)]
      exact ⟨(hquad c hcC).2.1, (hquad c hcC).2.2.1,
        ((hO c).2.inter hKc.isOpen_compl).mem_nhds ⟨(hO c).1, hCK c hcC⟩⟩
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c ∈ X ∪ C,
      closedBall 0 ρ ⊆ (w c).target ∧ chartDisc (w c) ρ ⊆ Ω c :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and ((X ∪ C).eventually_all.2 fun c hc =>
      eventually_chartDisc_subset (hwmem c hc).1 (hwmem c hc).2.1 (hwmem c hc).2.2)).exists
  set D : S → Set S := fun c => chartDisc (w c) ρ with hD
  have hcD : ∀ c ∈ X ∪ C, c ∈ D c := fun c hc =>
    ⟨(hwmem c hc).1, by simp [(hwmem c hc).2.1, hρ]⟩
  have hDO : ∀ c ∈ X ∪ C, D c ⊆ O c := fun c hc x hx => by
    have := (hball c hc).2 hx
    simp only [hΩ] at this
    split_ifs at this <;> exact this.1
  have hd : ∀ c ∈ X ∪ C, ∀ c' ∈ X ∪ C, c ≠ c' → Disjoint (D c) (D c') := fun c hc c' hc' hne =>
    (hOdisj hc hc' hne).mono (hDO c hc) (hDO c' hc')
  have hDX : ∀ c ∈ X, ∀ x ∈ D c, x ∈ (w₀ c).source ∧ x ∈ W := by
    intro c hc x hx
    have h1 := (hball c (Finset.mem_union_left _ hc)).2 hx
    simp only [hΩ, if_pos hc] at h1
    simp only [hD, chartDisc, hw, if_pos hc] at hx
    exact ⟨hx.1, h1.2⟩
  have hDC : ∀ c ∈ C, ∀ x ∈ D c, x ∉ K := by
    intro c hc x hx
    have h1 := (hball c (Finset.mem_union_right _ hc)).2 hx
    simp only [hΩ, if_neg (hCX c hc)] at h1
    exact h1.2
  -- the section of the height
  set P : S → ℂ := fun x => if hx : ∃ i, x ∈ circleSet (e i) then
      ((16 * G hx.choose x ^ 2 : ℝ) : ℂ) * gradient k (T hx.choose) x ^ 4
    else (((h x ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h x ^ 4 with hP
  have hPi : ∀ {i x}, x ∈ circleSet (e i) → x ∉ X →
      P x = ((16 * G i x ^ 2 : ℝ) : ℂ) * gradient k (T i) x ^ 4 := fun {i x} hi hx => by
    have h' : ∃ i, x ∈ circleSet (e i) := ⟨i, hi⟩
    have hc : h'.choose = i := by
      by_contra hne
      exact hx ((hXmem x).2 ⟨_, i, hne, h'.choose_spec, hi⟩)
    simp only [hP, dif_pos h', hc]
  have hP0 : ∀ x ∉ K, P x = (((h x ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h x ^ 4 := fun x hx =>
    dif_neg fun ⟨i, hi⟩ => hx (hsub hi)
  have hpos : ∀ x ∉ K, 0 < h x := fun x hx =>
    (hh0 x).lt_of_ne fun h0 => hx ((hhK x).1 h0.symm)
  set s : S → ℤ := fun c => if c ∈ X then -1 else n c with hs_def
  set m : S → S → ℝ := fun c => if c ∈ X then fun _ => 16 else fun q => (h q ^ 2)⁻¹ with hm
  set A : S → S → ℂ := fun c => if c ∈ X then gradient k (T (g c)) else
    fun q => ((2 * ε₁ c : ℝ) : ℂ) * gradient k (fun x => (ψC c x).re) q with hA
  set A' : S → S → ℂ := fun c => if c ∈ X then gradient k (T (f c)) else
    fun q => ((2 * ε₂ c : ℝ) : ℂ) * gradient k (fun x => (ψC c x).im) q with hA'
  have hcentre : ∀ c, ∃ r : ℝ, c ∈ X ∪ C →
      IsLinearCentre P c (w c) ρ r (s c) (m c) (A c) (A' c) := by
    intro c
    by_cases hc : c ∈ X ∪ C
    swap
    · exact ⟨0, fun h' => absurd h' hc⟩
    rcases Finset.mem_union.1 hc with hcX | hcC
    · obtain ⟨-, -, -, hwm, hcs, hc0, -⟩ := hw₀ c hcX
      have hb0 := (hball c hc).1
      have hDq := hDX c hcX
      simp only [hD, hw, if_pos hcX] at hb0 hDq
      have hnX : ∀ q ∈ chartDisc (w₀ c) ρ, (T (f c) q ≠ 0 ∨ T (g c) q ≠ 0) → q ∉ X := by
        intro q hq hT0 hqX
        obtain ⟨-, -, -, hqf, hqg, hq'⟩ := hcoord c hcX q hq.1
        obtain ⟨i, j, hij, hi, hj⟩ := (hXmem q).1 hqX
        have hfg : ∀ l, q ∈ circleSet (e l) → l = f c ∨ l = g c := fun l hl => by
          by_contra hn
          push Not at hn
          exact hq' l hn.1 hn.2 hl
        rcases hfg i hi with rfl | rfl <;> rcases hfg j hj with h' | h'
        · exact hij h'.symm
        · exact hT0.elim (fun h0 => h0 (hqf.1 hi)) fun h0 => h0 (hqg.1 (h' ▸ hj))
        · exact hT0.elim (fun h0 => h0 (hqf.1 (h' ▸ hj))) fun h0 => h0 (hqg.1 hi)
        · exact hij h'.symm
      obtain ⟨r, hr⟩ := exists_centre_crossing (k := k) (h := h) (P := P) (c := c) hk hwm hcs hc0 hρ
        hb0 (fun x hx => (hcoord c hcX x hx).1)
        (fun q hq => by rw [hhg q (hDq q hq).2, hg₀X c hcX q hq.1])
        (fun q hq h1 h2 => by
          obtain ⟨-, hq1, -, hqf, -⟩ := hcoord c hcX q hq.1
          rw [hPi (hqf.2 h1) (hnX q hq (Or.inr h2)), hq1])
        (fun q hq h1 h2 => by
          obtain ⟨-, -, hq1, -, hqg, -⟩ := hcoord c hcX q hq.1
          rw [hPi (hqg.2 h1) (hnX q hq (Or.inl h2)), hq1])
        (fun q hq h1 h2 => by
          obtain ⟨-, -, -, hqf, hqg, hq'⟩ := hcoord c hcX q hq.1
          refine hP0 q fun hqK => ?_
          obtain ⟨i, hi⟩ := mem_iUnion.1 hqK
          by_cases hif : i = f c
          · exact h1 (hqf.1 (hif ▸ hi))
          by_cases hig : i = g c
          · exact h2 (hqg.1 (hig ▸ hi))
          exact hq' i hif hig hi)
      exact ⟨r, fun _ => by simpa only [hw, hs_def, hm, hA, hA', if_pos hcX] using hr⟩
    · have hb0 := (hball c hc).1
      have hDq := hDC c hcC
      simp only [hD, hw, if_neg (hCX c hcC)] at hb0 hDq
      obtain ⟨r, hr⟩ := exists_centre_critical (k := k) (P := P) hk (hquad c hcC) (hnε c hcC) hρ
        hb0 hh.continuous.continuousOn (fun q hq => hpos q (hDq q hq)) fun q hq => hP0 q (hDq q hq)
      exact ⟨r, fun _ => by simpa only [hw, hs_def, hm, hA, hA', if_neg (hCX c hcC)] using hr⟩
  choose r hr using hcentre
  have hPq : IsQuartic P (↑(X ∪ C))ᶜ := isQuartic_of_forall_exists fun x hx => by
    by_cases hxK : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxK
      have hxX : x ∉ X := fun h' => hx (Finset.mem_coe.2 (Finset.mem_union_left _ h'))
      refine ⟨_, hW.inter (hVo i), ⟨hKW hxK, hVX hi hxX⟩,
        isQuartic_edge (h := h) hk (hW.inter (hVo i)) ((hT1 i).mono fun q hq => hq.2.1)
          (hG1 i).contMDiffOn (fun q hq => by rw [hhg q hq.1, hVg hq.2])
          (fun q hq => hVG hq.2) (fun q hq h0 => hPi ((hzT i q hq.2.1).1 h0) (hVnX hq.2))
          fun q hq h0 => hP0 q fun hqK => h0 ((hVK hq.2).1 hqK)⟩
    · have hinv : ContinuousOn (fun q => (h q ^ 2)⁻¹) Kᶜ :=
        (hh.continuous.continuousOn.pow 2).inv₀ fun q hq => pow_ne_zero 2 (hpos q hq).ne'
      exact ⟨_, hKc.isOpen_compl, hxK, IsQuartic.congr ((isField_gradient hk hKc.isOpen_compl
        ((hh.of_le (by simp)).contMDiffOn)).quartic hinv) hP0⟩
  have hgrad0 : ∀ {F : S → ℝ} {p : S}, chartGradient F p ≠ 0 → gradient k F p ≠ 0 :=
    fun {F} {p} h' => mul_ne_zero (Complex.ofReal_ne_zero.2 (hk.1 p).ne') h'
  have hPne : ∀ x ∉ X ∪ C, P x ≠ 0 := by
    intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxK
      have hxX : x ∉ X := fun h' => hx (Finset.mem_union_left _ h')
      have := hGX hi hxX
      rw [hPi hi hxX]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
        (pow_ne_zero 4 (hgrad0 (hgT i x (heU i hi))))
    · have := hpos x hxK
      rw [hP0 x hxK]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (pow_ne_zero 4
        (hgrad0 fun h0 => hx (Finset.mem_union_right _ ((hcrit x hxK).1 h0))))
  obtain ⟨σ, hσc, hσin, hσout, hσ0, hσd⟩ := exists_repair hPq hPne (w := w) (r := fun _ => ρ)
    (e := r) (s := s) (m := m) (A := A) (B := A') (fun c hc => hr c hc) hd
  choose ψ hψc hψin hψout using fun i : ι => exists_phase (P := P) (X := X.filter fun c => g c = i)
    (w := w) (r := fun _ => ρ) (e := r) (s := s) (m := m) (A := A) (B := A')
    (fun c hc => hr c (Finset.mem_union_left _ (Finset.mem_filter.1 hc).1))
    fun c hc c' hc' => hd c (Finset.mem_union_left _ (Finset.mem_filter.1 hc).1) c'
      (Finset.mem_union_left _ (Finset.mem_filter.1 hc').1)
  -- the zeros and their signs
  set zp : S × ZMod 4 → S := fun x => zeroPoint (w x.1) ρ x.2 with hzp
  have hzmem : ∀ c ∈ X ∪ C, ∀ j, zp (c, j) ∈ D c := fun c hc j =>
    (zeroPoint_mem hρ (hball c hc).1 j).1
  set Z : Finset S := ((X ∪ C) ×ˢ (Finset.univ : Finset (ZMod 4))).image zp with hZ
  set sgn : S → ℤ := fun q => if h : ∃ c ∈ X ∪ C, q ∈ D c then s h.choose else 0 with hsgn
  have hsgnz : ∀ c ∈ X ∪ C, ∀ j, sgn (zp (c, j)) = s c := by
    intro c hc j
    have h' : ∃ c' ∈ X ∪ C, zp (c, j) ∈ D c' := ⟨c, hc, hzmem c hc j⟩
    simp only [hsgn, dif_pos h']
    congr 1
    by_contra hne
    exact disjoint_left.1 (hd _ h'.choose_spec.1 c hc hne) h'.choose_spec.2 (hzmem c hc j)
  have hzinj : ∀ x ∈ (X ∪ C) ×ˢ (Finset.univ : Finset (ZMod 4)),
      ∀ y ∈ (X ∪ C) ×ˢ (Finset.univ : Finset (ZMod 4)), zp x = zp y → x = y := by
    rintro ⟨c, j⟩ hx ⟨c', j'⟩ hy hxy
    obtain rfl : c = c' := by
      by_contra hne
      exact disjoint_left.1 (hd c (Finset.mem_product.1 hx).1 c' (Finset.mem_product.1 hy).1 hne)
        (hzmem c (Finset.mem_product.1 hx).1 j) (hxy ▸ hzmem c' (Finset.mem_product.1 hy).1 j')
    exact Prod.ext rfl
      (zeroPoint_injective hρ (hball c (Finset.mem_product.1 hx).1).1 hxy)
  refine ⟨σ, Z, sgn, ψ, ?_, fun p => ?_, fun q hq => ?_, hψc, fun i l t => ?_, fun R hR => ?_⟩
  · exact fun φ hφ => (hσc φ hφ).mono fun x hx => ⟨hx, mem_univ x⟩
  · rw [hσ0 p, hZ, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, j, rfl⟩
      exact ⟨(c, j), Finset.mem_product.2 ⟨hc, Finset.mem_univ j⟩, rfl⟩
    · rintro ⟨⟨c, j⟩, hcj, rfl⟩
      exact ⟨c, (Finset.mem_product.1 hcj).1, j, rfl⟩
  · obtain ⟨⟨c, j⟩, hcj, rfl⟩ := Finset.mem_image.1 hq
    have hc := (Finset.mem_product.1 hcj).1
    rw [hsgnz c hc j]
    refine ⟨?_, hσd c hc j _ rfl⟩
    simp only [hs_def]
    split_ifs
    exacts [Or.inr rfl, hn1 c]
  · -- along a circle
    set p := e i l t with hp
    have hpi : p ∈ circleSet (e i) := mem_iUnion.2 ⟨l, mem_range_self t⟩
    obtain ⟨c', hc'0, hc'⟩ := exists_gradient_eq hk ((he i).velocity_ne_zero l t)
      (hgT i p (heU i hpi)) (hvT i l t)
    by_cases hpD : ∃ c ∈ X ∪ C, p ∈ D c
    · obtain ⟨c, hc, hpc⟩ := hpD
      have hcX : c ∈ X := by
        rcases Finset.mem_union.1 hc with h' | h'
        exacts [h', absurd (hsub hpi) (hDC c h' p hpc)]
      obtain ⟨⟨hre, him⟩, -, -, hpf, hpg, hp'⟩ := hcoord c hcX p (hDX c hcX p hpc).1
      have hwc : w c = w₀ c := by simp only [hw, if_pos hcX]
      by_cases hif : i = f c
      · -- the first family of the crossing
        have hz0 : (w c p).re = 0 := by rw [hwc, hre]; exact hpf.1 (hif ▸ hpi)
        obtain ⟨q, hq, hloc⟩ := exists_localForm_of_re_eq_zero (e := r c) (r := ρ) (δ := ρ / 8)
          (z := w c p) (A := A c p) (B := A' c p) hρ (by linarith) hz0
        have hψ0 : ψ i p = 0 := hψout i p fun c₂ hc₂ hpc₂ => by
          obtain ⟨hc₂X, hc₂i⟩ := Finset.mem_filter.1 hc₂
          have hcc : c = c₂ := by
            by_contra hne
            exact disjoint_left.1 (hd c hc c₂ (Finset.mem_union_left _ hc₂X) hne) hpc hpc₂
          exact (hw₀ c hcX).1 (hif.symm.trans (hc₂i.symm.trans (congrArg g hcc.symm)))
        refine ⟨16 * q * c' ^ 4, by positivity, ?_⟩
        rw [hσin c hc p hpc, hloc, hψ0]
        simp only [hm, hA', if_pos hcX, ← hif, hc']
        push_cast
        rw [mul_pow, mul_pow, Complex.I_pow_four]
        simp only [zero_mul, Complex.exp_zero, mul_one, one_mul]
        ring
      · -- the second family of the crossing
        have hig : i = g c := by
          by_contra hig
          exact hp' i hif hig hpi
        have hz0 : (w c p).im = 0 := by rw [hwc, him]; exact hpg.1 (hig ▸ hpi)
        obtain ⟨q, hq, hloc⟩ := exists_localForm_of_im_eq_zero (e := r c) (r := ρ) (δ := ρ / 8)
          (z := w c p) (A := A c p) (B := A' c p) (hr c hc).sign hρ (by linarith) hz0
        obtain ⟨hzre, hψp⟩ := hψin i c (Finset.mem_filter.2 ⟨hcX, hig.symm⟩) p hpc
        set z := turned (r c) (cutOff ρ (w c p)) (A c p) (A' c p) / A c p with hz
        have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hzre
        have hA0 : A c p ≠ 0 := fun h0 => hz0 (by simp [hz, h0])
        have hz4 : z ^ 4 = ((‖z‖ ^ 4 : ℝ) : ℂ) * Complex.exp (ψ i p * Complex.I) := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.exp_nat_mul]
          rw [hψp]
          push_cast
          congr 2
          ring
        refine ⟨16 * q * ‖z‖ ^ 4 * c' ^ 4, ?_, ?_⟩
        · have := norm_pos_iff.2 hz0
          positivity
        · rw [hσin c hc p hpc, hloc]
          rw [show turned (r c) (cutOff ρ (w c p)) (A c p) (A' c p) = z * A c p by
            rw [hz, div_mul_cancel₀ _ hA0], mul_pow z, hz4]
          simp only [hm, hA, if_pos hcX, ← hig, hc']
          push_cast
          rw [mul_pow, mul_pow, Complex.I_pow_four]
          ring
    · push Not at hpD
      have hpX : p ∉ X := fun h' => hpD p (Finset.mem_union_left _ h')
        (hcD p (Finset.mem_union_left _ h'))
      have := hGX hpi hpX
      refine ⟨16 * G i p ^ 2 * c' ^ 4, by positivity, ?_⟩
      rw [hψout i p fun c hc => hpD c (Finset.mem_union_left _ (Finset.mem_filter.1 hc).1),
        hσout p hpD, hPi hpi hpX, hc']
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      push_cast
      rw [mul_pow, mul_pow, Complex.I_pow_four]
      ring
  · -- in a region
    have hun : ∀ i, curveUnion (range ∘ e i) ∪ curveUnion (B i) = K := fun i => by
      rw [hB]
      ext x
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop, hK]
      refine ⟨fun h => h.elim (fun h => ⟨i, h⟩) fun ⟨j, _, h⟩ => ⟨j, h⟩,
        fun ⟨j, h⟩ => ?_⟩
      by_cases hj : j = i
      · exact Or.inl (hj ▸ h)
      · exact Or.inr ⟨j, hj, h⟩
    set i₀ := Classical.arbitrary ι
    have hoff : offCurves (range ∘ e i₀) (B i₀) = Kᶜ := by rw [offCurves, hun]
    have hR' : R ∈ regions (range ∘ e i₀) (B i₀) := by rwa [regions, hoff]
    have hCR : ∀ c ∈ C, ∀ j, zp (c, j) ∈ R ↔ c ∈ R := by
      intro c hc j
      have hcι : c ∈ X ∪ C := Finset.mem_union_right _ hc
      have hpre : IsPreconnected (D c) :=
        isPreconnected_chartDisc (ball_subset_closedBall.trans (hball c hcι).1)
      have hDoff : D c ⊆ offCurves (range ∘ e i₀) (B i₀) := fun q hq => hoff ▸ hDC c hc q hq
      rw [IND.mem_region_iff hR' (hDoff (hzmem c hcι j)),
        IND.mem_region_iff hR' (hDoff (hcD c hcι))]
      exact Eq.congr_left (connectedComponentIn_eq
        (hpre.subset_connectedComponentIn (hzmem c hcι j) hDoff (hcD c hcι)))
    have hcount := eulerCharacteristic_region (A := range ∘ e i₀) (B := B i₀) hh hh0
      (by rwa [hun]) (by rwa [hun]) hquad hnε hR'
    have hcor := sum_cornerCount (A := fun i => range ∘ e i) hB hρ hXmem (fun c hc => by
      obtain ⟨hne, -, -, -, hcs, hc0, -⟩ := hw₀ c hc
      have hwc : w c = w₀ c := by simp only [hw, if_pos hc]
      refine ⟨hne, hwc ▸ hcs, hwc ▸ hc0, (hball c (Finset.mem_union_left _ hc)).1, fun x hx => ?_⟩
      rw [hwc] at hx ⊢
      obtain ⟨⟨h1, h2⟩, -, -, h4, h5, h6⟩ := hcoord c hc x hx
      exact ⟨h1 ▸ h4, h2 ▸ h5, h6⟩) hR
    have hdis : Disjoint (X ×ˢ (Finset.univ : Finset (ZMod 4))) (C ×ˢ Finset.univ) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        hCX x.1 (Finset.mem_product.1 hx').1 (Finset.mem_product.1 hx).1
    have hsumX : ∑ x ∈ X ×ˢ (Finset.univ : Finset (ZMod 4)) with zp x ∈ R, sgn (zp x) =
        -(((X ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun x => zp x ∈ R).card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun x hx => ?_]
      · simp
      · have := (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
        rw [hsgnz x.1 (Finset.mem_union_left _ this)]
        simp [hs_def, this]
    have hsumC : ∑ x ∈ C ×ˢ (Finset.univ : Finset (ZMod 4)) with zp x ∈ R, sgn (zp x) =
        4 * ∑ c ∈ C with c ∈ R, n c := by
      rw [show ((C ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun x => zp x ∈ R) =
        (C.filter (· ∈ R)) ×ˢ Finset.univ from Finset.ext fun x => ?_, Finset.sum_product,
        Finset.mul_sum]
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hcC := (Finset.mem_filter.1 hc).1
        simp [hsgnz c (Finset.mem_union_right _ hcC), hs_def, hCX c hcC]
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨fun h' => ⟨h'.1, (hCR x.1 h'.1 x.2).1 h'.2⟩,
          fun h' => ⟨h'.1, (hCR x.1 h'.1 x.2).2 h'.2⟩⟩
    rw [hZ, Finset.filter_image, Finset.sum_image fun x hx y hy =>
        hzinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1,
      Finset.union_product, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdis), hsumX, hsumC, hcount]
    have hcor' := congrArg (Nat.cast : ℕ → ℤ) hcor
    push_cast at hcor'
    rw [hcor']
    ring

end FurtherNotions.TriangleChern

end
