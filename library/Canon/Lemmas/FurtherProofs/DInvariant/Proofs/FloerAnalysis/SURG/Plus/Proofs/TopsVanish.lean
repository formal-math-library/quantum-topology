import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxProduct
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.PointEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.TopBase

/-!
# The product of the tops in every multiplicity

Let the paths of the auxiliary quadruple count lenses oddly, let its families give the weighted
inputs, let the tops of the meridian, middle family and longitude have odd counts at the two
corners, and let the auxiliary map at the labels zero and one lead to generating vectors.  Then
at every truncation the product of the tops is zero, so it is zero in every multiplicity.

## Main results

*
  `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.IsSmall.triangleLevelCount_tops_eq_zero`:
  the product.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.IsAuxLensPath.count_eq_zero`: tops
  are cycles. -/

open scoped Manifold ContDiff Topology Real Matrix ENNReal

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

open FloerAnalysis.Degeneration (Gen Disc)

open FloerAnalysis.Weighted

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}

omit [CompactSpace S] in
/-- **The tuples of upper crossings are cycles in every multiplicity.** -/
theorem IsAuxLensPath.count_eq_zero {a b : Fin 4} {hab : a ≠ b}
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (h : ∀ N, F.IsAuxLensPath hε hε' hε8 hr hS hc (AdjoinRoot.root _ : Truncation N) a b hab J)
    {p : S} (hp : p ∈ F.auxMeets hε hε' a b)
    {top : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (htop : top.1 = F.auxTuple ε a b (fun _ => true) p)
    (y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)) (n : ℤ) :
    DiscLevels.count (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) F.base J top y n = 0 := by
  have hfam := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr
  have hcr := F.crosses_auxFamilies hε (by linarith) hr hab
  have hi₀ := (F.auxPoints_base ε a b).1
  have hoff : ∀ c k, F.base ∉ range (F.auxFamilies hε hε' c k) := fun c k hk =>
    F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr c (mem_iUnion.2 ⟨k, hk⟩))
  have hp' := mem_offCurves_of_notMem (hoff a) (hoff b)
  rcases lt_or_ge n 0 with hn | hn
  · exact DiscLevels.count_of_neg top y hn
  lift n to ℕ using hn
  obtain ⟨hu₁, hu₂⟩ := auxValues_apply t (AdjoinRoot.root _ : Truncation n)
  have hsum := (discSum_eq_point (w := F.auxPoints ε) (Jab := J) hu₂ hu₁ top y).symm.trans
    ((h n).discSum_eq_zero hp htop y)
  have hfin : (support (discWeight (truncValue n) (F.auxFamilies hε hε' a)
      (F.auxFamilies hε hε' b) (fun _ => F.auxPoints ε (auxBaseIndex t)) J
      (x := top) (y := y))).Finite := by
    obtain ⟨T, -, hl⟩ := id (h n)
    have hf : (support (discWeight (auxValues t (AdjoinRoot.root _ : Truncation n))
        (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (F.auxPoints ε) J
        (x := top) (y := y))).Finite := hl.finite top y
    refine hf.subset fun d hd => ?_
    rw [mem_support] at hd ⊢
    simp only [discWeight, Degeneration.exponent] at hd ⊢
    rw [weight_exponentOf_eq hu₂ hu₁]
    exact hd
  have hnn := fun d k hk => (h n).nonneg top y d (auxBaseIndex t) k hk
  simp only [hi₀] at hsum hfin hnn
  exact (truncCoeff_discSum (hfam a) (hfam b) hcr hp' le_rfl hfin hnn).symm.trans
    ((congrArg _ hsum).trans (map_zero _))

open scoped Classical in
/-- **The product of the tops vanishes in every multiplicity.** -/
theorem IsSmall.triangleLevelCount_tops_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))] {Q K : Set S}
    {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε20 : ε < 1 / 20) (hεr : ε ≤ F.radius / 2)
    (hadm : (F.auxQuadruple hε hε' hε8 hr hS hc).IsAdmissible) (I : MinusParity.SystemInputs)
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hJ : ∀ i j (hij : i < j), Δ.IsGoodPath 3 i j hij.ne (J i j))
    (hL : ∀ i j l, i < j → j < l → ∃ T,
      IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve i)
        (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve j)
        (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (L i j l))
    (hfacts : Plus.PlusFacts (F.auxQuadruple hε hε' hε8 hr hS hc) J L)
    (hlens : ∀ N a b (hab : a < b),
      F.IsAuxLensPath hε hε' hε8 hr hS hc (AdjoinRoot.root _ : Truncation N) a b hab.ne (J a b))
    {T₁ : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10)}
    {T₂ : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10)}
    (hodd₁ : Odd (Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) (L 1 2 3) ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
        ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k}, IsTriangleMultiplicity p s.1.1 0}))
    (hodd₂ : Odd (Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) (L 1 2 3) ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
        ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}, IsTriangleMultiplicity p s.1.1 0}))
    {D : Gen F.meridianSystem (F.longitudeSystem ε) → ℕ}
    (hD : ∀ z (φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.longitudeSystem ε)) F.topThird z.1) μ n,
      IsMaslovIndex (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) φ μ →
        IsClassMultiplicity (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) F.base φ n →
          μ = D z + 2 * n)
    (hD0 : ∀ z, D z = 0 → z = ⟨F.topThird, F.topThird_mem ε⟩)
    (θη : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)) (hθη : θη.1 = F.auxTopFirst ε)
    (hmap : ∀ N, (∀ x y v, (support (triangleWeight
          (auxValues t (AdjoinRoot.root _ : Truncation N)) (F.auxFamilies hε hε' 0)
          (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3) (F.auxPoints ε) (L 0 1 3)
          (x := x) (y := y) (v := v))).Finite) →
      ∀ j : ℤ, j = 0 ∨ j = 1 → ∀ p : Submodule (Truncation N)
        (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) → Truncation N),
      (fun v => (labelledTriangles (auxValues t (AdjoinRoot.root _ : Truncation N))
          (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)
          (F.auxPoints ε) (L 0 1 3) (auxSteps t) θη
          ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩ v).coeff (0, j)) ∈ p →
      (∀ [Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3))] (i : Fin t)
        (v : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) → Truncation N), v ∈ p →
        v ᵥ* loopOperator (auxValues t (AdjoinRoot.root _ : Truncation N))
          (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) (F.auxPoints ε) (J 0 3)
          (auxLoopValues false i) ∈ p) →
      p = ⊤)
    (v : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3)) (n : ℤ) :
    triangleLevelCount (range ∘ F.auxFamilies hε hε' 1) (range ∘ F.auxFamilies hε hε' 2)
      (range ∘ F.auxFamilies hε hε' 3) F.base (L 1 2 3) (F.topFirst ε) (F.topSecond ε) v.1 n =
      0 := by
  have hε2 : ε < 1 / 2 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  have hfam := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hcr : ∀ {i j : Fin 4}, i ≠ j → Crosses (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) :=
    fun hij => F.crosses_auxFamilies hε hε2 hr hij
  have hi₀ := (F.auxPoints_base ε 1 1).1
  have hw := F.auxPoints_notMem hε hε' hε8 hr
  have hbase : ∀ k, F.base ∉ range (F.auxFamilies hε hε' 1 k) ∧
      F.base ∉ range (F.auxFamilies hε hε' 2 k) ∧ F.base ∉ range (F.auxFamilies hε hε' 3 k) :=
    fun k => by
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [← hi₀] at e <;>
        exact hw _ _ (mem_iUnion.2 ⟨k, e⟩)
  obtain ⟨htri, -⟩ := hfacts (0 : Fin 1)
  let θ : Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2) :=
    ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
  let θ' : Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3) :=
    ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
  rcases lt_or_ge n 0 with hn | hn
  · exact (TriangleEnds.levelEnds (htri 1 2 3 (by decide) (by decide))
      ).triangleLevelCount_eq_zero_of_neg θ θ' v n hn
  lift n to ℕ using hn
  obtain ⟨hu₁, hu₂⟩ := auxValues_apply t (AdjoinRoot.root _ : Truncation n)
  obtain ⟨Jr, hJr⟩ := hfacts.exists_pointEnds (Δ := Δ) (w := F.auxPoints ε) I rfl hadm hJ hL
    (fun k a c e => hw k a (mem_iUnion.2 ⟨c, e⟩)) (k₀ := auxBaseIndex t) (0 : Fin 1) hi₀ n
  obtain ⟨hdisc, htriw, hrect⟩ := hJr _ hu₁ hu₂
  have hgen : ∀ i j : Fin 4, i ≠ j →
      Finite (Gen (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)) := fun i j hij =>
    ((F.auxQuadruple hε hε' hε8 hr hS hc).pair i j hij).finite_generator
  have := hgen 0 1 (by decide)
  have := hgen 1 2 (by decide)
  have := hgen 2 3 (by decide)
  have := hgen 0 2 (by decide)
  have := hgen 1 3 (by decide)
  have := hgen 0 3 (by decide)
  let := Fintype.ofFinite (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1))
  let := Fintype.ofFinite (Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 2))
  let := Fintype.ofFinite (Gen (F.auxFamilies hε hε' 2) (F.auxFamilies hε hε' 3))
  let := Fintype.ofFinite (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 2))
  let := Fintype.ofFinite (Gen (F.auxFamilies hε hε' 1) (F.auxFamilies hε hε' 3))
  let := Fintype.ofFinite (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3))
  have hzero := F.triangleSum_tops_eq_zero hε hε' hε20 hr hS hc (AdjoinRoot.root _ : Truncation n)
    J (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr θη θ θ'
    ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩
    ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' hε4 hr⟩ 0 0 (fun a b hab => hlens n a b hab)
    hθη rfl rfl rfl rfl (hdisc 1 3 (by decide)) (hdisc 0 3 (by decide)) (hdisc 0 2 (by decide))
    (htriw 0 1 3 (by decide) (by decide)) (htriw 0 2 3 (by decide) (by decide)) hrect
    (fun k hk q => by
      convert h.coeff_labelledTriangles_topThird (by linarith) hεr hε8 hr hS hc Δ
        (hL 1 2 3 (by decide) (by decide)).choose_spec hodd₁ hodd₂ hD hD0
        (AdjoinRoot.root _ : Truncation n) (fun z => (hrect.triangles₃ θ θ' z).1)
        (k := k) (by simpa using hk) q using 1
      · rfl
      · exact if_congr Iff.rfl rfl rfl)
    (fun j hj p hp hinv => hmap n (fun x y v => (hrect.triangles₄ x y v).1) j
      (by simpa using hj) p hp fun {inst} i v hv => by
        convert hinv i v hv) v
  rw [triangleSum_eq_point hu₂ hu₁, hi₀] at hzero
  refine (truncCoeff_triangleSum (hfam 1) (hfam 2) (hfam 3) (hcr (by decide)) (hcr (by decide))
    (hcr (by decide)) hbase le_rfl (x := θ) (y := θ') (v := v)
    ((htri 1 2 3 (by decide) (by decide) n).finite θ θ' v)
    fun s k hk => (htri 1 2 3 (by decide) (by decide) n).nonneg θ θ' v s 0 k hk).symm.trans ?_
  exact (congrArg _ hzero).trans (map_zero _)

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

end
