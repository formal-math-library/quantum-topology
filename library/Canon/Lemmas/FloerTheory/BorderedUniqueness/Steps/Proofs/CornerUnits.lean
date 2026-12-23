/-
Lemmas only: one triangle at the regions of small translates, for families of any corner size.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.RegionTriangle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleStability
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono

/-!
# Units for families of any corner size

The count of one triangle at disjoint regions of small translates holds along families near the
complex structure that agree with their paths only on smaller ends: the constant family is of
every corner size at least one, energy and charts are bounded for any fixed size, a disc spliced
at the vertices of the regions is seen at one of the points, and the triangle of the regions is
regular.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_forall_eq_of_positiveDiscs`: compactness.
* `FloerTheory.BorderedUniqueness.eventually_ncard_immersedTriangle_of_cornerSize`: the count at a
  product of immersed triangles.
* `FloerTheory.BorderedUniqueness.eventually_ncard_regionTriangle_of_cornerSize`: the count at
  regions.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Real
open Set Metric Filter Function HeegaardFloer FarFloer.Based
open HeegaardFloer.CurveFamily Manifold3 SymmetricProductSpace
open FloerAnalysis hiding MultiDiagram MultiAnalyticData

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {T : ℝ} (hT : 1 ≤ T) (hadm : D.IsAdmissible)
  {P : Set D.Surface} (hw : range D.w ⊆ P) (hP : ∀ s ∈ P, s ∉ ⋃ a, familySet D.curve a)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
  (hFlim : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))

include Δ hP in
/-- A disc of the complex structure has multiplicities at least zero at the points, and a positive
one if it ends at a generator that sees all of them. -/
theorem exists_disc_multiplicity_complexStructure {a b : Fin N} (hab : a ≠ b)
    {g g' : D.Generator a b} {φ : D.DiscClass g g'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) g.1 g'.1 φ) :
    ∃ k : D.Surface → ℤ, (∀ s ∈ P, 0 ≤ k s) ∧
      (∀ s ∈ P, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a)
        (range ∘ D.curve b) s φ (k s)) ∧
      ∀ h : D.Generator a b, D.HasPositiveDiscsAt P h → (g = h ∨ g' = h) →
        (∃ z z', u z ≠ u z') → ∃ s ∈ P, 0 < k s := by
  have hex : ∀ s ∈ P, ∃ k : ℤ, 0 ≤ k ∧ HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ D.curve a) (range ∘ D.curve b) s φ k := fun s hs => by
    obtain ⟨k, hk0, hk, -⟩ := exists_nonneg_disc_multiplicity Δ hab
      Δ.isNearlySymmetricPathFor_complexStructurePath (w := fun _ : Fin 1 => s) (fun _ => hP s hs)
      hu
    exact ⟨k 0, hk0 0, hk 0⟩
  choose! k hk0 hk using hex
  refine ⟨k, hk0, hk, fun h hpos hor hne => ?_⟩
  obtain ⟨s, hs, n, hn, hsn⟩ := hpos g g' φ hor u hu hne
  exact ⟨s, hs, ((CLS.existsUnique_hasClassMultiplicity (D.notMem_circle (hP s hs) a)
    (D.notMem_circle (hP s hs) b) φ).unique (hk s hs) hsn).symm ▸ hn⟩

include hij hjl hil hT hadm hw hP hJ hF hFlim in
/-- **Compactness.**  Where the discs at the vertices are seen at the points and one triangle of
the complex structure avoids them, the triangles avoiding them of families tending to it are
eventually near it in its class. -/
theorem eventually_forall_eq_of_positiveDiscs (hpos₁ : D.HasPositiveDiscsAt P x)
    (hpos₂ : D.HasPositiveDiscsAt P y) (hpos₃ : D.HasPositiveDiscsAt P v)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)
    (huniq : {u | ∃ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) c} = {u₀})
    {U : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ n in atTop, ∀ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c, u ∈ U ∧ c = Quot.mk _ ⟨u₀, h₀⟩ := by
  by_contra hbad
  obtain ⟨σ, hσ, hσbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
  push Not at hσbad
  choose c hc u hu hbad' using hσbad
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hj := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hF₀ := (Δ.isTriangleFamily_complexStructure i j l).mono hT
  have hFσ := hFlim.comp hσ.tendsto_atTop
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_varying G hij hjl hil (J := fun n k => J (σ n) k)
    (J' := fun _ => complexStructurePath _) (fun n => hJ (σ n)) (fun n => hF (σ n)) hF₀ hFσ
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw x y v)
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil (fun n => hF (σ n))
    hF₀ hFσ G (fun n => hJ (σ n) 0) (fun n => hJ (σ n) 1) (fun n => hJ (σ n) 2) hj hj hj hu
    (fun n => D.isWFreeTriangle_of_zero fun m => hc n _ (hw (mem_range_self m))) he
    (fun n => hA n _ (hc n) _ (hu n))
  obtain ⟨φ, x', y', v', c₀, W, hφ, hW, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil hu
    (fun z hz => (hF₀.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    hj.1 hj.1 hj.1 he h₁ h₂ h₃
  have hoff : ∀ s ∈ P, ∀ a k, s ∉ range (D.curve a k) := fun s hs a => D.notMem_circle (hP s hs) a
  have hex := fun {g g' g''} (e : D.TriClass (i := i) (j := j) (l := l) g g' g'') {s : D.Surface}
    (hs : s ∈ P) => existsUnique_isTriangleMultiplicity (hoff s hs i) (hoff s hs j) (hoff s hs l) e
  -- a splice that leads to the given vertices is positive at one of the points
  let R : Bool → ∀ (g : D.Generator i j) (g' : D.Generator j l) (g'' : D.Generator i l),
      D.TriClass g g' g'' → Prop := fun b g g' g'' e =>
    (∀ s ∈ P, ∀ a, IsTriangleMultiplicity s e a → 0 ≤ a) ∧
      (g = x → g' = y → g'' = v → (∀ s ∈ P, IsTriangleMultiplicity s e 0) → b = false) ∧
      (b = false → W ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) e)
  have hstep : ∀ {b g g' g''} {e : D.TriClass (i := i) (j := j) (l := l) g g' g''} {h h' h''}
      {e' : D.TriClass (i := i) (j := j) (l := l) h h' h''} {k : D.Surface → ℤ},
      (∀ s ∈ P, 0 ≤ k s) →
      (g = x → g' = y → g'' = v → ∃ s ∈ P, 0 < k s) →
      (∀ s ∈ P, ∀ a, IsTriangleMultiplicity s e' a → IsTriangleMultiplicity s e (k s + a)) →
      R b h h' h'' e' → R true g g' g'' e := by
    intro b g g' g'' e h h' h'' e' k hk0 hk hmul hR'
    refine ⟨fun s hs a ha => ?_, fun hx hy hv hz => ?_, by simp⟩
    · obtain ⟨a', ha', -⟩ := hex e' hs
      rw [(hex e hs).unique ha (hmul s hs a' ha')]
      linarith [hR'.1 s hs a' ha', hk0 s hs]
    · obtain ⟨s, hs, hks⟩ := hk hx hy hv
      obtain ⟨a', ha', -⟩ := hex e' hs
      exact absurd ((hex e hs).unique (hz s hs) (hmul s hs a' ha'))
        (by linarith [hR'.1 s hs a' ha'])
  obtain ⟨b, e₁, he₁, hev, huni⟩ := hR R
    ⟨fun s hs a ha => (Δ.multiplicity_nonneg_of_triangle hF₀ hW (hP s hs) ha).1,
      fun _ _ _ _ => rfl, fun _ => hW⟩
    (fun b g g' h _ d e ⟨w, hw', hne⟩ hR' => by
      obtain ⟨k, hk0, hk, hpos⟩ := exists_disc_multiplicity_complexStructure Δ hP hij hw'
      exact hstep hk0 (fun hx _ _ => hpos x hpos₁ (Or.inl hx)
          (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) hne))
        (fun s hs a ha => isTriangleMultiplicity_spliceFirst (hoff s hs i) (hoff s hs j)
          (hoff s hs l) (hk s hs) ha) hR')
    (fun b g g' g'' _ d e ⟨w, hw', hne⟩ hR' => by
      obtain ⟨k, hk0, hk, hpos⟩ := exists_disc_multiplicity_complexStructure Δ hP hjl hw'
      exact hstep hk0 (fun _ hy _ => hpos y hpos₂ (Or.inl hy)
          (exists_apply_ne_apply (Or.inr hw'.2.choose.2.1) hne))
        (fun s hs a ha => isTriangleMultiplicity_spliceSecond (hoff s hs i) (hoff s hs j)
          (hoff s hs l) (hk s hs) ha) hR')
    (fun b g g' g'' _ d e ⟨w, hw', hne⟩ hR' => by
      obtain ⟨k, hk0, hk, hpos⟩ := exists_disc_multiplicity_complexStructure Δ hP hil hw'
      exact hstep hk0 (fun _ _ hv => hpos v hpos₃ (Or.inr hv)
          (exists_apply_ne_apply (Or.inl hw'.2.choose.1) hne))
        (fun s hs a ha => add_comm a (k s) ▸ isTriangleMultiplicity_spliceThird (hoff s hs i)
          (hoff s hs j) (hoff s hs l) ha (hk s hs)) hR')
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have hzero : ∀ s ∈ P, IsTriangleMultiplicity s e₁ 0 := hn₀ ▸ hc (φ n₀)
  have hb := he₁.2.1 rfl rfl rfl hzero
  obtain rfl : W = u₀ := huniq.le ⟨e₁, hzero, he₁.2.2 hb⟩
  obtain ⟨n, hn₁, hn₂⟩ := (hev.and ((huni hb).eventually hU)).exists
  exact hbad' (φ n) hn₂ (hn₁.trans (he₁.2.2 hb).choose_spec.1.symm)

include hij hjl hil hT hadm hw hP hJ hF hFlim in
/-- **One triangle at a product of immersed triangles**, for families of a corner size at least
one: the factors turn like triangles with straight sides, the discs at the vertices are seen at
the points, and only this triangle of the complex structure avoids them. -/
theorem eventually_ncard_immersedTriangle_of_cornerSize {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hJlim : Tendsto (fun n => J n 1) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    {h : Fin D.d → ℂ → D.Surface} {O : Fin D.d → Set ℂ}
    {χ : Fin D.d → ℂ → OpenPartialHomeomorph D.Surface ℂ} {w : Fin D.d → ℂ → ℂ}
    (hχ : ∀ k, IsImmersedChart (h k) (O k) (χ k))
    (hwc : ∀ k, ContinuousOn (w k) (closedBall 0 1))
    (hwO : ∀ k, MapsTo (w k) (closedBall 0 1) (O k))
    (hdisjw : Pairwise (onFun Disjoint fun k => (h k ∘ w k) '' closedBall 0 1))
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)
    (huw : ∀ z, u₀ z = SymmetricProductSpace.mk fun k => h k (w k z))
    (huniq : {u | ∃ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) c} = {u₀})
    (hpos₁ : D.HasPositiveDiscsAt P x) (hpos₂ : D.HasPositiveDiscsAt P y)
    (hpos₃ : D.HasPositiveDiscsAt P v) (πa πb πc : Equiv.Perm (Fin D.d))
    {σa σb σc : ℝ → Fin D.d → Circle} {La Lb Lc : ℝ → Fin D.d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      D.curve i (πa k) (σa t k) = h k (w k (Complex.exp (t * Complex.I))))
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      D.curve l (πc k) (σc t k) = h k (w k (Complex.exp (t * Complex.I))))
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      D.curve j (πb k) (σb t k) = h k (w k (Complex.exp (t * Complex.I))))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      ClassMaslov.turn (chartVelocity (χ k (w k (Complex.exp (t * Complex.I)))) (D.curve i (πa k)) (σa t k)) =
        Complex.exp ((2 * La t k : ℝ) * Complex.I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      ClassMaslov.turn (chartVelocity (χ k (w k (Complex.exp (t * Complex.I)))) (D.curve l (πc k)) (σc t k)) =
        Complex.exp ((2 * Lc t k : ℝ) * Complex.I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      ClassMaslov.turn (chartVelocity (χ k (w k (Complex.exp (t * Complex.I)))) (D.curve j (πb k)) (σb t k)) =
        Complex.exp ((2 * Lb t k : ℝ) * Complex.I))
    {mx my mv : Fin D.d → ℤ}
    (hmx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hmy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hmv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π)
    (hm : ∀ k, mv k = mx k + my k) :
    ∀ᶠ n in atTop, {u | ∃ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard = 1 := by
  have hindex : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (Quot.mk _ ⟨u₀, h₀⟩ : D.TriClass x y v) 0 :=
    isTriangleIndex_immersedTriangle (α := D.curve i) (β := D.curve j) (γ := D.curve l) hχ hwc
      hwO hdisjw huw h₀ (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) πa πb πc hσa hσc hσb hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm
  obtain ⟨c, hc, hmem₀⟩ : u₀ ∈ _ := huniq.superset rfl
  obtain ⟨h₁, rfl, -⟩ := id hmem₀
  -- the triangle of the regions is regular in a chart
  have hj := Δ.isNearlySymmetricPathFor_complexStructurePath
  let J₀ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) T :=
    ⟨fun _ => complexStructure (SymmetricProductSpace D.Surface D.d),
      (Δ.isTriangleFamily_complexStructure i j l).mono hT⟩
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hj hj hj (J := J₀) hmem₀
  obtain ⟨Φ', Ψ', V, W, ρ, r, hΦ, ξ, hξ⟩ :=
    Δ.hasTriangleCharts hij hjl hil hj hj hj hp' T J₀ x.1 y.1 v.1 u₀ hsm
  obtain ⟨M, γ, Z, hE⟩ := hΦ.exists_isEndReduction T
  have hco₀ := Δ.isPuncturedCoeff_family hij hjl J₀.2 hΦ hE
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J₀.1 z q (J₀.1 z q w) = -w := fun z hz =>
    (J₀.2.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hzeroξ := puncturedMap_eq_zero_of_section hΦ (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀.1)
    (c := 0) (fun z hz => hsq z (mem_puncturedTriangle_of_mem_ball hz)) hsm.2.1 hsm.2.2 hξ
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hco₀).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hFred := Δ.hasTriangleFredholm hij hjl hil hj hj hj hp hp' T J₀ x.1 y.1 v.1 u₀ hsm
    Φ' Ψ' V W ρ r hΦ ξ hξ
  have hInd := Δ.hasTriangleFredholmIndex hij hjl hil hj hj hj hp hp' T J₀ x.1 y.1 v.1 u₀ hsm h₀ 0
    hindex Φ' Ψ' V W ρ r hΦ ξ hξ
  rw [fderiv_comp_inr_eq_slice hd₀] at hFred hInd
  have hbij := bijective_fderiv_slice_productTriangle (α := D.curve i) (β := D.curve j)
    (γ := D.curve l) hp hp' hχ hwc hwO hdisjw (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) πa πb πc
    hσa hσc hσb hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm
    hΦ hco₀ huw hξ hzeroξ hFred hInd
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨U, hU, hev⟩ := Δ.exists_nhds_eventually_existsUnique_triangle hij hjl hil he hp hp' hJ
    hF (F₀ := J₀.1) hΦ hco₀ (fun n => Δ.isPuncturedCoeff_family hij hjl (hF n) hΦ hE)
    (fun r hr ε hε => (hE.eventually_coefficients_close_of_tendsto hΦ (J := F) (J₀ := J₀.1)
        (fun n x₀ => contDiffOn_coefficients_family (hF n).1 x₀)
        (fun x₀ => contDiffOn_coefficients_family J₀.2.1 x₀)
        (fun n z hz => ((hF n).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hsq
        (fun n => (hF n).2.2.1) J₀.2.2.2.1 (fun n => (hF n).2.2.2.1) J₀.2.2.2.2.1
        (fun n => (hF n).2.2.2.2) J₀.2.2.2.2.2 (fun n => (hJ n 1).1) hj.1 hFlim hJlim
        (0 : EuclideanSpace ℝ (Fin 0)) hr hε).mono fun n hn q hq w hw =>
          And.intro (hn q hq w hw).1 (And.intro (hn q hq w hw).2.2.1
            (And.intro (hn q hq w hw).2.1 (hn q hq w hw).2.2.2)))
    h₀ hξ hzeroξ hbij
  filter_upwards [hev, eventually_forall_eq_of_positiveDiscs Δ hij hjl hil hT hadm hw hP hJ hF
    hFlim hpos₁ hpos₂ hpos₃ h₀ huniq hU]
    with n ⟨u, hu', hone⟩ hnear
  refine Set.ncard_eq_one.2 ⟨u, Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, hc, fun μ =>
    ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) _).unique hμ hindex,
      fun hμ => hμ ▸ hindex⟩, hu'.2⟩, fun u' ⟨c', hc', _, hu''⟩ => ?_⟩⟩
  obtain ⟨hmem', rfl⟩ := hnear c' hc' u' hu''
  exact hone u' ⟨hmem', hu''⟩

include hij hjl hil hT hadm hw hP hJ hF hFlim in
/-- **One triangle at the regions**, for families of a corner size at least one. -/
theorem eventually_ncard_regionTriangle_of_cornerSize {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hJlim : Tendsto (fun n => J n 1) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    (τ : Equiv.Perm (Fin D.d)) {K E : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {χ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (D.curve i)) (D.curve i k) (D.curve j (τ k))
      (D.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hsecond : ∀ k, circleSet (D.curve j) ∩ K k ⊆ range (D.curve j (τ k)))
    (hthird : ∀ k, circleSet (D.curve l) ∩ K k ⊆ range (D.curve l (τ k)))
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    (hdense : (⋃ k, K k)ᶜ ⊆ closure P) (hPK : ∀ q ∈ P, ∀ k, q ∉ K k) :
    ∀ᶠ n in atTop, {u | ∃ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard = 1 := by
  have hoff : ∀ q ∈ P,
      q ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) ∪ circleSet (D.curve l) := by
    rintro q hq ((h | h) | h) <;> exact hP q hq (mem_iUnion.2 ⟨_, h⟩)
  obtain ⟨u₀, h₀, hu, -, -, huniq⟩ := HS.exists_translateTriangle (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) τ hR hdisj
    (fun k q hq h => h.imp (fun h => hsecond k ⟨h, hq⟩) fun h => hthird k ⟨h, hq⟩)
    hx hy hv hdense hoff hPK
  have hmem : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ K k := fun k z hz =>
    (hR k).region.inv_mapsTo hz
  have hKc : ∀ k, IsCompact (K k) := fun k => (hR k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).region.inv_continuousOn
  have hno := fun k => (hR k).hasNoDisc (B := circleSet (D.curve j))
    (C₀ := circleSet (D.curve l)) (subset_iUnion (fun m => range (D.curve i m)) k) (hsecond k)
    (hthird k) ((D.finite_inter hjl).subset (inter_subset_inter
      (subset_iUnion (fun m => range (D.curve j m)) _)
      (subset_iUnion (fun m => range (D.curve l m)) _)))
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (χ k).symm (χ k (Ψ k z)) = Ψ k z :=
    fun k z hz => (χ k).left_inv ((hR k).subset_source (hmem k z hz))
  have hχ : ∀ k, IsImmersedChart (χ k).symm (χ k).target (fun _ => χ k) := fun k =>
    isImmersedChart_of_mem_maximalAtlas (hR k).mem_maximalAtlas
  have hwc : ∀ k, ContinuousOn (fun z => χ k (Ψ k z)) (closedBall 0 1) := fun k =>
    (χ k).continuousOn.comp (hR k).region.inv_continuousOn
      fun z hz => (hR k).subset_source (hmem k z hz)
  have hwO : ∀ k, MapsTo (fun z => χ k (Ψ k z)) (closedBall 0 1) (χ k).target := fun k z hz =>
    (χ k).map_source ((hR k).subset_source (hmem k z hz))
  have hdisjw : Pairwise (onFun Disjoint fun k =>
      ((χ k).symm ∘ fun z => χ k (Ψ k z)) '' closedBall 0 1) := fun k k' hkk =>
    (hdisj hkk).mono
      (image_subset_iff.2 fun z hz => (congrArg (· ∈ K k) (hback k z hz)).mpr (hmem k z hz))
      (image_subset_iff.2 fun z hz => (congrArg (· ∈ K k') (hback k' z hz)).mpr (hmem k' z hz))
  have huw : ∀ z, u₀ z = SymmetricProductSpace.mk fun k => (χ k).symm (χ k (Ψ k z)) := fun z =>
    (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm))
  have hcirc : ∀ (k : Fin D.d) (t : ℝ), Ψ k (Complex.exp (t * Complex.I)) =
      (χ k).symm (χ k (Ψ k (Complex.exp (t * Complex.I)))) := fun k t =>
    (hback k _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le)).symm
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hR k).directions
  have hoff₂ : ∀ {a b : Fin N}, ∀ q ∈ P, q ∉ circleSet (D.curve a) ∪ circleSet (D.curve b) := by
    rintro a b q hq (h | h) <;> exact hP q hq (mem_iUnion.2 ⟨_, h⟩)
  exact eventually_ncard_immersedTriangle_of_cornerSize Δ hij hjl hil hT hadm hw hP hJ hF hFlim hp
    hp' hJlim hχ hwc hwO hdisjw h₀ huw huniq
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense hoff₂
      (fun k => hmem k _ (by simp)) hx fun k => (hno k).1)
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense hoff₂
      (fun k => hmem k _ (by simp)) hy fun k => (hno k).2.1)
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense hoff₂
      (fun k => hmem k _ (by simp)) hv fun k => (hno k).2.2) 1 τ τ
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (e1 k t ht).trans (hcirc k t)) (fun t ht k => (e2 k t ht).trans (hcirc k t))
    (fun t ht k => (e3 k t ht).trans (hcirc k t)) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k)
    (fun k => by simpa using e12 k) fun _ => rfl

end FloerTheory.BorderedUniqueness

end
