/-
The triangles of families near a split one keep to the left classes of index at most theirs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.LeftClasses

/-!
# Exclusion near a split family

Suppose that at a family `F₀` every triangle avoiding the points `w`, and at its paths every
non-constant disc avoiding them, has a left class with related ends, and that from the related
starts no left class of index at most zero, zero at the test points among `w`, has multiplicities
at the test points that are non-negative and not all zero on a set `Z` of them.  Then along
families tending to `F₀` the triangles of index zero avoiding `w` from these starts eventually
have multiplicity zero at the test points in `Z`: a limit is a chain of such pieces, whose left
classes splice to one from the start of index at most zero.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_forall_multiplicity_eq_zero`: the exclusion.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.FamilySpace (Family)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N N' : ℕ} {D : MultiDiagram N} {DL : MultiDiagram N'} {K : ℕ} (Δ : MultiAnalyticData D)
  {i j l : Fin N} {i' j' l' : Fin N'} {m : ℕ} {w : Fin m → D.Surface} {pD : Fin K → D.Surface}
  {pL : Fin K → DL.Surface} {Z : Set (Fin K)}
  {r₁ : D.Generator i j → DL.Generator i' j' → Prop}
  {r₂ : D.Generator j l → DL.Generator j' l' → Prop}
  {r₃ : D.Generator i l → DL.Generator i' l' → Prop}
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {Start : D.Generator i j → D.Generator j l → Prop}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hij' : i' ≠ j') (hjl' : j' ≠ l') (hil' : i' ≠ l')
  (hadm : D.IsAdmissible) (hw : ∀ o, w o ∉ ⋃ a, familySet D.curve a)
  (hbase : range D.w ⊆ range w) (hpD : ∀ o, pD o ∉ ⋃ a, familySet D.curve a)
  (hpL : ∀ o, pL o ∉ ⋃ a, familySet DL.curve a)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
  (hd₁ : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g') (gL : DL.Generator i' j'), r₁ g gL →
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ (g'L : DL.Generator i' j') (χ : DL.DiscClass gL g'L), r₁ g' g'L ∧ IsLeftDisc pD pL φ χ)
  (hd₂ : ∀ (g g' : D.Generator j l) (φ : D.DiscClass g g') (gL : DL.Generator j' l'), r₂ g gL →
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ (g'L : DL.Generator j' l') (χ : DL.DiscClass gL g'L), r₂ g' g'L ∧ IsLeftDisc pD pL φ χ)
  (hd₃ : ∀ (g g' : D.Generator i l) (φ : D.DiscClass g g') (gL : DL.Generator i' l'), r₃ g gL →
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 2) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ (g'L : DL.Generator i' l') (χ : DL.DiscClass gL g'L), r₃ g' g'L ∧ IsLeftDisc pD pL φ χ)
  (hmain : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (c : D.TriClass x y v) (xL : DL.Generator i' j') (yL : DL.Generator j' l'),
    r₁ x xL → r₂ y yL → IsWFreeTriangle w c →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c,
      ∃ (vL : DL.Generator i' l') (χ : DL.TriClass xL yL vL),
        r₃ v vL ∧ IsLeftTriangle pD pL c χ)
  (hfinal : ∀ (x : D.Generator i j) (y : D.Generator j l), Start x y →
    ∃ (xL : DL.Generator i' j') (yL : DL.Generator j' l'), r₁ x xL ∧ r₂ y yL ∧
      ∀ (vL : DL.Generator i' l') (χ : DL.TriClass xL yL vL) (ν : ℤ),
        IsTriangleIndex (range ∘ DL.curve i') (range ∘ DL.curve j') (range ∘ DL.curve l') χ ν →
        ν ≤ 0 → (∀ o n, IsTriangleMultiplicity (pL o) χ n → 0 ≤ n) →
        (∀ o, pD o ∈ range w → IsTriangleMultiplicity (pL o) χ 0) →
          ∀ o ∈ Z, IsTriangleMultiplicity (pL o) χ 0)
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
  (hFlim : Tendsto F atTop (𝓝 F₀))

include hij hjl hil hij' hjl' hil' hadm hw hbase hpD hpL hP₀ hF₀ hd₁ hd₂ hd₃ hmain hfinal hJ hF
  hFlim in
/-- **Exclusion.**  Along families tending to `F₀`, eventually the triangles of classes of index
zero avoiding the points from a start in the set have multiplicity zero at the test points in
`Z`. -/
theorem eventually_forall_multiplicity_eq_zero :
    ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y v), Start x y → IsWFreeTriangle w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Nonempty →
        ∀ o ∈ Z, IsTriangleMultiplicity (pD o) c 0 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v => ?_
  rcases em (Start x y) with hs | hs
  swap
  · exact Eventually.of_forall fun _ _ h => absurd h hs
  by_contra hev
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hev)
  simp only [Classical.not_forall] at hbad
  choose c hc using hbad
  choose _ hfree hind hne hnz using hc
  choose u hu using hne
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hoff : ∀ (o : Fin m) (a : Fin N), ∀ k, w o ∉ range (D.curve a k) :=
    fun o a => D.notMem_circle (hw o) a
  have hzero : ∀ n, ∀ q ∈ range w, IsTriangleMultiplicity q (c n) 0 := by
    rintro n _ ⟨o, rfl⟩
    exact (hfree n o 0).2 rfl
  have hfreeD : ∀ n, IsWFreeTriangle D.w (c n) := fun n =>
    D.isWFreeTriangle_of_zero fun o => hzero n _ (hbase (mem_range_self o))
  have hlimσ := hFlim.comp hσ.tendsto_atTop
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_varying G hij hjl hil (J := fun n k => J (σ n) k)
    (J' := fun k => P₀ k) (fun n k => hJ (σ n) k) (fun n => hF (σ n)) hF₀ hlimσ
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hbase x y v)
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil
    (fun n => hF (σ n)) hF₀ hlimσ G (fun n => hJ (σ n) 0) (fun n => hJ (σ n) 1)
    (fun n => hJ (σ n) 2) (hP₀ 0) (hP₀ 1) (hP₀ 2) hu hfreeD he
    (fun n => hA n _ (hzero n) _ (hu n))
  obtain ⟨φ, x', y', v', c₀, U, -, hU, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil hu
    (fun z hz => (hF₀.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    (hP₀ 0).1 (hP₀ 1).1 (hP₀ 2).1 he h₁ h₂ h₃
  have hexw := fun {a b d} (e : D.TriClass (i := i) (j := j) (l := l) a b d) (o : Fin m) =>
    existsUnique_isTriangleMultiplicity (hoff o i) (hoff o j) (hoff o l) e
  let R : Bool → ∀ (g : D.Generator i j) (g' : D.Generator j l) (g'' : D.Generator i l),
      D.TriClass g g' g'' → Prop := fun _ g g' g'' e =>
    (∀ o a, IsTriangleMultiplicity (w o) e a → 0 ≤ a) ∧
      (IsWFreeTriangle w e → ∀ gL g'L, r₁ g gL → r₂ g' g'L →
        ∃ (g''L : DL.Generator i' l') (χ : DL.TriClass gL g'L g''L),
          r₃ g'' g''L ∧ IsLeftTriangle pD pL e χ)
  -- a splice adds non-negative multiplicities at the points
  have hstep : ∀ {g g' g''} {e : D.TriClass (i := i) (j := j) (l := l) g g' g''} {h h' h''}
      {e' : D.TriClass (i := i) (j := j) (l := l) h h' h''} (k : Fin m → ℤ), (∀ o, 0 ≤ k o) →
      (∀ o a, IsTriangleMultiplicity (w o) e' a → IsTriangleMultiplicity (w o) e (k o + a)) →
      (∀ o a, IsTriangleMultiplicity (w o) e' a → 0 ≤ a) →
      (∀ o a, IsTriangleMultiplicity (w o) e a → 0 ≤ a) ∧
        (IsWFreeTriangle w e → (∀ o, k o = 0) ∧ IsWFreeTriangle w e') := by
    intro g g' g'' e h h' h'' e' k hk0 hmul hR'
    refine ⟨fun o a ha => ?_, fun hf => ?_⟩
    · obtain ⟨a', ha', -⟩ := hexw e' o
      rw [(hexw e o).unique ha (hmul o a' ha')]
      linarith [hR' o a' ha', hk0 o]
    have hz : ∀ o, k o = 0 ∧ IsTriangleMultiplicity (w o) e' 0 := fun o => by
      obtain ⟨a', ha', -⟩ := hexw e' o
      have h0 := (hf o _).1 (hmul o a' ha')
      have h1 := hR' o a' ha'
      have h2 := hk0 o
      exact ⟨by omega, (show a' = 0 by omega) ▸ ha'⟩
    exact ⟨fun o => (hz o).1, fun o n =>
      ⟨fun hn => (hexw e' o).unique hn (hz o).2, fun hn => hn ▸ (hz o).2⟩⟩
  obtain ⟨b, e₁, he₁, hev₁, -⟩ := hR R
    ⟨fun o a ha => (Δ.multiplicity_nonneg_of_triangle hF₀ hU (hw o) ha).1,
      fun hf gL g'L h h' => hmain _ _ _ c₀ gL g'L h h' hf U hU⟩
    (fun b g g' h h' d e' hd hR' => by
      obtain ⟨u', hu', hne'⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hij (hP₀ 0) hw hu'
      obtain ⟨hnn, hz⟩ := hstep k hk0 (fun o a ha =>
          isTriangleMultiplicity_spliceFirst (hoff o i) (hoff o j) (hoff o l) (hk o) ha) hR'.1
      refine ⟨hnn, fun hf gL g'L hg hg' => ?_⟩
      obtain ⟨hk', hf'⟩ := hz hf
      obtain ⟨g₁, χd, hg₁, hχd⟩ := hd₁ _ _ d gL hg (hkf hk') u' hu'
        (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne')
      obtain ⟨g₃, χ, hg₃, hχ⟩ := hR'.2 hf' g₁ g'L hg₁ hg'
      exact ⟨g₃, spliceFirst χd χ, hg₃,
        isLeftTriangle_spliceFirst hij hjl hil hij' hjl' hil' hpD hpL hχd hχ⟩)
    (fun b g g' g'' h d e' hd hR' => by
      obtain ⟨u', hu', hne'⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hjl (hP₀ 1) hw hu'
      obtain ⟨hnn, hz⟩ := hstep k hk0 (fun o a ha =>
          isTriangleMultiplicity_spliceSecond (hoff o i) (hoff o j) (hoff o l) (hk o) ha) hR'.1
      refine ⟨hnn, fun hf gL g'L hg hg' => ?_⟩
      obtain ⟨hk', hf'⟩ := hz hf
      obtain ⟨g₁, χd, hg₁, hχd⟩ := hd₂ _ _ d g'L hg' (hkf hk') u' hu'
        (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne')
      obtain ⟨g₃, χ, hg₃, hχ⟩ := hR'.2 hf' gL g₁ hg hg₁
      exact ⟨g₃, spliceSecond χd χ, hg₃,
        isLeftTriangle_spliceSecond hij hjl hil hij' hjl' hil' hpD hpL hχd hχ⟩)
    (fun b g g' g'' h d e' hd hR' => by
      obtain ⟨u', hu', hne'⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hil (hP₀ 2) hw hu'
      obtain ⟨hnn, hz⟩ := hstep k hk0 (fun o a ha => add_comm a (k o) ▸
          isTriangleMultiplicity_spliceThird (hoff o i) (hoff o j) (hoff o l) ha (hk o)) hR'.1
      refine ⟨hnn, fun hf gL g'L hg hg' => ?_⟩
      obtain ⟨hk', hf'⟩ := hz hf
      obtain ⟨g₁, χ, hg₁, hχ⟩ := hR'.2 hf' gL g'L hg hg'
      obtain ⟨g₃, χd, hg₃, hχd⟩ := hd₃ _ _ d g₁ hg₁ (hkf hk') u' hu'
        (exists_apply_ne_apply (Or.inl hu'.2.choose.1) hne')
      exact ⟨g₃, spliceThird χ χd, hg₃,
        isLeftTriangle_spliceThird hij hjl hil hij' hjl' hil' hpD hpL hχd hχ⟩)
  obtain ⟨n₀, hn₀⟩ := hev₁.exists
  obtain ⟨xL, yL, hx, hy, hfin⟩ := hfinal x y hs
  subst hn₀
  obtain ⟨vL, χ, -, hχ⟩ := he₁.2 (hfree (φ n₀)) xL yL hx hy
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (DL.isCurveFamily_curve i')
    (DL.isCurveFamily_curve j') (DL.isCurveFamily_curve l') (DL.transverse i' j' hij')
    (DL.transverse j' l' hjl') (DL.transverse i' l' hil') χ
  obtain ⟨o, hoZ, ho⟩ := hnz (φ n₀)
  refine ho ?_
  have hexD := fun o => existsUnique_isTriangleMultiplicity (D.notMem_circle (hpD o) i)
    (D.notMem_circle (hpD o) j) (D.notMem_circle (hpD o) l) (c (φ n₀))
  have hexL := fun o => existsUnique_isTriangleMultiplicity (DL.notMem_circle (hpL o) i')
    (DL.notMem_circle (hpL o) j') (DL.notMem_circle (hpL o) l') χ
  have hpos : ∀ o a, IsTriangleMultiplicity (pL o) χ a → 0 ≤ a := fun o a ha => by
    obtain ⟨a', ha', -⟩ := hexD o
    rw [(hexL o).unique ha (hχ.1 o a' ha')]
    exact (Δ.multiplicity_nonneg_of_triangle (hF _) (hu (φ n₀)) (hpD o) ha').1
  have hfix : ∀ o, pD o ∈ range w → IsTriangleMultiplicity (pL o) χ 0 := fun o ho =>
    hχ.1 o 0 (hzero (φ n₀) _ ho)
  obtain ⟨a', ha', -⟩ := hexD o
  exact (hexL o).unique (hχ.1 o a' ha')
    (hfin vL χ ν hν (hχ.2 0 ν (hind (φ n₀)) hν) hpos hfix o hoZ) ▸ ha'

end FloerTheory.BorderedUniqueness

end
