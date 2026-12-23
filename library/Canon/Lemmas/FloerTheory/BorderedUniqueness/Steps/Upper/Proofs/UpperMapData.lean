/-
Lemmas only: data and chain maps for the map of a half step.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.GluedTripleData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PathSequences
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.TriangleSequence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperTuples

/-!
# Data and chain maps for a half step

A family over the triangle on the right scales to a family of the glued triple for data inside any
two given ones.  Regular paths near the vertices of such a family extend to families near it whose
triangles through a cycle are a chain map, with any property that holds along all sequences of
families tending to it.  The tuples chosen near the points of a left generator determine it.

## Main results

* `FloerTheory.BorderedUniqueness.exists_gluedTripleData`: the data.
* `FloerTheory.BorderedUniqueness.exists_open_chainMaps`: the chain maps.
* `FloerTheory.BorderedUniqueness.generator_eq_of_mk_eq`: the left generator of a tuple.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve topPoint topPoint_mem)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FarFloer.Signs (HasWaveRegion)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **Chain maps near a family.**  Regular paths near those of the outer pairs extend to families
whose triangles through a cycle are a chain map, with a property that holds along all sequences
of families tending to the given one. -/
theorem exists_open_chainMaps {N : FarFloer.Based.MultiDiagram 3} (Δ : MultiAnalyticData N)
    (hadm : N.IsAdmissible)
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {T : ℝ} (hT : 1 ≤ T)
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hF₀ : IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F₀)
    (E : AnalyticData (N.pair 0 1 (by decide))) (E' : AnalyticData (N.pair 0 2 (by decide)))
    (hE : Δ.nearDiagonal ⊆ E.nearDiagonal) (hE' : Δ.nearDiagonal ⊆ E'.nearDiagonal)
    (hPE : E.IsPath (P 0)) (hPE' : E'.IsPath (P 2)) (θ : N.Generator 1 2)
    (hθ : ∀ ON ∈ 𝓝 (P 1), ∃ K ∈ ON, (Δ.pairData 1 2 (by decide)).IsPath K ∧
      IsRegularBothWays (N.pair 1 2 (by decide)) K ∧
      (N.pair 1 2 (by decide)).hatDifferential K (Finsupp.single θ 1) = 0)
    {Φ : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) → Prop}
    (hΦ : ∀ (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
        (SymmetricProductSpace N.Surface N.d))
      (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ n, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n)) →
      Tendsto F atTop (𝓝 F₀) → Tendsto (fun n => J n 1) atTop (𝓝 (P 1)) →
      ∀ᶠ n in atTop, Φ (F n))
    [Fintype (N.Generator 0 1)] [Fintype (N.Generator 0 2)] :
    ∃ OP, IsOpen OP ∧ P 0 ∈ OP ∧ ∃ OP', IsOpen OP' ∧ P 2 ∈ OP' ∧
      ∀ J₀ ∈ OP, ∀ J₂ ∈ OP', E.IsPath J₀ → E'.IsPath J₂ →
        IsRegularBothWays (N.pair 0 1 (by decide)) J₀ →
        IsRegularBothWays (N.pair 0 2 (by decide)) J₂ →
        ∃ (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
            (SymmetricProductSpace N.Surface N.d)) (F : N.FamilyOn),
          IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
            Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T F ∧ Φ F ∧
          hatMatrix (N.pair 0 1 (by decide)) J₀ * triangleMatrix (i := 0) F θ =
            triangleMatrix (i := 0) F θ * hatMatrix (N.pair 0 2 (by decide)) J₂ := by
  refine exists_open_forall_of_seq Δ E E' hE hE' (hP 0) (hP 2) (hP 1) hPE hPE'
    (R₁ := IsRegularBothWays (N.pair 0 1 (by decide)))
    (R₂ := IsRegularBothWays (N.pair 0 2 (by decide)))
    (R := fun K => IsRegularBothWays (N.pair 1 2 (by decide)) K ∧
      (N.pair 1 2 (by decide)).hatDifferential K (Finsupp.single θ 1) = 0)
    hθ fun s s' K hs hs' hK hsQ hs'Q hKQ hr hr' hKR => ?_
  have hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![s n, K n, s' n] k) := fun n k => by
    fin_cases k
    exacts [hs n, hK n, hs' n]
  have hlim : ∀ k, Tendsto (fun n => ![s n, K n, s' n] k) atTop (𝓝 (P k)) := fun k => by
    fin_cases k
    exacts [hsQ, hKQ, hs'Q]
  obtain ⟨F, hF, hev⟩ := exists_seq_hatMatrix_mul_triangleMatrix Δ hadm hP hT hF₀ hJ hlim
    hr (fun n => (hKR n).1) hr' θ fun n => (hKR n).2
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn⟩ := (hΦ (fun n => ![s (n + n₁), K (n + n₁), s' (n + n₁)]) (fun n => F (n + n₁))
    (fun n => hJ _) (fun n => (hn₁ _ (n₁.le_add_left n)).1) (hF.comp (tendsto_add_atTop_nat n₁))
    ((hlim 1).comp (tendsto_add_atTop_nat n₁))).exists
  obtain ⟨h₁, h₂⟩ := hn₁ _ (n₁.le_add_left n)
  exact ⟨n + n₁, ![s (n + n₁), K (n + n₁), s' (n + n₁)], F (n + n₁), h₁, hn, h₂⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Data of the glued triple.**  A family of the right pieces scales to one of the glued triple
for data inside two given ones with the same marks. -/
theorem exists_gluedTripleData {b c : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    {hb : IsDiagramFamily (gluedBased L H) b} {hc : IsDiagramFamily (gluedBased L H) c}
    {hab : CurveFamily.Crosses (gluedBased L H).lower b}
    {hbc : CurveFamily.Crosses (S := (gluedBased L H).Surface) b c}
    {hac : CurveFamily.Crosses (gluedBased L H).lower c}
    {h3 : circleSet (gluedBased L H).lower ∩ circleSet b ∩ circleSet c = ∅}
    {M : Set (GluedSurface L H)} (hM : M.Finite) (hw : gluedBasepoint L H ∈ M)
    (hoff : Disjoint M (circleSet (lowerCircle L H) ∪ circleSet b ∪ circleSet c))
    (hmeet : ∀ p ∉ ⋃ j, ⋃ k, range ((withTriple (isDiagramFamily_lower (gluedBased L H)) hb hc hab
        hbc hac h3).curve j k),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ k, range ((withTriple
        (isDiagramFamily_lower (gluedBased L H)) hb hc hab hbc hac h3).curve j k))ᶜ p)
    {V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus)} (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V)
    (hVM : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : (gluedBased L H).Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : (gluedBased L H).Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k))
    (hPK : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ p ∈ points z, p ∉ rightCore L H) →
      ∀ v : Fin H.genus → ℂ, P k s z v = Complex.I • v)
    {T : ℝ} {a₁ a₂ a₃ : Fin H.genus → Set (gluedBased L H).Surface}
    {KR : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hKR : IsTriangleFamily (S := (gluedBased L H).Surface) a₁ a₂ a₃ M V g (P 0) (P 1) (P 2) T KR)
    (hKRK : ∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (gluedBased L H).Surface H.genus,
      (∃ p ∈ points y, p ∉ rightCore L H) → ∀ v : Fin H.genus → ℂ, KR z y v = Complex.I • v)
    {χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hV₁o : IsOpen V₁)
    (hV₁ : SymmetricProductSpace.mk ''
      {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V₁)
    (hV₁C : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁)
    (hV₁M : ∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) (hχ0 : ∀ x ∈ V₁, χ x = 0)
    (E : AnalyticData (FarFloer.Based.Isotopy.withCircles
      (isDiagramFamily_lower (gluedBased L H)) hb hab))
    (E' : AnalyticData (FarFloer.Based.Isotopy.withCircles
      (isDiagramFamily_lower (gluedBased L H)) hc hac))
    (hE : E.marked = M) (hE' : E'.marked = M) :
    let Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun k =>
      blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ (P k)
    let F : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun z =>
      blockMap (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ (KR z)
    ∃ Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower (gluedBased L H)) hb hc hab hbc hac
        h3),
      Δ.marked = M ∧ Δ.nearDiagonal ⊆ E.nearDiagonal ∧ Δ.nearDiagonal ⊆ E'.nearDiagonal ∧
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Q k)) ∧
      IsTriangleFamily
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hb hc hab hbc hac h3).curve 0)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hb hc hab hbc hac h3).curve 1)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hb hc hab hbc hac h3).curve 2)
        Δ.marked Δ.nearDiagonal Δ.metric (Q 0) (Q 1) (Q 2) T F := by
  obtain ⟨-, -, hEo, hEd, hEM, -⟩ := E.isData
  obtain ⟨-, -, hEo', hEd', hEM', -⟩ := E'.isData
  exact exists_gluedTripleData_of_families hM hw
    (circleSet_comp (lowerCircle L H) (lowerIndex L H) ▸ hoff) hmeet hVo hV hVM hg hP hPK hKR hKRK
    hχ hχI hV₁o hV₁ hV₁C hV₁M hχ0 hEo hEo' hEd hEd' (hE ▸ hEM) (hE' ▸ hEM')

/-- The tuples near the points of two left generators, in disjoint sets, are equal only if the
generators are. -/
theorem generator_eq_of_mk_eq {U : L.Surface → Set (GluedSurface L H)}
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U)) {x x' : L.Generator}
    {ps ps' : Fin L.genus → L.Surface} (hps : range ps = x.1) (hps' : range ps' = x'.1)
    {t t' : Fin L.genus → GluedSurface L H} (ht : ∀ l, t l ∈ U (ps l))
    (ht' : ∀ l, t' l ∈ U (ps' l))
    (he : SymmetricProductSpace.mk t = SymmetricProductSpace.mk t') : x = x' := by
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff t t').1 he
  have key : ∀ l, ps' l = ps (π l) := fun l => by
    by_contra hne
    have hc' := x'.2.1 (hps' ▸ mem_range_self l)
    have hc := x.2.1 (hps ▸ mem_range_self (π l))
    exact disjoint_left.1 (hUd ⟨hc'.1.1, hc'.2⟩ ⟨hc.1.1, hc.2⟩ hne) (ht' l) (by
        have := congrFun hπ l
        simp only [comp_apply] at this
        exact this ▸ ht (π l))
  refine Subtype.ext ?_
  rw [← hps, ← hps', show ps' = ps ∘ π from funext key, π.surjective.range_comp]

/-- The tuples at the vertices of short shifts lie on the tori of their circles. -/
theorem mk_mem_torus_of_hasWaveRegion {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H} {i : Fin 2}
    {ε v v' : ℝ} {σ : Equiv.Perm (Fin L.genus)} {xs ys : Fin L.genus → GluedSurface L H}
    (hreg : ∀ l, HasWaveRegion GB (leftLower L H i) ε (v, 0) (v', 0) l (σ l) (xs l) (ys l)) :
    SymmetricProductSpace.mk xs ∈
        torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) ∧
      SymmetricProductSpace.mk ys ∈
        torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v', 0)) := by
  refine ⟨⟨⟨xs, fun l => (mem_circleSets_of_hasWaveRegion (hreg l)).1.1, rfl⟩, ?_⟩,
    ⟨ys, fun l => (mem_circleSets_of_hasWaveRegion (hreg l)).2.1, rfl⟩, ?_⟩
  · exact torus_comp_perm (range ∘ bandCurve GB (v, 0)) σ ▸
      ⟨xs, fun l => (mem_circleSets_of_hasWaveRegion (hreg l)).1.2, rfl⟩
  · exact torus_comp_perm (range ∘ bandCurve GB (v', 0)) σ ▸
      ⟨ys, fun l => (mem_circleSets_of_hasWaveRegion (hreg l)).2.2, rfl⟩

/-- The tops of waves with a middle tuple are on the tori of pushed families. -/
theorem mk_sumElim_mem_torus_pushedWith {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) (v v' : ℝ) {a a' : Fin H.genus → Circle → GluedSurface L H}
    {θt : Fin H.genus → GluedSurface L H}
    (hθt : SymmetricProductSpace.mk θt ∈ torus (range ∘ a) ∩ torus (range ∘ a')) :
    SymmetricProductSpace.mk
        (fun k => Sum.elim (topPoint GB (v, 0) (v', 0)) θt (upperIndex L H k)) ∈
      torus (range ∘ pushedWith L H GB v a) ∩ torus (range ∘ pushedWith L H GB v' a') := by
  classical
  have key : ∀ {u : ℝ} {c : Fin H.genus → Circle → GluedSurface L H},
      (∀ l, topPoint GB (v, 0) (v', 0) l ∈ range (bandCurve GB (u, 0) l)) →
      SymmetricProductSpace.mk θt ∈ torus (range ∘ c) →
      SymmetricProductSpace.mk
          (fun k => Sum.elim (topPoint GB (v, 0) (v', 0)) θt (upperIndex L H k)) ∈
        torus (range ∘ pushedWith L H GB u c) := fun {u c} htop hc => by
    obtain ⟨r, hr, hre⟩ := hc
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r θt).1 hre
    refine ⟨fun k => Sum.elim (topPoint GB (v, 0) (v', 0)) r (upperIndex L H k), fun k => ?_,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨((upperIndex L H).trans
        ((Equiv.refl _).sumCongr π)).trans (upperIndex L H).symm, funext fun k => ?_⟩⟩
    · show Sum.elim (topPoint GB (v, 0) (v', 0)) r (upperIndex L H k) ∈
        range (Sum.elim (bandCurve GB (u, 0)) c (upperIndex L H k))
      rcases upperIndex L H k with l | j
      exacts [htop l, hr j]
    · show _ = Sum.elim (topPoint GB (v, 0) (v', 0)) r (upperIndex L H
        ((upperIndex L H).symm (((Equiv.refl _).sumCongr π) (upperIndex L H k))))
      rw [Equiv.apply_symm_apply]
      rcases upperIndex L H k with l | j
      · rfl
      · exact congrFun hπ j
  exact ⟨key (fun l => (topPoint_mem hGL.bands (v, 0) (v', 0) l).1) hθt.1,
    key (fun l => (topPoint_mem hGL.bands (v, 0) (v', 0) l).2) hθt.2⟩

end FloerTheory.BorderedUniqueness

end
