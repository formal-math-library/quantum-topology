/-
Lemmas only: the map of a half step.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.RestrictedFamilies
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.LeftPairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.LeftRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.LeftTests
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.MiddleDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedTuples
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.RigidTests
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SwitchDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SwitchTriangles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperEntries
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperMapData

/-!
# The map of a half step

Between pushed families over two nodes, one of which is not pushed, the triangles through the top
give the map of a half step: at regular paths near the split ones they are a chain map, with no
entry into the numbered pairs from elsewhere when the domains of triangles into them say so, and on
the pairs over one left generator they are as many as those of the capped piece.

## Main results

* `FloerTheory.BorderedUniqueness.exists_upperMap`: the map.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve topPoint)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Crossing families of at least one circle differ. -/
private theorem ne_of_crosses {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} (hd : 0 < d) {c c' : Fin d → Circle → S} (h : CurveFamily.Crosses c c') : c ≠ c' := by
  rintro rfl
  refine h ⟨0, hd⟩ ⟨0, hd⟩ 1 1 rfl ?_
  simp [Complex.mul_im]
  ring

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A matrix between the right generators from numbers at the common arcs. -/
private theorem exists_entryMatrix {Qw : Set (GluedSurface L H)}
    {a a' : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw a)
    (h' : IsRightNode L H Qw a') {A : Type} (eL : A → L.Generator)
    (c : Fin 2 → MatchedGenerator L h.diagram eL → MatchedGenerator L h'.diagram eL → ZMod 2) :
    ∃ G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h'.diagram eL) (ZMod 2),
      IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h'.diagram) G ∧
      ∀ i y y', i ∈ h.diagram.occupied y.1 → i ∈ h'.diagram.occupied y'.1 → G y y' = c i y y' := by
  classical
  refine ⟨fun y y' => ∑ i, if i ∈ h.diagram.occupied y.1 ∧ i ∈ h'.diagram.occupied y'.1 then
    c i y y' else 0, fun y y' hne => Finset.sum_eq_zero fun i _ => if_neg fun hi => hne ?_,
    fun i y y' hi hi' => ?_⟩
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y.1)
    obtain ⟨j', hj'⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y'.1)
    have he : h.diagram.occupied y.1 = h'.diagram.occupied y'.1 := by
      have e₁ : i = j := Finset.mem_singleton.1 (hj ▸ hi.1)
      have e₂ : i = j' := Finset.mem_singleton.1 (hj' ▸ hi.2)
      rw [hj, hj', ← e₁, ← e₂]
    simp only [matchedIdem, rightIdem, he]
  · refine (Finset.sum_eq_single i (fun j _ hj => if_neg fun hj' => hj ?_)
      (fun hn => absurd (Finset.mem_univ i) hn)).trans (if_pos ⟨hi, hi'⟩)
    exact Finset.card_le_one.1 (CurveArcs.card_occupied y.1).le _ hj'.1 _ hi

/-- The points of a tuple of the circles of a node are in the right core. -/
private theorem points_subset_rightCore {Qw : Set (GluedSurface L H)}
    {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw c)
    {z : SymmetricProductSpace (gluedBased L H).Surface H.genus} (hz : z ∈ torus (range ∘ c))
    (r : GluedSurface L H) (hr : r ∈ points z) : r ∈ rightCore L H := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
  exact range_subset_rightCore h k (ht k)

/-- The points of a tuple of the pushed left circles are inside the left core. -/
private theorem points_subset_interior_leftCore {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {v : ℝ} (hv : |v| < 1 / 2)
    {z : SymmetricProductSpace (gluedBased L H).Surface L.genus}
    (hz : z ∈ torus (range ∘ bandCurve GB (v, 0))) (r : GluedSurface L H) (hr : r ∈ points z) :
    r ∈ interior (leftCore L H) := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
  exact range_bandCurve_subset_interior hGL hv k (ht k)

/-- The two sides of the numbered pairs of a pushed family. -/
private theorem exists_rightTuples {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {Qw : Set (GluedSurface L H)}
    {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw c) {v : ℝ}
    (hv : |v| < 1 / 2) {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v c)}
    {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v c)}
    (hn : H.genus + L.genus = (gluedBased L H).d) {U : L.Surface → Set (GluedSurface L H)}
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H))
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U))
    (hsub : ∀ i : Fin 2, (∀ p ∈ L.alphaSet ∩ L.betaSet, (circleSet (leftLower L H i) ∩
        circleSet (bandCurve GB (v, 0)) ∩ U p).Subsingleton) ∧
      ∀ z ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)),
        ∃ x : L.Generator, Fin.rev i ∈ L.occupied x ∧ ∀ t, SymmetricProductSpace.mk t = z →
          (∀ p ∈ x.1, ∃! k, t k ∈ U p) ∧ ∀ k, ∃ p ∈ x.1, t k ∈ U p)
    {A : Type} {eL : A → L.Generator}
    (eA : {p : A × MatchedGenerator L h.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
    (hp : ∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) (ι : A → Fin 2)
    (hocc : ∀ a₀ i, Fin.rev i ∈ L.occupied (eL a₀) ↔ i = ι a₀)
    (ps : A → Fin L.genus → L.Surface) (xs : A → Fin L.genus → GluedSurface L H)
    (hps : ∀ a₀, range (ps a₀) = (eL a₀).1) (hpsi : ∀ a₀, Injective (ps a₀))
    (hxs : ∀ a₀ l, xs a₀ l ∈ circleSet (leftLower L H (ι a₀)) ∩
      circleSet (bandCurve GB (v, 0)) ∩ U (ps a₀ l)) :
    ∃ gR : MatchedGenerator L h.diagram eL →
        SymmetricProductSpace (gluedBased L H).Surface H.genus,
      (∀ y t, range t = right L H '' y.1.1 → SymmetricProductSpace.mk t = gR y) ∧
      ∀ p, ι p.1.1 ∈ h.diagram.occupied p.1.2.1 ∧
        gR p.1.2 ∈ torus (range ∘ (cappedBased L H (ι p.1.1)).lower) ∩ torus (range ∘ c) ∧
        (eA p).1 = castTuple hn (gluePair (inclusion L H)
          (gR p.1.2, SymmetricProductSpace.mk (xs p.1.1))) ∧
        SymmetricProductSpace.mk (xs p.1.1) ∈ torus (range ∘ bandCurve GB (v, 0)) := by
  choose i g gL hi hri hg hgL hrange hglue hlast using fun p =>
    IsPushedPair.exists_eq_glue hGL h hv hn hU hUd (fun i => (hsub i).2) (hp p)
  have hι : ∀ p, i p = ι p.1.1 := fun p => (hocc _ _).1 (hri p)
  have huniq : ∀ p t, range t = right L H '' p.1.2.1.1 → SymmetricProductSpace.mk t = g p :=
    fun p t ht => by
      obtain ⟨r, hr, hrg⟩ := (hg p).2
      have hinj : Injective r := fun k l hkl => by
        by_contra hne
        exact disjoint_left.1 ((capped_of_node h 0).1.disjoint hne) (hr k) (hkl ▸ hr l)
      exact ((mk_eq_mk_of_range_eq hinj ((hrange p r hrg).trans ht.symm)).symm).trans hrg
  choose a₀ ha₀ using fun y : MatchedGenerator L h.diagram eL => y.2
  refine ⟨fun y => g ⟨(a₀ y, y), ha₀ y⟩, fun y => huniq ⟨(a₀ y, y), ha₀ y⟩, fun p => ?_⟩
  obtain ⟨r, hr, hrg⟩ := (hg p).2
  have he : g ⟨(a₀ p.1.2, p.1.2), ha₀ p.1.2⟩ = g p :=
    (huniq ⟨(a₀ p.1.2, p.1.2), ha₀ p.1.2⟩ r (hrange p r hrg)).symm.trans hrg
  have hpsm : ∀ l, ps p.1.1 l ∈ L.alphaSet ∩ L.betaSet := fun l => by
    have := (eL p.1.1).2.1 (hps p.1.1 ▸ mem_range_self l)
    exact ⟨this.1.1, this.2⟩
  have hgxs : gL p = SymmetricProductSpace.mk (xs p.1.1) :=
    hlast p (hps p.1.1) (hpsi p.1.1) (hι p ▸ (hsub _).1) fun l => hι p ▸ hxs p.1.1 l
  show _ ∧ g ⟨(a₀ p.1.2, p.1.2), ha₀ p.1.2⟩ ∈ _ ∧
    (eA p).1 = castTuple hn (gluePair (inclusion L H) (g ⟨(a₀ p.1.2, p.1.2), ha₀ p.1.2⟩, _)) ∧ _
  rw [he]
  exact ⟨hι p ▸ hi p, hι p ▸ hg p, hgxs ▸ hglue p, hgxs ▸ (hgL p).2⟩

/-- The families of the two capped triples near the complex structure, equal to it at given
parameters off the left half of the circle. -/
private theorem exists_nhds_cappedFamilies {Qw : Set (GluedSurface L H)}
    {a a' : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw a)
    (h' : IsRightNode L H Qw a')
    (hcxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a')
    (hc3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅)
    (Δ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h' i).1 (capped_of_node h i).2.1 hcxx
      (capped_of_node h' i).2.1 (hc3 i)))
    {V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : (gluedBased L H).Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hV : ∀ q, (Δ q).nearDiagonal = V) (hg : ∀ q, (Δ q).metric = g)
    {Ω : Set ℂ} (hΩ : IsCompact Ω) (hvert : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z ∉ Ω) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface H.genus),
        (∀ k, J k ∈ N) →
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k)) →
        (∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
          ∀ w : Fin H.genus → ℂ, J k r x w = Complex.I • w) →
        ∃ F ∈ O, (∀ q, IsTriangleFamily (S := (gluedBased L H).Surface)
            (range ∘ (cappedBased L H q).lower) (range ∘ a) (range ∘ a') (Δ q).marked V g
            (J 0) (J 1) (J 2) T F) ∧
          (∀ z ∈ puncturedTriangle, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
            ∀ w : Fin H.genus → ℂ, F z x w = Complex.I • w) ∧
          (∃ W : Set ℂ, IsOpen W ∧ Ω ⊆ W ∧ ∀ z ∈ W ∩ puncturedTriangle, ∀ x (w : Fin H.genus → ℂ),
            F z x w = Complex.I • w) ∧
          ∀ q, HasRegularTriangles (S := (gluedBased L H).Surface) (range ∘
              (cappedBased L H q).lower)
            (range ∘ a) (range ∘ a') 4 F := by
  have hz₀ : ‖(-(3 / 5 : ℂ) - 4 / 5 * Complex.I)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  have conv : ∀ (q : Fin 2) (c : Fin H.genus → Circle → GluedSurface L H),
      IsDiagramFamily (cappedBased L H q) c → IsDiagramFamily (cappedBased L H 0) c :=
    fun q c hf => ⟨hf.isSmoothEmbedding, hf.disjoint, hf.w_notMem, hf.component⟩
  obtain ⟨T, hT, hfam⟩ := exists_nhds_restrictedTriples (E := cappedBased L H 0) (ι := Fin 2)
    (a := fun q => (cappedBased L H q).lower) (b := fun _ => a) (c := fun _ => a')
    (ha := fun q => conv q _ (isDiagramFamily_lower (cappedBased L H q)))
    (hb := fun q => conv q _ (capped_of_node h q).1)
    (hc := fun q => conv q _ (capped_of_node h' q).1)
    (hab := fun q => (capped_of_node h q).2.1) (hbc := fun _ => hcxx)
    (hac := fun q => (capped_of_node h' q).2.1) (h3 := hc3) Δ hV hg (p := 4) (by norm_num)
    (by norm_num) (K := rightCore L H) (s := 1)
    (fun q k => range_subset_interior_rightCore h k) hΩ
    (z₀ := -(3 / 5 : ℂ) - 4 / 5 * Complex.I) (by simpa using hz₀.le)
    (fun k e => by fin_cases k <;> norm_num [Complex.ext_iff] at e)
    (hvert _ hz₀ (by norm_num))
    (fun q u x y w hu => by
      have hz : (-(3 / 5 : ℂ) - 4 / 5 * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa using hz₀.le
      simp only [diskExtension, dif_pos hz]
      exact hu.2.2.2.2.1 ⟨_, hz⟩ hz₀ (by norm_num) (by norm_num))
  refine ⟨T, hT, fun O hO => ?_⟩
  obtain ⟨N, hN, hN'⟩ := hfam O hO
  exact ⟨N, hN, fun J h₁ h₂ h₃ => hN' J h₁ h₂ h₃ fun k hk =>
    absurd hk (hvert _ (by fin_cases k <;> simp) (by fin_cases k <;> simp))⟩

/-- **The chain maps of a half step** with given entries on the numbered pairs, near paths over
which the entries are eventually those, when the domains keep the other starts away. -/
private theorem exists_open_halfMap {b c : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    {hd : IsDiagramFamily (gluedBased L H) b} {hd' : IsDiagramFamily (gluedBased L H) c}
    {hx : CurveFamily.Crosses (gluedBased L H).lower b}
    {hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) b c}
    {hx' : CurveFamily.Crosses (gluedBased L H).lower c}
    {h3 : circleSet (gluedBased L H).lower ∩ circleSet b ∩ circleSet c = ∅}
    (hadm : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).IsAdmissible)
    (Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3))
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {T : ℝ} (hT : 1 ≤ T)
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hF₀ : IsTriangleFamily
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F₀)
    (E : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx))
    (E' : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx'))
    (hE : Δ.nearDiagonal ⊆ E.nearDiagonal) (hE' : Δ.nearDiagonal ⊆ E'.nearDiagonal)
    (hPE : E.IsPath (P 0)) (hPE' : E'.IsPath (P 2))
    (θ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 1 2)
    (hθ : ∀ ON ∈ 𝓝 (P 1), ∃ K ∈ ON, (Δ.pairData 1 2 (by decide)).IsPath K ∧
      IsRegularBothWays ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).pair 1 2 (by decide)) K ∧
      ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).pair 1 2
        (by decide)).hatDifferential K (Finsupp.single θ 1) = 0)
    {B B' : Type} (eA : B → (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
    (eA' : B' → (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator)
    (cnt : B → B' → ZMod 2)
    (hcnt : ∀ (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
      (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ n, IsTriangleFamily
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
        Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n)) →
      Tendsto F atTop (𝓝 F₀) → Tendsto (fun n => J n 1) atTop (𝓝 (P 1)) →
      ∀ᶠ n in atTop, ∀ p q, triangleMatrix
        (N := withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3)
        (i := 0) (j := 1) (l := 2) (F n) θ (eA p) (eA' q) = cnt p q)
    (hthr : ∀ (x : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator) q
        (f : GluedSurface L H → ℤ),
      HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower b c x.1 θ.1
        (eA' q).1 f →
      (∀ z ∉ circleSet (gluedBased L H).lower ∪ circleSet b ∪ circleSet c, 0 ≤ f z) →
      f (gluedBasepoint L H) = 0 → x ∈ range eA) :
    ∃ OP, IsOpen OP ∧ P 0 ∈ OP ∧ ∃ OP', IsOpen OP' ∧ P 2 ∈ OP' ∧
      ∀ J₀ ∈ OP, ∀ J₂ ∈ OP', E.IsPath J₀ → E'.IsPath J₂ →
      IsRegularBothWays (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) J₀ →
      IsRegularBothWays (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx') J₂ →
      ∀ [Fintype (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator]
        [Fintype (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator],
      ∃ F : Matrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator
          (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator (ZMod 2),
        hatMatrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) J₀ * F =
          F * hatMatrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx') J₂ ∧
        (∀ x, x ∉ range eA → ∀ q, F x (eA' q) = 0) ∧ ∀ p q, F (eA p) (eA' q) = cnt p q := by
  obtain ⟨i₁⟩ : Nonempty (Fintype ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
    hxx hx' h3).Generator 0 1)) :=
      have := (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).finite_generator
      nonempty_fintype (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator
  obtain ⟨i₂⟩ : Nonempty (Fintype ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
    hxx hx' h3).Generator 0 2)) :=
      have := (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').finite_generator
      nonempty_fintype (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator
  obtain ⟨OP, hOP, hPOP, OP', hOP', hPOP', hchain⟩ := exists_open_chainMaps Δ hadm hP hT hF₀ E E'
    hE hE' hPE hPE' θ hθ (Φ := fun F => ∀ p q, triangleMatrix
      (N := withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3)
      (i := 0) (j := 1) (l := 2) F θ (eA p) (eA' q) = cnt p q) hcnt
  refine ⟨OP, hOP, hPOP, OP', hOP', hPOP', fun J₀ hJ₀ J₂ hJ₂ hp₀ hp₂ hr₀ hr₂ f₁ f₂ => ?_⟩
  obtain rfl : i₁ = f₁ := Subsingleton.elim (α := Fintype
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator) _ _
  obtain rfl : i₂ = f₂ := Subsingleton.elim (α := Fintype
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator) _ _
  obtain ⟨Jf, F, hFf, hFcnt, hcomm⟩ := hchain J₀ hJ₀ J₂ hJ₂ hp₀ hp₂ hr₀ hr₂
  refine ⟨triangleMatrix
    (N := withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3)
    (i := 0) (j := 1) (l := 2) F θ, hcomm, fun x hx₀ q => ?_, hFcnt⟩
  by_contra hne
  obtain ⟨f, hf, hfw, hfn⟩ := exists_domain_of_triangleMatrix_ne_zero Δ hFf hne
  refine hx₀ (hthr x q f hf (fun z hz => hfn z ⟨⟨mem_univ z, fun hz' => hz (.inl ?_)⟩,
    fun hz' => hz (.inr hz')⟩) (hfw _ ⟨(0 : Fin 1), rfl⟩))
  exact hz'

/-- **The map of a half step** between pushed families, one of them not pushed. -/
theorem exists_upperMap {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hGL : IsLeftBands L H GB)
    (hadm : L.IsAdmissible) (hN : IsNiceBordered L) :
    ∃ τ > 0, ∃ U : L.Surface → Set (GluedSurface L H),
    (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H)) ∧
    (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U) ∧
    ∀ v v' : ℝ, |v| < τ → |v'| < τ → v ≠ v' → (v = 0 ∨ v' = 0) →
    ∀ {Qw : Set (GluedSurface L H)} {a a' : Fin H.genus → Circle → GluedSurface L H}
      (h : IsRightNode L H Qw a) (h' : IsRightNode L H Qw a')
      (hcxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a')
      (hc3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅)
      (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v a))
      (hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v a))
      (hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' a'))
      (hx' : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v' a'))
      (hxx : CurveFamily.Crosses (pushedWith L H GB v a) (pushedWith L H GB v' a'))
      (h3 : circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H GB v a) ∩
        circleSet (pushedWith L H GB v' a') = ∅),
      (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).IsAdmissible →
      (∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1
        (capped_of_node h' i).1 (capped_of_node h i).2.1 hcxx (capped_of_node h' i).2.1
        (hc3 i)).IsAdmissible) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (eL : A → L.Generator), Injective eL →
    ∀ (eA : {p : A × MatchedGenerator L h.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
      (eA' : {p : A × MatchedGenerator L h'.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h'.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator),
      (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
    ∀ θt : Fin H.genus → GluedSurface L H,
      SymmetricProductSpace.mk θt ∈ torus (range ∘ a) ∩ torus (range ∘ a') →
    -- middle right paths near `i` with discs of positive index and the top a cycle over them
    (∀ A₁₂ : AnalyticData (withCircles (D := cappedBased L H 0) (capped_of_node h 0).1
        (capped_of_node h' 0).1 hcxx),
      ∀ Nm ∈ 𝓝 (complexStructurePath
          (SymmetricProductSpace (GluedSurface L H) H.genus) :
          EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (GluedSurface L H) H.genus)),
      ∃ Jm : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (GluedSurface L H) H.genus),
        Jm ∈ Nm ∧ A₁₂.IsPath Jm ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
          ∀ w : Fin H.genus → ℂ, Jm t x w = Complex.I • w) ∧
        (∀ (g g' : (withCircles (D := cappedBased L H 0) (capped_of_node h 0).1
            (capped_of_node h' 0).1 hcxx).Generator)
          (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ a')) g.1 g'.1),
          IsWFree (range ∘ a) (range ∘ a') (cappedBased L H 0).w φ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) Jm (torus (range ∘ a)) (torus (range ∘ a'))
            g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
          ∃ μ, 1 ≤ μ ∧ IsMaslovIndex (range ∘ a) (range ∘ a') φ μ) ∧
        ∀ χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ,
          ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
          (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) →
          let Pm : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
              (SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d) :=
            blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
              (disjoint_leftPart_rightPart L H) χ Jm
          ∀ (E : AnalyticData (withCircles hd hd' hxx))
            (θg : (withCircles hd hd' hxx).Generator),
            θg.1 = SymmetricProductSpace.mk (fun k =>
              Sum.elim (topPoint GB (v, 0) (v', 0)) θt (upperIndex L H k)) → E.IsPath Pm →
          ∀ ON ∈ 𝓝 Pm, ∃ K ∈ ON, E.IsPath K ∧
            IsRegularBothWays (withCircles hd hd' hxx) K ∧
            (withCircles hd hd' hxx).hatDifferential K (Finsupp.single θg 1) = 0) →
    -- the threshold
    (∀ (x : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator) p'
        (f : GluedSurface L H → ℤ),
      HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower
        (pushedWith L H GB v a) (pushedWith L H GB v' a') x.1
        (SymmetricProductSpace.mk fun k =>
          Sum.elim (topPoint GB (v, 0) (v', 0)) θt (upperIndex L H k)) (eA' p').1 f →
      (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (pushedWith L H GB v a) ∪
        circleSet (pushedWith L H GB v' a'), 0 ≤ f q) →
      f (gluedBasepoint L H) = 0 → x ∈ range eA ∧ ∀ z ∈ neckMarks L H, f z = 0) →
    HasUpperMap h h' hcxx hc3 hd hx hd' hx' θt eL eA eA' := by
  classical
  obtain ⟨τA, hτA, U, hU, hUd, hA⟩ := exists_leftRegions hGL hadm
  obtain ⟨τB, hτB, hB⟩ := exists_leftTests hGL hadm hN
  obtain ⟨τC, hτC, hC⟩ := exists_one_le_index_leftPairs hGL hN
  have hn : H.genus + L.genus = (gluedBased L H).d := Nat.add_comm _ _
  obtain ⟨τD, hτD, hD⟩ := exists_switch_triangles hGL hn
  obtain ⟨τF, hτF, hF⟩ := exists_rigidTests hGL hadm (fun p hp => ⟨(hU p hp).1, (hU p hp).2.1⟩) hUd
  refine ⟨min (1 / 2) (min τA (min τB (min τC (min τD τF)))), by positivity, U, hU, hUd, ?_⟩
  intro v v' hv hv' hne h0 Qw a a' h h' hcxx hc3 hd hx hd' hx' hxx h3 hadmT hadmC A _ _ eL hinj
    eA eA' hpA hpA' θt hθt hmid hthr X hX hXi
  simp only [lt_min_iff] at hv hv'
  obtain ⟨hv2, hvA, hvB, hvC, hvD, hvF⟩ := hv
  obtain ⟨hv2', hvA', hvB', hvC', hvD', hvF'⟩ := hv'
  -- the left triples and the tuples over the left generators
  choose hb hc hab hbc hac hl3 hadmL hsel hsub using hA v v' hvA hvA' hne h0
  choose j hj using fun a₀ : A => Finset.card_eq_one.1 (CurveArcs.card_occupied (eL a₀))
  have hocc : ∀ (a₀ : A) (i : Fin 2), Fin.rev i ∈ L.occupied (eL a₀) ↔ i = Fin.rev (j a₀) :=
    fun a₀ i => by rw [hj a₀, Finset.mem_singleton]; exact ⟨fun e => by rw [← e, Fin.rev_rev],
      fun e => by rw [e, Fin.rev_rev]⟩
  let ι : A → Fin 2 := fun a₀ => Fin.rev (j a₀)
  choose ε σ ps xs ys hps hpsi hreg using
    fun a₀ : A => hsel (ι a₀) (eL a₀) ((hocc a₀ _).2 rfl)
  have hpsm : ∀ a₀ l, ps a₀ l ∈ L.alphaSet ∩ L.betaSet := fun a₀ l => by
    have := (eL a₀).2.1 (hps a₀ ▸ mem_range_self l)
    exact ⟨this.1.1, this.2⟩
  have htor : ∀ a₀, _ := fun a₀ => mk_mem_torus_of_hasWaveRegion fun l => (hreg a₀ l).1
  -- the triangles split at small switches
  obtain ⟨Ω, hΩ, hΩb, hΩe, hD⟩ := hD v v' hvD hvD' hne h0 h h' (hd := hd) (hd' := hd') (hx := hx)
    (hx' := hx') (hxx := hxx) (h3 := h3) (hb := hb) (hc := hc) (hab := hab) (hbc := hbc 0)
    (hac := hac) (hl3 := hl3) (hca := fun i => (capped_of_node h i).1)
    (hca' := fun i => (capped_of_node h' i).1) (hcx := fun i => (capped_of_node h i).2.1)
    (hcx' := fun i => (capped_of_node h' i).2.1) (hcxx := hcxx) (hc3 := hc3) hadmL hadmC
  -- the marks
  choose Ψ Qx hQx hQxU hQxd hblock using fun a₀ : A => exists_pushedBlock hGL h h' hv2 hv2' hd hd'
    hx hx' hxx h3 hn (ι a₀) (σ a₀) (fun l => (hreg a₀ l).1) hXi
  obtain ⟨Qm, hQm, hQmX, hQmc, hQmeet⟩ := exists_finite_marks
    (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3) hXi
  have hlow : circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) :=
    circleSet_comp (lowerCircle L H) (lowerIndex L H)
  refine ⟨Qm ∪ ⋃ a₀, Qx a₀, hQm.union (finite_iUnion hQx), ?_, ?_⟩
  · refine disjoint_union_left.2 ⟨hQmX.union_right (hQmc.mono_right ?_),
      disjoint_iUnion_left.2 hQxd⟩
    rintro z ((hz | hz) | hz)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hlow.symm ▸ hz)
      exact mem_iUnion₂.2 ⟨0, k, hk⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨1, k, hk⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨2, k, hk⟩
  intro M D D' Δ hM hQM hMoff hDM hDM' hΔ
  obtain ⟨_, hJΔ⟩ := (Δ 0).exists_isNearlySymmetric
  obtain ⟨-, -, hVo₀, hVd₀, hVM₀, -, hg₀⟩ := (hJΔ 0 1).1
  rw [(hΔ 0).1] at hVM₀
  let V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus) := (Δ 0).nearDiagonal
  let g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : (gluedBased L H).Surface => TangentSpace 𝓘(ℝ, ℂ) p := (Δ 0).metric
  have hVo : IsOpen V := hVo₀
  have hVd : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V := hVd₀
  have hVM : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ V := hVM₀
  have hg : ∀ (p : (gluedBased L H).Surface) (u w : ℂ),
      g.inner p (Complex.I * u) (Complex.I * w) = g.inner p u w := hg₀
  have : CompactSpace (gluedBased L H).Surface := (gluedBased L H).isOfType.compactSpace
  have hwM : gluedBasepoint L H ∈ M := hDM 0 ▸ (D 0).w_mem (0 : Fin 1)
  choose Z hZf hZb hblock using fun a₀ : A =>
    hblock a₀ M hM (fun z hz => hQM (.inr (mem_iUnion.2 ⟨a₀, hz⟩))) hMoff
  have hΩZ : IsCompact (Ω ∪ ⋃ a₀, Z a₀) := hΩ.union (finite_iUnion hZf).isCompact
  have hvert : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z ∉ Ω ∪ ⋃ a₀, Z a₀ := by
    rintro z hz hre (hzΩ | hzZ)
    · exact disjoint_left.1 hΩe hzΩ ⟨hz, hre⟩
    · obtain ⟨a₀, ha₀⟩ := mem_iUnion.1 hzZ
      exact absurd hz (ne_of_lt (mem_ball_zero_iff.1 (hZb a₀ ha₀)))
  obtain ⟨T, hT, hfam⟩ := exists_nhds_cappedFamilies h h' hcxx hc3 Δ (V := V) (g := g)
    (fun q => (hΔ q).2.1) (fun q => (hΔ q).2.2.1) hΩZ hvert
  refine ⟨T, hT, fun O hO Om hOm => ?_⟩
  obtain ⟨NR, hNR, hfam⟩ := hfam O hO
  -- discs split at small switches
  have hvne : ∀ i, leftLower L H i ≠ bandCurve GB (v, 0) :=
    fun i => ne_of_crosses (leftBased L H i).d_pos (hab i)
  have hvne' : ∀ i, leftLower L H i ≠ bandCurve GB (v', 0) :=
    fun i => ne_of_crosses (leftBased L H i).d_pos (hac i)
  obtain ⟨NC, hNC, hdisc₁⟩ := exists_switch_discs hGL h hv2 hd hx (hadmT.pair (i := 0) (j := 1)
    (by decide)) hn (fun i g g' φ hy hg hg' hφ => hC v v' hvC hvC' hne h i hy _ (.inl rfl) _
      (.inl rfl) (hvne i) g g' hg hg' φ hφ) hM
    (hMoff.mono_right subset_union_left) D
  obtain ⟨NC', hNC', hdisc₃⟩ := exists_switch_discs hGL h' hv2' hd' hx' (hadmT.pair (i := 0)
    (j := 2) (by decide)) hn (fun i g g' φ hy hg hg' hφ => hC v' v hvC' hvC hne.symm h' i hy _
      (.inl rfl) _ (.inl rfl) (hvne' i) g g' hg hg' φ hφ) hM
    (hMoff.mono_right (union_subset_union_left _ subset_union_left)) D'
  refine ⟨NR ∩ NC ∩ NC' ∩ {J | IsAlmostComplexPath 𝓘(ℝ, Fin H.genus → ℂ) J →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ w : Fin H.genus → ℂ, J s x w = Complex.I • w) →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J},
    inter_mem (inter_mem (inter_mem hNR hNC) hNC') ?_, ?_⟩
  · exact eventually_isNearlySymmetricPathFor_of_isPath hVo hVd
      (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hVd g)
  rintro J J' ⟨⟨⟨hJR, hJC⟩, -⟩, hJt⟩ ⟨⟨⟨hJR', -⟩, hJC'⟩, hJt'⟩ hgood hgood'
  obtain ⟨Jm, ⟨hJmO, hJmR⟩, hJmp, hJmK, hJmd, hmid⟩ :=
    hmid ((Δ 0).pairData 1 2 (by decide)) (Om ∩ NR) (inter_mem hOm hNR)
  have hsub₀ := (hΔ 0).2.2.2
  have hJn : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J :=
    hJt (hgood.2 0).1.1 fun s hs x hx => (hgood.2 0).1.2.1 s hs x (hsub₀ hx).1
  have hJn' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J' :=
    hJt' (hgood'.2 0).1.1 fun s hs x hx => (hgood'.2 0).1.2.1 s hs x (hsub₀ hx).2
  have hNSP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (![J, Jm, J'] k) :=
    fun k => by fin_cases k; exacts [hJn, hJmp, hJn']
  have hJK : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
      ∀ w : Fin H.genus → ℂ, (![J, Jm, J'] k) s x w = Complex.I • w :=
    fun k => by fin_cases k; exacts [hgood.1, hJmK, hgood'.1]
  obtain ⟨KR, hKRO, hKR, hKRK, ⟨TW, hTWo, hTW, hKRW⟩, hKRr⟩ := hfam ![J, Jm, J']
    (fun k => by fin_cases k; exacts [hJR, hJmR, hJR']) hNSP hJK
  refine ⟨Jm, hJmO, KR, hKRO, fun i => ⟨fun k => ?_, ?_⟩, ?_⟩
  · show IsNearlySymmetricPathFor SymmetricProductSpace.mk (Δ i).nearDiagonal (Δ i).metric _
    rw [(hΔ i).2.1, (hΔ i).2.2.1]
    exact hNSP k
  · rw [(hΔ i).2.1, (hΔ i).2.2.1, ← (hΔ i).1]
    exact hKR i
  -- the open set of the switches
  choose VZ hVZ hswZ hblock using fun a₀ : A =>
    hblock a₀ TW hTWo ((subset_iUnion Z a₀).trans (subset_union_right.trans hTW))
  obtain ⟨V₁', hV₁', hsw₁, hdisc₁⟩ := hdisc₁ J hJC hgood
  obtain ⟨V₃', hV₃', hsw₃, hdisc₃⟩ := hdisc₃ J' hJC' hgood'
  -- two waves of the bands are a band pair
  have hG := hGL.isBandFamily_basepoint
  have h1 : ∀ {u : ℝ}, |u| < 1 / 2 → |(u, (0 : ℝ)).1| + |(u, (0 : ℝ)).2| < 1 := fun hu => by
    simpa using hu.trans one_half_lt_one
  obtain ⟨GW, hGW, -⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave
    (D := withCircles (hb 0) (hc 0) (hbc 0)) (G := GB)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun l p hp hm =>
      hG.notMem l p hp (by obtain ⟨_, e⟩ := hm; rw [← e]; exact rfl)⟩
    (h1 hv2) (h1 hv2') (fun e => hne (congrArg Prod.fst e)) (fun _ => rfl) fun _ => rfl
  obtain ⟨V₂', hV₂', hsw₂, hdisc₂⟩ := exists_switch_middleDiscs hGL h h' hv2 hv2' hd hd' hxx
    (capped_of_node h 0).1 (capped_of_node h' 0).1 hcxx ((hadmC 0).pair (i := 1) (j := 2)
      (by decide)) hn (fun g g' φ hg hg' hφ u hu hne' =>
      exists_one_le_index_of_isBandPair hGW (x := ⟨g, hg⟩) (y := ⟨g', hg'⟩) hφ hu hne') hM
    (hMoff.mono_right (union_subset_union_left _ subset_union_right))
    ((Δ 0).pairData 1 2 (by decide)) (hΔ 0).1 hJmp hJmK hJmd
  obtain ⟨VD, hVD, hswD, hD⟩ := hD M Δ ![J, Jm, J'] V g T KR hM hwM hMoff (fun i => (hΔ i).1)
    (fun i => ⟨(hΔ i).2.1, (hΔ i).2.2.1⟩) hNSP
    (fun i => by rw [(hΔ i).2.1, (hΔ i).2.2.1]; exact hKR i) hKRK
    (fun z hz => hKRW z ⟨hTW (.inl hz.1), hz.2⟩) hKRr (by
      intro i k A B hAB g g' hg hg' φ hφ u hu hne'
      fin_cases k <;> (cases hAB)
      exacts [exists_one_le_index_of_isGoodRight h hgood i hg hg' hφ hu hne',
        hJmd ⟨g, hg⟩ ⟨g', hg'⟩ φ hφ u hu hne',
        exists_one_le_index_of_isGoodRight h' hgood' i hg hg' hφ hu hne'])
  refine ⟨(⋂ a₀, VZ a₀) ∩ V₁' ∩ V₂' ∩ V₃' ∩ VD, ((((isOpen_iInter_of_finite hVZ).inter hV₁').inter
      hV₂').inter hV₃').inter hVD, subset_inter (subset_inter (subset_inter (subset_inter
      (subset_iInter hswZ) hsw₁) hsw₂) hsw₃) hswD, ?_⟩
  intro χ V₁ hχ hχI hV₁o hV₁ hV₁C hV₁M hχ0 hχ1 P P' E E' hEM hEM' hEP hEP'
  have hχC : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0 := fun x hx => hχ0 x (hV₁C x hx)
  obtain ⟨Δ₃, hΔ₃M, hΔ₃E, hΔ₃E', hΔ₃P, hΔ₃F⟩ := exists_gluedTripleData (hbc := hxx) (h3 := h3) hM
    hwM hMoff (fun p hp => (hQmeet p hp).imp fun z hz => ⟨hQM (.inl hz.1), hz.2⟩) hVo hVd hVM hg
    hNSP hJK ((hΔ 0).1 ▸ hKR 0) hKRK hχ hχI hV₁o hV₁ hV₁C hV₁M hχ0 E E' hEM hEM'
  let Pk : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun k =>
    blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) χ (![J, Jm, J'] k)
  let F₀ : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun z =>
    blockMap (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) χ (KR z)
  let θ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 1 2
      :=
    ⟨_, mk_sumElim_mem_torus_pushedWith hGL v v' hθt⟩
  let R : Set ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator
    0 2) := range eA'
  -- the tuples over the generators on the right
  obtain ⟨gR, hgR, hgp⟩ := exists_rightTuples hGL h hv2 hn hU hUd
    (fun i => hsub i v (.inl rfl)) eA hpA ι hocc ps xs hps hpsi fun a₀ l =>
      ⟨⟨mem_iUnion.2 ⟨l, (mem_circleSets_of_hasWaveRegion (hreg a₀ l).1).1.1⟩,
        mem_iUnion.2 ⟨σ a₀ l, (mem_circleSets_of_hasWaveRegion (hreg a₀ l).1).1.2⟩⟩,
        (hreg a₀ l).2.1⟩
  obtain ⟨gR', hgR', hgq⟩ := exists_rightTuples hGL h' hv2' hn hU hUd
    (fun i => hsub i v' (.inr rfl)) eA' hpA' ι hocc ps ys hps hpsi fun a₀ l =>
      ⟨⟨mem_iUnion.2 ⟨l, (mem_circleSets_of_hasWaveRegion (hreg a₀ l).1).2.1⟩,
        mem_iUnion.2 ⟨σ a₀ l, (mem_circleSets_of_hasWaveRegion (hreg a₀ l).1).2.2⟩⟩,
        (hreg a₀ l).2.2⟩
  let cnt : Fin 2 → SymmetricProductSpace (gluedBased L H).Surface H.genus →
      SymmetricProductSpace (gluedBased L H).Surface H.genus → ZMod 2 := fun i x z =>
    ((rigidTriangles (S := (gluedBased L H).Surface) (range ∘ (cappedBased L H i).lower) (range ∘ a)
      (range ∘ a') (cappedBased L H i).w KR x (SymmetricProductSpace.mk θt) z).ncard : ZMod 2)
  obtain ⟨G, hGi, hGs⟩ := exists_entryMatrix h h' eL fun i y y' => cnt i (gR y) (gR' y')
  -- the entries of the families near the split one
  have hentries : ∀ (Jn : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
      (Fn : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ₃.nearDiagonal Δ₃.metric
        (Jn n k)) →
      (∀ n, IsTriangleFamily
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
        Δ₃.marked Δ₃.nearDiagonal Δ₃.metric (Jn n 0) (Jn n 1) (Jn n 2) T (Fn n)) →
      Tendsto Fn atTop (𝓝 F₀) → Tendsto (fun n => Jn n 1) atTop (𝓝 (Pk 1)) →
      ∀ᶠ n in atTop, ∀ p q, triangleMatrix
        (N := withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3)
        (i := 0) (j := 1) (l := 2) (Fn n) θ (eA p) (eA' q) =
          if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0 := fun Jn Fn hJn hFn hFlim hJlim => by
    suffices key : ∀ a₀ : A, ∀ᶠ n in atTop, ∀ p q, p.1.1 = a₀ → triangleMatrix
        (N := withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3)
        (i := 0) (j := 1) (l := 2) (Fn n) θ (eA p) (eA' q) =
          if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0 from
      (eventually_all.2 key).mono fun n hn' p q => hn' p.1.1 p q rfl
    intro a₀
    by_cases hex : ∃ p : {p : A × MatchedGenerator L h.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h.diagram p.2}, p.1.1 = a₀
    swap
    · exact Eventually.of_forall fun n p q hp => absurd ⟨p, hp⟩ hex
    obtain ⟨p₁, hp₁⟩ := hex
    have hy : ∃ y : h.diagram.Generator, ι a₀ ∈ h.diagram.occupied y := by
      obtain ⟨i, gR, gL, hi, hri, -⟩ := IsPushedPair.exists_eq_glue hGL h hv2 hn hU hUd
        (fun i => (hsub i v (.inl rfl)).2) (hpA p₁)
      rw [hp₁, hocc] at hri
      exact ⟨_, hri ▸ hi⟩
    obtain ⟨k, w, A₁, B₁, C₁, Jb, hw, hA₁, hB₁, hC₁, hblk, hJb⟩ := hblock a₀ hg hVo hVd
      (fun z hz => ((hKR 0).2.1 z hz).1.2) hKRK (fun z hz => hKRW z hz) hχ hχI hV₁o hV₁ hχ0 hV₁C
      hV₁M fun q hq => hχ1 q fun hq' => hq (mem_iInter.1 hq'.1.1.1.1 a₀)
    obtain ⟨C, hCc, hCi, hwC, hlC, hbC, -, haC⟩ := exists_nodeCurves h hd hx
    obtain ⟨C', hC'c, hC'i, hwC', -, hbC', -, haC'⟩ := exists_nodeCurves h' hd' hx'
    have hCCi : interior (C ∪ C') = ∅ := interior_union_eq_empty hCc hCi hC'i
    obtain ⟨Ot, hOt, hbpO, hOtU, hOtd, htests⟩ := hB v v' hvB hvB' hne h0 h (ι a₀) hy hCCi
      (fun hw' => hw'.elim hwC hwC')
    obtain ⟨O', hO', hO'U, hO'Ψ, hO'd, hrigid⟩ := hF v v' hvF hvF' hne h0 (ι a₀)
      (fun l => ⟨ps a₀ l, hpsm a₀ l, (hreg a₀ l).2⟩) hblk.thin hCCi
    have hband : ∀ (u : ℝ) (c : Fin H.genus → Circle → GluedSurface L H),
        circleSet (bandCurve GB (u, 0)) ⊆ circleSet (pushedWith L H GB u c) := fun u c => by
      rw [circleSet_pushedWith]
      exact subset_union_left
    have hoff : Disjoint (Ot ∪ O' ∪ Qx a₀) (circleSet (lowerCircle L H) ∪
        circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a')) := by
      have hsub' : circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
          circleSet (pushedWith L H GB v' a') ⊆ C ∪ C' :=
        union_subset (union_subset (hlC.trans subset_union_left) (hbC.trans subset_union_left))
          (hbC'.trans subset_union_right)
      exact disjoint_union_left.2 ⟨disjoint_union_left.2
        ⟨hOtd.mono_right (hsub'.trans subset_union_left),
          hO'd.mono_right (hsub'.trans subset_union_left)⟩,
        (hQxd a₀).mono_right subset_union_right⟩
    have hev := eventually_ncard_pushedTriangles_eq (hb := hb (ι a₀)) (hc := hc (ι a₀))
      (hab := hab (ι a₀)) (hbc := hbc (ι a₀)) (hac := hac (ι a₀)) (hl3 := hl3 (ι a₀))
      hGL h h' hv2 hv2' hn hadmT Δ₃ (P := Pk) (F₀ := F₀) hΔ₃P hΔ₃F
      (htor a₀).1 (htor a₀).2
      (fun j g g' φ gR gL => hdisc₁ χ hχ hχI hχC (fun x hx => hχ1 x fun h => hx h.1.1.1.2)
        j gR gL g g' φ)
      (hdisc₂ χ hχ hχI hχC fun x hx => hχ1 x fun h => hx h.1.1.2)
      (fun j g g' φ gR gL => hdisc₃ χ hχ hχI hχC (fun x hx => hχ1 x fun h => hx h.1.2)
        j gR gL g g' φ)
      (hD χ hχ hχI hχC (fun x hx => hχ1 x fun h => hx h.2) (ι a₀))
      hOt hO' (hQx a₀) hbpO hOtU hO'U (hQxU a₀) hoff hrigid
      (fun vL hvL ψ ν hψ hν hpos hbp => by
        obtain ⟨he, hz⟩ := htests (P := range w ∪ O') (fun l => (hreg a₀ l).1)
          (hblk.thin.mono subset_union_left fun l z hz => hz.elim (hblk.thin.notMem l z)
            (disjoint_left.1 (hO'Ψ l) (mem_range_self z))) vL hvL ψ ν hψ hν hpos hbp
        refine ⟨he, fun q hq => hz q ?_ ?_ ?_⟩
        · exact hq.elim (fun hq => .inl (hw ▸ .inl hq)) .inr
        · exact .inl (hq.elim (fun hq => hQxU a₀ hq) fun hq => hO'U hq)
        · refine fun hqc => disjoint_left.1 hoff (hq.elim .inr fun hq => .inl (.inr hq)) ?_
          rcases hqc with (hqc | hqc) | hqc
          exacts [.inl (.inl ((mem_iUnion.1 hqc).elim fun l hl => mem_iUnion.2 ⟨_, hl⟩)), .inl (.inr
              (hband v a hqc)),
            .inr (hband v' a' hqc)])
      hw hA₁ hB₁ hC₁ hblk hJb.symm (Δ (ι a₀)) (PR := ![J, Jm, J'])
      (fun o => by rw [(hΔ (ι a₀)).2.1, (hΔ (ι a₀)).2.2.1]; exact hNSP o)
      (by rw [(hΔ (ι a₀)).2.1, (hΔ (ι a₀)).2.2.1]; exact hKR (ι a₀)) (hKRr (ι a₀))
      (θ := θ) hθt (mk_sumElim_eq_glue hn _ _) (R := R)
      (fun x z f ⟨q, hq⟩ hf hnn hbp => ((hq ▸ hthr x q f) hf hnn hbp).2) hJn hFn hFlim hJlim
    refine hev.mono fun n hn' p q hp => ?_
    subst hp
    obtain ⟨hi, hxR, hxe, -⟩ := hgp p
    obtain ⟨hi', hzR, hze, hzL⟩ := hgq q
    obtain ⟨h₁, h₂⟩ := hn' (eA p) (eA' q) _ _ _ hxR hxe
      (fun r hr => (cores_subset_parts L H).2 (points_subset_rightCore h' hzR.2 r hr))
      (fun r hr => (cores_subset_parts L H).1
        (interior_subset (points_subset_interior_leftCore hGL hv2' hzL r hr))) hze ⟨q, rfl⟩
    split_ifs with he
    · exact (congrArg Nat.cast (h₁ (by rw [he]))).trans
        (hGs _ _ _ hi (he ▸ hi')).symm
    · refine (congrArg Nat.cast (h₂ fun hys => he (hinj ?_))).trans Nat.cast_zero
      exact generator_eq_of_mk_eq hUd (hps p.1.1) (hps q.1.1) (fun l => (hreg _ l).2.2)
        (fun l => (hreg _ l).2.2) hys.symm
  obtain ⟨OP, hOP, hPOP, OP', hOP', hPOP', hhalf⟩ := exists_open_halfMap hadmT Δ₃ (P := Pk) hΔ₃P hT
    (F₀ := F₀) hΔ₃F E E' hΔ₃E hΔ₃E' hEP hEP' θ
    (fun ON hON => hmid χ hχ hχI hχC (Δ₃.pairData 1 2 (by decide)) θ rfl (hΔ₃P 1) ON hON) eA eA'
    (fun p q => if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0) hentries
    fun x q f hf hnn hbp => (hthr x q f hf hnn hbp).1
  refine ⟨OP, hOP, hPOP, OP', hOP', hPOP', fun J₀ hJ₀ J₂ hJ₂ hp₀ hp₂ hr₀ hr₂ _ _ => ?_⟩
  obtain ⟨F, hcomm, hout, hent⟩ := hhalf J₀ hJ₀ J₂ hJ₂ hp₀ hp₂ hr₀ hr₂
  refine ⟨F, G, hGi, fun i y y' t t' hi hi' ht ht' => ?_, hcomm, hout, hent⟩
  rw [hGs i y y' hi hi', ← hgR y t ht, ← hgR' y' t' ht']
  rfl

end FloerTheory.BorderedUniqueness

end
