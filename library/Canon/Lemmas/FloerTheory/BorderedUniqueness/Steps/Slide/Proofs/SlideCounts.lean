/-
Lemmas only: what a thin slide gives to the counts of a step on the capped pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.MatchedGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Sigma
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.CappedSlide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Counts

/-!
# The counts of a thin slide

The waves before a slide are copies of the cores and the cores are matched with the thin family on
both capped pieces.  So matrices of triangles and discs with ones at these units and non-negative
domains at the other entries make a translate followed by a birth on the matched generators.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.exists_partners_of_counts`: partners of the counts.
* `FloerTheory.BorderedUniqueness.Slide.eventually_slideCounts`: the units and partners of a slide.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve IsCircleWitness topPoint)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners thinTop)
open FloerTheory.BorderedUniqueness.Glue FloerTheory.BorderedUniqueness.Cap
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {a b c : Fin H.genus → Circle → GluedSurface L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The generators of a capped piece with the system of a node. -/
abbrev NodeGenerator (h : IsRightNode L H Q a) (i : Fin 2) : Type :=
  CoreGenerator (D := cappedBased L H i) (capped_of_node h i).1 (capped_of_node h i).2.1

/-- The generators related by partners. -/
def Partners {h : IsRightNode L H Q a} {h' : IsRightNode L H Q b}
    (σ : ∀ i, NodeGenerator h i → NodeGenerator h' i) (i : Fin 2)
    (x y : SymmetricProductSpace (GluedSurface L H) H.genus) : Prop :=
  ∃ g, g.1 = x ∧ (σ i g).1 = y

/-- The generators related by pairs. -/
def Pairs {h : IsRightNode L H Q a} {E : Fin 2 → Type}
    (p : ∀ i, E i → NodeGenerator h i × NodeGenerator h i) (i : Fin 2)
    (x y : SymmetricProductSpace (GluedSurface L H) H.genus) : Prop :=
  ∃ m, (p i m).1.1 = x ∧ (p i m).2.1 = y

/-- **Partners of the counts.**  On both pieces let the generators of `a` have copies with `b`
without a cycle of triangles and let the slide from `b` to `c` be matched.  Then counts with ones
at these units number a translate and a birth. -/
theorem exists_partners_of_counts (h : IsRightNode L H Q a) (h₁ : IsRightNode L H Q b)
    (h₂ : IsRightNode L H Q c) (θ θ' : Fin H.genus → GluedSurface L H)
    (σ : ∀ i, NodeGenerator h i ≃ NodeGenerator h₁ i)
    (hσ : ∀ i g, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ f,
      HS.IsTriangleDomain (S := (cappedBased L H i).Surface) (cappedBased L H i).lower a b
        x.1 (SymmetricProductSpace.mk θ) (σ i x').1 f ∧
      (∀ u ∈ range (cappedBased L H i).w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet (cappedBased L H i).lower ∪ circleSet a)) \ circleSet b, 0 ≤ f u)
        g g)
    {E : Fin 2 → Type} [∀ i, Fintype (E i)]
    (e : ∀ i, NodeGenerator h₁ i ⊕ (E i ⊕ E i) ≃ NodeGenerator h₂ i)
    (he : ∀ i p, ¬ Relation.TransGen (SlideArrow (e i) (SymmetricProductSpace.mk θ')) p p)
    {A : Type} (eL : A → L.Generator)
    {G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h₁.diagram eL) (ZMod 2)}
    {G' : Matrix (MatchedGenerator L h₁.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    {dR : Matrix (MatchedGenerator L h₂.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2)}
    (hG : IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h₁.diagram) G)
    (hG' : IsIdemCompatible (matchedIdem L h₁.diagram) (matchedIdem L h₂.diagram) G')
    (hR : IsIdemCompatible (matchedIdem L h₂.diagram) (matchedIdem L h₂.diagram) dR)
    (hGc : IsTriangleCount h h₁ θ (Partners fun i => σ i) eL G)
    (hGc' : IsTriangleCount h₁ h₂ θ' (Partners fun i g => e i (.inl g)) eL G')
    (hRc : IsDiscCount h₂ (Pairs fun i m => (e i (.inr (.inl m)), e i (.inr (.inr m)))) eL dR) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (τ : MatchedGenerator L h.diagram eL ≃ MatchedGenerator L h₁.diagram eL)
      (τ' : MatchedGenerator L h₁.diagram eL ⊕ (ι ⊕ ι) ≃ MatchedGenerator L h₂.diagram eL),
      (∀ y, G y (τ y) ≠ 0) ∧
      (∀ y, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ G x (τ x') ≠ 0) y y) ∧
      (∀ m, G' m (τ' (.inl m)) ≠ 0) ∧
      (∀ m, dR (τ' (.inr (.inl m))) (τ' (.inr (.inr m))) ≠ 0) ∧
      ∀ p : MatchedGenerator L h₁.diagram eL ⊕ ι, ¬ Relation.TransGen (fun p q => p ≠ q ∧
        Sum.elim G' (fun m => dR (τ' (.inr (.inl m)))) p (τ' (Sum.map id Sum.inr q)) ≠ 0) p p := by
  classical
  obtain ⟨f, hf⟩ := exists_matchedCapped_equiv eL h (fun i => (capped_of_node h i).1)
    fun i => (capped_of_node h i).2.1
  obtain ⟨f₁, hf₁⟩ := exists_matchedCapped_equiv eL h₁ (fun i => (capped_of_node h₁ i).1)
    fun i => (capped_of_node h₁ i).2.1
  obtain ⟨f₂, hf₂⟩ := exists_matchedCapped_equiv eL h₂ (fun i => (capped_of_node h₂ i).1)
    fun i => (capped_of_node h₂ i).2.1
  have occ := fun p => (rightIdem_eq_iff (H := h.diagram) (f p).1 p.1.1).1 (hf p).1
  have occ₁ := fun p => (rightIdem_eq_iff (H := h₁.diagram) (f₁ p).1 p.1.1).1 (hf₁ p).1
  have occ₂ := fun p => (rightIdem_eq_iff (H := h₂.diagram) (f₂ p).1 p.1.1).1 (hf₂ p).1
  have one : ∀ {r : ZMod 2}, r = 1 → r ≠ 0 := fun hr => hr ▸ one_ne_zero
  obtain ⟨τ, τ', h1, h2, h3, h4, h5⟩ := exists_partners_of_parts f f₁ f₂
    (z := fun i => ((i.1 : ℕ) : ZMod 2) + 1) (fun i j hij => Subtype.ext
      ((show ∀ a b : Fin 2, ((a : ℕ) : ZMod 2) = (b : ℕ) → a = b by decide) _ _
        (add_right_cancel hij)))
    (fun p => (hf p).1) (fun p => (hf₁ p).1) (fun p => (hf₂ p).1) hG hG' hR
    (fun i => σ i.1) (fun i => e i.1)
    (fun i x => one ((hGc i.1 _ _ _ _ (occ ⟨i, x⟩) (occ₁ ⟨i, σ i.1 x⟩) (hf ⟨i, x⟩).2
      (hf₁ ⟨i, σ i.1 x⟩).2).1 ⟨x, rfl, rfl⟩))
    (fun i x hx => hσ i.1 x (Relation.TransGen.mono (fun x x' h' => ⟨h'.1,
      (hGc i.1 _ _ _ _ (occ ⟨i, x⟩) (occ₁ ⟨i, σ i.1 x'⟩) (hf ⟨i, x⟩).2 (hf₁ ⟨i, σ i.1 x'⟩).2).2
        h'.2⟩) _ _ hx))
    (fun i m => one ((hGc' i.1 _ _ _ _ (occ₁ ⟨i, m⟩) (occ₂ ⟨i, _⟩) (hf₁ ⟨i, m⟩).2
      (hf₂ ⟨i, _⟩).2).1 ⟨m, rfl, rfl⟩))
    (fun i m => one ((hRc i.1 _ _ _ _ (occ₂ ⟨i, _⟩) (occ₂ ⟨i, _⟩) (hf₂ ⟨i, _⟩).2
      (hf₂ ⟨i, _⟩).2).1 ⟨m, rfl, rfl⟩))
    fun i p hp => he i.1 p (Relation.TransGen.mono (fun x x' h' => ⟨h'.1, by
      rcases x with x | m
      · obtain ⟨g, hg, hgw, hnn⟩ := (hGc' i.1 _ _ _ _ (occ₁ ⟨i, x⟩) (occ₂ ⟨i, _⟩) (hf₁ ⟨i, x⟩).2
          (hf₂ ⟨i, _⟩).2).2 h'.2
        exact ⟨g, Or.inl ⟨x, rfl, hg⟩, hgw, hnn⟩
      · obtain ⟨φ, g, hg, hgw, hnn⟩ := (hRc i.1 _ _ _ _ (occ₂ ⟨i, _⟩) (occ₂ ⟨i, _⟩) (hf₂ ⟨i, _⟩).2
          (hf₂ ⟨i, _⟩).2).2 h'.2
        exact ⟨g, Or.inr ⟨m, φ, rfl, hg⟩, hgw, fun u hu => hnn u fun hu' =>
          hu'.elim (fun hu' => hu.1.2 (Or.inl hu')) hu.2⟩⟩) _ _ hp)
  exact ⟨_, inferInstance, inferInstance, τ, τ', h1, h2, h3, h4, h5⟩

/-- **The counts of a thin slide.**  For small pushes of the cores and small parameters both
capped triples are admissible, have units and number any counts at them. -/
theorem eventually_slideCounts {K : Set (GluedSurface L H)}
    (B : SlideFrame (GluedSurface L H) H.genus K) {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    (hQ : Q.Finite) (hQK : fixedSide L H ∪ Q ⊆ K) (hG : IsBandFamily (fixedSide L H ∪ Q) G)
    (hBG : B.coreCurve = bandCurve G 0) (h₀ : IsRightNode L H Q (bandCurve G 0))
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet (gluedBased L H).lower)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (circleSet (gluedBased L H).lower))
    (hcor : Disjoint (thinCorners B) (circleSet (gluedBased L H).lower))
    (hthin : ∀ ν η, IsThinParam B ν η → IsRightSystem L H (thinFamily B ν η) ∧
      IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
        (upperWith L H (thinFamily B ν η))) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∃ (h : IsRightNode L H Q (bandCurve G (s, 0)))
      (hxx : CurveFamily.Crosses (S := GluedSurface L H) (bandCurve G (s, 0))
        (bandCurve G 0))
      (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet (bandCurve G (s, 0)) ∩
        circleSet (bandCurve G 0) = ∅),
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∃ (h' : IsRightNode L H Q (thinFamily B ν η))
        (hxx' : CurveFamily.Crosses (S := GluedSurface L H) (bandCurve G 0)
          (thinFamily B ν η))
        (h3' : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet (bandCurve G 0) ∩
          circleSet (thinFamily B ν η) = ∅)
        (R R' Rp : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
          SymmetricProductSpace (GluedSurface L H) H.genus → Prop),
        (∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1
          (capped_of_node h₀ i).1 (capped_of_node h i).2.1 hxx (capped_of_node h₀ i).2.1
          (h3 i)).IsAdmissible) ∧
        (∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₀ i).1
          (capped_of_node h' i).1 (capped_of_node h₀ i).2.1 hxx' (capped_of_node h' i).2.1
          (h3' i)).IsAdmissible) ∧
        SymmetricProductSpace.mk (thinTop B ν η) ∈
          torus (range ∘ bandCurve G 0) ∩ torus (range ∘ thinFamily B ν η) ∧
        HasTriangleUnits h h₀ hxx h3 (topPoint G (s, 0) 0) R ∧
        HasTriangleUnits h₀ h' hxx' h3' (thinTop B ν η) R' ∧ HasPairUnits h' Rp ∧
        ∀ {A : Type} (eL : A → L.Generator)
          (G₁ : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h₀.diagram eL)
            (ZMod 2))
          (G₂ : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h'.diagram eL)
            (ZMod 2))
          (dR : Matrix (MatchedGenerator L h'.diagram eL) (MatchedGenerator L h'.diagram eL)
            (ZMod 2)),
          IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h₀.diagram) G₁ →
          IsIdemCompatible (matchedIdem L h₀.diagram) (matchedIdem L h'.diagram) G₂ →
          IsIdemCompatible (matchedIdem L h'.diagram) (matchedIdem L h'.diagram) dR →
          IsTriangleCount h h₀ (topPoint G (s, 0) 0) R eL G₁ →
          IsTriangleCount h₀ h' (thinTop B ν η) R' eL G₂ → IsDiscCount h' Rp eL dR →
          ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
            (τ : MatchedGenerator L h.diagram eL ≃ MatchedGenerator L h₀.diagram eL)
            (τ' : MatchedGenerator L h₀.diagram eL ⊕ (ι ⊕ ι) ≃ MatchedGenerator L h'.diagram eL),
            (∀ y, G₁ y (τ y) ≠ 0) ∧
            (∀ y, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ G₁ x (τ x') ≠ 0) y y) ∧
            (∀ m, G₂ m (τ' (.inl m)) ≠ 0) ∧
            (∀ m, dR (τ' (.inr (.inl m))) (τ' (.inr (.inr m))) ≠ 0) ∧
            ∀ p : MatchedGenerator L h₀.diagram eL ⊕ ι, ¬ Relation.TransGen (fun p q => p ≠ q ∧
              Sum.elim G₂ (fun m => dR (τ' (.inr (.inl m)))) p (τ' (Sum.map id Sum.inr q)) ≠ 0)
                p p := by
  obtain ⟨ε, -, hev⟩ := eventually_cappedSlide B hQ hQK hG hBG h₀ hoff harc hcor hthin
    (U := fun _ => univ) fun _ _ => univ_mem
  filter_upwards [hev, self_mem_nhdsWithin] with s ⟨h, hwave, hthin'⟩ (hs : s ≠ 0)
  choose hd₀ hx₀ hd hx e hW using hwave
  have hne : (![s, 0] : Fin 2 → ℝ) 0 ≠ ![s, 0] 1 := hs
  obtain ⟨hxx, -⟩ := (hW 0).generic 0 1 hne
  refine ⟨h, hxx, fun i => ((hW i).generic 0 1 hne).2, ?_⟩
  filter_upwards [hthin'] with ν hν
  filter_upwards [hν] with η ⟨P, h', hm⟩
  refine ⟨P, h', ?_⟩
  revert hm
  rw [hBG]
  intro hm
  choose hb hab hc hac hbc h3' E hE e' hm using hm
  let σ : ∀ i, NodeGenerator h i ≃ NodeGenerator h₀ i := fun i => (e i 0).symm.trans (e i 1)
  let pr : ∀ i, E i → NodeGenerator h' i × NodeGenerator h' i :=
    fun i m => (e' i (.inr (.inl m)), e' i (.inr (.inr m)))
  let σ' : ∀ i, NodeGenerator h₀ i → NodeGenerator h' i := fun i g => e' i (.inl g)
  refine ⟨hbc 0, h3', Partners fun i => σ i, Partners σ', Pairs pr,
    fun i => ((hW i).matched 0 1 hne _ _).1, fun i => (hm i).admissible, (hm 0).top, ?_, ?_, ?_, ?_⟩
  · intro i Δ T hT J hJ hJlim Kf hK hKlim
    filter_upwards [((hW i).matched 0 1 hne _ _).2.units Δ T hT J hJ hJlim Kf hK hKlim] with n hn
    rintro z z' ⟨g, hg, hg'⟩
    exact hn z z' ⟨(e i 0).symm g,
      (congrArg Subtype.val ((e i 0).apply_symm_apply g)).trans hg, hg'⟩
  · intro i Δ T hT J hJ hJlim Kf hK hKlim
    filter_upwards [(hm i).units Δ T hT J hJ hJlim Kf hK hKlim] with n hn
    rintro z z' ⟨g, hg, hg'⟩
    exact hg ▸ hg' ▸ hn g
  · intro i A
    filter_upwards [(hm i).unitsPair A] with J hJ
    rintro z z' ⟨m, hz, hz'⟩
    rw [← Subtype.ext hz, ← Subtype.ext hz']
    exact hJ m
  · intro A eL G₁ G₂ dR hG₁ hG₂ hR hc₁ hc₂ hcR
    refine exists_partners_of_counts h h₀ h' _ _ σ (fun i g hg => (hW i).acyclic ((e i 0).symm g)
      (Relation.TransGen.lift (e i 0).symm (fun x x' hx => ⟨fun he =>
        hx.1 ((e i 0).symm.injective he), ?_⟩) _ _ hg))
      (fun i => e' i) (fun i => (hm i).acyclic) eL hG₁ hG₂ hR hc₁ hc₂ hcR
    obtain ⟨f, hf, hfw, hnn⟩ := hx.2
    exact ⟨0, 1, _, f, by erw [Equiv.apply_symm_apply]; exact hf, hfw, hnn⟩

end FloerTheory.BorderedUniqueness.Slide

end
