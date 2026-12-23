/-
Polygons of a glued diagram as pairs of rigid domains.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedCorners
import Canon.Lemmas.FloerTheory.BorderedPairing.Split
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# Polygons and pairs of rigid domains

The counted domains of the diagram glued from two nice bordered diagrams, normalised to vanish on
the circles, correspond to the pairs of a rigid domain without chords with a zero domain, on either
side, and to the pairs of rigid domains with one chord and its reverse (Lipshitz, Ozsváth and
Thurston, pairing through nice diagrams).

## Main definitions

* `FloerTheory.BorderedPairing.gluedPolygons`: the counted domains.
* `FloerTheory.BorderedPairing.rigidPairs`: the pairs of rigid domains.

## Main results

* `FloerTheory.BorderedPairing.exists_gluedPolygon`: matching domains glue to a polygon.
* `FloerTheory.BorderedPairing.bijOn_pieces`: the correspondence.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

section

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The zero function is a positive domain from a generator to itself. -/
theorem isPositiveDomain_zero (x : H.Generator) : Boundedness.IsPositiveDomain H x x 0 where
  eq_on_regions _ _ _ _ := rfl
  nonneg _ _ := le_rfl
  baseRay _ _ := rfl
  corners p hp := by
    obtain ⟨Ψ, hΨ, hax⟩ := exists_straightening H hp
    exact ⟨Ψ, hΨ, hax, by simp [CornerChart.alternatingSum]⟩

/-- The values of a rigid domain without chords in the sectors are zero. -/
theorem rigidDomains_nil_sectorPoint {x y : H.Generator} {n : H.Surface → ℤ}
    (hn : n ∈ rigidDomains H x y []) (j : Fin (4 * k + 1)) : n (H.sectorPoint j) = 0 :=
  (hn.2.2.1 j).trans (by rw [sectorProfile_nil, Nat.cast_zero])

/-- The zero function is no rigid domain. -/
theorem zero_notMem_rigidDomains_nil (x y : H.Generator) :
    (0 : H.Surface → ℤ) ∉ rigidDomains H x y [] := fun h => by
  have h1 := h.2.2.2
  rw [show (0 : H.Surface → ℤ) = fun _ => 0 from rfl, embeddedIndex_zero] at h1
  exact zero_ne_one h1

/-- The zero function has no chord. -/
theorem zero_notMem_rigidDomains_chord (x y : H.Generator) {c : Fin (4 * k) × Fin (4 * k)}
    (hc : c.1 < c.2) : (0 : H.Surface → ℤ) ∉ rigidDomains H x y [{c}] := fun h => by
  have h1 := h.2.2.1 ⟨c.2, by omega⟩
  rw [sectorProfile_singleton, if_pos ⟨hc, le_rfl⟩] at h1
  simp at h1

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

/-- The domains counted from `z` to `w` in the glued diagram, zero on the circles. -/
def gluedPolygons (z w : (gluedDiagram H₁ H₂ hd).Generator) :
    Set (GluedSurface H₁ H₂ → ℤ) :=
  {f | (∀ p ∈ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂), f p = 0) ∧
    BP.IsPolygonClass (gluedDiagram H₁ H₂ hd) z w f}

/-- The pairs of rigid domains from the pair `x` to the pair `y`: one without chords beside a zero
domain of equal ends, or two with one chord and its reverse. -/
def rigidPairs (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator) :
    Set ((H₁.Surface → ℤ) × (H₂.Surface → ℤ)) :=
  {p | (x₂ = y₂ ∧ p.2 = 0 ∧ p.1 ∈ rigidDomains H₁ x₁ y₁ []) ∨
    (x₁ = y₁ ∧ p.1 = 0 ∧ p.2 ∈ rigidDomains H₂ x₂ y₂ []) ∨
    ∃ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 ∧ p.1 ∈ rigidDomains H₁ x₁ y₁ [{c}] ∧
      p.2 ∈ rigidDomains H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}]}

/-- The two parts of a function on the glued surface. -/
def pieces (f : GluedSurface H₁ H₂ → ℤ) : (H₁.Surface → ℤ) × (H₂.Surface → ℤ) :=
  (pieceDomain H₁ (left H₁ H₂) f, pieceDomain H₂ (right H₁ H₂) f)

/-- The values of a class are constant on the regions of the glued surface. -/
theorem eq_on_regions_glued {z w : (gluedDiagram H₁ H₂ hd).Generator}
    {f : GluedSurface H₁ H₂ → ℤ}
    {φ : WhitneyClass (torus (range ∘ (gluedDiagram H₁ H₂ hd).lower))
      (torus (range ∘ (gluedDiagram H₁ H₂ hd).upper)) z.1 w.1}
    (hf : FloerAnalysis.IsDomain (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) φ f) :
    ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
      ∀ p' ∈ connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p := by
  have hrc : (gluedPair H₁ H₂ hd).IsRegionConstant f :=
    Cells.CurvePair.isRegionConstant_of_isDomain hf
  have hoff := offCurves_glued_eq H₁ H₂ hd
  intro p hp p' hp'
  refine hrc p (hoff.symm.subset hp) p' ?_
  rw [← hoff] at hp'
  exact hp'

variable {z w : (gluedDiagram H₁ H₂ hd).Generator} {x₁ y₁ : H₁.Generator} {x₂ y₂ : H₂.Generator}
  (h₁ : IsNiceBordered H₁) (h₂ : IsNiceBordered H₂)
  (hd₂ : 2 ≤ H₁.genus + H₂.genus) (hform : BP.HasIndexFormula (gluedDiagram H₁ H₂ hd))
  (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
    range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1)
  (hw : ∀ t, SymmetricProductSpace.mk t = w.1 →
    range t = left H₁ H₂ '' y₁.1 ∪ right H₁ H₂ '' y₂.1)
include h₁ h₂ hd₂ hform hz hw

omit h₁ h₂ hd₂ hz hw in
/-- A counted domain has index one. -/
theorem index_gluedPolygon {f : GluedSurface H₁ H₂ → ℤ} (hf : f ∈ gluedPolygons H₁ H₂ hd z w) :
    ∃ φ : WhitneyClass (torus (range ∘ (gluedDiagram H₁ H₂ hd).lower))
        (torus (range ∘ (gluedDiagram H₁ H₂ hd).upper)) z.1 w.1,
      FloerAnalysis.IsDomain (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper) φ f ∧
        FloerAnalysis.eulerMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
            (range ∘ (gluedDiagram H₁ H₂ hd).upper) f +
          FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
            (range ∘ (gluedDiagram H₁ H₂ hd).upper) f z.1 +
          FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
            (range ∘ (gluedDiagram H₁ H₂ hd).upper) f w.1 = 1 := by
  obtain ⟨-, ⟨φ, hφ, hμ⟩, -⟩ := hf
  exact ⟨φ, hφ, ((hform z w φ).2 1 f hμ hφ).symm.trans Int.cast_one⟩

/-- **Matching positive domains of total index one glue to a polygon.** -/
theorem exists_gluedPolygon {n₁ : H₁.Surface → ℤ} {n₂ : H₂.Surface → ℤ}
    (hc₁ : ∀ a ∈ H₁.alphaSet ∪ H₁.betaSet, n₁ a = 0)
    (hc₂ : ∀ a ∈ H₂.alphaSet ∪ H₂.betaSet, n₂ a = 0)
    (hP₁ : Boundedness.IsPositiveDomain H₁ x₁ y₁ n₁)
    (hP₂ : Boundedness.IsPositiveDomain H₂ x₂ y₂ n₂)
    (hm : ∀ j, n₁ (H₁.sectorPoint j) = n₂ (H₂.sectorPoint j.rev))
    (hμ : H₁.embeddedIndex x₁ y₁ n₁ [] + H₂.embeddedIndex x₂ y₂ n₂ [] = 1) :
    ∃ f ∈ gluedPolygons H₁ H₂ hd z w, pieces H₁ H₂ f = (n₁, n₂) := by
  obtain ⟨f, hf0, hf, hp₁, hp₂⟩ :=
    exists_glued_domain H₁ H₂ hP₁.eq_on_regions hP₂.eq_on_regions hm hc₁ hc₂
  subst hp₁ hp₂
  have hoff := offCurves_glued_eq H₁ H₂ hd
  have hreg : ∀ p ∈ offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper), ∀ q ∈ connectedComponentIn
        (offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper)) p, f q = f p := fun p hp q hq => by
    refine hf p (hoff.subset hp) q ?_
    rw [← hoff]
    exact hq
  have hpos : ∀ p ∈ offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper), 0 ≤ f p := fun p hp => by
    rcases exists_piece_or_neck H₁ H₂ (hoff.subset hp) with
      ⟨a, ha, ha', rfl⟩ | ⟨b, hb, hb', rfl⟩ | ⟨r, hr, θ, -, j, hj, rfl⟩
    · rw [← pieceDomain_of_notMem (f := f) ha' ha]
      exact hP₁.nonneg a ha'
    · rw [← pieceDomain_of_notMem (f := f) hb' hb]
      exact hP₂.nonneg b hb'
    · rw [apply_neck H₁ H₂ hf ⟨by linarith [hr.1], by linarith [hr.2]⟩ hj]
      exact hP₁.nonneg _ (H₁.sectorPoint_notMem j)
  have hbp : f (gluedBasepoint H₁ H₂) = 0 := by
    have h := apply_neck H₁ H₂ hf (r := 1 / 4) ⟨by norm_num, by norm_num⟩ (θ := 0) (j := 0)
      ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, fun q =>
        ⟨fun h => absurd h (by simp), fun _ => (neckAngle_mem H₁ H₂ q _).2⟩⟩
    refine h.trans ?_
    obtain ⟨a, ha⟩ : H₁.baseRay.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [← apply_baseRay H₁ hP₁.eq_on_regions ha]
    exact hP₁.baseRay a ha
  have hK := hasCorners_of_pieces H₁ H₂ hd z hz w hw hf hP₁.corners hP₂.corners
  obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners
    (D := gluedDiagram H₁ H₂ hd) hd₂ z w hreg hK
  have hindex := index_glued H₁ H₂ hd hf hbp h₁ h₂ z w hz hw
  obtain ⟨μ, hμ', -⟩ := (hform z w φ).1
  have hone : μ = 1 := by
    have h := ((hform z w φ).2 μ f hμ' hφ).trans (hindex.trans hμ)
    exact_mod_cast h
  subst hone
  exact ⟨f, ⟨hf0, ⟨φ, hφ, hμ'⟩, fun _ => hbp,
    Cells.isEmptyPolygon_of_index_one (isNiceDiagram_gluedDiagram H₁ H₂ hd h₁ h₂) hφ hpos
      (fun _ => hbp) ((hform z w φ).2 1 f hμ' hφ)⟩, rfl⟩

/-- A pair of rigid domains glues. -/
theorem exists_gluedPolygon_of_rigid {p : (H₁.Surface → ℤ) × (H₂.Surface → ℤ)}
    (hp : p ∈ rigidPairs H₁ H₂ x₁ y₁ x₂ y₂) :
    ∃ f ∈ gluedPolygons H₁ H₂ hd z w, pieces H₁ H₂ f = p := by
  obtain ⟨n₁, n₂⟩ := p
  rcases hp with ⟨hxy, h0, hn⟩ | ⟨hxy, h0, hn⟩ | ⟨c, hc, hn, hn'⟩
  · dsimp only at h0 hn
    subst hxy h0
    refine exists_gluedPolygon H₁ H₂ hd h₁ h₂ hd₂ hform hz hw hn.1 (fun _ _ => rfl) hn.2.1
      (isPositiveDomain_zero x₂) (fun j => rigidDomains_nil_sectorPoint hn j) ?_
    rw [show (0 : H₂.Surface → ℤ) = fun _ => 0 from rfl, embeddedIndex_zero, add_zero]
    exact hn.2.2.2
  · dsimp only at h0 hn
    subst hxy h0
    refine exists_gluedPolygon H₁ H₂ hd h₁ h₂ hd₂ hform hz hw (fun _ _ => rfl) hn.1
      (isPositiveDomain_zero x₁) hn.2.1 (fun j => (rigidDomains_nil_sectorPoint hn j.rev).symm) ?_
    rw [show (0 : H₁.Surface → ℤ) = fun _ => 0 from rfl, embeddedIndex_zero, zero_add]
    exact hn.2.2.2
  · dsimp only at hn hn'
    refine exists_gluedPolygon H₁ H₂ hd h₁ h₂ hd₂ hform hz hw hn.1 hn'.1 hn.2.1 hn'.2.1
      (fun j => ?_) ?_
    · rw [hn.2.2.1 j, hn'.2.2.1 j.rev, sectorProfile_rev]
    · have e := hn.2.2.2
      have e' := hn'.2.2.2
      rw [embeddedIndex_singleton _ _ _ hc] at e
      rw [embeddedIndex_singleton _ _ _ (c := (c.2.rev, c.1.rev)) (Fin.rev_lt_rev.2 hc)] at e'
      linarith

omit hd₂ in
/-- The parts of a counted domain are a pair of rigid domains. -/
theorem pieces_mem_rigidPairs {f : GluedSurface H₁ H₂ → ℤ}
    (hf : f ∈ gluedPolygons H₁ H₂ hd z w) :
    pieces H₁ H₂ f ∈ rigidPairs H₁ H₂ x₁ y₁ x₂ y₂ := by
  obtain ⟨φ, hφ, hμ⟩ := index_gluedPolygon H₁ H₂ hd hform hf
  rcases exists_split H₁ H₂ hd hz hw h₁ h₂ hφ hf.2.nonneg (hf.2.2.1 ⟨0, Nat.one_pos⟩) hμ with
    ⟨e, h0, hn⟩ | ⟨e, h0, hn⟩ | hc
  exacts [.inl ⟨e, funext h0, hn⟩, .inr (.inl ⟨e, funext h0, hn⟩), .inr (.inr hc)]

/-- **The counted domains are the pairs of rigid domains.** -/
theorem bijOn_pieces :
    BijOn (pieces H₁ H₂) (gluedPolygons H₁ H₂ hd z w) (rigidPairs H₁ H₂ x₁ y₁ x₂ y₂) := by
  refine ⟨fun f hf => pieces_mem_rigidPairs H₁ H₂ hd h₁ h₂ hform hz hw hf, fun f hf g hg he => ?_,
    fun p hp => exists_gluedPolygon_of_rigid H₁ H₂ hd h₁ h₂ hd₂ hform hz hw hp⟩
  obtain ⟨φ, hφ, -⟩ := index_gluedPolygon H₁ H₂ hd hform hf
  obtain ⟨ψ, hψ, -⟩ := index_gluedPolygon H₁ H₂ hd hform hg
  have h := eqOn_of_pieces H₁ H₂ (eq_on_regions_glued H₁ H₂ hd hφ)
    (eq_on_regions_glued H₁ H₂ hd hψ) (congrArg Prod.fst he) (congrArg Prod.snd he)
  funext p
  by_cases hp : p ∈ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂)
  · rw [hf.1 p hp, hg.1 p hp]
  · exact h hp

omit h₁ h₂ hd₂ hform hz hw in
/-- A nice diagram has finitely many counted domains. -/
theorem finite_gluedPolygons (hg : IsNiceDiagram (univ : Set (gluedDiagram H₁ H₂ hd).Surface)
    (gluedDiagram H₁ H₂ hd).lower (gluedDiagram H₁ H₂ hd).upper
    (range (gluedDiagram H₁ H₂ hd).w)) :
    (gluedPolygons H₁ H₂ hd z w).Finite := by
  classical
  obtain ⟨n, dom, hdom⟩ := BP.exists_isPolygonList hg z w
  refine (Set.finite_range fun i (p : GluedSurface H₁ H₂) =>
    if p ∈ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂) then 0
      else dom i p).subset fun f hf => ?_
  obtain ⟨i, hi⟩ := hdom.surjective f hf.2
  refine ⟨i, funext fun p => ?_⟩
  dsimp only
  split_ifs with hp
  · exact (hf.1 p hp).symm
  · exact (hi ((offCurves_glued_eq H₁ H₂ hd).symm.subset hp)).symm

omit h₁ h₂ hd₂ hform hz hw in
/-- A counted domain is one of the normalised ones off the curves. -/
theorem exists_gluedPolygon_eqOn {f : GluedSurface H₁ H₂ → ℤ}
    (hf : BP.IsPolygonClass (gluedDiagram H₁ H₂ hd) z w f) :
    ∃ g ∈ gluedPolygons H₁ H₂ hd z w,
      EqOn f g (offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper)) := by
  classical
  have h : EqOn f (fun p => if p ∈ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂)
      then 0 else f p) (offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper)) := fun p hp =>
    (if_neg ((offCurves_glued_eq H₁ H₂ hd).subset hp)).symm
  exact ⟨_, ⟨fun p hp => if_pos hp, hf.congr h⟩, h⟩

end FloerTheory.BorderedPairing
