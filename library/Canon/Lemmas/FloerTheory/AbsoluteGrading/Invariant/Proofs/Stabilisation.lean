/-
Stabilisations keep a degree on graded sets.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinModelInvariance

/-!
# Graded equivalence under stabilisations

For each multiplicity a model next to the basepoint has the counts of the diagram up to it under a
bijection that keeps relative degrees, and a diffeomorphism carries the model to the given
stabilisation.  So the counts on a graded set and the set over it are matched.  Every generator of
the stabilised diagram lies over one of the same degree, and this fixes the shift: a translate of
a finite set of rationals that is contained in the set is the set itself.

## Main results

* `FloerTheory.AbsoluteGrading.holdsAtRegularPaths_matched_of_isStabilisationMap`: matched counts.
* `FloerTheory.AbsoluteGrading.areDegreeKeptEquivalentOn_of_isStabilisationMap`: stabilisations.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open FloerAnalysis.PointedDiagram FloerAnalysis.Stab

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **Pinning by a map**: a bijection that shifts the degrees by a constant keeps them when some
map backwards keeps them. -/
theorem degree_eq_of_map {G G' : Type*} [Finite G] {δ : G → ℚ} {δ' : G' → ℚ} (g : G ≃ G')
    (hg : ∀ x y, δ' (g x) - δ x = δ' (g y) - δ y) {u : G' → G} (hu : ∀ y, δ (u y) = δ' y) (x : G) :
    δ' (g x) = δ x := by
  have : Nonempty G := ⟨x⟩
  obtain ⟨a, ha⟩ := Finite.exists_max δ
  obtain ⟨b, hb⟩ := Finite.exists_min δ
  have h1 := hu (g a)
  have h2 := ha (u (g a))
  have h3 := hu (g b)
  have h4 := hb (u (g b))
  linarith [hg x a, hg x b]

variable {δ : PointedDegree} {D D' : PointedDiagram} {p : D.Surface}
  {f : OpenPartialHomeomorph D.Surface D'.Surface} {S : Set D.Generator} {S' : Set D'.Generator}

/-- **A stabilisation matches the counts** on a closed set and the set over it. -/
theorem holdsAtRegularPaths_matched_of_isStabilisationMap (hk : D.k = 1) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) (hf : IsStabilisationMap D D' p f) (hw : f '' range D.w = range D'.w)
    (hp : ∃ m, p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (hSS' : IsStabilisedSet f S S') (N : ℕ) :
    D'.k = 1 ∧ HoldsAtRegularPaths (fun _ _ => AreMatchedEquivalentUpTo N) D S D' S' := by
  obtain ⟨c, hc, hdis, f₁, m, m', A, J, A₁, K, hJ, hK, hm, hf₁, hw₁, h⟩ :=
    exists_model_setCount_eq hk hD N
  obtain ⟨Φ, hΦd, himg⟩ := exists_modelDiffeomorph hk hf hw hp ⟨m, hm⟩ hf₁ hw₁
  set S₁ := stabilisedSet (modelDiagram D c hc hdis) f₁ S
  have hS₁ : IsStabilisedSet f₁ S S₁ := isStabilisedSet_stabilisedSet hf₁ S
  have himg₁ := himg S S' hSS' S₁ hS₁
  have hS₁' : IsClassClosed (modelDiagram D c hc hdis) S₁ := hS'.of_isImageSet hΦd himg₁
  obtain ⟨hadm, hk₁⟩ := admissible_and_k_of_isStabilisationAt hk hD
    (isStabilisationAt_model hc hdis)
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq Φ.injective hΦd.2.2.2).trans hk₁
  have hanti := hasDomainAntichain_of_isAdmissible hD S
  have hanti₁ := hasDomainAntichain_of_isAdmissible hadm S₁
  have hρ := isStepRelation_areMatchedEquivalentUpTo N
  obtain ⟨e, hd, he⟩ := h S S₁ hS₁
  refine ⟨hk', (HoldsAtRegularPaths.of_paths hρ.isCountRelation hJ hK
    (hρ.refl ⟨hk, hanti, hS⟩) (hρ.refl ⟨hk₁, hanti₁, hS₁'⟩)
    (hρ.of_eq ⟨hk, hanti, hS⟩ ⟨hk₁, hanti₁, hS₁'⟩ hJ hK e m m' hd he)).trans hρ.isCountRelation
    (hk₁.symm ▸ Nat.one_pos) ?_⟩
  exact hρ.holdsAtRegularPaths_of_isPointedDiffeomorphism hasPlusPersistence hk₁ Φ hΦd
    ⟨hk₁, hanti₁, hS₁'⟩ ⟨hk', hasDomainAntichain_of_isAdmissible hD' S', hS'⟩ himg₁

/-- **A stabilisation next to the basepoint keeps the degree** on a graded closed set and the set
over it. -/
theorem areDegreeKeptEquivalentOn_of_isStabilisationMap (hδ : IsMoveDegree δ) (hk : D.k = 1)
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (hf : IsStabilisationMap D D' p f)
    (hw : f '' range D.w = range D'.w)
    (hp : ∃ m, p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (hSS' : IsStabilisedSet f S S')
    (hgr : IsGradedSet D S) : AreDegreeKeptEquivalentOn δ D S D' S' := by
  have hm := holdsAtRegularPaths_matched_of_isStabilisationMap hk hD hD' hf hw hp hS hS' hSS'
  have hk' := (hm 0).1
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J, hJ⟩ := exists_isPlusRegular A
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  obtain ⟨-, -, g, hg, -, -⟩ := (hm 0).2 A A' J J' hJ hJ' ⟨0, by omega⟩ ⟨0, by omega⟩
  have hgr' : IsGradedSet D' S' := hgr.of_equiv g hg
  choose u hu using fun y : S' => (hf.existsUnique_over y.1).exists
  have := D.finite_generator
  refine areDegreeKeptEquivalentOn_of_matched hδ hk hk' hgr (fun N => (hm N).2) g
    fun x => degree_eq_of_map (δ := setPotential δ D S) (δ' := setPotential δ D' S') g
      (fun a b => ?_) (u := fun y => ⟨u y, (hSS' _ y.1 (hu y)).2 y.2⟩) (fun y => ?_) x
  · obtain ⟨d, hd⟩ := (hgr a.1 a.2 b.1 b.2).exists
    have h₁ := hδ.sub_eq hk hgr a b d hd
    have h₂ := hδ.sub_eq hk' hgr' _ _ d ((hg a b d).2 hd)
    linarith
  · exact (hδ.stabilisation D D' p f hk hf hw hp _ y.1 (hu y)
      (hgr.isTorsionAt ((hSS' _ y.1 (hu y)).2 y.2))).symm

end FloerTheory.AbsoluteGrading

end
