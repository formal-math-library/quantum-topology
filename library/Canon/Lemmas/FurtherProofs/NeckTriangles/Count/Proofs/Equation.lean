/-
The equation of the triangles and the discs of a long neck, read on pairs.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Tori

/-!
# The equation on a long neck

A pair of a disc of the surface and one of the torus solves the equation of the family of the model
exactly when the second part is holomorphic and the first part solves the equation of the scaled
structures.  When the second part is a triangle of the torus, scaling changes nothing: where the
triangle is near a marked point the structures are the complex structure, elsewhere the cut-off is
one.  The same holds for the paths.

## Main definitions

* `FurtherProofs.NeckTriangles.IsNeckFamily`: families of structures of a long neck.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.isFamilyDisc_iff`: the equation of a pair.
* `FurtherProofs.NeckTriangles.IsNeckTriple.isFamilyDisc_iff_of_isNeckFamily`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.isFamilyDisc_iff_of_isTriangle`: that of a pair with a
  holomorphic map, or a triangle of the torus.
* `FurtherProofs.NeckTriangles.IsNeckTriple.isHolomorphicDisk_iff`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.isHolomorphicDisk_iff_of_isDisc`: the same for discs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- The open disc lies in the punctured triangle. -/
theorem ball_subset_puncturedTriangle : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
  ⟨ball_subset_closedBall hz, by
    rintro (rfl | rfl | rfl) <;> simp at hz⟩

/-- A structure of a path of the data squares to `-1` and has `J + i` invertible. -/
theorem isUnit_of_isNearlySymmetricPathFor (Δ : MultiAnalyticData D) {P : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace D.Surface D.d) :
    Scaling.modelMap (P s x) * Scaling.modelMap (P s x) = -1 ∧
      IsUnit (Scaling.modelMap (P s x) + Scaling.mulI (Fin D.d → ℂ)) := by
  obtain ⟨I, hI⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨⟨-, -, -, hV, -, -, hg⟩, -⟩ := hI 0 1
  exact ⟨ContinuousLinearMap.ext fun v => hP.1.1 s hs x v,
    (isUnit_scaling hV hg hP hs (t := 1) ⟨zero_le_one, le_rfl⟩ x).1⟩

/-- Families `G` and `G'` over the triangle, of the surface and of a long neck, whose structures at
each point are those of the neck.  They are the complex structure at the times at which the map `e`
to the torus is near a marked point. -/
structure IsNeckFamily (S : TripleSetup Δ J K V T) (C : ℝ≥0)
    (O : Set (SymmetricProductSpace D.Surface D.d)) (t : ℝ) (χ : AngleTorus → ℝ)
    (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) (β : ℂ → ℝ)
    (Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem))
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1)))
    (e : C(closedBall (0 : ℂ) 1, AngleTorus)) (G : D.FamilyOn)
    (G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn) : Prop where
  isNearlySymmetric : ∀ z ∈ puncturedTriangle,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => G z
  isMarkedStructure : ∀ z ∈ puncturedTriangle,
    IsMarkedStructure S.coord C χ O T.mark T.radius t c β Δ'.metric Θ (G z) (G' z)
  eq_I : ∀ z, e z ∈ markDiscs T.mark (2 * T.radius) →
    ∀ x, ∀ v : Fin D.d → ℂ, G z x v = Complex.I • v

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u')
include h hu

/-- **The equation of the family** on a pair. -/
theorem IsNeckTriple.isFamilyDisc_iff :
    IsFamilyDisc K' u' ↔ IsFamilyDisc (scaledAlong χ e K) u ∧
      ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z :=
  hu.isFamilyDisc_iff h.contMDiffOn h.contMDiffOn_symm fun z hz =>
    (h.structure_family z (ball_subset_puncturedTriangle hz)).intertwines

/-- **The equation of a path** on a pair. -/
theorem IsNeckTriple.isHolomorphicDisk_iff {i j : Fin 3} (hij : i < j) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j) u' ↔
      IsFamilyDisc (scaledAlong χ e fun z => J i j (stripCoordinate z)) u ∧
        ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z :=
  hu.isFamilyDisc_iff h.contMDiffOn h.contMDiffOn_symm
    (F' := fun z => J' i j (stripCoordinate z)) fun _ hz =>
      (h.structure_path i j hij _ (MultiplicityPositive.stripCoordinate_mem_Icc hz)).intertwines

/-- Off the marked points the cut-off is one along the second part of a pair. -/
theorem IsNeckTriple.cutoff_eq_one_of_notMem (hρ : ρ ≤ 2 * T.radius) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (he : diskExtension e z ∉ markDiscs T.mark (2 * T.radius)) :
    χ (diskExtension e z) = 1 := by
  refine h.cutoff_eq_one _ (crossNbhd_mono (by norm_num : (1 : ℝ) ≤ 3 / 2) ?_) fun hm =>
    he (image_mono (iUnion_mono fun i => closedBall_subset_closedBall hρ) hm)
  rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
  exact h.mem_crossNbhd (hu.mem_source _)

/-- **The equation of families of a long neck on a pair** with a holomorphic map to the torus is
that of the family of the surface. -/
theorem IsNeckTriple.isFamilyDisc_iff_of_isNeckFamily (hρ : ρ ≤ 2 * T.radius) {G : D.FamilyOn}
    {G' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
    (hG : IsNeckFamily S C O t χ c hc hdis β Δ' Θ e G G')
    (he : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z) :
    IsFamilyDisc G' u' ↔ IsFamilyDisc G u := by
  refine (hu.isFamilyDisc_iff h.contMDiffOn h.contMDiffOn_symm (F' := G') fun z hz =>
    (hG.isMarkedStructure z (ball_subset_puncturedTriangle hz)).intertwines).trans
      ((and_iff_left he).trans (isFamilyDisc_congr fun z hz x => scaledAlong_eq ?_ x))
  have hz' := ball_subset_closedBall hz
  by_cases hm : diskExtension e z ∈ markDiscs T.mark (2 * T.radius)
  · rw [diskExtension, dif_pos hz'] at hm
    exact Or.inl (hG.eq_I ⟨z, hz'⟩ hm)
  · exact Or.inr ⟨h.cutoff_eq_one_of_notMem hu hρ hz hm, fun x =>
      isUnit_of_isNearlySymmetricPathFor Δ (hG.isNearlySymmetric z
        (ball_subset_puncturedTriangle hz)) (left_mem_Icc.2 zero_le_one) x⟩

omit hu in
/-- The families of the neck are such families for the triangles of the torus. -/
theorem IsNeckTriple.isNeckFamily (he : T.IsTriangle e) :
    IsNeckFamily S C O t χ c hc hdis β Δ' Θ e K K' := by
  obtain ⟨-, τ, -, hK⟩ := S.regular_family
  exact ⟨fun z hz => (hK.2.1 z hz).1.2, h.structure_family, S.family_eq_I e he⟩

/-- **The equation of the family on a pair with a triangle of the torus** is that of the family of
the surface. -/
theorem IsNeckTriple.isFamilyDisc_iff_of_isTriangle (hρ : ρ ≤ 2 * T.radius) (he : T.IsTriangle e) :
    IsFamilyDisc K' u' ↔ IsFamilyDisc K u :=
  h.isFamilyDisc_iff_of_isNeckFamily hu hρ (h.isNeckFamily he) he.2

/-- **The equation of a path on a pair with a disc of the torus** is that of the path of the
surface. -/
theorem IsNeckTriple.isHolomorphicDisk_iff_of_isDisc (hρ : ρ ≤ 2 * T.radius) {i j : Fin 3}
    (hij : i < j) (he : T.IsDisc i j e) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j) u' ↔
      IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) (J i j) u := by
  rw [h.isHolomorphicDisk_iff hu hij, and_iff_left he.2]
  refine isFamilyDisc_congr fun z hz x => scaledAlong_eq ?_ x
  have hz' := ball_subset_closedBall hz
  by_cases hm : diskExtension e z ∈ markDiscs T.mark (2 * T.radius)
  · rw [diskExtension, dif_pos hz'] at hm
    exact Or.inl (S.path_eq_I i j hij e he ⟨z, hz'⟩ hm)
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact Or.inr ⟨h.cutoff_eq_one_of_notMem hu hρ hz hm, fun x =>
      isUnit_of_isNearlySymmetricPathFor Δ (S.regular_path i j hij).path
        (MultiplicityPositive.stripCoordinate_mem_Icc hz) x⟩

end FurtherProofs.NeckTriangles

end
