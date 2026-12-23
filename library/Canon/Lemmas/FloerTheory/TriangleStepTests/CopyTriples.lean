/-
The triple-diagrams of the parallel copies of the circles of the standard torus.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.PermutedBoundary
import Canon.Lemmas.FloerTheory.TriangleStepTests.ParallelCopies
import Canon.Lemmas.FloerAnalysis.Naturality.TripleAdmissible
import Canon.Lemmas.FloerAnalysis.Naturality.TripleData
import Canon.Lemmas.FloerAnalysis.TripleDiagram.CharacteristicVectors
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily

/-!
# Triple-diagrams of parallel copies in genus one

A parallel copy of one of the two standard circles is the third family of a triple-diagram that is
not weakly admissible: the annulus between the circle and its copy is a periodic domain of one sign.
But the standard diagram is admissible; and so is the triple for a structure that is not torsion on
the pair of the circle and its copy.  Nothing here mentions steps.

## Main definitions and results

* `FloerTheory.ParallelCopies.upperData`, `lowerData`: data for the triangles of the triples.
* `FloerTheory.ParallelCopies.not_isAdmissibleDiagram_upper`, `not_isAdmissibleDiagram_lower`: the
  annuli.
* `FloerTheory.ParallelCopies.isAdmissibleFor_base`: the standard diagram.
* `FloerTheory.ParallelCopies.upperVector`, `lowerVector`: twice the multiplicity in the annulus.
* `FloerTheory.ParallelCopies.isWeaklyAdmissibleTripleFor_vectors`: the triples are weakly admissible
  for these vectors.
-/

open scoped Manifold ContDiff Real
open Set Topology HeegaardFloer FloerAnalysis
open CliffordFinger TorusSphereMaps TorusCircles StabilisationExample
open FloerTheory.CliffordMoves

noncomputable section

namespace FloerTheory.ParallelCopies

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Data for the triangles of the copy of the upper circle. -/
abbrev upperData : TripleData (X := baseSphere) base :=
  IsTripleDiagram.triangleData (γ := upperCopy) (isTripleDiagram_of_third (X := baseSphere)
      (isSmoothEmbedding_longitudeCurve _)
      (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h) upperCopy_triple.2.2)
    (fun i j s t _ => velocity_cross _ _ i j s t) upperCopy_triple.1 upperCopy_triple.2.1 one_pos

/-- Data for the triangles of the copy of the lower circle. -/
abbrev lowerData : TripleData (X := baseSphere) base :=
  IsTripleDiagram.triangleData (γ := lowerCopy) (isTripleDiagram_of_third (X := baseSphere)
      (isSmoothEmbedding_meridianCurve _)
      (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h) lowerCopy_triple.2.2.2)
    lowerCopy_triple.1 lowerCopy_triple.2.1 lowerCopy_triple.2.2.1 one_pos

/-! ### The triples are not admissible -/

/-- **The upper circle and its copy are not an admissible pair**: the annulus between them is a
periodic domain with no negative multiplicity. -/
theorem not_isAdmissibleDiagram_upper :
    ¬ Manifold3.IsAdmissibleDiagram (base.lowerBody ∩ base.upperBody)
      (fun i => base.inclusion ∘ base.upper i) (fun i => base.inclusion ∘ upperData.third i)
      {base.inclusion base.basepoint} := fun h => by
  obtain ⟨p, hp, hp1⟩ := exists_annulus_one.1
  have := h _ isPeriodicDomain_upperAnnulus (fun q _ => (annuli_nonneg q).1) p
    ⟨hp.1, fun e => hp.2 (e.elim (fun e => Or.inl (Or.inr e)) Or.inr)⟩
  exact one_ne_zero (hp1.symm.trans this)

/-- **The lower circle and its copy are not an admissible pair.** -/
theorem not_isAdmissibleDiagram_lower :
    ¬ Manifold3.IsAdmissibleDiagram (base.lowerBody ∩ base.upperBody)
      (fun i => base.inclusion ∘ base.lower i) (fun i => base.inclusion ∘ lowerData.third i)
      {base.inclusion base.basepoint} := fun h => by
  obtain ⟨p, hp, hp1⟩ := exists_annulus_one.2
  have := h _ (isPeriodicDomain_swap isPeriodicDomain_lowerAnnulus)
    (fun q _ => (annuli_nonneg q).2) p
    ⟨hp.1, fun e => hp.2 (e.elim (fun e => Or.inl (Or.inr e)) fun e => Or.inl (Or.inl e))⟩
  exact one_ne_zero (hp1.symm.trans this)

/-- The standard diagram is admissible: it has no periodic domain but zero. -/
theorem isAdmissibleFor_base (f : Flavour) (s : baseSphere.SpinClass) :
    (base : AnalyticDiagram baseSphere.orientation).IsAdmissibleFor f s := by
  have hsc := base.isDiagram.complexStructure
  have key : ∀ P, Manifold3.IsPeriodicDomain (base.lowerBody ∩ base.upperBody)
      (Manifold3.circleSet fun i => base.inclusion ∘ base.lower i)
      (Manifold3.circleSet fun i => base.inclusion ∘ base.upper i)
      {base.inclusion base.basepoint} P →
      ¬ ∃ y ∈ (base.lowerBody ∩ base.upperBody) \
        ((Manifold3.circleSet fun i => base.inclusion ∘ base.lower i) ∪
          Manifold3.circleSet fun i => base.inclusion ∘ base.upper i), P y ≠ 0 := by
    rintro P hP ⟨y, hy, hne⟩
    exact hne (periodicDomain_eq_zero (γ := lowerCircle) (δ := upperCircle) hsc.isEmbedding
      hsc.range_eq ⟨trivial, fun e => e.elim basept_notMem.1.1 basept_notMem.1.2⟩
      isPreconnected_compl_standard hP y hy)
  exact ⟨fun _ P hP hne => absurd hne (key P hP), fun _ P hP hne => absurd hne (key P hP)⟩

/-! ### A structure that is not torsion on the pair -/

/-- An angle between those of a circle and its copy. -/
abbrev between : Circle := Circle.exp (-(π * 3 / 4))

/-- Off the angles of a circle and its copy every angle is joined to zero or to the one between. -/
theorem mem_component_of_ne {u : Circle} (h : u ≠ Circle.exp π)
    (h' : u ≠ Circle.exp π * rightAngle) :
    u ∈ connectedComponentIn {Circle.exp π, Circle.exp π * rightAngle}ᶜ 1 ∨
      u ∈ connectedComponentIn {Circle.exp π, Circle.exp π * rightAngle}ᶜ between := by
  have hπ := Real.pi_pos
  have e : Circle.exp π * rightAngle = Circle.exp (-(π / 2)) := by
    rw [← Circle.exp_add, Circle.exp_eq_exp]
    exact ⟨1, by ring⟩
  have key : ∀ a b s t : ℝ, -π ≤ a → b ≤ π → -(π / 2) ∉ Ioo a b → s ∈ Ioo a b → t ∈ Ioo a b →
      Circle.exp t ∈ connectedComponentIn {Circle.exp π, Circle.exp π * rightAngle}ᶜ
        (Circle.exp s) := fun a b s t ha hb hab hs ht => by
    refine (isPreconnected_Ioo.image _
      Circle.exp.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hs) ?_
      (mem_image_of_mem _ ht)
    rintro _ ⟨r, hr, rfl⟩ hr'
    rw [e] at hr'
    have hI : r ∈ Ioc (-π) π := ⟨ha.trans_lt hr.1, hr.2.le.trans hb⟩
    rcases hr' with hr' | hr'
    · have := Circle.injective_arg.eq_iff.2 hr'
      rw [Circle.arg_exp hI.1 hI.2, Circle.arg_exp (by linarith) le_rfl] at this
      exact (hr.2.trans_le hb).ne this
    · have := Circle.injective_arg.eq_iff.2 hr'
      rw [Circle.arg_exp hI.1 hI.2, Circle.arg_exp (by linarith) (by linarith)] at this
      exact hab (this ▸ hr)
  have h1 := Complex.neg_pi_lt_arg (u : ℂ)
  have h2 : (u : ℂ).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun h0 =>
    h (by rw [← h0, Circle.exp_arg])
  have h3 : (u : ℂ).arg ≠ -(π / 2) := fun h0 => h' (by rw [e, ← h0, Circle.exp_arg])
  rw [← Circle.exp_arg u]
  rcases h3.lt_or_gt with h3 | h3
  · exact Or.inr (key (-π) (-(π / 2)) _ _ le_rfl (by linarith) (by simp) ⟨by linarith, by linarith⟩
      ⟨h1, h3⟩)
  · rw [← Circle.exp_zero]
    exact Or.inl (key (-(π / 2)) π _ _ (by linarith) le_rfl (by simp) ⟨by linarith, by linarith⟩
      ⟨h3, h2⟩)

/-- That angle is another one than those two and zero. -/
theorem between_ne : between ≠ Circle.exp π ∧ between ≠ Circle.exp π * rightAngle := by
  have hπ := Real.pi_pos
  have key : ∀ t ∈ Ioc (-π) π, t ≠ -(π * 3 / 4) → between ≠ Circle.exp t := fun t ht hne h => by
    have := congrArg (fun u : Circle => (u : ℂ).arg) h
    change ((between : Circle) : ℂ).arg = (Circle.exp t : ℂ).arg at this
    rw [Circle.arg_exp (by linarith) (by linarith), Circle.arg_exp ht.1 ht.2] at this
    exact hne this.symm
  refine ⟨key π ⟨by linarith, le_rfl⟩ (by linarith), ?_⟩
  rw [show Circle.exp π * rightAngle = Circle.exp (-(π / 2)) by
    rw [← Circle.exp_add, Circle.exp_eq_exp]
    exact ⟨1, by ring⟩]
  exact key _ ⟨by linarith, by linarith⟩ (by linarith)

/-- A circle and its copy do not cross. -/
theorem algebraicIntersection_copy (i j : Fin (1 + 1 - 1)) :
    algebraicIntersection (upperCircle i) (upperCopy j) = 0 ∧
      algebraicIntersection (lowerCircle i) (lowerCopy j) = 0 := by
  have key : ∀ {γ δ : Circle → AngleTorus}, (∀ s t, γ s ≠ δ t) → algebraicIntersection γ δ = 0 :=
    fun {γ δ} h => by
      unfold algebraicIntersection
      rw [show {p : Circle × Circle | γ p.1 = δ p.2} = ∅ from
        eq_empty_of_forall_notMem fun p hp => h _ _ hp, finsum_mem_empty]
  exact ⟨key fun s t h => copyAngle_ne.1 (congrArg Prod.fst h).symm,
    key fun s t h => copyAngle_ne.1 (congrArg Prod.snd h).symm⟩

/-- The annulus between the upper circle and its copy has a point off the circles. -/
theorem between_mem_offTriple :
    AngleTorus.mk between 1 ∈ offTriple lowerCircle upperCircle upperCopy ∧
      AngleTorus.mk 1 between ∈ offTriple upperCircle lowerCircle lowerCopy := by
  refine ⟨?_, ?_⟩ <;> rintro ((h | h) | h)
  · exact copyAngle_ne.2.2 ((mem_meridian (c := Circle.exp π)).1 h).symm
  · exact between_ne.1 ((mem_longitude (c := Circle.exp π)).1 h)
  · exact between_ne.2 (mem_longitude.1 h)
  · exact copyAngle_ne.2.2 ((mem_longitude (c := Circle.exp π)).1 h).symm
  · exact between_ne.1 ((mem_meridian (c := Circle.exp π)).1 h)
  · exact between_ne.2 (mem_meridian.1 h)

/-- Where all pairs of families but the last have connected complements and each region of the last
has the basepoint or the point `q`, the triple is weakly admissible for twice the multiplicity at
`q`. -/
theorem isWeaklyAdmissibleTripleFor_twiceAt {a b c : Fin (1 + 1 - 1) → Circle → AngleTorus}
    {q : AngleTorus} (hT : IsPointedTriple a b c basept)
    (h : ∀ i j, algebraicIntersection (b i) (c j) = 0) (hq : q ∈ offTriple a b c)
    (hab : IsPreconnected (univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b)))
    (hac : IsPreconnected (univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet c)))
    (hbc : ∀ p ∈ univ \ (Manifold3.circleSet b ∪ Manifold3.circleSet c),
      p ∈ connectedComponentIn (univ \ (Manifold3.circleSet b ∪ Manifold3.circleSet c)) basept ∨
        p ∈ connectedComponentIn (univ \ (Manifold3.circleSet b ∪ Manifold3.circleSet c)) q) :
    IsWeaklyAdmissibleTripleFor (CharacteristicVector.twiceAt (z := basept) h hq) := by
  rintro _ P₁ P₂ P₃ ⟨-, ⟨p, hp, hne⟩, h₁, h₂, h₃, rfl⟩ hk
  obtain ⟨-, ha, hb, hc, -⟩ := id hT
  have v₁ := periodicDomain_eq_zero (M := AngleTorus) (S := univ) IsEmbedding.id range_id
    ⟨trivial, fun e => e.elim ha.2.2.2 hb.2.2.2⟩ hab h₁
  have v₃ := periodicDomain_eq_zero (M := AngleTorus) (S := univ) IsEmbedding.id range_id
    ⟨trivial, fun e => e.elim ha.2.2.2 hc.2.2.2⟩ hac h₃
  rw [CharacteristicVector.twiceAt_apply _ _ (hT.isTriplyPeriodicDomain.1 h₁),
    CharacteristicVector.twiceAt_apply _ _ (hT.isTriplyPeriodicDomain.2.1 h₂),
    CharacteristicVector.twiceAt_apply _ _ (hT.isTriplyPeriodicDomain.2.2 h₃),
    v₁ q ⟨trivial, fun e => hq (Or.inl e)⟩, v₃ q ⟨trivial, fun e => hq (e.imp_left Or.inl)⟩] at hk
  have hz : basept ∈ univ \ (Manifold3.circleSet b ∪ Manifold3.circleSet c) :=
    ⟨trivial, fun e => e.elim hb.2.2.2 hc.2.2.2⟩
  have hq' : q ∈ univ \ (Manifold3.circleSet b ∪ Manifold3.circleSet c) :=
    ⟨trivial, fun e => hq (e.imp_left Or.inr)⟩
  have v₂ : P₂ p = 0 := by
    rcases hbc p ⟨trivial, fun e => hp (e.imp_left Or.inr)⟩ with hp' | hp'
    · exact (h₂.1 _ hz p hp').trans (h₂.2.1 _ rfl)
    · rw [h₂.1 _ hq' p hp']
      omega
  refine absurd ?_ hne
  rw [Pi.add_apply, Pi.add_apply, v₁ p ⟨trivial, fun e => hp (Or.inl e)⟩, v₂,
    v₃ p ⟨trivial, fun e => hp (e.imp_left Or.inl)⟩]
  rfl

/-- Twice the multiplicity in the annulus between the upper circle and its copy. -/
def upperVector : CharacteristicVector base.lower base.upper upperData.third base.basepoint :=
  .twiceAt (fun i j => (algebraicIntersection_copy i j).1) between_mem_offTriple.1

/-- Twice the multiplicity in the annulus between the lower circle and its copy. -/
def lowerVector : CharacteristicVector base.upper base.lower lowerData.third base.basepoint :=
  .twiceAt (fun i j => (algebraicIntersection_copy i j).2) between_mem_offTriple.2

/-- The vectors are zero on the pairs other than that of a circle and its copy. -/
theorem vectors_eq_zero {P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℤ} {a b : Circle}
    (hP : Manifold3.IsPeriodicDomain (lowerTorus ∩ upperTorus)
      (Manifold3.circleSet fun i => torusEmbed ∘ meridianCurve a i)
      (Manifold3.circleSet fun i => torusEmbed ∘ longitudeCurve b i) {torusEmbed basept} P)
    (ha : a ≠ 1) (hb : b ≠ 1) :
    (between ≠ b → upperVector (P ∘ torusEmbed) = 0) ∧
      (between ≠ a → lowerVector (P ∘ torusEmbed) = 0) := by
  have hι : IsEmbedding torusEmbed := base.isDiagram.complexStructure.isEmbedding
  have key : ∀ q, q ∉ Manifold3.circleSet (meridianCurve a) →
      q ∉ Manifold3.circleSet (longitudeCurve b) → P (torusEmbed q) = 0 := fun q h h' => by
    refine periodicDomain_eq_zero hι range_torusEmbed ⟨trivial, fun e => e.elim
      (fun e => ha (mem_meridian.1 e).symm) fun e => hb (mem_longitude.1 e).symm⟩
      (isPreconnected_compl a b).1 hP _ ⟨range_torusEmbed ▸ mem_range_self q, ?_⟩
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp]
    exact fun e => e.elim (fun e => h (hι.injective.mem_set_image.1 e))
      fun e => h' (hι.injective.mem_set_image.1 e)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key (AngleTorus.mk between 1) (fun e => ha (mem_meridian.1 e).symm)
      fun e => h (mem_longitude.1 e)
    by_cases hT : IsTriplyPeriodicDomain base.lower base.upper upperData.third base.basepoint
      (P ∘ torusEmbed)
    · exact (CharacteristicVector.twiceAt_apply _ _ hT).trans
        ((congrArg (fun n : ℤ => 2 * n) this).trans (mul_zero 2))
    · exact upperVector.eq_zero _ hT
  · have := key (AngleTorus.mk 1 between) (fun e => h (mem_meridian.1 e))
      fun e => hb (mem_longitude.1 e).symm
    by_cases hT : IsTriplyPeriodicDomain base.upper base.lower lowerData.third base.basepoint
      (P ∘ torusEmbed)
    · exact (CharacteristicVector.twiceAt_apply _ _ hT).trans
        ((congrArg (fun n : ℤ => 2 * n) this).trans (mul_zero 2))
    · exact lowerVector.eq_zero _ hT

/-- **The triples are weakly admissible for these vectors.** -/
theorem isWeaklyAdmissibleTripleFor_vectors :
    IsWeaklyAdmissibleTripleFor upperVector ∧ IsWeaklyAdmissibleTripleFor lowerVector := by
  have hC : ∀ {x u : Circle},
      u ∈ connectedComponentIn {Circle.exp π, Circle.exp π * rightAngle}ᶜ x →
        x ∈ connectedComponentIn {Circle.exp π, Circle.exp π * rightAngle}ᶜ x := fun h =>
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  refine ⟨isWeaklyAdmissibleTripleFor_twiceAt upperData.isPointedTriple _ _
    isPreconnected_compl_standard (isPreconnected_compl _ _).1 fun p hp => ?_,
    isWeaklyAdmissibleTripleFor_twiceAt lowerData.isPointedTriple.swap _ _
      (by rw [union_comm]; exact isPreconnected_compl_standard)
      (by rw [union_comm]; exact (isPreconnected_compl _ _).1) fun p hp => ?_⟩
  · have key : ∀ x, p.1 ∈ connectedComponentIn {Circle.exp π, Circle.exp π * rightAngle}ᶜ x →
        p ∈ connectedComponentIn (univ \ (Manifold3.circleSet upperCircle ∪
          Manifold3.circleSet upperCopy)) (AngleTorus.mk x 1) := fun x hx =>
      (isPreconnected_connectedComponentIn.prod (isPreconnected_univ (α := Circle))
        ).subset_connectedComponentIn (x := AngleTorus.mk x 1) ⟨hC hx, trivial⟩
        (fun (r : AngleTorus) hr => show r ∈ univ \ _ from ⟨trivial, fun e =>
          connectedComponentIn_subset _ _ hr.1 (e.imp
          (fun e => (mem_longitude (c := Circle.exp π)).1 e) fun e => mem_longitude.1 e)⟩)
        ⟨hx, trivial⟩
    exact (mem_component_of_ne (fun e => hp.2 (Or.inl ((mem_longitude (c := Circle.exp π)).2 e)))
      fun e => hp.2 (Or.inr (mem_longitude.2 e))).imp (key _) (key _)
  · have key : ∀ x, p.2 ∈ connectedComponentIn {Circle.exp π, Circle.exp π * rightAngle}ᶜ x →
        p ∈ connectedComponentIn (univ \ (Manifold3.circleSet lowerCircle ∪
          Manifold3.circleSet lowerCopy)) (AngleTorus.mk 1 x) := fun x hx =>
      ((isPreconnected_univ (α := Circle)).prod isPreconnected_connectedComponentIn
        ).subset_connectedComponentIn (x := AngleTorus.mk 1 x) ⟨trivial, hC hx⟩
        (fun (r : AngleTorus) hr => show r ∈ univ \ _ from ⟨trivial, fun e =>
          connectedComponentIn_subset _ _ hr.2 (e.imp
          (fun e => (mem_meridian (c := Circle.exp π)).1 e) fun e => mem_meridian.1 e)⟩)
        ⟨trivial, hx⟩
    exact (mem_component_of_ne (fun e => hp.2 (Or.inl ((mem_meridian (c := Circle.exp π)).2 e)))
      fun e => hp.2 (Or.inr (mem_meridian.2 e))).imp (key _) (key _)

end FloerTheory.ParallelCopies

end
