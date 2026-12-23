/-
The triple-diagrams of the finger moves of the two circles of the standard torus.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Lemmas.FloerAnalysis.Naturality.TripleAdmissible
import Canon.Lemmas.FloerAnalysis.Naturality.TripleData
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily

/-!
# Triple-diagrams of finger moves in genus one

On the standard torus of the three-sphere the longitude `x = π` is moved to the finger
`x = π + cos y`, and the meridian `y = π` to `y = π + cos x`.  Each finger is the third family of a
triple-diagram with triangle data, which is admissible for the vector zero.  Nothing here mentions
steps.

## Main definitions and results

* `FloerAnalysis.FingerSteps.upperData`, `lowerData`: triangle data with the fingers.
* `FloerAnalysis.FingerSteps.upperVector`, `lowerVector`: the vector zero.
* `FloerAnalysis.FingerSteps.isTriangleAdmissibleFor_vectors`: the triples are admissible for every
  flavour.
* `FloerAnalysis.FingerSteps.range_finger_ne`: the fingers lie elsewhere than the standard circles.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace FingerSteps

open CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves StabilisationExample

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Data for the triangles of the finger of the upper circle. -/
abbrev upperData : TripleData (X := baseSphere) upperBase :=
  IsTripleDiagram.triangleData (γ := finger) (isTripleDiagram_of_third (X := baseSphere)
      (isSmoothEmbedding_fingerAt 1) (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
      fun _ hp => isPreconnected_compl_fingers.1.subset_connectedComponentIn hp subset_rfl
        point_notMem_finger.1)
    (fun i j s t _ => transverse_lower_finger (i := i) (j := j) (s := s) (t := t))
    (fun i j s t h => transverse_upper_finger (i := i) (j := j) (s := s) (t := t) h)
    no_triple_point one_pos

/-- Data for the triangles of the finger of the lower circle. -/
abbrev lowerData : TripleData (X := baseSphere) lowerBase :=
  IsTripleDiagram.triangleData (γ := finger') (isTripleDiagram_of_third (X := baseSphere)
      isSmoothEmbedding_finger' (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
      fun _ hp => isPreconnected_compl_fingers.2.subset_connectedComponentIn hp subset_rfl
        point_notMem_finger.2)
    (fun i j s t h => transverse_lower_finger' (i := i) (j := j) (s := s) (t := t) h)
    (fun i j s t _ => transverse_upper_finger' (i := i) (j := j) (s := s) (t := t))
    no_triple_point' one_pos

/-- The standard circles cross their fingers as often in one sense as in the other. -/
theorem algebraicIntersection_finger (i j : Fin (1 + 1 - 1)) :
    algebraicIntersection (upperCircle i) (finger j) = 0 ∧
      algebraicIntersection (lowerCircle i) (finger' j) = 0 := by
  have key : ∀ {γ δ : Circle → AngleTorus}, (∀ s t, γ s = δ t → γ s⁻¹ = δ t⁻¹) →
      (∀ s t, crossingSign γ δ s⁻¹ t⁻¹ = -crossingSign γ δ s t) →
        algebraicIntersection γ δ = 0 := fun {γ δ} h hs => by
    have e : algebraicIntersection γ δ = -algebraicIntersection γ δ := by
      unfold algebraicIntersection
      simp only [← finsum_neg_distrib]
      refine finsum_mem_eq_of_bijOn (fun p => (p.1⁻¹, p.2⁻¹)) ⟨fun p hp => h _ _ hp,
        fun p _ q _ e => ?_, fun p hp => ⟨(p.1⁻¹, p.2⁻¹), h _ _ hp, by simp⟩⟩ fun p _ => ?_
      · simpa [Prod.ext_iff] using e
      · simp [hs]
    omega
  have hf : ∀ t : Circle, fingerHeight 1 (t⁻¹ : Circle) = fingerHeight 1 t := fun t => by
    simp [fingerHeight]
  refine ⟨key (fun s t h => ?_) fun s t => ?_, key (fun s t h => ?_) fun s t => ?_⟩
  · have h1 : Circle.exp π = Circle.exp (fingerHeight 1 t) := congrArg Prod.fst h
    have h2 : s = t := congrArg Prod.snd h
    exact Prod.ext (h1.trans (congrArg Circle.exp (hf t).symm)) (congrArg (·⁻¹) h2)
  · unfold crossingSign
    rw [velocity_finger, velocity_finger, show velocity (upperCircle i) s = Complex.I from
      AngleTorus.deriv_chartAt_snd _ s, show velocity (upperCircle i) s⁻¹ = Complex.I from
      AngleTorus.deriv_chartAt_snd _ _]
    simp [Left.sign_neg]
  · have h1 : Circle.exp π = Circle.exp (fingerHeight 1 t) := congrArg Prod.snd h
    have h2 : s = t := congrArg Prod.fst h
    exact Prod.ext (congrArg (·⁻¹) h2) (h1.trans (congrArg Circle.exp (hf t).symm))
  · unfold crossingSign
    rw [velocity_finger', velocity_finger', show velocity (lowerCircle i) s = 1 from
      AngleTorus.deriv_chartAt_fst _ s, show velocity (lowerCircle i) s⁻¹ = 1 from
      AngleTorus.deriv_chartAt_fst _ _]
    simp [Left.sign_neg]

/-- The vector zero of the triple with the finger of the upper circle. -/
def upperVector : CharacteristicVector upperBase.lower upperBase.upper upperData.third
    upperBase.basepoint :=
  .ofPairing (fun i j => (algebraicIntersection_finger i j).1) (fun _ => 0) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ => Even.zero

/-- The vector zero of the triple with the finger of the lower circle. -/
def lowerVector : CharacteristicVector lowerBase.upper lowerBase.lower lowerData.third
    lowerBase.basepoint :=
  .ofPairing (fun i j => (algebraicIntersection_finger i j).2) (fun _ => 0) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ => Even.zero

/-- **The triples with the fingers are admissible** for every flavour. -/
theorem isTriangleAdmissibleFor_vectors (f : Flavour) :
    IsTriangleAdmissibleFor upperVector f true ∧ IsTriangleAdmissibleFor lowerVector f true := by
  obtain ⟨⟨hlow, hup⟩, hlow', hup'⟩ := finger_triples
  have hl : ∀ i, Continuous (lowerCircle i) := fun _ =>
    AngleTorus.continuous_mk continuous_id continuous_const
  have hu : ∀ i, Continuous (upperCircle i) := fun _ =>
    AngleTorus.continuous_mk continuous_const continuous_id
  refine ⟨(isTriangleAdmissibleFor_iff_of_torsion upperData.isPointedTriple
    fun _ _ _ _ _ => rfl).2 ?_, (isTriangleAdmissibleFor_iff_of_torsion ?_
    fun _ _ _ _ _ => rfl).2 ?_⟩
  · rintro _ P₁ P₂ P₃ ⟨-, ⟨p, hp, hne⟩, h₁, h₂, h₃, rfl⟩
    obtain ⟨⟨q, hq, hq'⟩, r, hr, hr'⟩ := exists_pos_neg_of_sum (y := point) (a := lowerCircle)
      (b := upperCircle) (c := finger) (S := univ) Topology.IsEmbedding.id range_id hl hu
      (fun i => (isSmoothEmbedding_fingerAt 1 i).isEmbedding.continuous) hlow hup
      point_notMem_finger.1 isPreconnected_compl_finger
      (Or.inl ⟨isPreconnected_compl_standard, isAdmissibleDiagram_finger.1,
        (dense_compl_circle (Circle.exp π)).1⟩) P₁ P₂ P₃ h₁ h₂ h₃ ⟨p, ⟨trivial, hp⟩, hne⟩
    exact ⟨⟨q, hq.2, hq'⟩, r, hr.2, hr'⟩
  · obtain ⟨hS, ha, hb, hc, -, hac, hbc, htri⟩ := lowerData.isPointedTriple
    refine ⟨hS, hb, ha, hc, fun i j s t _ => ?_, hbc, hac,
      by rwa [inter_comm (Manifold3.circleSet _)]⟩
    unfold crossingSign
    rw [show velocity (lowerBase.upper i) s = Complex.I from AngleTorus.deriv_chartAt_snd _ s,
      show velocity (lowerBase.lower j) t = 1 from AngleTorus.deriv_chartAt_fst _ t]
    simp
  · rintro _ P₁ P₂ P₃ ⟨-, ⟨p, hp, hne⟩, h₁, h₂, h₃, rfl⟩
    obtain ⟨⟨q, hq, hq'⟩, r, hr, hr'⟩ := exists_pos_neg_of_sum (y := swap point)
      (a := upperCircle) (b := lowerCircle) (c := finger') (S := univ) Topology.IsEmbedding.id
      range_id hu hl (fun i => (isSmoothEmbedding_finger' i).isEmbedding.continuous) hup' hlow'
      point_notMem_finger.2 (by rw [union_comm]; exact isPreconnected_compl_finger')
      (Or.inl ⟨by rw [union_comm]; exact isPreconnected_compl_standard,
        isAdmissibleDiagram_finger'.1, (dense_compl_circle (Circle.exp π)).2⟩) P₁ P₂ P₃ h₁ h₂ h₃
      ⟨p, ⟨trivial, hp⟩, hne⟩
    exact ⟨⟨q, hq.2, hq'⟩, r, hr.2, hr'⟩

/-- The finger lies elsewhere in the sphere than the circle that it replaces. -/
theorem range_finger_ne :
    (range fun i => range (upperImage.inclusion ∘ upperImage.upper i)) ≠
        (range fun i => range (upperBase.inclusion ∘ upperBase.upper i)) ∧
      (range fun i => range (lowerImage.inclusion ∘ lowerImage.lower i)) ≠
        range fun i => range (lowerBase.inclusion ∘ lowerBase.lower i) := by
  have key : ∀ {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus} (g : AngleTorus → Circle) (a : Circle),
      (∀ i u, g (δ i u) = Circle.exp π) → g (γ 0 a) ≠ Circle.exp π →
      (range fun i => range (torusEmbed ∘ γ i)) ≠
        range fun i => range (torusEmbed ∘ δ i) := by
    intro γ δ g a hδ hγ h
    obtain ⟨j, hj⟩ := h.subset ⟨0, rfl⟩
    obtain ⟨u, hu⟩ := hj.superset ⟨a, rfl⟩
    exact hγ (upperBase.isDiagram.complexStructure.isEmbedding.injective hu ▸ hδ j u)
  have h := key (γ := finger) (δ := upperCircle) (fun q => q.1) 1 (fun _ _ => rfl) fun h =>
    im_ne_zero_of_exp_eq h rfl
  have h' := key (γ := finger') (δ := lowerCircle) (fun q => q.2) 1 (fun _ _ => rfl) fun h =>
    im_ne_zero_of_exp_eq h rfl
  simp only [finger_eq, finger'_eq] at h h'
  exact ⟨h, h'⟩

end FingerSteps

end FloerAnalysis

end
