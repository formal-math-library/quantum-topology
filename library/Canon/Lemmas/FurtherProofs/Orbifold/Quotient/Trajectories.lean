/-
Trajectories over quotients of three-manifolds which are flat or positively curved.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FlatCokernel
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.DenseImage
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution

/-!
# Trajectories over quotients of curved cylinders

A closed orbifold is the quotient of a three-manifold by finitely many moves, and the curvature of
the cylinder over this manifold is not negative on self-dual two-forms.  The anti-self-dual equation
over the cylinder is taken without a perturbation.  Its linearisations lift to those over the
cylinder upstairs, which have dense images.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isRegularTo_of_isPositivelyCurved`: all solutions are
  regular.
* `FurtherProofs.Orbifold.SliceDatum.isRegularTo_of_isFlat`: all solutions are regular over
  quotients of flat three-manifolds.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The cylinder over a quotient by an involution. -/
theorem OrbifoldSpace.IsInvolution.prod {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {s : Finset (Move I X)} {m : Move I X} (h : IsInvolution s m) :
    IsInvolution (I := 𝓘(ℝ, ℝ).prod I) (X := ℝ × X) s m where
  isUniformized := by
    have h1 := h.isUniformized.prod isOpen_univ
    rwa [univ_prod_univ] at h1
  mem := h.mem
  move_eq ha ham p := Prod.ext rfl (h.move_eq ha ham p.2)
  move_ne hp hmp := h.move_ne hp.2 (congrArg Prod.snd hmp)

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] {N : SliceDatum I}

/-- The perturbation of the equation over the cylinder is zero. -/
theorem SliceDatum.perturbation_toFun_eq_zero (hN : N.term = 0) (A : ℝ × N.Slice → FormSpace) :
    N.perturbation.toFun A = 0 := funext fun p => by
  refine (N.term.perturbation_toFun _ _ A p).trans ((one_smul ℝ _).trans ?_)
  rw [hN]
  exact map_zero (InstantonKnot.headForm 3 ℍ[ℝ])

/-- The equation over a quotient of the cylinder without a perturbation. -/
theorem SliceDatum.isBelow_problem (hN : N.term = 0)
    (s : Finset (Move (𝓘(ℝ, ℝ).prod I) (ℝ × N.Slice))) :
    N.perturbation.problem.IsBelow
      (0 : InstantonKnot.Perturbation N.bundle.cylinder.onCover).problem s := by
  have h1 (l : Unit) (A : ℝ × N.Slice → FormSpace) : N.perturbation.problem.term l A = 0 :=
    (congrFun (N.perturbation.family_term l) A).trans (N.perturbation_toFun_eq_zero hN A)
  have h2 (l : Unit) (A : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × N.Slice) → FormSpace) :
      (0 : InstantonKnot.Perturbation N.bundle.cylinder.onCover).problem.term l A = 0 :=
    congrFun ((0 : InstantonKnot.Perturbation N.bundle.cylinder.onCover).family_term l) A
  exact {
    metric_eq _ := rfl
    term_comp l A _ := by rw [h1]; exact h2 l _
    condition_comp _ _ _ := rfl
    term_move l A B _ _ _ _ _ y _ := (congrFun (h2 l B) y).trans (congrFun (h2 l A) _).symm
    condition_move _ _ _ _ _ _ _ _ := rfl }

variable [ConnectedSpace (Cover I N.Slice)] [CompactSpace (Cover I N.Slice)]
  {s : Finset (Move I N.Slice)}

/-- **Trajectories without perturbation are regular** over quotients of three-manifolds by finitely
many moves, if the cylinder over the manifold is positively curved. -/
theorem SliceDatum.isRegularTo_of_isPositivelyCurved
    (hs : IsUniformized (univ : Set (Cover I N.Slice)) s)
    (hT : N.frame.cover.cylinder.IsPositivelyCurved) (hN : N.term = 0)
    (X : Set (Unit × (ℝ × N.Slice → FormSpace))) (d : ℤ) :
    N.perturbation.problem.IsRegularTo X d := by
  rintro z ⟨hz, -⟩ L hL hF -
  have : PreconnectedSpace (Cover (𝓘(ℝ, ℝ).prod I) (ℝ × N.Slice)) :=
    inferInstanceAs (PreconnectedSpace (ℝ × Cover I N.Slice))
  have h1 := N.isBelow_problem hN s
  obtain ⟨τ, hτ⟩ := N.frame.cover.exists_isEndSystem_cylinder
  have hv : N.frame.cylinder.cover.volume univ = ⊤ := by
    refine (congrArg (fun μ : Measure (ℝ × Cover I N.Slice) => μ univ)
      N.frame.cover.volume_cylinder).trans ?_
    rw [← univ_prod_univ, Measure.prod_prod, Real.volume_univ]
    exact ENNReal.top_mul (isOpen_univ.measure_ne_zero _ univ_nonempty)
  obtain ⟨L', hL', h2⟩ := InstantonKnot.MetricFrame.IsPositivelyCurved.exists_denseRange
    (T := N.frame.cylinder.cover) hT hτ hv (h1.isSolution_iff.2 hz)
  have hs' : IsUniformized (univ : Set (Cover (𝓘(ℝ, ℝ).prod I) (ℝ × N.Slice))) s := by
    rw [← univ_prod_univ]
    exact hs.prod isOpen_univ
  have h3 := h1.denseRange hs' hz.isField.1 hL' h2 hL
  exact range_eq_univ.1 ((IsClosed.closure_eq hF.isClosed_range).symm.trans h3.closure_range)

/-- **Trajectories without perturbation are regular** over quotients of flat three-manifolds by
involutions. -/
theorem SliceDatum.isRegularTo_of_isFlat {m : Move I N.Slice} (hs : IsInvolution s m)
    (hT : N.frame.cover.cylinder.IsFlat) (hN : N.term = 0)
    (X : Set (Unit × (ℝ × N.Slice → FormSpace))) (d : ℤ) :
    N.perturbation.problem.IsRegularTo X d :=
  isRegularTo_of_isPositivelyCurved hs.isUniformized hT.isPositivelyCurved hN X d

end FurtherProofs.Orbifold
