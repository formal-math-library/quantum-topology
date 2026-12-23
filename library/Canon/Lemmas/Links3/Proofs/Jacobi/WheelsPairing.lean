import Canon.Lemmas.Jacobi.Parallel.DoubledWheeling
import Canon.Lemmas.Jacobi.WheelsPairing.Inverse
import Canon.Lemmas.Jacobi.WheelsPairing.PairSums
import Canon.Published3.JacobiDiagram.WheelsSeries

/-!
# Exponentials and pairings of Jacobi diagrams

The terms of the exponential of half a strut, the inverse of the wheels element at a colour and the
sum over all pairings of the legs of a graph, which the proofs of the wheeling theorem define for
themselves, are an exponential, an exponential of the series of wheels and a pairing with struts.

## Main results

* `Published3.Links.WheelsPairing.component_exp_half_strut`
* `Published3.Links.WheelsPairing.invWheelsColour_eq`
* `Published3.Links.WheelsPairing.pairSum_eq_strutPairing`
-/

noncomputable section

namespace Published3.Links.WheelsPairing

open _root_.Jacobi _root_.Jacobi.GaussianParts TangleSpace GradedCompletion

variable {K : Type*} [Field K] [CharZero K]

/-- Half a strut has degree one. -/
theorem half_strut_mem_degreePart : (2 : K)⁻¹ • (of K _ SmallDiagram.strut : OpenSpace K) ∈
    degreePart K (fun _ : Unit => SiteKind.asterisk) 1 :=
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨SmallDiagram.strut, by
    change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
    simp, rfl⟩)

/-- **The exponential of half a strut.**  Its terms are those of the proofs. -/
theorem component_exp_half_strut (d : ℕ) :
    component _ d (exp (ofHomogeneous _ 1 ⟨_, half_strut_mem_degreePart (K := K)⟩)) =
      halfStrutPower K d := by
  refine (component_exp_ofHomogeneous_one _ d).trans ?_
  have h : ((2 : K)⁻¹ • (of K _ SmallDiagram.strut : OpenSpace K)) ^ d =
      (2 : K)⁻¹ ^ d • (of K _ SmallDiagram.strut : OpenSpace K) ^ d := by
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
  refine (congrArg _ h).trans ?_
  rw [smul_smul, halfStrutPower]
  congr 1
  simp [mul_comm]

variable {q : ℕ}

/-- An open diagram with its legs at a colour. -/
theorem atColour_of (c : Colour q) (D : TangleDiagram Unit) :
    atColour K c (of K _ D) = of K _ (D.colourLegs c) := by
  rw [atColour, AlgHom.ofLinearMap_apply, recolour_of, of_eq_openClass]
  refine congrArg (fun f => openClass K f (D.graph.cls K)) (funext fun l => ?_)
  refine ((D.colourLegs c).site_eq_of_mem ?_).symm
  change l ∈ if c = c then D.legs () else []
  rw [if_pos rfl]
  exact D.mem_legs_site l

/-- **The inverse wheels element at a colour** is the exponential of minus the series of wheels at
the colour. -/
theorem invWheelsColour_eq (c : Colour q) :
    invWheelsColour K c = exp (-JacobiDiagram.wheelsSeries K c) := by
  have h : wheelsLog K c = JacobiDiagram.wheelsSeries K c := by
    refine Subtype.ext (PowerSeries.ext fun m => (component_wheelsLog c m).trans ?_)
    rw [wheel, atColour_of]
    exact (PowerSeries.coeff_mk m fun m => algebraMap ℚ K (modifiedBernoulli m) •
      of K (colourKinds q) ((wheelDiagram m).colourLegs c)).symm
  rw [invWheelsColour, h]

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- **The sum over the pairings of the legs.**  Give the legs of a graph different colours.  If
every component has a leg, the sum over the pairings with the weights `w` is the official pairing
of the coloured diagram, for the matrix of the weights `-w`. -/
theorem pairSum_eq_strutPairing (w : Sym2 L → K) (e : L ≃ Colour q) (G : Diagram V L)
    (hG : AllLinked G) : pairSum w (G.cls K) =
      strutPairing (Matrix.of fun x y => -w s(e.symm x, e.symm y))
        (of K (colourKinds q) (colouredTangle G e hG)) := by
  classical
  rw [← openValue_of_linked, ← openClass_cls, strutPairing_openClass_cls, if_pos hG,
    ← pairSum_symEntry]
  refine congrArg (fun w => pairSum w (G.cls K)) (funext fun z => ?_)
  induction z with
  | _ a b =>
    simp [symEntry, Sym2.eq_swap (a := b)]

end Published3.Links.WheelsPairing

end
