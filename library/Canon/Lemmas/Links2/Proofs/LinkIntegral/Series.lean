/-
Configuration space integrals of Jacobi diagrams on a link, in the proofs and officially.
-/
import Canon.Knot.Basic
import Canon.Published2.LinkIntegral.Integral
import Canon.RozanskyWitten.Proofs.RWKKT.Links.Series

/-!
# Configuration space integrals of a link

The proofs integrate the form of a named uni-trivalent graph over the configurations of its vertices
on the curves of a link.  These are the official configuration space integrals of the Jacobi diagram
whose legs lie on the circles in their natural order.

## Main results

* `Published2.Links.LinkIntegral.isCurveSystem_iff`: the curves of the proofs are the links in `ℝ³`.
* `Published2.Links.LinkIntegral.roundForm_eq`: the form of Gauss.
* `Published2.Links.LinkIntegral.formValue_eq`: the product of the forms of the edges.
* `Published2.Links.LinkIntegral.configurations_eq`: the configurations.
* `Published2.Links.LinkIntegral.integral_eq`: the integrals.
-/

open ConjectureProofs.RWKKT Jacobi Jacobi.Diagram
open scoped ContDiff Manifold

namespace Published2.Links.LinkIntegral

variable {m : ℕ}

/-- **The curves of a link.**  Curves in `ℝ³` form a system in the sense of the proofs exactly when
they are the components of an official link in `ℝ³`. -/
theorem isCurveSystem_iff (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Links.IsCurveSystem γ ↔ ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) m, K.toFun = γ := by
  constructor
  · intro h
    refine ⟨{ toFun := γ, contMDiff' := fun i ↦ (h.smooth i).contMDiff, periodic' := h.periodic,
              mfderiv_ne_zero' := fun i t h₀ ↦ h.immersion i t ?_, injective' := h.embedded }, rfl⟩
    rw [mfderiv_eq_fderiv] at h₀
    rw [← fderiv_apply_one_eq_deriv, h₀]
    rfl
  · rintro ⟨K, rfl⟩
    refine ⟨fun i ↦ (K.contMDiff i).contDiff, K.periodic, fun i t h₀ ↦ K.mfderiv_ne_zero i t ?_,
      K.injective'⟩
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring ((fderiv_apply_one_eq_deriv).trans h₀)

/-- **The form of Gauss.**  The round form of the proofs is the official form of Gauss. -/
theorem roundForm_eq : Links.roundForm = LinkIntegral.gaussForm :=
  rfl

/-- **The product of the forms of the edges.**  The proofs allow a form for each edge; for the same
form at all edges their product is the official one. -/
theorem formValue_eq {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (η : Links.PairForm) (D : Diagram V L) (T : Finset (HalfEdge V L))
    (p : V ⊕ L → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge V L → V ⊕ L → EuclideanSpace ℝ (Fin 3)) :
    Links.formValue D T (fun _ ↦ η) p w = LinkIntegral.edgeProduct η D T p w :=
  rfl

/-- **The configurations.**  For every Jacobi diagram on `m` circles and all curves the
configurations of the proofs, with each leg on its circle and the legs of each circle in their
cyclic order, are the official ones. -/
theorem configurations_eq (D : TangleDiagram (Fin m)) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Links.configurations γ D.site D.legs = LinkIntegral.configurationSpace D γ :=
  rfl

/-- The circle of a leg of a named graph. -/
theorem site_toTangleDiagram {t : ℕ} {c : Fin m → ℕ} (D : Diagram (Fin t) (Σ i, Fin (c i)))
    (h : D.IsLegLinked) : (Links.toTangleDiagram D h).site = Sigma.fst := by
  funext l
  obtain ⟨j, -, hj⟩ := List.mem_map.1
    (Classical.choose_spec ((Links.toTangleDiagram D h).legs_cover l))
  exact congrArg Sigma.fst hj

/-- **The integrals.**  For every named graph with a leg in each component, every form and all
curves the integral of the proofs is the official configuration space integral. -/
theorem integral_eq {t : ℕ} {c : Fin m → ℕ} (D : Diagram (Fin t) (Σ i, Fin (c i)))
    (h : D.IsLegLinked) (η : Links.PairForm) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Links.integral D η γ =
      LinkIntegral.integral η (Links.toTangleDiagram D h) (Links.someTails D) γ := by
  have key : ∀ site : (Σ i, Fin (c i)) → Fin m, site = Sigma.fst →
      Links.integral D η γ = ∫ x in Links.configurations γ site (Links.circleLegs c),
        Links.density D (Links.someTails D) (fun _ ↦ η) γ site x := by
    rintro _ rfl
    rfl
  exact key _ (site_toTangleDiagram D h)

end Published2.Links.LinkIntegral
