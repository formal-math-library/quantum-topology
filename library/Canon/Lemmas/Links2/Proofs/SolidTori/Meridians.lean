/-
The meridians of open solid tori that the proofs use are the official ones.
-/
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.FundamentalGroup.SolidTori
import Canon.Published2.SolidTori.Meridian

/-!
# Meridians of open solid tori

The proofs about fundamental groups take the meridian of an open solid torus, parametrised by
`ℂ × S¹` or by `ℝ × ℂ` with period `2π` in the first variable.  It is the official meridian of the
closed solid torus inside, over the point one of the circle: `Published2.SolidTori.meridian` in any
space, and `KnotTube.meridian` for a knot in the 3-sphere.

## Main definitions

* `Published2.Links.SolidTori.circleTube ν`: a tube map as a map of `S¹ × ℂ`.

## Main results

* `Published2.Links.SolidTori.inclusion_comp_meridianIn`,
  `Published2.Links.SolidTori.circleLoop_meridianIn`: the meridian as a closed curve.
* `Published2.Links.SolidTori.coe_meridianPath`, `Published2.Links.SolidTori.meridianPath_eq`:
  the meridian as a loop.
-/

open Metric Set Topology
open FundamentalGroup (IsTubeMap meridianIn)

noncomputable section

namespace Published2.Links.SolidTori

variable {X : Type*} [TopologicalSpace X]

private theorem isEmbedding_inner :
    IsEmbedding fun p : Circle × closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ)) :=
  IsEmbedding.id.prodMap IsEmbedding.subtypeVal

/-- The closed solid torus inside an embedded open one is a disjoint family with one member. -/
theorem isDisjointFamily_inner {ν : Circle × ℂ → X} (hν : IsEmbedding ν) :
    Published2.SolidTori.IsDisjointFamily fun (_ : Unit) (p : Circle × closedBall (0 : ℂ) 1) =>
      ν (p.1, (p.2 : ℂ)) where
  isEmbedding _ := hν.comp isEmbedding_inner
  disjoint _ _ h := (h rfl).elim

/-- The closed solid torus inside an open one embedded in the 3-sphere, as a tube of its core. -/
def knotTube {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hν : IsEmbedding ν) :
    KnotTube fun z => ν (z, 0) where
  toFun p := ν (p.1, (p.2 : ℂ))
  isEmbedding := hν.comp isEmbedding_inner
  toFun_zero _ := rfl

section MeridianIn

variable {U : Set X} {φ : ℂ × Circle → X}

omit [TopologicalSpace X] in
/-- A set that an open solid torus meets in the points off its core lies in the complement of the
core. -/
theorem subset_coresComplement (hoff : ∀ a, φ a ∈ U ↔ a.1 ≠ 0) :
    U ⊆ Published2.SolidTori.coresComplement
      fun (_ : Unit) (p : Circle × closedBall (0 : ℂ) 1) => φ ((p.2 : ℂ), p.1) := by
  intro x hx hc
  obtain ⟨_, z, hz⟩ := mem_iUnion.1 hc
  have h0 : φ (0, z) = x := hz
  exact (hoff (0, z)).1 (h0 ▸ hx) rfl

/-- The meridian `u ↦ φ (u, 1)` of an embedded open solid torus `φ` in the sense of the proofs, a
closed curve in a set that the solid torus meets in the points off its core, is the official
meridian, over the point one of the circle, of the closed solid torus inside. -/
theorem inclusion_comp_meridianIn (hφ : IsEmbedding φ) (hoff : ∀ a, φ a ∈ U ↔ a.1 ≠ 0) :
    (ContinuousMap.inclusion (subset_coresComplement hoff)).comp
        (meridianIn hφ.continuous hoff) =
      Published2.SolidTori.meridian (isDisjointFamily_inner
        (hφ.comp (Homeomorph.prodComm Circle ℂ).isEmbedding)) () 1 :=
  rfl

end MeridianIn

/-- In the complement of a knot in the 3-sphere the meridian of an open solid torus in the sense
of the proofs, run once as a loop, is the official meridian of the knot for the tube inside the
solid torus. -/
theorem circleLoop_meridianIn {φ : ℂ × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hφ : IsEmbedding φ) (hoff : ∀ a, φ a ∈ (range fun z => φ (0, z))ᶜ ↔ a.1 ≠ 0) :
    (meridianIn hφ.continuous hoff).circleLoop =
      (knotTube (hφ.comp (Homeomorph.prodComm Circle ℂ).isEmbedding)).meridian :=
  rfl

section Tube

variable {ν : ℝ × ℂ → X}

/-- A tube map `ℝ × ℂ → X`, of period `2π` in the first variable, as a map of `S¹ × ℂ`. -/
def circleTube (ν : ℝ × ℂ → X) (p : Circle × ℂ) : X :=
  ν (Complex.arg p.1, p.2)

theorem circleTube_exp (h : IsTubeMap ν) (s : ℝ) (w : ℂ) :
    circleTube ν (Circle.exp s, w) = ν (s, w) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  rw [circleTube, hk, h.apply_add_int_mul]

/-- A tube map is an open embedding of `S¹ × ℂ`. -/
theorem isOpenEmbedding_circleTube (h : IsTubeMap ν) : IsOpenEmbedding (circleTube ν) := by
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩ .id
  have hcomp : circleTube ν ∘ Prod.map Circle.exp id = ν :=
    funext fun p => circleTube_exp h p.1 p.2
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · rw [hq.isQuotientMap.continuous_iff, hcomp]
    exact h.continuous
  · rintro ⟨z, w⟩ ⟨z', w'⟩ e
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨s', rfl⟩ := Circle.exp_surjective z'
    rw [circleTube_exp h, circleTube_exp h] at e
    obtain ⟨rfl, k, hk⟩ := h.injective _ _ _ _ e
    rw [(Circle.exp_eq_exp.2 ⟨k, by linarith⟩ : Circle.exp s = Circle.exp s')]
  · intro V hV
    rw [← image_preimage_eq V hq.surjective, ← image_comp, hcomp]
    exact h.isOpenMap _ (hV.preimage hq.continuous)

/-- The meridian `t ↦ ν (0, exp (2πit))` of a tube map in the sense of the proofs, a loop in a set
that contains the points of the tube off its core, runs through the official meridian, over the
point one, of the closed solid torus inside the tube. -/
theorem coe_meridianPath (h : IsTubeMap ν) {S : Set X}
    (hS : ∀ s : ℝ, ∀ w : ℂ, w ≠ 0 → ν (s, w) ∈ S) (t : unitInterval) :
    (PathTransport.meridianPath h hS t : X) =
      Published2.SolidTori.meridian
        (isDisjointFamily_inner (isOpenEmbedding_circleTube h).isEmbedding) () 1
        (Circle.exp (2 * Real.pi * t)) := by
  show ν (0, _) = ν (Complex.arg ((1 : Circle) : ℂ), _)
  simp

end Tube

omit [TopologicalSpace X] in
private theorem apply_zero_one (ν : ℝ × ℂ → X) :
    ν (0, 1) = circleTube ν (1, ((1 : Circle) : ℂ)) := by
  simp [circleTube]

/-- In the complement of a knot in the 3-sphere the meridian of a tube map in the sense of the
proofs is the official meridian of the knot for the closed tube inside. -/
theorem meridianPath_eq {ν : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTubeMap ν)
    (hS : ∀ s : ℝ, ∀ w : ℂ, w ≠ 0 → ν (s, w) ∈ (range fun z => circleTube ν (z, 0))ᶜ) :
    PathTransport.meridianPath h hS =
      (knotTube (isOpenEmbedding_circleTube h).isEmbedding).meridian.cast
        (Subtype.ext (apply_zero_one ν)) (Subtype.ext (apply_zero_one ν)) :=
  Path.ext (funext fun t => Subtype.ext (coe_meridianPath h hS t))

end Published2.Links.SolidTori
