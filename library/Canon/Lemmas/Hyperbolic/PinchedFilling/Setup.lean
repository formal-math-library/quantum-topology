/-
Cusp charts adapted to a slope and the model of a Dehn filling of a cusped hyperbolic manifold.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Topology.GluedSpace

/-!
# Filling data and the model of the filled manifold

Let `S` be a complete hyperbolic structure on a space `X`.

* `Hyperbolic.CompleteStructure.CuspChart S`: a rank two cusp of `X` in coordinates adapted to a
  slope: a Möbius coordinate `g`, two translation vectors `w` (the slope) and `v`, and a closed
  embedding `E` of `S¹ × S¹ × [1, ∞)` into `X` with
  `E (e^{2πix}, e^{2πiy}, t) = [g • (x w + y v, t)]`.
* `Hyperbolic.CompleteStructure.FillingData S ι`: a family of cusp charts with pairwise disjoint
  images, indexed by `ι`: the cusps to be filled, each with its slope.
* `FillingData.ofCharts chart h J`: the filling data of the cusps in `J`, from disjoint charts of
  a family of cusps.
* `FillingData.core D c`: the points of `X` outside the parts of height greater than `c` of
  these cusps.
* `FillingData.Model D`: the core at height `2` with a solid torus `D² × S¹` attached along each
  torus of height `2`, by `(u₁, u₂) ↦ E (u₁, u₂, 2)`, so that the circles `S¹ × {u₂}` bound discs.
-/

open Metric Set Topology

noncomputable section

namespace Hyperbolic

/-- The point of height `1` of the ray `[1, ∞)`. -/
def rayOne : Ici (1 : ℝ) := ⟨1, mem_Ici.2 le_rfl⟩

/-- The point of height `2` of the ray `[1, ∞)`. -/
def rayTwo : Ici (1 : ℝ) := ⟨2, mem_Ici.2 one_le_two⟩

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- A rank two cusp of the complete hyperbolic structure `S` in coordinates adapted to a slope:
in the Möbius coordinate `g` the cusp is the closed horoball of height one, two elements of the
group are the translations by `w` and `v`, and `E` identifies the cusp with the product of a
torus and a ray, the circle `e^{2πix}` of the first factor running along `w`. -/
structure CuspChart (S : CompleteStructure X) where
  /-- The Möbius coordinate of the horoball. -/
  g : Matrix.SpecialLinearGroup (Fin 2) ℂ
  /-- The translation vector of the slope. -/
  w : ℂ
  /-- A second translation vector. -/
  v : ℂ
  /-- The parametrisation of the cusp by the product of a torus and a ray. -/
  E : Circle × Circle × Ici (1 : ℝ) → X
  /-- The two translation vectors are linearly independent. -/
  linearIndependent : LinearIndependent ℝ ![w, v]
  /-- The parametrisation is a closed embedding. -/
  isClosedEmbedding : IsClosedEmbedding E
  /-- The parametrisation in the coordinate `g`. -/
  apply_exp : ∀ (x y : ℝ) (t : Ici (1 : ℝ)),
    E (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y), t) =
      S.proj (g • UpperHalfSpace.mk (x * w + y * v) t (lt_of_lt_of_le one_pos t.2))

/-- The cusps to be filled: a family of cusp charts, each adapted to its slope, with pairwise
disjoint images. -/
structure FillingData (S : CompleteStructure X) (ι : Type) where
  /-- The chart of each cusp. -/
  chart : ι → S.CuspChart
  /-- The cusps are pairwise disjoint. -/
  disjoint : Pairwise (Function.onFun Disjoint fun i => range (chart i).E)

namespace FillingData

/-- The filling data of the cusps in `J`, from pairwise disjoint charts of a family of cusps. -/
def ofCharts {S : CompleteStructure X} {κ : Type} (chart : κ → S.CuspChart)
    (h : Pairwise (Function.onFun Disjoint fun i => range (chart i).E)) (J : Set κ) :
    S.FillingData J :=
  ⟨fun i => chart i, fun _ _ hij => h fun e => hij (Subtype.ext e)⟩

variable {S : CompleteStructure X} {ι : Type} (D : S.FillingData ι)

/-- The points of `X` outside the parts of height greater than `c` of the cusps. -/
def core (c : ℝ) : Set X :=
  {x | ∀ i, x ∉ (D.chart i).E '' {q | c < (q.2.2 : ℝ)}}

/-- The tori of height `2` lie in the core at height `2`. -/
theorem apply_two_mem_core (p : ι × (Circle × Circle)) :
    (D.chart p.1).E (p.2.1, p.2.2, rayTwo) ∈ D.core 2 := by
  intro j hj
  obtain ⟨q, hq, hqe⟩ := hj
  by_cases hji : j = p.1
  · subst hji
    have := (D.chart p.1).isClosedEmbedding.injective hqe
    rw [this] at hq
    simp [rayTwo] at hq
  · exact Set.disjoint_left.1 (D.disjoint hji) ⟨q, rfl⟩ ⟨_, hqe.symm⟩

/-- The tori of height `2`, as a map into the core at height `2`. -/
def seamCore (p : ι × (Circle × Circle)) : D.core 2 :=
  ⟨(D.chart p.1).E (p.2.1, p.2.2, rayTwo), D.apply_two_mem_core p⟩

/-- The boundary tori of the solid tori `D² × S¹`, one for each cusp. -/
def seamTorus (p : ι × (Circle × Circle)) : ι × (closedBall (0 : ℂ) 1 × Circle) :=
  (p.1, Manifold3.torusToSolidTorus p.2)

/-- The model of the filled manifold: the core at height `2` with a solid torus attached along
each torus of height `2`. -/
def Model : Type _ :=
  GluedSpace D.seamCore (seamTorus (ι := ι))

/-- The topology of the model of the filled manifold, that of the glued space. -/
instance [TopologicalSpace ι] : TopologicalSpace D.Model :=
  inferInstanceAs (TopologicalSpace (GluedSpace D.seamCore (seamTorus (ι := ι))))

end FillingData

end CompleteStructure

end Hyperbolic
