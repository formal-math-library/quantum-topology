/-
The walls of a cube of links in one bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OneNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.WithSteps

/-!
# The walls of a cube in one bundle

The orbifold of all changes of a cube of links has two kinds of walls: the links themselves, along
the graphs of the functions which say when the changes take place, and necks, which go round two
changes in one ball.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.AreWalls R hs P V K G C f`: the walls.
-/

open Manifold Metric Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ} {X : SaddleCube N} {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}

/-- **The walls of a cube** in one bundle `F`.  It is isomorphic to the given one by isometries `V`,
which are the identity near all links.  The links are the walls `K v` along their graphs.  There are
necks as well, which go round the changes from the picture `z.2 + 2` to the picture `z.2` in the
ball `z.1`, over the part `P z.1` of the sphere.  Their metrics `G z`, cores `C z` and places `f z`
are given, and their slices can be as even and as small as one wishes. -/
structure SaddleCube.Realization.AreWalls (R : X.Realization 5) (hs : X.AreSteps s)
    (P : Fin N → Set S3) {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4}
    {F : QuaternionBundle T} {r : ℝ}
    (V : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (K : ∀ v : Fin N → Fin 6, Wall F (R.slice (pictures v)).datum r)
    (G : Fin N × Fin 4 → T.Stretch) (C : Fin N × Fin 4 → Set (ℝ × S3))
    (f : Fin N × Fin 4 → ℝ × S3 → ℝ) : Prop where
  isPositive : (R.frame.remodel c₀).IsPositive T (.refl _)
  map_mul x p q : V x (p * q) = V x p * V x q
  isCovered : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) V
  eq_refl v : ∀ x ∈ (K v).core, V x = .refl ℝ ℍ[ℝ]
  mem_of_ne_refl (p : ℝ × S3) : V p ≠ .refl ℝ ℍ[ℝ] → ∃ z : Fin N × Fin 4, p.1 ∈ Ioo
    (eventTime z.1 z.2.succ - 4) (eventTime z.1 z.2.castSucc + 5) ∧ p.2 ∈ P z.1
  place_eq v (p : ℝ × S3) : (K v).place p = 4 * (r + 4) * (p.1 - (R.withSteps hs).graph v p.2)
  map_eq v (p : ℝ × (R.slice (pictures v)).Space) : (K v).map p =
    ((R.withSteps hs).graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2)
  abs_lt_one v (p : ℝ × S3) : p ∈ (K v).core → |p.1 - (R.withSteps hs).graph v p.2| < 1
  areApart v w : w < v → (K v).AreApart (K w) 1 1
  mem z p : p ∈ C z ∨ f z p ≤ 0 → p.1 ∈ Ioo
    (eventTime z.1 z.2.succ - 4) (eventTime z.1 z.2.castSucc + 5) ∧ p.2 ∈ P z.1
  notMem z p : p.2 ∈ X.ball z.1 '' closedBall 0 1 → p.1 ∈ Icc (eventTime z.1 z.2.succ)
    (eventTime z.1 z.2.castSucc + 1) → p ∉ C z ∧ f z p < 0
  exists_wall : ∀ η > 0, ∃ (H : Fin N × Fin 4 → FloerSlice) (J : ∀ z, Wall F (H z).datum r),
    (∀ z, (H z).IsEven ∧ (H z).datum.term.bound ≤ η) ∧
    (∀ z, (J z).metric = G z ∧ (J z).core = C z ∧ (J z).place = f z) ∧
    (∀ z v, (z.2 : ℕ) + 2 ≤ v z.1 → (J z).AreApart (K v) 1 (-1)) ∧
    (∀ z, ∀ v ∈ tower 5 z.1, (v z.1 : ℕ) ≤ z.2 → (J z).AreApart (K v) 1 1) ∧
    ∀ [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
      [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))] (z),
      Nonempty (WallPart (fun _ : Unit => J z) fun _ => 1)

end FurtherProofs.SingularCube
