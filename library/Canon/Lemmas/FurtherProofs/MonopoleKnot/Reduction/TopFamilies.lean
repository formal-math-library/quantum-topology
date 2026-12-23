/-
Data of all spin-c structures with the top value on copies of a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Degrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Manifold3.MappingTorus

/-!
# Data with the top value on a surface

A closed three-manifold is cut along two copies of a surface and glued again crosswise.  The sum of
the monopole Floer homologies over all spin-c structures with the top value on the copies uses data
of each of these structures.  The ends of the traces are products of the surface and the circle.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsTopFamily a oN u c F`: data of all spin-c structures with the
  value `2 c` on the copies of the surface.
* `FurtherProofs.MonopoleKnot.IsTubeDatum oS c D`: data of the product of the surface and the
  circle with one critical class.
-/

open scoped Manifold ContDiff
open Set Manifold SeibergWitten
open Manifold3 (IsMappingTorusMap)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {m : ℕ} {N : Fin m → FramedSlice}

/-- The data `F x` are those of the spin-c structures whose first Chern class has the value `2 c` on
both copies of the surface `S`, each of them once.  The manifold consists of the slices `N i`, by
the maps `a i`, and the copies are the middles of the collars `u`. -/
structure IsTopFamily (a : ∀ i, (N i).Slice → Y) (oN : ∀ i, Manifold.Orientation (𝓡 3) (N i).Slice)
    (u : (S ⊕ S) × ℝ → Y) (c : ℝ) {A : Type} (F : A → ∀ i, (N i).FloerData) : Prop where
  eq_of_homologous (x y : A) :
    (∀ i, SmoothEulerStructure.Homologous (𝓡 3) (F x i).field (F y i).field) → x = y
  exists_degree_eq (x : A) (b : Bool) : ∃ D : Y → ℂ, IsCircleMap D ∧
    IsDual D (fun p : S × ℝ => u (copy b p.1, p.2)) ∧
      ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => D (a i y)) (F x i).field = c
  exists_homologous (w : ∀ i, (y : (N i).Slice) → TangentSpace (𝓡 3) y)
    (hw : ∀ i, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, w i y⟩ : TangentBundle (𝓡 3) (N i).Slice)) (h0 : ∀ i y, w i y ≠ 0) :
    (∀ (b : Bool) (D : Y → ℂ), IsCircleMap D → IsDual D (fun p : S × ℝ => u (copy b p.1, p.2)) →
      ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => D (a i y)) (w i) = c) →
    ∃ x, ∀ i, SmoothEulerStructure.Homologous (𝓡 3) (w i) (F x i).field

/-- The slice `K` is the product of the surface `S` and the circle.  The data `D` have one critical
class.  Each other spin-c structure whose first Chern class has the value `2 c` on the surface has
data without critical points. -/
def IsTubeDatum [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (c : ℝ)
    {K : FramedSlice} (D : K.FloerData) : Prop :=
  (∃ s : D.CriticalClass, ∀ a, a = s) ∧
  ∃ (oK : Manifold.Orientation (𝓡 3) K.Slice) (q : S × ℝ → K.Slice) (e : K.Slice ≃ₜ S × Circle)
    (θ : K.Slice → ℂ), K.metric.IsOriented oK ∧
    IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q ∧
    (∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * Real.pi * x)))) ∧ IsCircleMap θ ∧
    (∀ s x, θ (q (s, x)) = Complex.exp (2 * Real.pi * x * .I)) ∧
    ∀ v : (y : K.Slice) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) K.Slice)) → (∀ y, v y ≠ 0) →
      IsTuraevClass.degree oK K.isLocalFrameOn θ v = c →
      SmoothEulerStructure.Homologous (𝓡 3) v D.field ∨ ∃ D' : K.FloerData,
        SmoothEulerStructure.Homologous (𝓡 3) v D'.field ∧ IsEmpty D'.CriticalClass

end FurtherProofs.MonopoleKnot
