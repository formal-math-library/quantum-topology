/-
The action of generators and the area of classes of Whitney disks.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Passages
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Positivity

/-!
# The action of the generators of a diagram

Let `η` be a smooth one-form on the surface of a pointed diagram that has a primitive `A` along the
lower circles and a primitive `B` along the upper circles.  The area of the domain of a class from
`x` to `y` is the action of `y` less that of `x`, where the action of a tuple is the sum of `A - B`
over its points.  So if `dη` is non-negative off the regions of the basepoints, the hat differential
does not lower the action.

## Main definitions

* `FurtherProofs.TautFoliation.tupleSum g x`: the sum of `g` over the points of `x`.
* `FurtherProofs.TautFoliation.IsPrimitiveAlong c η A`: along the curves `c` the form `η` is the
  differential of `A`.
* `FurtherProofs.TautFoliation.IsAreaNonneg D η`: off the regions of the basepoints the form `dη`
  is non-negative.

## Main results

* `FurtherProofs.TautFoliation.sum_edgeIntegral_of_isDomain`
* `FurtherProofs.TautFoliation.tupleSum_le_of_hatDifferential`: the hat differential does not
  lower the action.
-/

open MeasureTheory Set Filter Topology Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.TautFoliation

section Family

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The sum of the function `g` over the points of the tuple `x`. -/
def tupleSum (g : S → ℝ) (x : SymmetricProductSpace S d) : ℝ :=
  ((SymmetricProductSpace.points x).map g).sum

/-- The sum over an ordered tuple. -/
theorem tupleSum_mk (g : S → ℝ) (p : Fin d → S) :
    tupleSum g (SymmetricProductSpace.mk p) = ∑ k, g (p k) := by
  rw [tupleSum, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn]
  rfl

variable [ChartedSpace ℂ S]

/-- Along the curves `c` the one-form `η` is the differential of the function `A`. -/
def IsPrimitiveAlong (c : Fin d → Circle → S)
    (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) (A : S → ℝ) : Prop :=
  ∀ k (θ : ℝ), HasDerivAt (fun θ : ℝ => A (c k (Circle.exp θ)))
    (η (c k (Circle.exp θ)) fun _ => velocity (c k) (Circle.exp θ)) θ

variable [RiemannSurface S]

/-- The integral along arcs of the curves is the difference of the primitive at the ends. -/
theorem IsPrimitiveAlong.sum_arcIntegral {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η)
    {A : S → ℝ} (hA : IsPrimitiveAlong c η A) (s t : Fin d → ℝ) :
    ∑ k, arcIntegral (c k) η (s k) (t k) =
      tupleSum A (SymmetricProductSpace.mk fun k => c k (Circle.exp (t k))) -
        tupleSum A (SymmetricProductSpace.mk fun k => c k (Circle.exp (s k))) := by
  rw [tupleSum_mk, tupleSum_mk, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hA k θ) ((continuous_velocity (hc.contMDiff k) hη).intervalIntegrable _ _)

variable [Nonempty S] {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hab : Crosses a b)

include ha hb hab in
/-- **The area of a class is the difference of the actions** of its generators. -/
theorem sum_edgeIntegral_of_isDomain {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η)
    {A B : S → ℝ} (hA : IsPrimitiveAlong a η A) (hB : IsPrimitiveAlong b η B) :
    ∑ k, edgeIntegral f (a k) η + ∑ k, edgeIntegral f (b k) η =
      tupleSum A y - tupleSum A x - (tupleSum B y - tupleSum B x) := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ := exists_boundary_jumps ha hb hf
  have hfin := finite_curves_inter ha hb hab
  have h1 : ∀ k, edgeIntegral f (a k) η = _ := fun k =>
    edgeIntegral_eq_arcIntegral (ha.injective k) (ha.contMDiff k) (N := ⋃ j, range (b j))
      (hfin.subset (inter_subset_inter_left _ (subset_iUnion (fun j => range (a j)) k)))
      (fun θ h => hja k θ fun j hj => h (mem_iUnion.2 ⟨j, hj⟩)) hη
  have h2 : ∀ k, edgeIntegral f (b k) η = _ := fun k =>
    edgeIntegral_eq_arcIntegral (hb.injective k) (hb.contMDiff k) (N := ⋃ j, range (a j))
      (hfin.subset (inter_comm _ _ ▸
        inter_subset_inter_right _ (subset_iUnion (fun j => range (b j)) k)))
      (fun θ h => hjb k θ fun j hj => h (mem_iUnion.2 ⟨j, hj⟩)) hη
  simp only [h1, h2, hA.sum_arcIntegral ha hη, hB.sum_arcIntegral hb hη, hs, ht, hs', ht']
  ring

end Family

variable {D : PointedDiagram} {η : (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}

variable (D η) in
/-- Off the regions of the basepoints the two-form `dη` is non-negative. -/
def IsAreaNonneg : Prop :=
  ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
    (∀ m, D.w m ∉ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p) →
      0 ≤ extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I]

section Domain

variable {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
  (hw : ∀ m, f (D.w m) = 0)
include hf hw

/-- A region in which the domain does not vanish contains no basepoint. -/
theorem w_notMem_of_ne_zero {p : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (h : f p ≠ 0) (m : Fin D.k) :
    D.w m ∉ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p := fun hm =>
  h (by rw [← hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) hp hm, hw])

variable (hpos : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p)
include hpos

/-- The area of a non-negative domain that vanishes at the basepoints has no negative part. -/
theorem IsAreaNonneg.mul_nonneg (hD : IsAreaNonneg D η) {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    0 ≤ f p * extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I] := by
  by_cases h : f p = 0
  · simp [h]
  · exact _root_.mul_nonneg (by exact_mod_cast hpos p hp) (hD p hp (w_notMem_of_ne_zero hf hw hp h))

variable (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) {A B : D.Surface → ℝ} (hA : IsPrimitiveAlong D.lower η A)
  (hB : IsPrimitiveAlong D.upper η B)
include hη hA hB

/-- **A class with a non-negative domain that vanishes at the basepoints does not lower the
action.** -/
theorem tupleSum_le_of_isDomain (hD : IsAreaNonneg D η) :
    tupleSum A x.1 - tupleSum B x.1 ≤ tupleSum A y.1 - tupleSum B y.1 := by
  have h := sum_edgeIntegral_nonneg D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff)
    (fun p hp => hf.eventually_eq D.isCurveFamily_lower D.isCurveFamily_upper hp) hη
    fun p hp => hD.mul_nonneg hf hw hpos hp
  rw [sum_edgeIntegral_of_isDomain D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hf hη
    hA hB] at h
  linarith

end Domain

section Differential

variable (data : NearlySymmetricData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hJ : data.IsPath J) {x y : D.Generator}
  (hne : D.hatDifferential J (Finsupp.single x 1) y ≠ 0)
include hJ hne

/-- A term of the hat differential comes from a class of index one whose domain is non-negative and
vanishes at the basepoints. -/
theorem exists_isDomain_of_hatDifferential :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ (∀ m, f (D.w m) = 0) ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, hμ, ⟨-, hw⟩, hu⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hne)
  obtain ⟨-, u, hu, -⟩ := hu
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := data.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) data.meetsEveryRegion hV hBV hJ.2.1 hu
  exact ⟨φ, f, hμ, hf, fun m => (hw m _).1 ((hf _ (fun h => D.w_notMem m h) _).2 rfl), hpos⟩

variable (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) {A B : D.Surface → ℝ} (hA : IsPrimitiveAlong D.lower η A)
  (hB : IsPrimitiveAlong D.upper η B)
include hη hA hB

/-- **The hat differential does not lower the action.** -/
theorem tupleSum_le_of_hatDifferential (hD : IsAreaNonneg D η) :
    tupleSum A x.1 - tupleSum B x.1 ≤ tupleSum A y.1 - tupleSum B y.1 := by
  obtain ⟨φ, f, -, hf, hw, hpos⟩ := exists_isDomain_of_hatDifferential data hJ hne
  exact tupleSum_le_of_isDomain hf hw hpos hη hA hB hD

end Differential

end FurtherProofs.TautFoliation
