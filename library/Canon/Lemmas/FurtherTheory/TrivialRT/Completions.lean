import Canon.Lemmas.FurtherTheory.PointDefects.Extend
import Canon.Lemmas.FurtherTheory.TrivialRT.AddPoints
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.SphericalPoints

/-!
# The completions of the trivial Reshetikhin–Turaev theory

The defect data `trivialRTData` of the trivial Reshetikhin–Turaev theory arise from those of the
theory itself by two completions, which add weights on regions and surfaces and labels of points.

## Main results

* `DefectTQFT.exists_defectMap_trivialRTData`: for fixed weights the labels of regions, surfaces and
  lines are those of the theory itself.
* `DefectTQFT.exists_withPoints_trivialRTData`: the labels of points without a state at negative
  points are the invariant states on spheres.
-/

universe u

open DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

namespace FurtherTheory.TrivialRT.Insertions

variable {k : Type u} [Field k] (w : Insertions k)

/-- A line without the insertions of its surfaces and regions. -/
def eraseLine (x : LineMultimodule k) : Multimodule k where
  size := x.size
  sheet i := (x.sheet i).uncompleted
  carrier := x.carrier
  act := x.act
  act_one := x.act_one
  act_mul := x.act_mul
  act_comm := x.act_comm
  rotation := x.rotate
  rotation_eq_refl := x.rotate_eq_refl
  rotation_add := x.rotate_add
  rotation_act := x.rotate_act

/-- A line is determined by the line with insertions. -/
theorem line_injective : Function.Injective w.line := fun _ _ h => congrArg eraseLine h

/-- The surfaces with the insertions `w`. -/
theorem range_label : Set.range w.label = {σ | σ.euler = w.surface σ.toSurfaceAlgebra ∧
    σ.source = w.region ∧ σ.target = w.region} := by
  refine Set.ext fun σ => ⟨?_, fun ⟨h₁, h₂, h₃⟩ => ⟨σ.toSurfaceAlgebra, ?_⟩⟩
  · rintro ⟨A, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨A, e, s, t⟩ := σ
    obtain rfl : e = w.surface A := h₁
    obtain rfl : s = w.region := h₂
    obtain rfl : t = w.region := h₃
    rfl

/-- The lines with the insertions `w`. -/
theorem range_line : Set.range w.line = {x | x.bulk = w.region ∧
    ∀ i, (x.sheet i).surface ∈ Set.range w.label} := by
  refine Set.ext fun x => ⟨?_, fun ⟨hb, h⟩ => ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rfl, fun i => ⟨(y.sheet i).1, rfl⟩⟩
  · have h' i : (x.sheet i).surface = w.label (x.sheet i).surface.toSurfaceAlgebra := by
      obtain ⟨A, hA⟩ := h i
      rw [← hA]
      rfl
    refine ⟨eraseLine x, ?_⟩
    obtain ⟨n, L, φ, h0, hm, V, ρ, h1, hmul, hcomm, rot, hrefl, hadd, hact⟩ := x
    obtain ⟨A, ε, rfl⟩ : ∃ (A : Fin n → SurfaceAlgebra k) (ε : Fin n → ℤˣ),
        L = fun i => (w.label (A i), ε i) :=
      ⟨fun i => (L i).1.toSurfaceAlgebra, fun i => (L i).2, funext fun i => Prod.ext (h' i) rfl⟩
    obtain rfl : φ = w.region := hb
    rfl

end FurtherTheory.TrivialRT.Insertions

namespace DefectTQFT

open FurtherTheory FurtherTheory.TrivialRT

variable {k : Type u} [Field k]

/-- **The theory without weights and points.** For every choice `w` of weights the labels of the
theory itself, which has one region, the algebras and the multimodules over them, are exactly the
labels of regions, surfaces and lines with these weights, and they have the same spheres. -/
theorem exists_defectMap_trivialRTData (w : Insertions k) :
    ∃ F : DefectMap (defectData k) (trivialRTData k), (∀ i, Function.Injective (F.label i)) ∧
      Set.range (F.label 3) = {ULift.up w.region} ∧
      Set.range (F.label 2) = {σ : SurfaceLabel k | σ.euler = w.surface σ.toSurfaceAlgebra ∧
        σ.source = w.region ∧ σ.target = w.region} ∧
      Set.range (F.label 1) = {x : LineMultimodule k | x.bulk = w.region ∧
        ∀ i, (x.sheet i).surface ∈ Set.range (F.label 2)} := by
  refine ⟨⟨fun i x => (addPoints k).label i (w.eulerMap.label i x), fun i x ε S h => ?_⟩,
    fun i => ?_, ?_, w.range_label, w.range_line⟩
  · rw [← (addPoints k).mk_mapLabel i _ ε _ (w.eulerMap.mk_mapLabel i x ε S h), mapLabel_mapLabel]
  · match i with
    | 0 => exact fun x => x.elim
    | 1 => exact w.line_injective
    | 2 => exact fun _ _ => w.label_injective
    | 3 => exact fun _ _ _ => rfl
  · have : Nonempty ((defectData k).Label 3) := ⟨PUnit.unit⟩
    exact Set.range_const

/-- **The completion by points.** The invariant states on spheres, with these spheres, are the
points that the completion adds to the data without points.  They are the labels of points whose
state at negative points is zero, and the other labels are those of the data without points. -/
theorem exists_withPoints_trivialRTData :
    ∃ (σ : PointDefect k → PointSphere (eulerRTData k))
      (h : DefectMap (withPoints σ) (trivialRTData k)),
      (∀ x : PointDefect k, .mk (σ x).1.complex = x.sphere ∧
        (h.label 0 x : SignedPointDefect k).1 1 = x) ∧
      Set.range (h.label 0) = {x : SignedPointDefect k | ∀ S hS μ, (x.1 (-1)).state S hS μ = 0} ∧
      ∀ i : Fin 3, Function.Bijective (h.label i.succ) := by
  choose S hS hd using fun x : PointDefect k => x.exists_isDefectSphere
  let σ (x : PointDefect k) : PointSphere (eulerRTData k) := ⟨⟨S x, (hd x).1⟩, hd x⟩
  let z (x : PointDefect k) : PointDefect k :=
    { sphere := x.sphere.reverse
      exists_isDefectSphere := ⟨(S x).reverse, congrArg Class.reverse (hS x), (hd x).reverse⟩
      state _ _ _ := 0
      value_state _ _ _ _ _ _ _ := map_zero _ }
  let q (x : PointDefect k) : SignedPointDefect k := ⟨fun ε => if ε = 1 then x else z x, rfl⟩
  have hσ (x : PointDefect k) : Class.mk ((σ x).1.complex.mapLabel (addPoints k).label) =
      (trivialRTData k).adjacency 0 (q x) 1 := congrArg pointedClass (hS x)
  refine ⟨σ, extendPoints _ _ hσ, fun x => ⟨hS x, rfl⟩, ?_, fun i => ?_⟩
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x _ _ _ => rfl) fun x hx =>
      ⟨x.1 1, Subtype.ext (funext fun ε => ?_)⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · obtain ⟨T, hT, hTd⟩ := (x.1 (-1)).exists_isDefectSphere
      obtain ⟨μ⟩ := EulerRT.nonempty_endFraming (⟨T, hTd.1⟩ : DefectObj (eulerRTData k))
      exact PointDefect.eq_of_state_eq (T := ⟨T, hTd.1⟩) (hT.trans x.2) hT (hx _ _ μ).symm
  · match i with
    | 0 | 1 | 2 => exact Function.bijective_id

end DefectTQFT

end
