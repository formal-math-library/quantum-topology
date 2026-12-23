/-
The cylinder over the three-sphere with a link as an orbifold over `ℝ × S³`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Cylinder
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularForms.Volume

/-!
# Cylinders over the three-sphere as cobordisms

The cylinder over the three-sphere with an orbifold metric along a link is an orbifold over
`ℝ × S³`, for the metric and the connection that do not depend on the time.  So the spaces of
sections over a cobordism give those over the cylinder.

## Main results

* `Supplements.isCobordism_cylinder`: **the cylinder**.
* `Supplements.exists_jetValue_eq_iff`: forms of class `L²_1` over a cylinder as pairs of a
  function and a form on the slice.
-/

open scoped Manifold Quaternion
open SingularInstanton Set
open FurtherProofs.Orbifold
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPair)

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T}

/-- **The cylinder over the three-sphere** is `ℝ × S³`. -/
theorem isCobordism_cylinder {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}
    (h : IsSphere V G A₀ R F r) :
    IsCobordism (fun _ => V) (fun _ x => productGram (G x)) (fun _ => (0, A₀))
      (fun _ x => productGram (R x)) F.cylinder (Prod.map id r) where
  isReading := h.isCobordismReading_cylinder
  injective := Function.injective_id.prodMap h.injective
  mem_range {t x} hx := by
    obtain ⟨y, rfl⟩ := h.subset_range hx
    exact ⟨(t, y), rfl⟩
  isThin {K} hK := by
    have : T2Space X := .of_injective_continuous h.injective h.continuous
    obtain ⟨C, hC⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    exact isThin_cylinder h.isThin ((hK.isClosed.preimage OrbifoldSpace.continuous_proj).inter
      (h.isThin.isClosed.preimage continuous_snd)) (fun p hp => hp.2) fun p hp =>
        hC _ (mem_image_of_mem _ hp.1)
  isSmoothOver μ := Fin.cases contDiffOn_const
    (fun i => (h.smoothOn i).comp contDiff_snd.contDiffOn fun _ hq => hq) μ
  re_eq_zero μ t x hx := by
    refine Fin.cases rfl (fun i => h.re_eq_zero i hx) μ

/-- **A form over the cylinder is of class `L²_1`** if and only if it is one as a pair of a function
and a form on the slice. -/
theorem exists_jetValue_eq_iff [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {u : ℝ × X → ImaginaryForm 4} :
    (∃ J, F.cylinder.imaginaryForms.jetValue J =ᵐ[T.cylinder.volume] u) ↔
      ∃ K, F.imaginaryPairs.cylinder.jetValue K =ᵐ[T.cylinder.volume] fun p =>
        imaginaryPair (u p) := by
  rw [F.toPairJets.surjective.exists]
  refine exists_congr fun J => ?_
  rw [QuaternionBundle.jetValue_toPairJets]
  have h1 := coeFn_toPairs (F.cylinder.imaginaryForms.jetValue J)
  constructor <;> intro h <;> filter_upwards [h, h1] with p h2 h3
  · rw [h3, h2]
  · exact imaginaryPair.injective (h3.symm.trans h2)

end Supplements
