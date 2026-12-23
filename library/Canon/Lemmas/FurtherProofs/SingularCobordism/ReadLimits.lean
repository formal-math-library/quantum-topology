/-
One-forms over a cobordism of links that are forms over its orbifold, and their limits.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces

/-!
# Limits of one-forms over a cobordism

In an orthonormal frame a one-form over the complement of a cobordism of links is a one-form over
the orbifold of the cobordism.  It is smooth if the latter is smooth.  Limits almost everywhere over
the complement are limits almost everywhere over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isSmoothOver_component_of_isConnection`
* `FurtherProofs.Orbifold.IsCobordism.ae_tendsto_readPath`
-/

open scoped Quaternion Topology
open SingularInstanton Filter
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {r : X → ℝ × ℍ[ℝ]}

/-- **One-forms over the complement which are smooth forms over the orbifold** are smooth. -/
theorem isSmoothOver_component_of_isConnection (h : IsCobordism V G A₀ R F r) {a : X → FormSpace}
    (ha : F.IsConnection a) (e : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r u x) (μ : Fin 4) :
    IsSmoothOver V (component u μ) := by
  have h1 := h.isSmoothSection_ofPath ha
  rw [← h.restrict_eq_ofPath (u := u) fun x hx => (e x hx).symm] at h1
  refine (μ.cases h1.1 h1.2.1 : IsSmoothOver V (component
    (fun t => restrict (V t) (u t)) μ)).congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ V p.1) => ?_
  refine μ.cases ?_ fun k => ?_ <;> exact (Set.indicator_of_mem hp _).symm

/-- **Limits almost everywhere** over the complement are limits in the orthonormal frame. -/
theorem ae_tendsto_readPath [MeasurableSpace X] [BorelSpace X] (h : IsCobordism V G A₀ R F r)
    {ψ : ℕ → PairPath} (hψ : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V p.1 →
      Tendsto (fun n => valueAt (ψ n) p) atTop (𝓝 (valueAt u p))) :
    ∀ᵐ x ∂T.volume, Tendsto (fun n => readPath R r (ψ n) x) atTop (𝓝 (readPath R r u x)) := by
  filter_upwards [h.isVolume.quasiMeasurePreserving.ae hψ, h.ae_mem] with x hx hxV
  have h1 : toQuaternion (Quaternion.linearIsometryEquivTuple (r x).2) = (r x).2 :=
    Quaternion.linearIsometryEquivTuple.symm_apply_apply _
  have h2 := hx (h1.symm ▸ hxV)
  have h3 (ν : Fin 4) : Tendsto (fun n => component (ψ n) ν (r x).1 (r x).2) atTop
      (𝓝 (component u ν (r x).1 (r x).2)) := by
    simp only [valueAt, h1] at h2
    exact ν.cases h2.fst_nhds fun k => (tendsto_pi_nhds.1 h2.snd_nhds) k
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.2 fun μ => ?_)
  exact tendsto_finsetSum _ fun ν _ => (h3 ν).const_smul _

end FurtherProofs.Orbifold.IsCobordism
