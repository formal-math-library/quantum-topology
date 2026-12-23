/-
A connection over a cobordism of links as the reference connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm

/-!
# Change of the model connection over a cobordism

The bundle over the orbifold of a cobordism of links has the model connection as its reference
connection.  Every other smooth connection can take its place.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.recentre`
-/

open scoped Quaternion
open Set SingularInstanton
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ B : PairPath} {r : X → ℝ × ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The connection `B` as the model connection** of a cobordism. -/
theorem IsCobordism.recentre (h : IsCobordism V G A₀ R F r) (hb : F.IsConnection b)
    (hbB : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r (B - A₀) x) :
    IsCobordism V G B R (F.recentre hb.1) r := by
  have h1 := h.restrict_eq_ofPath (u := B - A₀) (a := b) fun x hx => (hbB x hx).symm
  have h2 := h.isSmoothSection_ofPath hb
  have h3 (μ : Fin 4) {t : ℝ} {q : ℍ[ℝ]} (hq : q ∈ V t) :
      component B μ t q = component A₀ μ t q + component (ofPath V R r b) μ t q := by
    rw [← h1]
    refine μ.cases ?_ fun k => ?_ <;>
    · refine Eq.trans ?_ (congrArg (_ + ·) (indicator_of_mem hq _).symm)
      exact (add_sub_cancel _ _).symm
  have h4 (μ : Fin 4) : IsSmoothOver V (component (ofPath V R r b) μ) := μ.cases h2.1 h2.2.1
  refine ⟨{ h.isReading with exists_gauge := fun {y} hy => ?_ }, h.injective, h.mem_range, h.isThin,
    fun μ => ((h.isSmoothOver μ).add (h4 μ)).congr fun p hp => h3 μ hp, fun μ t q hq => ?_⟩
  · obtain ⟨k, hk, h5⟩ := h.isReading.exists_gauge hy
    refine ⟨k, hk, fun z hz => ?_⟩
    obtain ⟨hzV, h6, h7, h8⟩ := h5 z hz
    refine ⟨hzV, h6, h7, fun μ => ?_⟩
    refine (InstantonKnot.QuaternionBundle.potential_recentre
      (QuaternionBundle.isConnection_comp_proj_iff.2 hb) k μ z).trans ?_
    rw [h7, h8, Function.comp_apply, hbB _ hzV]
    refine (congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v μ)
      (InstantonKnot.readPath_add R (r ∘ proj) A₀ (B - A₀) z)).symm.trans ?_
    rw [add_sub_cancel]
  · rw [h3 μ hq, Quaternion.re_add, h.re_eq_zero μ hq, zero_add]
    exact μ.cases (h2.2.2 t q).1 fun k => ((h2.2.2 t q).2.2 k).1

end FurtherProofs.Orbifold
