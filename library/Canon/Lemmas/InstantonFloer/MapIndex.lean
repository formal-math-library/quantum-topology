/-
The index of a path of connections as the index of a linear map.
-/
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.LinearAlgebra.IndexOfBases

/-!
# The index of a path of connections as the index of a linear map

On the charts the linearised operator along a path of connections on a marked bifold is a linear map
of the decaying sections over the cylinder.  Its kernel and cokernel give the index of the path.

## Main result

* `InstantonWeb.hasIndex_iff_index`
-/

open Set GaugeAnalysis

set_option maxSynthPendingDepth 3

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {π : Perturbation A U w}
  {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))} {B : ℝ → FrameOneForm A}

/-- Decaying sections which agree on the charts are equal. -/
theorem agreeOnCharts_iff_eq {u v : ℝ → FramePair A} (hu : u ∈ cylinderSections P)
    (hv : v ∈ cylinderSections P) : AgreeOnCharts u v ↔ u = v := by
  refine ⟨fun h => funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => ?_), fun h => h ▸ fun _ _ _ _ => ⟨rfl, rfl⟩⟩ <;>
  by_cases hx : x ∈ A.domain i
  · exact (h t i x hx).1
  · rw [(hu.1 t).1.2.1 i x hx, (hv.1 t).1.2.1 i x hx]
  · exact (h t i x hx).2
  · rw [(hu.1 t).2.2.1 i x hx, (hv.1 t).2.2.1 i x hx]

/-- **The index of a path of connections** is that of the linear map of the decaying sections which
the linearised operator gives on the charts. -/
theorem hasIndex_iff_index {f : decayingSections P →ₗ[ℝ] decayingSections P}
    (hf : ∀ u : decayingSections P, AgreeOnCharts (linearizedOperator g π L B u) (f u)) {d : ℤ} :
    HasIndex g π L B d ↔ FiniteDimensional ℝ f.ker ∧
      FiniteDimensional ℝ (decayingSections P ⧸ f.range) ∧ f.index = d := by
  have key (u r y : decayingSections P) :
      AgreeOnCharts (linearizedOperator g π L B u + (r : ℝ → FramePair A)) y ↔ f u + r = y := by
    refine Iff.trans (forall_congr' fun t => forall_congr' fun i => forall₂_congr fun x hx => ?_)
      ((agreeOnCharts_iff_eq (f u + r).2 y.2).trans Subtype.ext_iff.symm)
    have h := hf u t i x hx
    exact and_congr (by simp [h.1]) (by simp [h.2])
  have key' (u : decayingSections P) :
      AgreeOnCharts (linearizedOperator g π L B u) 0 ↔ f u = 0 := by
    simpa only [ZeroMemClass.coe_zero, add_zero] using key u 0 0
  have hsum {m : ℕ} (z : Fin m → decayingSections P) (c : Fin m → ℝ) (y : decayingSections P) :
      (∃ u ∈ cylinderSections P, AgreeOnCharts (linearizedOperator g π L B u +
        ∑ j, c j • (z j : ℝ → FramePair A)) y) ↔ ∃ u, f u + ∑ j, c j • z j = y := by
    have h : ((∑ j, c j • z j : decayingSections P) : ℝ → FramePair A) =
        ∑ j, c j • (z j : ℝ → FramePair A) := by simp
    rw [← h]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, (key ⟨u, hu⟩ _ y).1 h⟩,
      fun ⟨u, h⟩ => ⟨u, u.2, (key u _ y).2 h⟩⟩
  rw [LinearMap.index_eq_iff_exists_bases]
  constructor
  · rintro ⟨k, m, v, z, hd, hv, hk, hs, hz, hc⟩
    refine ⟨k, m, fun j => ⟨v j, (hk j).1⟩, fun j => ⟨z j, hz j⟩, hd,
      .of_comp (decayingSections P).subtype hv, fun j => (key' _).1 (hk j).2, fun u hu => ?_,
      fun y => ?_⟩
    · have h1 : (u : ℝ → FramePair A) ∈ Submodule.span ℝ (range ((decayingSections P).subtype ∘
          fun j => ⟨v j, (hk j).1⟩)) := hs u u.2 ((key' u).2 hu)
      rw [range_comp, ← Submodule.map_span] at h1
      obtain ⟨u', hu', h2⟩ := h1
      rwa [Subtype.ext h2] at hu'
    · exact (existsUnique_congr fun c => hsum _ c y).1 (hc y y.2)
  · rintro ⟨k, m, v, z, hd, hv, hk, hs, hc⟩
    refine ⟨k, m, fun j => v j, fun j => z j, hd,
      hv.map' (decayingSections P).subtype (Submodule.ker_subtype _),
      fun j => ⟨(v j).2, (key' _).2 (hk j)⟩, fun u hu h0 => ?_, fun j => (z j).2, fun y hy => ?_⟩
    · have h1 := Submodule.mem_map_of_mem (f := (decayingSections P).subtype)
        (hs ⟨u, hu⟩ ((key' ⟨u, hu⟩).1 h0))
      rwa [Submodule.map_span, ← range_comp] at h1
    · exact (existsUnique_congr fun c => hsum z c ⟨y, hy⟩).2 (hc ⟨y, hy⟩)

end InstantonWeb
