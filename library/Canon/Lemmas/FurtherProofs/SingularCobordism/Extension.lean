/-
Singular one-forms over a cobordism with bounded derivatives as one-forms over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularCobordism.Sections

/-!
# Extensions of one-forms over the surface and the sheet

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold, in which
the surface and the sheet are thin.  So a one-form on their complement extends to the orbifold if
its covariant derivatives are bounded on compact sets.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isThin_complement`: surface and sheet are thin.
* `FurtherProofs.Orbifold.IsCobordism.exists_isConnection`: the extension.
-/

open scoped Manifold Quaternion NNReal
open SingularInstanton Set
open FurtherProofs.InstantonKnot (IsSmoothOver IsThin component readPath)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}
  (h : IsCobordism W G A₀ R F r)
include h

/-- The part of the manifold over the surface and the sheet is thin. -/
theorem isThin_complement :
    IsThin T.cover {y : Cover I X | (r (proj y)).2 ∉ W (r (proj y)).1} := by
  have h1 : IsClosed {y : Cover I X | (r (proj y)).2 ∉ W (r (proj y)).1} := by
    refine isOpen_compl_iff.1 ?_
    convert h.isReading.isOpen.preimage h.isReading.contMDiff.continuous using 1
    ext y
    simp [h.norm_eq_one]
  refine InstantonKnot.isThin_of_countable (fun n : ℕ =>
    h.isThin ((isCompact_compactCovering (Cover I X) n).image continuous_proj)) h1 fun y hy => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering (Cover I X)).ge (mem_univ y))
  exact mem_iUnion.2 ⟨n, mem_image_of_mem _ hn, hy⟩

variable [I.Boundaryless]

/-- The part over the complement of surface and sheet is dense. -/
theorem dense : Dense {y : Cover I X | (r (proj y)).2 ∈ W (r (proj y)).1} := by
  simpa only [compl_ofPred, not_not] using h.isThin_complement.dense_compl

/-- **One-forms with bounded derivatives** over the complement extend to the orbifold. -/
theorem exists_isConnection (hs : ∀ μ, IsSmoothOver W (component u μ))
    (h0 : ∀ μ t, ∀ x ∈ W t, (component u μ t x).re = 0)
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ y ∈ K, (r (proj y)).2 ∈ W (r (proj y)).1 →
      F.onCover.forms.orderSize m (readPath R (r ∘ proj) u) y ≤ C) :
    ∃ a, F.IsConnection a ∧ ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r u x := by
  obtain ⟨v, hv, hvu⟩ := h.isThin_complement.exists_isSmooth_of_orderSize
    (F := F.onCover.forms) (u := readPath R (r ∘ proj) u)
    (fun y hy => h.isReading.isSmoothAt_readPath hs (not_not.1 hy)) fun m K hK => by
      obtain ⟨C, hC⟩ := hb m K hK
      exact ⟨C, fun y hyK hy => hC y hyK (not_not.1 hy)⟩
  have h1 {y : Cover I X} (hy : (r (proj y)).2 ∈ W (r (proj y)).1) :
      v y = readPath R r u (proj y) := hvu y (not_not.2 hy)
  obtain ⟨a, ha, hav⟩ := MetricBundle.exists_isSmooth_of_dense (F := F.forms) h.dense hv
    fun y hy z hz => by rw [h1 hy, hz, h1 (hz ▸ hy)]
  -- the real parts vanish on a dense set
  have h2 (y : Cover I X) (i : Fin 4) : (v y i).re = 0 := by
    have h3 := (F.onCover.isParallel_re.forms.isSmooth hv).eq_of_dense
      InstantonKnot.MetricBundle.isSmooth_zero h.dense fun y hy => PiLp.ext fun i => by
        have h4 (q : ℍ[ℝ]) : innerₗ ℍ[ℝ] 1 q = q.re := by simp [Quaternion.inner_def]
        rw [InstantonKnot.mapForm_apply, h4, h1 hy]
        change (∑ ν, R _ _ i ν • component u ν _ _).re = 0
        simp [Fin.sum_univ_four, h0 _ _ _ hy]
    simpa [Quaternion.inner_def] using
      congrArg (fun q : PiLp 2 fun _ : Fin 4 => ℝ => q i) (congrFun h3 y)
  refine ⟨a, ⟨ha, fun x i => ?_⟩, fun x hx => ?_⟩
  · have h3 := h2 (lift x) i
    rwa [← hav, Function.comp_apply, proj_lift] at h3
  · rw [← proj_lift (I := I) x] at hx ⊢
    exact (congrFun hav _).trans (h1 hx)


end FurtherProofs.Orbifold.IsCobordism
