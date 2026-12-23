/-
Four-orbifolds with cylindrical ends in the place of points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic

/-!
# Punctured four-orbifolds

Near some of its points the metric of a four-orbifold may be a cone.  Without these points and with
another metric of the same conformal class the orbifold has further cylindrical ends, over the links
of the points.  The equation of anti-self-duality is the same for both metrics, and bundles which
only differ at these points are the same without them.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture W' W j q K`: the ends `W'` are those of
  the orbifold with the ends `W` without the points `q i`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.pull`: connections without these points.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.outer`: a closed set with the new ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled`: families of perturbations
  which are the same without these points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.isConnection_pull`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.mem_outer`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq re_apply_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}

/-- The map `j` identifies the orbifold with the ends `W'` with the one with the ends `W` without
the points `q i`.  Off the neighbourhood `K` of these points the metrics, the bundles and the ends
are the same.  In `K` the metrics are conformal, and there are the ends over the slices `N₀ i`
instead of the points: there the metric of `M` is that of a cone, and some connection does not
depend on the radius. -/
structure Puncture (W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)) (W : F.Ends N ε)
    (j : OpenPartialHomeomorph M' M) (q : ι → M) (K : Set M) where
  source_eq : j.source = univ
  target_eq : j.target = (range q)ᶜ
  injective : q.Injective
  isPositive : T'.IsPositive T j
  /-- The isomorphisms of the fibres. -/
  turn : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The matrices between the frames. -/
  matrix : M' → Matrix (Fin 4) (Fin 4) ℝ
  /-- The difference of the reference connections. -/
  shift : M' → FormSpace
  isBundleMap : F'.IsBundleMap F j turn matrix shift
  isClosed : IsClosed K
  isCompact : IsCompact K
  mem_nhds (i : ι) : K ∈ 𝓝 (q i)
  time_nonpos {x : M} : x ∈ K → W.time x ≤ 0
  isIdentification : F'.toMetricBundle.IsIdentification F.toMetricBundle
    (j.trans (.ofSet Kᶜ isClosed.isOpen_compl))
  eq_of_notMem {y : M'} : j y ∉ K → turn y = .refl ℝ ℍ[ℝ] ∧ matrix y = 1 ∧ shift y = 0
  apply_inl (k : κ) (p : ℝ × (N k).Slice) : 0 < ε k * p.1 →
    j ((W'.endAt (.inl k)).map p) = (W.endAt k).map p
  apply_inr_mem (i : ι) (p : ℝ × (N₀ i).Slice) : 0 < p.1 → j ((W'.endAt (.inr i)).map p) ∈ K
  tendsto (i : ι) :
    Tendsto (fun p => j ((W'.endAt (.inr i)).map p)) (comap Prod.fst atTop) (𝓝 (q i))
  exists_rays (i : ι) : ∃ (P : EuclideanSpace ℝ (Fin 4) → Cover I M) (ρ : ℝ), 0 < ρ ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ P 0 ∧ ∀ θ, ‖θ‖ = 1 → ∃ y, ∀ t, 0 < t →
      proj (P ((ρ * Real.exp (-t)) • θ)) = j ((W'.endAt (.inr i)).map (t, y))
  /-- The factor between the lengths in `M` and in `M'`. -/
  factor : M' → ℝ
  factor_pos (y : M') : 0 < factor y
  matrix_mul_transpose (y : M') : matrix y * (matrix y)ᵀ = factor y ^ 2 • 1
  exists_factor_eq (i : ι) : ∃ r, ∀ p : ℝ × (N₀ i).Slice, 0 < p.1 →
    factor ((W'.endAt (.inr i)).map p) = r * Real.exp (-p.1)
  exists_static : ∃ (A : M → FormSpace) (R : ℝ), F.IsConnection A ∧
    ∀ i, ∃ β : (N₀ i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
      ∀ p y, R < p.1 → (W'.endAt (.inr i)).map p = y →
        formMap (matrix y) (turn y).symm (A (j y)) + shift y = liftForm (β p.2)

namespace Puncture

variable {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

/-- A connection without the points. -/
def pull (A : M → FormSpace) (y : M') : FormSpace :=
  formMap (p.matrix y) (p.turn y).symm (A (j y)) + p.shift y

/-- **Connections without the points** are connections. -/
theorem isConnection_pull [I.Boundaryless] {A : M → FormSpace} (hA : F.IsConnection A) :
    F'.IsConnection (p.pull A) := by
  refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩
  · have hy : y ∈ j.source := p.source_eq ▸ mem_univ y
    exact (p.isBundleMap.isSmoothAt_form hy (hA.1.isSmoothAt _)).add
      (p.isBundleMap.isSmoothAt_shift hy)
  · rw [pull, PiLp.add_apply, Quaternion.re_add, p.isBundleMap.re_eq_zero, add_zero,
      formMap_apply_eq, re_apply_of_map_mul fun a b => ?_]
    · exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [hA.2]
    · exact (p.turn y).injective (by simp [p.isBundleMap.map_mul])

/-- The part over `C` together with the new ends. -/
def outer (_ : Puncture W' W j q K) (C : Set M) : Set M' :=
  j ⁻¹' C ∪ closure (⋃ i, (W'.endAt (.inr i)).map.target)

/-- The outer part is closed. -/
theorem isClosed_outer {C : Set M} (hC : IsClosed C) : IsClosed (p.outer C) := by
  have h1 : Continuous j := by simpa [p.source_eq, continuousOn_univ] using j.continuousOn
  exact (hC.preimage h1).union isClosed_closure

/-- The outer part contains the ends. -/
theorem mem_outer {C : Set M} (hC : ∀ x, 0 < W.time x → x ∈ C) (y : M') (hy : 0 < W'.time y) :
    y ∈ p.outer C := by
  obtain ⟨k | i, z, hz, rfl⟩ := W'.isEndSystem.exists_map_eq hy
  · have hz : 0 < ε k * z.1 := ((W'.endAt (.inl k)).mem_source_map z).1 hz
    refine .inl (hC _ ?_)
    change 0 < W.time (j ((W'.endAt (.inl k)).map z))
    rw [p.apply_inl k z hz]
    have h2 := W.isEndSystem.apply_map k z (((W.endAt k).mem_source_map z).2 hz)
    exact hz.trans_eq h2.symm
  · exact .inr (subset_closure (mem_iUnion.2 ⟨i, (W'.endAt (.inr i)).map.map_source hz⟩))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
  [BorelSpace M'] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- In `K` the metrics of the family `P` do not change and its terms vanish.  Elsewhere the metrics
and terms of `P'` are those of `P`, and the terms only depend on the connections off `K`. -/
structure IsPulled (_ : Puncture W' W j q K) (P' : Family F' Λ) (P : Family F Λ) : Prop where
  metric_eq_one (l : Λ) {x : M} : x ∈ K → (P.metric l).toFun x = 1
  metric_eq (l : Λ) (y : M') : (P'.metric l).toFun y = (P.metric l).toFun (j y)
  term_eq_zero (l : Λ) (A : M → FormSpace) {x : M} : x ∈ K → P.term l A x = 0
  term_eq (l : Λ) {A : M → FormSpace} {A' : M' → FormSpace} : F.IsConnection A →
    F'.IsConnection A' → (∀ y, j y ∉ K → A' y = A (j y)) → ∀ y, P'.term l A' y = P.term l A (j y)

end Puncture

end FurtherProofs.Orbifold.QuaternionBundle.Ends
