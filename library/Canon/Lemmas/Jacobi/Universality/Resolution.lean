/-
From limits over push-offs to the order and the symbol of an invariant.
-/
import Canon.Lemmas.Jacobi.Universality.Setup
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Vassiliev.Symbol

/-!
# From limits over push-offs to the order and the symbol of an invariant

Let `v` be an invariant of isotopy of knots that is a function `F` of the curve of a knot, and
`g r ε` curves isotopic to the knots of a positive resolution of a singular knot `K` for every
small `r > 0`.  The alternating sum of `F (g r ε)` is then independent of `r`, so that its limit
at `0` is the alternating sum of `v` over every positive resolution of `K`.  For values in a real
vector space it suffices to know the limit after every linear form.

## Main results

* `Jacobi.Universality.sum_resolution_eq_of_tendsto`
* `Jacobi.Universality.isVassilievOfOrderLE_of_tendsto`
* `Jacobi.Universality.isSymbol_of_tendsto`
-/

open Knot Filter Topology
open scoped Manifold

noncomputable section

namespace Jacobi.Universality

variable {k : ℕ}

/-- An alternating sum over resolutions is the limit of that over curves isotopic to them. -/
theorem sum_resolution_eq_of_tendsto
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) {A : Type*} [AddCommGroup A] [TopologicalSpace A] [T2Space A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    {F : (ℝ → Space) → A} (hF : ∀ L, v L = F (L 0))
    {g : ℝ → (Fin k → Bool) → ℝ → Space} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg : ∀ r ∈ Set.Ioo 0 r₀, ∃ T' : (Fin k → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsPositiveResolution T' ∧ ∀ ε, ∃ L, (T' ε).IsotopicB L ∧ L 0 = g r ε)
    {l : A} (hlim : Tendsto (fun r => altSum fun ε => F (g r ε)) (𝓝[>] 0) (𝓝 l)) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      l := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  obtain ⟨T', hT', hiso⟩ := hg r hr
  rw [Vassiliev.sum_eq_of_isPositiveResolution K hT hT' v hv]
  refine Finset.sum_congr rfl fun ε _ => ?_
  obtain ⟨L, hL, hL0⟩ := hiso ε
  rw [hv _ _ hL, hF, hL0]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → V}
  {F : (ℝ → Space) → V}

/-- The same for values in a real vector space, with limits after every linear form. -/
theorem sum_resolution_eq_of_forall_tendsto
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    (hF : ∀ L, v L = F (L 0)) {g : ℝ → (Fin k → Bool) → ℝ → Space} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg : ∀ r ∈ Set.Ioo 0 r₀, ∃ T' : (Fin k → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsPositiveResolution T' ∧ ∀ ε, ∃ L, (T' ε).IsotopicB L ∧ L 0 = g r ε)
    {l : V} (hlim : ∀ φ : Module.Dual ℝ V,
      Tendsto (fun r => altSum fun ε => φ (F (g r ε))) (𝓝[>] 0) (𝓝 (φ l))) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      l := by
  refine Module.eval_apply_injective ℝ (LinearMap.ext fun φ => ?_)
  simp only [Module.Dual.eval_apply]
  have h := sum_resolution_eq_of_tendsto (v := fun L => φ (v L)) (F := fun γ => φ (F γ)) hT
    (fun L L' h => congrArg φ (hv L L' h)) (fun L => congrArg φ (hF L)) hr₀ hg (hlim φ)
  simpa only [map_sum, map_zsmul] using h

/-- An invariant whose alternating sums tend to zero beyond `n` double points has order at most
`n`. -/
theorem isVassilievOfOrderLE_of_tendsto {n : ℕ} (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    (hF : ∀ L, v L = F (L 0))
    (hlim : ∀ (m : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 m), n < m →
      ∃ (g : ℝ → (Fin m → Bool) → ℝ → Space) (r₀ : ℝ), 0 < r₀ ∧
        (∀ r ∈ Set.Ioo 0 r₀, ∃ T' : (Fin m → Bool) →
          Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            K.IsPositiveResolution T' ∧ ∀ ε, ∃ L, (T' ε).IsotopicB L ∧ L 0 = g r ε) ∧
        ∀ φ : Module.Dual ℝ V,
          Tendsto (fun r => altSum fun ε => φ (F (g r ε))) (𝓝[>] 0) (𝓝 0)) :
    Link.IsVassilievOfOrderLE n v := by
  refine (Link.isVassilievOfOrderLE_iff_forall_pos n v).2 ⟨hv, fun m K G T hm hG hpos hT => ?_⟩
  obtain ⟨g, r₀, hr₀, hg, h⟩ := hlim m K hm
  exact sum_resolution_eq_of_forall_tendsto ⟨G, hG, hpos, hT⟩ hv hF hr₀ hg fun φ => by
    simpa using h φ

/-- An invariant of order at most `n` whose alternating sums at `n` double points tend to the
values of `f` has the symbol `f`. -/
theorem isSymbol_of_tendsto {n : ℕ} (hV : Link.IsVassilievOfOrderLE n v)
    (hF : ∀ L, v L = F (L 0)) {f : {D : ChordDiagram.OnCircles 1 // D.order = n} → V}
    (hlim : ∀ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 n) (hK : K.chordDiagram.order = n),
      ∃ (g : ℝ → (Fin n → Bool) → ℝ → Space) (r₀ : ℝ), 0 < r₀ ∧
        (∀ r ∈ Set.Ioo 0 r₀, ∃ T' : (Fin n → Bool) →
          Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            K.IsPositiveResolution T' ∧ ∀ ε, ∃ L, (T' ε).IsotopicB L ∧ L 0 = g r ε) ∧
        ∀ φ : Module.Dual ℝ V, Tendsto (fun r => altSum fun ε => φ (F (g r ε))) (𝓝[>] 0)
          (𝓝 (φ (f ⟨K.chordDiagram, hK⟩)))) :
    Vassiliev.IsSymbol n v f := by
  rintro ⟨D, hD⟩
  refine ⟨by rw [hD]; exact hV, fun m K T hKD hT => ?_⟩
  subst hKD
  obtain rfl : m = n := K.order_chordDiagram.symm.trans hD
  obtain ⟨g, r₀, hr₀, hg, h⟩ := hlim K hD
  exact sum_resolution_eq_of_forall_tendsto hT hV.1 hF hr₀ hg h

end Jacobi.Universality
