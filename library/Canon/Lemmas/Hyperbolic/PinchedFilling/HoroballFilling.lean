/-
Filling data from a system of horoball neighbourhoods of the cusps and slope geodesics.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.PinchedFilling.CuspChartExists
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelFilling

/-!
# Filling data from a horoball system

Let `S` be a complete hyperbolic structure on `X` with a basis `B` of its cusps, let the
horoballs with coordinates `g i` be horoball neighbourhoods of the cusps
(`CuspBasis.IsHoroballSystem`), and let the meridian and the longitude of the `i`-th cusp be the
translations by `a i` and `b i` in the coordinate `g i`. For a set `J` of cusps with coprime
slopes `d i = (p, q)` and closed geodesics `c i` of the horospherical tori in the classes
`m ^ p * l ^ q` this file produces the data from which the filled manifold is built.

## Main results

* `Hyperbolic.CompleteStructure.shift_vector_unique`: in a Möbius coordinate an isometry is the
  translation by at most one vector.
* `CompleteStructure.proj_image_horoball`, `CompleteStructure.proj_image_horosphere`,
  `CompleteStructure.truncationAt`, `CompleteStructure.truncation_eq_core`: for charts that parametrise the projections of the
  closed horoballs level by level, the horoball neighbourhoods are the parts of the cusps above
  height one, the horospherical tori are the tori of height one, and the truncation is the core
  at height one.
* `CuspBasis.IsHoroballSystem.exists_cuspChart_family`, `CuspBasis.IsHoroballSystem.exists_charts`:
  cusp charts `C i` of all the cusps, with pairwise disjoint images, `C i` parametrising the
  projection of the closed horoball of `g i` level by level; for `i ∈ J` the slope vector of
  `C i` is `p a i + q b i` and its circle `u ↦ (u, 1)` at height one is the curve `c i`; the
  complement of the parts of the cusps above a height `t ≥ 1` is compact.
* `CuspBasis.IsHoroballSystem.nonempty_homeomorph_model`: every space obtained from the
  truncation `S.truncationAt hg J` by Dehn filling along the curves `c i` is homeomorphic to the
  model of the filling data of the charts of the cusps in `J`.
-/

open Metric Set Topology

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- In a Möbius coordinate an isometry is the translation by at most one vector. -/
theorem shift_vector_unique {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w w' : ℂ}
    (h : ∀ P, γ (g • P) = g • UpperHalfSpace.shift w P)
    (h' : ∀ P, γ (g • P) = g • UpperHalfSpace.shift w' P) : w = w' := by
  have h1 := (h (UpperHalfSpace.mk 0 1 one_pos)).symm.trans (h' (UpperHalfSpace.mk 0 1 one_pos))
  have h2 := congrArg UpperHalfSpace.z (MulAction.injective g h1)
  simpa [UpperHalfSpace.shift] using h2

variable {k : ℕ} {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- The open horoball neighbourhood of a cusp is the part above height one of a chart that
parametrises the projection of the closed horoball level by level. -/
theorem proj_image_horoball (S : CompleteStructure X) {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {chart : Fin k → S.CuspChart}
    (hE : ∀ (i : Fin k) (I : Set ℝ), (chart i).E '' {x | (x.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}))
    (i : Fin k) :
    S.proj '' horoball (g i) = (chart i).E '' {q | 1 < (q.2.2 : ℝ)} := by
  have h := hE i (Ioi 1)
  have e : {P : UpperHalfSpace | 1 ≤ P.t ∧ P.t ∈ Ioi (1 : ℝ)} = {P | 1 < P.t} := by
    ext P
    exact ⟨fun h => h.2, fun h => ⟨le_of_lt h, h⟩⟩
  rw [e] at h
  exact h.symm

/-- The horospherical torus of a cusp is the torus of height one of a chart that parametrises
the projection of the closed horoball level by level. -/
theorem proj_image_horosphere (S : CompleteStructure X) {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {chart : Fin k → S.CuspChart}
    (hE : ∀ (i : Fin k) (I : Set ℝ), (chart i).E '' {x | (x.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}))
    (i : Fin k) :
    S.proj '' horosphere (g i) = (chart i).E '' {q | (q.2.2 : ℝ) = 1} := by
  have h := hE i {1}
  have e : {P : UpperHalfSpace | 1 ≤ P.t ∧ P.t ∈ ({1} : Set ℝ)} = {P | P.t = 1} := by
    ext P
    exact ⟨fun h => h.2, fun h => ⟨le_of_eq (Eq.symm h), h⟩⟩
  rw [e] at h
  exact h.symm

/-- The truncation of `X` at the cusps in `J`: the truncation at all the cusps together with the
open horoball neighbourhoods of the cusps outside `J`, which are left open. -/
abbrev truncationAt (S : CompleteStructure X) {k : ℕ} {B : S.CuspBasis k}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (hg : B.IsHoroballSystem g)
    (J : Set (Fin k)) : Set X :=
  S.truncation hg ∪ ⋃ i ∈ Jᶜ, S.horoballNeighbourhood hg i

/-- The truncation at the cusps in `J` is the core at height one of the filling data of the
charts of these cusps. -/
theorem truncation_eq_core (S : CompleteStructure X) {k : ℕ} {B : S.CuspBasis k}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {hg : B.IsHoroballSystem g} {chart : Fin k → S.CuspChart}
    (h : Pairwise (Function.onFun Disjoint fun i => range (chart i).E))
    (hE : ∀ (i : Fin k) (I : Set ℝ), (chart i).E '' {x | (x.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}))
    (J : Set (Fin k)) :
    S.truncationAt hg J = (FillingData.ofCharts chart h J).core 1 := by
  have hsub : ∀ i x, x ∈ S.horoballNeighbourhood hg i → x ∈ range (chart i).E := fun i x hx =>
    image_subset_range _ _ ((S.proj_image_horoball hE i).subset hx)
  ext x
  constructor
  · intro hx i hxi
    have hxi' : x ∈ S.horoballNeighbourhood hg i := (S.proj_image_horoball hE i).symm.subset hxi
    rcases hx with hx | hx
    · exact hx (mem_iUnion.2 ⟨i, hxi'⟩)
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (h fun (hji : j = i) => hj (hji ▸ i.2)) (hsub j x hxj) (hsub i x hxi')
  · intro hx
    by_cases hx' : ∃ j, x ∈ S.horoballNeighbourhood hg j
    · obtain ⟨j, hxj⟩ := hx'
      refine Or.inr (mem_iUnion₂.2 ⟨j, fun hj => ?_, hxj⟩)
      exact hx ⟨j, hj⟩ ((S.proj_image_horoball hE j).subset hxj)
    · exact Or.inl fun hx'' => hx' (mem_iUnion.1 hx'')

namespace CuspBasis.IsHoroballSystem

/-- Cusp charts for a horoball system: charts of all the cusps with pairwise disjoint images,
each parametrising the projection of its closed horoball level by level; the chart of a cusp in
`J` is adapted to the slope `d i` and its circle `u ↦ (u, 1)` at height one is the given closed
geodesic `c i` of the horospherical torus. -/
theorem exists_cuspChart_family (hg : B.IsHoroballSystem g) {a b : Fin k → ℂ}
    (hli : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i P, (B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • P) =
      g i • UpperHalfSpace.shift (a i) P)
    (hl : ∀ i P, (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • P) =
      g i • UpperHalfSpace.shift (b i) P)
    (J : Set (Fin k)) (d : Fin k → ℤ × ℤ) (hd : ∀ i ∈ J, IsCoprime (d i).1 (d i).2)
    (c : J → Circle → X)
    (hc : ∀ i : J, S.IsSlopeGeodesic (g i)
      (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2) (c i)) :
    ∃ C : Fin k → S.CuspChart,
      Pairwise (Function.onFun Disjoint fun i => range (C i).E) ∧
      (∀ (i : Fin k) (I : Set ℝ), (C i).E '' {q | (q.2.2 : ℝ) ∈ I} =
        S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I})) ∧
      (∀ i ∈ J, (C i).w = (d i).1 * a i + (d i).2 * b i) ∧
      (∀ (i : J) (u : Circle), c i u = (C i).E (u, 1, rayOne)) ∧
      ∀ h : ℝ, 1 ≤ h → IsCompact {x : X | ∀ i, x ∉ (C i).E '' {q | h < (q.2.2 : ℝ)}} := by
  have := S.metrizableSpace
  obtain ⟨-, hdisj, K, hK, hcover⟩ := hg
  have hstab : ∀ i, ∀ γ ∈ S.Γ, (γ '' closedHoroball (g i) ∩ closedHoroball (g i)).Nonempty →
      γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} :=
    fun i γ hγ hne => (hdisj i i γ hγ hne).2
  have hex : ∀ i : Fin k, ∃ C : S.CuspChart,
      (∀ I : Set ℝ, C.E '' {q | (q.2.2 : ℝ) ∈ I} =
        S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I})) ∧
      (i ∈ J → C.w = (d i).1 * a i + (d i).2 * b i) ∧
      ∀ (hi : i ∈ J) (u : Circle), c ⟨i, hi⟩ u = C.E (u, 1, rayOne) := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨z₀, w, -, hγ, hcs⟩ := hc ⟨i, hi⟩
      obtain ⟨C, hw, hlevel, hslope⟩ := S.exists_cuspChart (hm i) (hl i) (hli i) (hstab i)
        (B.meridian i).2 (B.longitude i).2 (hd i hi) z₀
      have hww : w = (d i).1 * a i + (d i).2 * b i := by
        refine shift_vector_unique hγ fun P => ?_
        have h := zpow_mul_zpow_apply_smul (hm i) (hl i) (d i).1 (d i).2 P
        simpa using h
      refine ⟨C, hlevel, fun _ => hw, fun _ u => ?_⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have hθ : θ = 2 * Real.pi * (θ / (2 * Real.pi)) := by field_simp
      rw [hθ, hcs, hslope, hww]
    · obtain ⟨C, -, hlevel, -⟩ := S.exists_cuspChart (hm i) (hl i) (hli i) (hstab i)
        (B.meridian i).2 (B.longitude i).2 (isCoprime_one_left (x := (0 : ℤ))) 0
      exact ⟨C, hlevel, fun h => absurd h hi, fun h => absurd h hi⟩
  choose C hlevel hw hslope using hex
  refine ⟨C, ?_, hlevel, fun i hi => hw i hi, fun i u => hslope i i.2 u,
    fun h hh => S.isCompact_setOf_forall_notMem_image C g hlevel hK hcover hh⟩
  intro i j hij
  change Disjoint (range (C i).E) (range (C j).E)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hr : ∀ i, range (C i).E =
      S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t}) := by
    intro i
    have h := hlevel i univ
    simpa using h
  rw [hr i] at hxi
  rw [hr j] at hxj
  obtain ⟨_, ⟨P, hP, rfl⟩, rfl⟩ := hxi
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hPQ⟩ := hxj
  obtain ⟨γ, hγ, hγPQ⟩ := S.proj_eq_iff_exists_mem.1 hPQ.symm
  exact hij (hdisj i j γ hγ ⟨g j • Q, ⟨g i • P, ⟨P, hP, rfl⟩, hγPQ⟩, ⟨Q, hQ, rfl⟩⟩).1

/-- Cusp charts of a horoball system, adapted to the slopes of the cusps in `J`: with `a i`,
`b i` the translation vectors of the meridian and the longitude of the `i`-th cusp in the
coordinate `g i`, for coprime slopes `d i` and closed geodesics `c i` of the horospherical tori
in the classes of the slopes there are charts of all the cusps as in
`exists_cuspChart_family`. -/
theorem exists_charts (hg : B.IsHoroballSystem g) :
    ∃ a b : Fin k → ℂ, (∀ i, LinearIndependent ℝ ![a i, b i]) ∧
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ), (∀ i ∈ J, IsCoprime (d i).1 (d i).2) →
      ∀ c : J → Circle → S.truncationAt hg J,
        (∀ i : J, S.IsSlopeGeodesic (g i) (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2)
          fun u => (c i u : X)) →
        ∃ chart : Fin k → S.CuspChart,
          Pairwise (Function.onFun Disjoint fun i => range (chart i).E) ∧
          (∀ i ∈ J, (chart i).w = (d i).1 * a i + (d i).2 * b i) ∧
          (∀ (i : Fin k) (I : Set ℝ), (chart i).E '' {x | (x.2.2 : ℝ) ∈ I} =
            S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I})) ∧
          (∀ (i : J) (u : Circle), (c i u : X) = (chart i).E (u, 1, rayOne)) ∧
          ∀ t : ℝ, 1 ≤ t → IsCompact {x : X | ∀ i, x ∉ (chart i).E '' {q | t < (q.2.2 : ℝ)}} := by
  have hab := hg.1
  choose a b hli hm hl using hab
  refine ⟨a, b, hli, fun J d hd c hc => ?_⟩
  obtain ⟨C, hdisj, hlevel, hw, hslope, hcpt⟩ :=
    hg.exists_cuspChart_family hli hm hl J d hd (fun i u => (c i u : X)) hc
  exact ⟨C, hdisj, hw, hlevel, hslope, hcpt⟩

/-- The filled manifold is the model: for charts as in `exists_charts`, every space obtained
from the truncation at the cusps in `J` by Dehn filling along the curves `c i` is homeomorphic to
the model of the filling data of the charts of the cusps in `J`. -/
theorem nonempty_homeomorph_model {hg : B.IsHoroballSystem g} {J : Set (Fin k)} {c : J → Circle → S.truncationAt hg J}
    {chart : Fin k → S.CuspChart}
    (h : Pairwise (Function.onFun Disjoint fun i => range (chart i).E))
    (hE : ∀ (i : Fin k) (I : Set ℝ), (chart i).E '' {x | (x.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}))
    (hc : ∀ (i : J) (u : Circle), (c i u : X) = (chart i).E (u, 1, rayOne))
    {M : Type*} [TopologicalSpace M]
    (hM : Manifold3.IsDehnFilling (S.truncationAt hg J)
      (fun i : J => Subtype.val ⁻¹' (S.proj '' horosphere (g i))) c M) :
    Nonempty (M ≃ₜ (FillingData.ofCharts chart h J).Model) :=
  (FillingData.ofCharts chart h J).nonempty_homeomorph_model (S.truncation_eq_core h hE J) _
    (fun i => by rw [S.proj_image_horosphere hE i]; rfl) c hc hM

end CuspBasis.IsHoroballSystem

end CompleteStructure

end Hyperbolic
