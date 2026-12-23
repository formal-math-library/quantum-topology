/-
The square of the master operator where two gauge fixings are compared.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeDependence.Graphs
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.TripleContraction.Square
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleRegular

/-!
# The square of the master operator on a boundary of points

The square of `ħ² Δ + Ω` is that of `Ω`, and to second order this consists of two collapses of one
vertex.  On the composite field of the word `1, 2, 5` a vertex with constant coefficient cannot
collapse, and one with coefficient `dt` leaves a form of degree one on the points.  So the square
vanishes there to second order.

## Main results

* `FurtherTheorems.BVBFVGluing.coeff_two_masterOperator_masterOperator`: the square to second order.
* `FurtherTheorems.BVBFVGluing.GaugeDependence.collapseTerm_marks`: no vertex collapses.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV.StateScaling

section Square

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {V : Interaction n M ι}
  {G : GaugeData n M N} {oN : Manifold.Orientation (𝓡 n) N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A collapse to a form of positive degree on a boundary of points leaves nothing. -/
theorem collapsedValue_of_degree_ne_zero (hn : n = 0)
    {F : List (G.variables ι).Point → StateRing} (hF : KillsZeros F) (inA : Bool) (J : List ι)
    {q : ℕ} (hq : q ≠ 0) (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (T : List (G.variables ι).Point) : collapsedValue G oN inA J q σ F T = 0 := by
  obtain rfl : σ = 0 := funext fun y =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin, hn]; exact Nat.pos_of_ne_zero hq) _
  unfold collapsedValue
  split_ifs with hJ hσ
  · exact hF _ ⟨_, List.mem_cons_self, rfl⟩
  · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun y => mul_eq_zero_of_left ?_ _
    rw [Manifold.integral, dif_neg (by rwa [finrank_euclideanSpace_fin, hn])]
    simp [constantCoefficient, hbarMonomial_zero]

variable [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The square of the master operator to second order** vanishes on lists on which no vertex
collapses. -/
theorem coeff_two_masterOperator_masterOperator (hn : n = 0)
    {φ : List (G.variables ι).Point → StateRing}
    (hφ : φ ∈ formalFunctionals (G.variables ι) StateRing) {l : List (G.variables ι).Point}
    (hl : ∀ F, KillsZeros F → collapseTerm V G oN 0 F l = 0) :
    PowerSeries.coeff 2 (masterOperator V G oN (masterOperator V G oN φ) l) = 0 := by
  have := finite_of_dim_zero (N := N) hn
  have := Fintype.ofFinite N
  set Ω := boundaryOperator V G oN
  set Θ := pointOperator G V oN 2
  set a := constantCoefficient 1 2
  have hΩ : ∀ f, KillsZeros f → ∀ m, AgreeUpTo 2 (Ω f m) (Θ f m) :=
    fun f hf => agreeUpTo_boundaryOperator_of_dim_zero V oN hn hf 2
  have hφ0 := killsZeros_of_mem_formalFunctionals hφ
  have hΔ0 : KillsZeros (residualLaplacian G φ) := fun m ⟨x, hx, h0⟩ =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
      (hφ0 _ ⟨x, by simp [hx], h0⟩)
  have hΩ0 : KillsZeros (Ω φ) := hφ0.boundaryOperator V oN hn
  set D := masterOperator V G oN φ
  have hD0 : KillsZeros D := fun m hm => by
    show a * residualLaplacian G φ m + Ω φ m = 0
    rw [hΔ0 m hm, hΩ0 m hm, mul_zero, add_zero]
  have hD : ∀ m, AgreeUpTo 2 (D m) ((a • residualLaplacian G φ + Θ φ) m) := fun m j hj => by
    show PowerSeries.coeff j (a * residualLaplacian G φ m + Ω φ m) =
      PowerSeries.coeff j (a * residualLaplacian G φ m + Θ φ m)
    rw [map_add, map_add, hΩ φ hφ0 m j hj]
  have hflat : a * residualLaplacian G (a • residualLaplacian G φ + Θ φ) l +
      Θ (a • residualLaplacian G φ + Θ φ) l = Θ (Θ φ) l := by
    have h := pointOperator_residualLaplacian (V := V) (oN := oN) (K := 2) hφ l
    rw [map_add, map_smul, FieldTheoryResults.BVBFV.residualLaplacian_add,
      FieldTheoryResults.BVBFV.residualLaplacian_smul, FieldTheoryResults.BVBFV.residualLaplacian_residualLaplacian hφ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination a * h
  have hsq : PowerSeries.coeff 2 (Θ (Θ φ) l) = PowerSeries.coeff 2 (Ω (Ω φ) l) := by
    rw [hΩ _ hΩ0 l 2 le_rfl, agreeUpTo_pointOperator V oN 2 (hΩ φ hφ0) l 2 le_rfl]
  show PowerSeries.coeff 2 (a * residualLaplacian G D l + Ω D l) = 0
  rw [map_add, hΩ D hD0 l 2 le_rfl, agreeUpTo_pointOperator V oN 2 hD l 2 le_rfl,
    (FieldTheoryResults.BVBFV.agreeUpTo_residualLaplacian hD l).mul_left a 2 le_rfl, ← map_add, hflat, hsq]
  obtain ⟨f, hf, -⟩ := exists_boundaryOperator_eq_X_smul (V := V) (oN := oN) hn hφ0
  have hf0 : KillsZeros f := fun m hm => by
    have h0 := hΩ0 m hm
    rw [show Ω φ = _ from hf] at h0
    exact (mul_eq_zero.1 h0).resolve_left PowerSeries.X_ne_zero
  obtain ⟨f', hf', h'⟩ := exists_boundaryOperator_eq_X_smul (V := V) (oN := oN) hn hf0
  rw [show Ω φ = _ from hf, show Ω _ = _ from boundaryOperator_smul _ _, hf']
  show PowerSeries.coeff 2 (PowerSeries.X * (PowerSeries.X * f' l)) = 0
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, h', hl f hf0, map_zero]

end Square

namespace GaugeDependence

open QuantisationTheory.BVBFV (splitSum_congr_sublist)
open QuantisationTheory.BVBFV.SecondGauge (rightMark)
open QuantisationTheory.BVBFV.TwoVertexNeeded (joins joins_iff)

/-- The composite field among the marks. -/
abbrev endMark (g : Bool) : ((data g).variables (Fin 6)).Point :=
  ⟨Sum.inr (true, ⟨[1, 2, 5], List.cons_ne_nil _ _⟩, 0), rightMark⟩

/-- The vertex with constant coefficient has a field without a partner at the end. -/
theorem exists_unjoined : ∀ g b inA : Bool, (inA = false → b = false) →
    ∃ h : HalfEdge interaction (data g) (fun _ : Fin (0 + 1) => (none : Option (Fin 2 × Fin 2)))
      (bif b then [endMark g] else []), h.field.isLeft = inA ∧ ∀ h', joins h h' = false := by
  decide +kernel

/-- **No vertex collapses** where the two gauge fixings are compared. -/
theorem collapseTerm_marks (g : Bool) {F : List ((data g).variables (Fin 6)).Point → StateRing}
    (hF : KillsZeros F) :
    collapseTerm interaction (data g) space.boundaryOrientation 0 F (marks g) = 0 := by
  classical
  rw [collapseTerm_eq_splitSum_collapsedValue]
  refine (splitSum_congr_sublist (Ψ := fun _ _ => 0) fun S T hS _ =>
    Finset.sum_eq_zero fun inA _ => ?_).trans (by simp [splitSum])
  split_ifs with hpart
  swap
  · rfl
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => mul_eq_zero_of_right _ ?_
  refine collapsedValue_of_degree_ne_zero rfl hF _ _ ?_ _ _
  obtain ⟨b, rfl⟩ : ∃ b : Bool, S = bif b then [endMark g] else [] := by
    have h := hS.filter fun x => (CompositeIndex.block? x.1).isSome
    rw [List.filter_eq_self.2 fun x hx => by
      obtain ⟨J, hJ⟩ := hpart x hx
      exact Option.isSome_iff_exists.2 ⟨_, hJ⟩] at h
    rcases List.sublist_singleton.1 (show S.Sublist [endMark g] from h) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨hjoin, hext⟩ := (Finset.mem_filter.1 hP).2
  have hb : inA = false → b = false := by
    rintro rfl
    cases b
    · rfl
    · obtain ⟨J, hJ⟩ := hpart (endMark g) List.mem_cons_self
      cases hJ
  obtain ⟨t, rfl⟩ : ∃ t : Option (Fin 2 × Fin 2), τ = fun _ => t :=
    ⟨τ 0, funext fun i => congrArg τ (Subsingleton.elim (α := Fin 1) i 0)⟩
  have ht : t ≠ none := by
    rintro rfl
    obtain ⟨h, hleft, hh⟩ := exists_unjoined g b inA hb
    cases e : P h with
    | some h' => exact Bool.false_ne_true ((hh h').symm.trans ((joins_iff h h').2 (hjoin h h' e).2))
    | none =>
      obtain ⟨i, hi⟩ := hext h e
      rw [hi] at hleft
      cases inA <;> simp at hleft
  obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 ht
  rw [boundaryFaceDegree, internalDegree, Fin.sum_univ_one]
  show 1 + _ + _ - _ ≠ 0
  simp

end GaugeDependence

end FurtherTheorems.BVBFVGluing

end
