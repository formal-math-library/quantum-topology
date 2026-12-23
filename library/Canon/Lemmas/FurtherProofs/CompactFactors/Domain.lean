/-
The complexification of a connected compact group of matrices is irreducible.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.Lie.MatrixGroup.Representation
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Functions on the complexification of a connected group

Representative functions of a compact group of unitary matrices are polynomials in the entries of a
matrix and their conjugates, so they are analytic in every exponential chart.  If the group is
connected, a representative function that vanishes near a point vanishes, and the product of two
functions that are not zero is not zero.

## Main statements

* `FurtherProofs.CompactFactors.analyticOnNhd_comp_of_isRepresentativeFunction`
* `FurtherProofs.CompactFactors.eq_zero_of_eventuallyEq`
* `FurtherProofs.CompactFactors.isDomain_of_isComplexification`
-/

open Filter HopfAlgebra NormedSpace Set Topology WithConv
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.CompactFactors

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G]

/-- A representative function is analytic along every map with analytic entries. -/
theorem analyticOnNhd_comp_of_isRepresentativeFunction {u : G → ℂ}
    (hu : IsRepresentativeFunction u) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V → G} (hE : ∀ i j, AnalyticOnNhd ℝ (fun X => (E X : Matrix n n ℂ) i j) univ) :
    AnalyticOnNhd ℝ (fun X => u (E X)) univ := by
  let e := Fintype.equivFin n
  let ρ : G →* Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    (Matrix.reindexAlgEquiv ℂ ℂ e : Matrix n n ℂ →* _).comp
      ((Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)
  have hρ : Continuous ρ := Continuous.matrix_reindex
    (continuous_subtype_val.comp continuous_subtype_val) e e
  have hinj : Function.Injective ρ := (Matrix.reindexAlgEquiv ℂ ℂ e).injective.comp
    (Subtype.val_injective.comp Subtype.val_injective)
  have hmem : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin (Fintype.card n)) ℂ := fun g => by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := congrArg (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.mem_unitaryGroup_iff.1 g.1.2)
    rwa [map_mul, map_one] at h
  obtain ⟨f, hf⟩ := LowDimensionalTopology.Complexification.exists_toPoints_eq hρ hinj hmem hu
  rw [← hf]
  clear hf hu
  induction f using LowDimensionalTopology.Complexification.closureRing_induction ρ with
  | const a => simpa using analyticOnNhd_const
  | coord c i j =>
    simp only [LowDimensionalTopology.Complexification.toPoints_coord]
    cases c
    · exact hE (e.symm i) (e.symm j)
    · simp only [if_true, LowDimensionalTopology.Complexification.map_inv_apply_eq_star hmem]
      exact fun X hX => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
        (hE (e.symm j) (e.symm i) X hX)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | mul x y hx hy =>
    simp only [map_mul]
    exact hx.mul hy

/-- **Continuation.**  A representative function on a connected compact group that vanishes near a
point vanishes. -/
theorem eq_zero_of_eventuallyEq [ConnectedSpace G] {u : G → ℂ} (hu : IsRepresentativeFunction u)
    {x : G} (hx : u =ᶠ[𝓝 x] 0) : u = 0 := by
  let H : Submonoid (Matrix n n ℂ) := G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype
  let r : G → H := fun g => ⟨g, g, g.2, rfl⟩
  have hr : Continuous r :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  choose s hs using fun h : H => h.2
  let θ : H → G := fun h => ⟨s h, (hs h).1⟩
  have hθ : ∀ h, ((θ h : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = h := fun h => (hs h).2
  have hrθ : ∀ g, θ (r g) = g := fun g => Subtype.ext (Subtype.ext (hθ _))
  have hθc : Continuous θ := IsInducing.subtypeVal.continuous_iff.2
    (IsInducing.subtypeVal.continuous_iff.2 (continuous_subtype_val.congr fun h => (hθ h).symm))
  have hrs : Function.Surjective r := fun h => ⟨θ h, Subtype.ext (hθ h)⟩
  have : ConnectedSpace H := hrs.connectedSpace hr
  have : CompactSpace H := hrs.compactSpace hr
  have hcl : IsClosed (H : Set (Matrix n n ℂ)) := (isCompact_iff_compactSpace.2 this).isClosed
  have hinv : ∀ g ∈ H, ∃ h ∈ H, g * h = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g⁻¹, G.inv_mem hg, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  let E : 𝔤 → H := fun X => ⟨exp (X : Matrix n n ℂ), JonesRep.exp_mem_of_mem_lieSet
    ((h𝔤 _).1 X.2) (H := (H : Set (Matrix n n ℂ)))⟩
  have hE : ∀ y : H, AnalyticOnNhd ℝ (fun X => u (x * θ (y * E X))) univ := fun y => by
    refine analyticOnNhd_comp_of_isRepresentativeFunction hu (E := fun X => x * θ (y * E X))
      fun i j => ?_
    have e : (fun X : 𝔤 => (x * θ (y * E X) : Matrix n n ℂ) i j) = fun X : 𝔤 =>
        (x * (y * exp (𝔤.subtypeL X)) : Matrix n n ℂ) i j := funext fun X => by
      rw [hθ]
      rfl
    change AnalyticOnNhd ℝ (fun X : 𝔤 => (x * θ (y * E X) : Matrix n n ℂ) i j) univ
    rw [e]
    exact fun X _ => ((LinearMap.toContinuousLinearMap
      ((Matrix.entryLinearMap ℂ ℂ i j).restrictScalars ℝ)).analyticAt _).comp
        (analyticAt_const.mul (analyticAt_const.mul
          ((exp_analytic _).comp (𝔤.subtypeL.analyticAt X))))
  have h0 : ∀ h : H, u (x * θ h) = 0 := by
    refine Gauge.eq_zero_of_forall_analyticOnNhd hcl hinv h𝔤 _ hE fun X => ?_
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
    have h1 : (fun X => u (x * θ (1 * E X))) =ᶠ[𝓝 0] 0 := by
      have hc : Continuous fun X => x * θ (1 * E X) := continuous_const.mul (hθc.comp
        (continuous_const.mul ((exp_continuous.comp continuous_subtype_val).subtype_mk _)))
      have hx1 : x * θ (1 * E 0) = x := by
        have h2 : 1 * E 0 = r 1 := Subtype.ext (by simp [E, r])
        rw [h2, hrθ, mul_one]
      exact (hc.tendsto' 0 x hx1).eventually hx
    simpa using (hE 1).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) h1 (mem_univ X)
  funext g
  simpa [hrθ] using h0 (r (x⁻¹ * g))

/-- The functions on the complexification of a connected compact group of matrices form a domain. -/
theorem isDomain_of_isComplexification [ConnectedSpace G] {A : Type*} [CommRing A]
    [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) :
    IsDomain A := by
  have hrep : ∀ a : A, IsRepresentativeFunction fun g => (ι g).ofConv a := fun a =>
    hι.range_eq.subset (mem_range_self a)
  have hzero : ∀ a : A, (fun g => (ι g).ofConv a) = 0 → a = 0 := fun a ha =>
    hι.injective (ha.trans (funext fun g => (map_zero (ι g).ofConv).symm))
  have : Nontrivial A := (ι 1).ofConv.toRingHom.domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} hab => by
    refine or_iff_not_imp_left.2 fun ha => hzero b ?_
    obtain ⟨x, hx⟩ : ∃ x, (ι x).ofConv a ≠ 0 := by
      by_contra! h
      exact ha (hzero a (funext h))
    refine eq_zero_of_eventuallyEq (hrep b) (x := x) ?_
    filter_upwards [(hrep a).1.continuousAt.eventually_ne hx] with g hg
    have h := congrArg (ι g).ofConv hab
    rw [map_mul, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hg⟩
  exact NoZeroDivisors.to_isDomain A

end FurtherProofs.CompactFactors
