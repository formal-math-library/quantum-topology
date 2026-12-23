/-
The identification of theta functions with vacua is unique up to a scalar.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.DenseHolomorphic
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.QuantisationTheory.ThetaGluing.Uniqueness

/-!
# The identity theorem for theta functions

If the irreducible classes form a connected space, a holomorphic section that vanishes on an open
set is zero.  So two identifications of theta functions with vacua, which have the same zeros,
differ by a number.

## Main results

* `LaszloRoute.eq_zero_of_eventually`: the identity theorem.
* `LaszloRoute.exists_forall_eq_smul`: linear maps that keep the zeros.
* `LaszloRoute.exists_smul_eq_of_isThetaIdentification`: uniqueness of the identification.
-/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn QuantisationTheory.ThetaGluing

namespace LaszloRoute

/-- **The identity theorem**: a holomorphic section that vanishes near a point is zero. -/
theorem eq_zero_of_eventually {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    [PreconnectedSpace (irreducibleModuli g n d)] {k : ℕ+}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre k h hh) {p₀ : IrrTotal Q} (h0 : ∀ᶠ p in 𝓝 p₀, s p = 0) : s = 0 := by
  let := Q.charted
  have := Q.isManifold
  have H := hasHolomorphicFamilies_charted Q.toPrequantumModuli
  let A : Set (irreducibleModuli g n d) := {m | ∀ᶠ p in (𝓝 m).comap Q.projIrr, s p = 0}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun m hm => by
    filter_upwards [(eventually_comap.1 hm).eventually_nhds] with x hx using eventually_comap.2 hx
  have hAc : IsClosed A := isClosed_of_closure_subset fun m hm => by
    obtain ⟨e, -, he, hφ⟩ := (moduliLine Q h hh k).exists_frame m
    obtain ⟨φ, -, hφs, hφh⟩ := hφ s hs.1
    have h1 : ∀ᶠ x in 𝓝 m, φ x = 0 := by
      refine eventually_eq_zero_of_mem_closure
        (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt H.hasHolomorphicCoordinates hh m)
        (hφh.mono fun x hx => hx.1 fun p _ => hs.2.1 p) hA hm ?_
      filter_upwards [eventually_comap.1 (he.and hφs)] with x hx hxA
      obtain ⟨p, rfl⟩ := surjective_projIrr Q x
      obtain ⟨h2, h3⟩ := hx p rfl
      rw [(eventually_comap.1 hxA).self_of_nhds p rfl] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_right h2
    filter_upwards [hφs, tendsto_comap.eventually h1] with p h2 h3
    rw [h2]
    exact (congrArg (· * e p) h3).trans (zero_mul _)
  have hp₀ : Q.projIrr p₀ ∈ A := by
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h0
    refine eventually_comap.2 ?_
    filter_upwards [exists_projIrr_eq_mem_nhds Q hUo hpU]
    rintro _ ⟨q, hq, rfl⟩ p hp
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hp)
    rw [← hs.1.2 c p q hc, hU q hq, zero_mul]
  have h1 := IsClopen.eq_univ ⟨hAc, hA⟩ ⟨_, hp₀⟩
  exact funext fun p => (eventually_comap.1
    (show Q.projIrr p ∈ A from h1 ▸ mem_univ _)).self_of_nhds p rfl

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {e e' : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}

/-- **A linear map of the holomorphic sections that keeps their zeros** multiplies them with a
number. -/
theorem exists_forall_eq_smul [PreconnectedSpace (irreducibleModuli g N 0)]
    [FiniteDimensional ℂ (Q.verlindeFibre k h hh)] (σ : Module.End ℂ (Q.verlindeFibre k h hh))
    (hσ : ∀ (p : IrrTotal Q) (s : Q.verlindeFibre k h hh), s.1 p = 0 → (σ s).1 p = 0) :
    ∃ a : ℂ, ∀ s, σ s = a • s := by
  by_cases hV : ∃ (s₀ : Q.verlindeFibre k h hh) (p₀ : IrrTotal Q), s₀.1 p₀ ≠ 0
  · obtain ⟨s₀, p₀, h₀⟩ := hV
    let c : IrrTotal Q → ℂ := fun p => (σ s₀).1 p / s₀.1 p
    have hne : ∀ᶠ p in 𝓝 p₀, s₀.1 p ≠ 0 :=
      (continuous_verlindeFibre s₀).continuousAt.eventually_ne h₀
    have hc : ∀ p, s₀.1 p ≠ 0 → ∀ s, (σ s).1 p = c p * s.1 p := fun p hp =>
      exists_eq_mul_of_zero_imp σ (fun s => hσ p s) hp
    let D : Module.End ℂ (Module.Dual ℂ (Q.verlindeFibre k h hh)) := σ.dualMap
    have heig : ∀ p, s₀.1 p ≠ 0 → D.HasEigenvalue (c p) := fun p hp =>
      Module.End.hasEigenvalue_of_hasEigenvector
        (x := (LinearMap.proj p).comp (Q.verlindeFibre k h hh).subtype)
        ⟨Module.End.mem_eigenspace_iff.2 (LinearMap.ext (hc p hp)),
          fun h0 => hp (LinearMap.congr_fun h0 s₀)⟩
    have hfin : ({a | D.HasEigenvalue a} \ {c p₀}).Finite :=
      (Module.End.finite_hasEigenvalue D).subset sdiff_subset
    have hcc : ContinuousAt c p₀ := (continuous_verlindeFibre _).continuousAt.div
      (continuous_verlindeFibre s₀).continuousAt h₀
    have hconst : ∀ᶠ p in 𝓝 p₀, c p = c p₀ := by
      filter_upwards [hne, hcc.eventually (hfin.isClosed.isOpen_compl.mem_nhds fun h1 => h1.2 rfl)]
        with p hp h1
      by_contra h2
      exact h1 ⟨heig p hp, h2⟩
    refine ⟨c p₀, fun s => sub_eq_zero.1 (Subtype.ext
      (eq_zero_of_eventually (σ s - c p₀ • s).2 (p₀ := p₀) ?_))⟩
    filter_upwards [hne, hconst] with p hp h1
    exact sub_eq_zero.2 ((hc p hp s).trans (congrArg (· * s.1 p) h1))
  · push Not at hV
    exact ⟨1, fun s => by rw [one_smul]; exact Subtype.ext (funext fun p => by rw [hV, hV])⟩

/-- **Two identifications of theta functions with vacua differ by a number.** -/
theorem exists_smul_eq_of_isThetaIdentification [PreconnectedSpace (irreducibleModuli g N 0)]
    [FiniteDimensional ℂ (Q.verlindeFibre k h hh)] (he : Q.IsThetaIdentification hN k h hh e)
    (he' : Q.IsThetaIdentification hN k h hh e')
    (hglue : ∀ ρ : IrreducibleRep g N 0, ∃ w,
      IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e' s = a • e s := by
  obtain ⟨a, ha⟩ := exists_forall_eq_smul (e'.trans e.symm).toLinearMap fun p s hs => by
    obtain ⟨ρ, hρ, hq⟩ := p.2
    obtain ⟨w, hw⟩ := hglue ⟨ρ, hρ⟩
    exact (apply_eq_zero_iff_of_isThetaIdentification he he' hw (Subtype.ext hq.symm) s).1 hs
  by_cases ha0 : a = 0
  · have h1 : ∀ s : Q.verlindeFibre k h hh, s = 0 := fun s =>
      (e'.trans e.symm).map_eq_zero_iff.1 ((ha s).trans (by rw [ha0, zero_smul]))
    exact ⟨1, one_ne_zero, fun s => by rw [h1 s, map_zero, map_zero, smul_zero]⟩
  · exact ⟨a, ha0, fun s => e.symm.injective (by rw [map_smul, e.symm_apply_apply]; exact ha s)⟩

end LaszloRoute

end
