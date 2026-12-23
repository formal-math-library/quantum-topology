/-
Isomorphisms of projective bundles with connection, by their horizontal curves.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Proofs.Theorem

/-!
# Isomorphisms of projective bundles with connection

Along a path a curve of theta functions is horizontal for Hitchin's connection of the projectivised
Verlinde bundle when its covariant derivative is a multiple of itself.  Such curves are, up to
numbers, the values of covariantly constant sections over Teichmüller space.  So isomorphisms of the
fibres carry Hitchin's connection to the WZW connection exactly when, along every path, they carry
the horizontal curves of lines of the one to those of the other.

## Main definitions

* `LaszloRoute.IsHitchinHorizontal`: the horizontal curves of Hitchin's connection.

## Main results

* `LaszloRoute.exists_isCovariantConstant_eq_smul`: they belong to covariantly constant sections.
* `LaszloRoute.carriesHitchinToWZW_iff_isHitchinHorizontal`: the isomorphisms.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn QuantisationTheory
open FurtherProofs.LaszloSection

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Along the path `c` the curve `s` of non-zero sections is horizontal for the connection of the
projectivised Verlinde bundle with the operators `u`: its covariant derivative is a multiple of
itself. -/
def IsHitchinHorizontal (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ))
    (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (s : ℝ → IrrTotal Q → ℂ) : Prop :=
  ∀ t, s t ≠ 0 ∧ ∃ a : ℂ, ∀ p,
    HasDerivAt (fun τ => s τ p) (u (c t) (markingVelocity c t) (s t) p + a * s t p) t

/-- **A horizontal curve belongs to a covariantly constant section**, up to numbers. -/
theorem exists_isCovariantConstant_eq_smul (hu : Q.IsProjectiveHitchinConnection k u) (hN : 2 ≤ N)
    (hc : IsSmoothMarkingCurve c) {s : ∀ t, Q.verlindeFibre k (c t) (hc.1 t)}
    (h : IsHitchinHorizontal u c fun t => (s t).1) :
    ∃ (S : _) (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S), ∀ t, ∃ a : ℂ, a ≠ 0 ∧
      s t = a • (⟨S (c t), (hS.1 _ (hc.1 t)).1⟩ : Q.verlindeFibre k (c t) (hc.1 t)) := by
  have hθ (h hh) : ∃ e, Q.IsThetaIdentification hN k h hh e := by
    obtain ⟨W, κ, h0, hκ⟩ := exists_comparisonFamily Q hN (h := fun _ : ℝ => h) (fun _ => hh)
      (fun _ _ _ => contDiff_const) 0
    exact (exists_unique_isThetaIdentification
      (hκ.isComparison (fun _ _ _ => contDiff_const) h0) k).imp fun _ he => he.1
  choose e he using hθ
  obtain ⟨_, ⟨S, s', hs', hS, rfl⟩, hb⟩ := (carriesHitchinToWZW hu he c hc _).1
    (exists_scaling (exists_isHorizontalAt_smul hu he hc h))
  obtain rfl : s' = fun h hh => ⟨S h, (hS.1 h hh).1⟩ :=
    funext fun h => funext fun hh => Subtype.ext (hs' h hh)
  refine ⟨S, hS, fun t => (hb t).imp fun b hb => ⟨hb.1, (e (c t) (hc.1 t)).injective ?_⟩⟩
  rw [map_smul]
  exact Subtype.ext hb.2

/-- **Isomorphisms of projective bundles with connection.**  Isomorphisms `e` of the fibres carry
Hitchin's connection to the WZW connection exactly when over every path a curve of lines is
horizontal for Hitchin's connection if and only if its image under `e` is horizontal for the WZW
connection. -/
theorem carriesHitchinToWZW_iff_isHitchinHorizontal (hu : Q.IsProjectiveHitchinConnection k u)
    (e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)) :
    CarriesHitchinToWZW Q hN k u hu e ↔ ∀ (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
      (hc : IsSmoothMarkingCurve c) (s : ∀ t, Q.verlindeFibre k (c t) (hc.1 t)),
        (∃ b : ℝ → ℂ, (∀ t, b t ≠ 0) ∧ IsHitchinHorizontal u c fun t => b t • (s t).1) ↔
          ∃ b : ℝ → ℂ, (∀ t, b t ≠ 0) ∧ IsWZWHorizontal hN k (fun t => mirrorMarking (c t))
            fun t => b t • vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s t)) := by
  -- up to numbers the horizontal curves are the values of covariantly constant sections
  have key {c} (hc : IsSmoothMarkingCurve c) (s : ∀ t, Q.verlindeFibre k (c t) (hc.1 t)) :
      (∃ b : ℝ → ℂ, (∀ t, b t ≠ 0) ∧ IsHitchinHorizontal u c fun t => b t • (s t).1) ↔
        ∃ Ψ, (∃ (S : _) (s' : ∀ h hh, Q.verlindeFibre k h hh), (∀ h hh, (s' h hh).1 = S h) ∧
          Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧ Ψ = fun t =>
            vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s' (c t) (hc.1 t)))) ∧
          ∀ t, ∃ b : ℂ, b ≠ 0 ∧
            vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s t)) = b • Ψ t := by
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨S, hS, h'⟩ := exists_isCovariantConstant_eq_smul hu hN hc (s := fun t => b t • s t) h
      refine ⟨_, ⟨S, fun h hh => ⟨S h, (hS.1 h hh).1⟩, fun _ _ => rfl, hS, rfl⟩, fun t => ?_⟩
      obtain ⟨a, ha, h'⟩ := h' t
      refine ⟨(b t)⁻¹ * a, mul_ne_zero (inv_ne_zero (hb t)) ha, ?_⟩
      rw [← map_smul, ← map_smul, mul_smul, ← h', inv_smul_smul₀ (hb t)]
    · rintro ⟨_, ⟨S, s', hs', hS, rfl⟩, h⟩
      choose b hb h using h
      refine ⟨fun t => (b t)⁻¹, fun t => inv_ne_zero (hb t), ?_⟩
      have h' : (fun t => (b t)⁻¹ • (s t).1) = fun t => S (c t) := funext fun t => by
        have h1 : s t = b t • s' (c t) (hc.1 t) := (e (c t) (hc.1 t)).injective (by
          rw [map_smul]
          exact Subtype.ext (h t))
        rw [h1, Submodule.coe_smul, inv_smul_smul₀ (hb t), hs']
      rw [h']
      exact fun t => ⟨(hS.1 _ (hc.1 t)).2, hS.2.2 c hc t⟩
  refine ⟨fun h c hc s => (key hc s).trans (h c hc _).symm, fun h c hc Φ => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, hΦ⟩
    have hv (t : ℝ) : Φ t ∈ vacuaFibre hN k (mirrorMarking (c t)) := by
      simpa [ha t] using Submodule.smul_mem _ (a t)⁻¹ (hΦ.1 t).1
    let s (t : ℝ) := (e (c t) (hc.1 t)).symm ⟨Φ t, hv t⟩
    have hs : (fun t => vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s t))) = Φ :=
      funext fun t => congrArg _ ((e (c t) (hc.1 t)).apply_symm_apply _)
    have h1 := (key hc s).1 ((h c hc s).2 ⟨a, ha, by simpa only [← hs] using hΦ⟩)
    simpa only [← hs] using h1
  · rintro ⟨_, ⟨S, s', hs', hS, rfl⟩, h'⟩
    choose b hb h' using h'
    obtain ⟨a, ha, h1⟩ := (h c hc fun t => s' (c t) (hc.1 t)).1 ((key hc _).2
      ⟨_, ⟨S, s', hs', hS, rfl⟩, fun t => ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩⟩)
    refine ⟨fun t => a t / b t, fun t => div_ne_zero (ha t) (hb t), ?_⟩
    convert h1 using 2 with t
    rw [h', smul_smul, div_mul_cancel₀ _ (hb t)]

end LaszloRoute

end
