/-
The affine data of a base of a simple Lie algebra and its root vectors.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Exists
import Canon.Lemmas.FurtherProofs.AffineModules.Transport

/-!
# The affine data of a base and root vectors

## Main results

* `LieAlgebra.AffineDatum.exists_of_lieEquiv`: the affine data of a base, with the weights of the
  root vectors.
-/

open LieAlgebra.IsKilling LieModule QuantumGroup

namespace LieAlgebra.AffineDatum

/-- **The affine data of a base** of a simple Lie algebra `L`, carried to an isomorphic one.  The
coroots act on the root vectors by integers that do not all vanish. -/
theorem exists_of_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [IsSimple ℂ L]
    [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    [IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : CartanDatum ι} (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {e : ι ≃ b.support}
    (he : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] (η : L ≃ₗ⁅ℂ⁆ g) :
    ∃ A : AffineDatum ι g, (∀ i j, A.gen.A i j = C.cartan j i) ∧ A.comark = C.comark ∧
      H.IsLongRootNormalized (A.form.compl₁₂ η.toLinearMap η.toLinearMap) ∧
      ∀ (a : H.root) (x : g), η.symm x ∈ rootSpace H ((a : Weight ℂ H L) : H → ℂ) →
        ∃ c : ι → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, x⁆ = c i • x := by
  obtain ⟨A, -, hh, -, -, hA, hm, hlong⟩ := exists_of_base H b C hC hI e he
  have hβ : (A.map η).form.compl₁₂ η.toLinearMap η.toLinearMap = A.form :=
    LinearMap.ext₂ fun x y ↦ A.map_form_apply η x y
  refine ⟨A.map η, hA, hm, hβ ▸ hlong, fun a x hx ↦
    ⟨fun i ↦ (rootSystem H).pairingIn ℤ a (e i : H.root), fun h0 ↦ ?_, fun i ↦ ?_⟩⟩
  · refine (rootSystem H).ne_zero a (LinearMap.ext fun y ↦ ?_)
    have hy : y ∈ Submodule.span ℂ ((rootSystem H).coroot '' b.support) := by
      rw [b.span_coroot_support, RootPairing.corootSpan,
        RootPairing.IsRootSystem.span_coroot_eq_top]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, rfl⟩ := hy
      obtain ⟨i, hi⟩ := e.surjective ⟨c, hc⟩
      have h1 := congrFun h0 i
      have h2 := (rootSystem H).algebraMap_pairingIn ℤ a (e i : H.root)
      rw [hi] at h1 h2
      rw [h1] at h2
      simpa using h2.symm
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, map_add]
    | smul r y _ hy => rw [map_smul, hy, map_smul]
  · have h2 := congrArg η (lie_eq_smul_of_mem_rootSpace hx ((rootSystem H).coroot (e i : H.root)))
    rw [LieSubalgebra.coe_bracket_of_module, LieEquiv.map_lie, map_smul,
      LieEquiv.apply_symm_apply] at h2
    rw [map_gen, mapBasis_h, hh, h2, ← Int.cast_smul_eq_zsmul ℂ]
    have h3 := (rootSystem H).algebraMap_pairingIn ℤ a (e i : H.root)
    rw [rootSystem_pairing_apply] at h3
    exact congrArg (· • x) h3.symm

end LieAlgebra.AffineDatum

