/-
Morphisms out of a representation pulled back along the quantum Frobenius homomorphism.
-/
import Canon.Lemmas.QuantumGroup.FullForm.WeightSpace
import Canon.QuantumGroup.FrobeniusPullback
import Canon.QuantumGroup.QuantumQuiver.Action

/-!
# Morphisms out of `Fr^* V`

Let `V` be a representation of a connected reductive group `G` and `W` an object of `Rep_q(G)`, for
a root of unity `q` of order `ℓ`. A morphism from `Fr^* V` to `W` is a linear map `f` with
`h · f(v) = f(Fr(h) · v)` that sends the vectors of weight `y` to vectors of weight `ℓ y`. If the
pieces of `W` are the weight spaces for Lusztig's quantum group with the divided powers of the
torus, the second law is the first one for these divided powers.

For module algebras over the quantum and the classical `𝔤𝔩_d` this tells which algebra maps are
morphisms `Fr^*(Z) → A`.

## Main results

* `FurtherNotions.QuantumQuiver.exists_hom_iff_lusztigFrobenius`: morphisms are equivariant maps.
* `FurtherNotions.QuantumQuiver.exists_hom_iff_isFrobeniusEquivariant`: the case of module algebras.
-/

open CategoryTheory

namespace FurtherNotions.QuantumQuiver

open QuantumGroup QuantumGroup.ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q)
  {V : ClassicalRep G ℂ} {W : LocallyFiniteLusztigRep G ℂ q} {f : V.V →ₗ[ℂ] W.obj.V}

/-- A linear map is a morphism from `Fr^* V` exactly when it is equivariant through `Fr` and sends
weight `y` to weight `ℓ y`. -/
theorem exists_hom_iff :
    (∃ g : (frobeniusPullback hq).obj V ⟶ W, g.hom.1 = f) ↔
      (∀ h v, W.obj.ρ h (f v) = f (V.ρ (G.quantumFrobenius q h) v)) ∧
        ∀ y, ∀ v ∈ V.weight y, f v ∈ W.obj.weight (orderOf q • y) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun h v => (LinearMap.congr_fun (g.hom.2.1 h) v).symm, fun y v hv =>
      g.hom.2.2 _ v (IsQuantumFrobenius.weightSpace_le_pullbackWeight V.ρ y hv)⟩
  · rintro ⟨h, h'⟩
    refine ⟨ObjectProperty.homMk ⟨f, fun a => LinearMap.ext fun v => (h a v).symm,
      fun x v hv => ?_⟩, rfl⟩
    refine IsQuantumFrobenius.pullbackWeight_induction V.ρ (P := (W.obj.weight x).comap f) hv ?_
    rintro y rfl v hv
    exact h' y v hv

/-- A linear map is a morphism from `Fr^* V` exactly when it is equivariant through quantum
Frobenius for all of Lusztig's quantum group, whose weight spaces are the pieces of `W`. -/
theorem exists_hom_iff_lusztigFrobenius
    {τ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ W.obj.V}
    (hτ : ∀ h, τ (LusztigUq.ofRestricted _ q h) = W.obj.ρ h)
    (hW : ∀ x, W.obj.weight x = LusztigUq.weightSpace G q τ x) :
    (∃ g : (frobeniusPullback hq).obj V ⟶ W, g.hom.1 = f) ↔
      ∀ h v, τ h (f v) = f (V.ρ (G.lusztigFrobenius q h) v) := by
  have hFr := isLusztigFrobenius_of_isFrobeniusOrder hq
  refine (exists_hom_iff hq).trans ⟨fun ⟨h, h'⟩ u => ?_, fun h => ⟨fun u v => ?_, fun y v hv => ?_⟩⟩
  · induction (LusztigUq.adjoin_range_ofRestricted_union G.latticeDatum q ▸ Algebra.mem_top :
      u ∈ Algebra.adjoin ℂ _) using Algebra.adjoin_induction with
    | mem s hs =>
      intro v
      rcases hs with ⟨u, rfl⟩ | ⟨μ, n, rfl⟩
      · rw [hτ]
        exact h u v
      · induction (V.iSup_weightSpace ▸ Submodule.mem_top : v ∈ ⨆ x, V.weight x)
          using Submodule.iSup_induction' with
        | mem y v hv =>
          rw [(LusztigUq.mem_weightSpace.1 (hW _ ▸ h' y v hv) μ).2 n, hFr.binom_apply hq.odd V.ρ hv,
            map_smul f, map_nsmul, nsmul_eq_mul]
        | zero => simp
        | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | algebraMap c => intro v; simp [AlgHomClass.commutes, Module.algebraMap_end_apply]
    | add a b _ _ ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha, hb]
    | mul a b _ _ ha hb => intro v; simp only [map_mul, Module.End.mul_apply, ha, hb]
  · rw [← hτ]
    exact h _ v
  · rw [hW]
    refine LusztigUq.mem_weightSpace.2 fun μ => ⟨?_, fun n => ?_⟩
    · rw [← LusztigUq.ofRestricted_K]
      refine (h _ v).trans ((congrArg f (IsQuantumFrobenius.pullback_K_apply V.ρ
        (G.quantumFrobenius q) μ v)).trans ?_)
      rw [map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        Units.val_one, one_smul]
    · rw [h, hFr.binom_apply hq.odd V.ρ hv, map_smul f, map_nsmul, nsmul_eq_mul]

/-- **Frobenius equivariant maps of algebras and morphisms `Fr^*(Z) → A`.** Let `φ : Z → A` be a map
from an algebra with actions of the groups `GL_(d w)` to an algebra with actions of their quantum
groups, which are objects `V w` of `Rep(GL_(d w))` and `W w` of `Rep_q(GL_(d w))`, the degrees of
`W w` being the weights. Then `φ` is a morphism from `Fr^* (V w)` to `W w` at every vertex exactly
when it is equivariant through quantum Frobenius. -/
theorem exists_hom_iff_isFrobeniusEquivariant {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ}
    (hd : ∀ w, (gl (d w)).IsFrobeniusOrder q) {Z A : Type*} [Ring Z] [Algebra ℂ Z] [Ring A]
    [Algebra ℂ A] (σ : GlModuleAlgebra d Z) (ρ : QuantumGlModuleAlgebra q d A) (φ : Z →ₐ[ℂ] A)
    (V : ∀ w, ClassicalRep (gl (d w)) ℂ) (W : ∀ w, LocallyFiniteLusztigRep (gl (d w)) ℂ q)
    (eZ : ∀ w, Z ≃ₗ[ℂ] (V w).V) (eA : ∀ w, A ≃ₗ[ℂ] (W w).obj.V)
    (hZ : ∀ w h z, eZ w ((σ.atVertex w).act h z) = (V w).ρ h (eZ w z))
    (hA : ∀ w h a, eA w ((ρ.atVertex w).act h a) = (W w).obj.ρ h (eA w a))
    (hW : ∀ w x a, eA w a ∈ (W w).obj.weight x ↔
      a ∈ LusztigUq.weightSpace (gl (d w)) q (ρ.fullAtVertex w).act x) :
    (∀ w, ∃ g : (frobeniusPullback (hd w)).obj (V w) ⟶ W w, ∀ z, g.hom.1 (eZ w z) = eA w (φ z)) ↔
      IsFrobeniusEquivariant σ ρ φ := by
  refine forall_congr' fun w => ?_
  let c := ((eA w).conjAlgEquiv ℂ).toAlgHom.comp (ρ.fullAtVertex w).act
  have hc : ∀ h a, c h (eA w a) = eA w ((ρ.fullAtVertex w).act h a) := fun h a => by
    simp [c, LinearEquiv.conjAlgEquiv_apply]
  have e := exists_hom_iff_lusztigFrobenius (hd w) (V := V w) (W := W w) (τ := c)
    (f := (eA w).toLinearMap ∘ₗ φ.toLinearMap ∘ₗ (eZ w).symm.toLinearMap)
    (fun h => LinearMap.ext <| (eA w).surjective.forall.2 fun a => (hc _ a).trans (hA w h a))
    (fun x => Submodule.ext <| (eA w).surjective.forall.2 fun a => (hW w x a).trans <| by
      simp only [LusztigUq.mem_weightSpace, hc, ← map_smul, (eA w).injective.eq_iff])
  simp only [(eZ w).surjective.forall, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ← hZ, hc, (eA w).injective.eq_iff,
    AlgHom.toLinearMap_apply] at e
  have hs z := congrArg (fun x => eA w (φ x)) ((eZ w).symm_apply_apply z)
  refine (exists_congr fun g => ⟨fun h => LinearMap.ext ((eZ w).surjective.forall.2 fun z => ?_),
    fun h z => (LinearMap.congr_fun h _).trans (hs z)⟩).trans e
  exact (h z).trans (hs z).symm

end FurtherNotions.QuantumQuiver
