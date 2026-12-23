/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Theory
import Canon.Lemmas.RootSystem.Normalization

/-!
# The theory of the Verlinde ring for any symmetrizer

The Verlinde ring of a Cartan datum, with its values at the weights of the level, its trace and
the Verlinde numbers, does not see a positive factor of the symmetrizer.  So the two-dimensional
theory of the Verlinde ring exists for every indecomposable datum of finite type.

## Main results

* `QuantumGroup.CartanDatum.IsMultiple.exists_ringEquiv`: the Verlinde rings of multiples agree.
* `FurtherProofs.VerlindeRow.exists_verlindeTheory`: the theory.
-/

noncomputable section

open QuantumGroup BordismB CategoryTheory MonoidalCategory
open FurtherProofs FurtherProofs.PushPull
open scoped TensorProduct

namespace QuantumGroup.CartanDatum.IsMultiple

section Trace

variable {I : Type*} [Fintype I] [DecidableEq I] {C C' : CartanDatum I} {m : ℕ}
  (h : IsMultiple C C' m)

include h

/-- The traces of the idempotents agree. -/
theorem projectorTrace_eq (k : ℕ) (σ : I → ℤ) :
    Verlinde.projectorTrace C' k σ = Verlinde.projectorTrace C k σ := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hr : C'.positiveRoots = C.positiveRoots := by rw [positiveRoots, h.roots_eq, positiveRoots]
  have hn : C'.rootNorm C'.highestRoot = C'.rootNorm C.highestRoot := by rw [h.highestRoot_eq]
  rw [Verlinde.projectorTrace, Verlinde.projectorTrace, hr, h.dualCoxeterNumber_eq, h.cartan_eq, hn]
  simp only [h.form_eq, h.rootNorm_eq, h.d_eq, show C'.rho = C.rho from rfl]
  congr 1
  · refine finprod_mem_congr rfl fun β _ => ?_
    congr 3
    push_cast
    field_simp
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    field_simp

/-- The Verlinde numbers agree. -/
theorem number_eq (k g : ℕ) : Verlinde.number C' k g = Verlinde.number C k g := by
  rw [Verlinde.LevelWeights.number_eq_sum, Verlinde.LevelWeights.number_eq_sum]
  simp only [h.projectorTrace_eq]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun σ => by rw [h.levelWeights_eq]) _ _
    fun σ => rfl

end Trace

variable {N : ℕ} {C C' : CartanDatum (Fin N)} {m : ℕ} (h : IsMultiple C C' m)

/-- The weights of a level of two multiples. -/
def pointEquiv (k : ℕ) : Point C k ≃ Point C' k :=
  Equiv.subtypeEquivRight fun σ => by rw [h.levelWeights_eq]

/-- **The Verlinde rings of multiples agree**, with their values at the weights of the level. -/
theorem exists_ringEquiv (k : ℕ) : ∃ Ψ : Verlinde.ring C k ≃+* Verlinde.ring C' k,
    ∀ u σ, ringValue C' k (h.pointEquiv k σ) (Ψ u) = ringValue C k σ u := by
  let E : CommFrobAlgCat.ofTraces (fun σ : Point C k => (Verlinde.projectorTrace C k σ : ℂ)) ≃+*
      CommFrobAlgCat.ofTraces fun σ : Point C' k => (Verlinde.projectorTrace C' k σ : ℂ) :=
    { toFun := fun f σ => f ((h.pointEquiv k).symm σ)
      invFun := fun f σ => f (h.pointEquiv k σ)
      left_inv := fun f => funext fun σ => congrArg f ((h.pointEquiv k).symm_apply_apply σ)
      right_inv := fun f => funext fun σ => congrArg f ((h.pointEquiv k).apply_symm_apply σ)
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hE : ∀ x, E (Verlinde.simpleClass C k x) = Verlinde.simpleClass C' k x := fun x =>
    funext fun σ => (h.simpleClass_eq k x ((h.pointEquiv k).symm σ) σ rfl).symm
  have hmap : (Verlinde.ring C k).map E.toRingHom = Verlinde.ring C' k := by
    rw [Verlinde.ring, RingHom.map_closure, Verlinde.ring, ← Set.image_comp]
    exact congrArg _ ((Set.image_congr fun x _ => hE x).trans
      (congrArg (fun s : Finset (Fin N → ℤ) => Verlinde.simpleClass C' k '' ↑s)
        (h.levelWeights_eq k).symm))
  exact ⟨(E.subringMap (s := Verlinde.ring C k)).trans (RingEquiv.subringCongr hmap),
    fun u σ => congrArg (fun σ => ringValue C k σ u) ((h.pointEquiv k).symm_apply_apply σ)⟩

end QuantumGroup.CartanDatum.IsMultiple

namespace FurtherProofs.VerlindeRow

variable {N : ℕ} {C : CartanDatum (Fin N)} {h : ℕ}

/-- **The two-dimensional theory of the Verlinde ring**, for any symmetrizer. -/
theorem exists_verlindeTheory (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    ∃ (R : TQFT 1 (ModuleCat.{0} ℤ)) (ψ : Verlinde.ring C h ≃+ R.obj circle),
      ψ 1 = R.circleUnit 1 ∧ (∀ u v, ψ (u * v) = R.circleMul (ψ u ⊗ₜ ψ v)) ∧
      (∀ u, ((R.circleCounit (ψ u) : ℤ) : ℂ) = Coalgebra.counit (R := ℂ) u.1) ∧
      (∀ (g : ℕ) (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1))),
        Surface.IsOfType W.carrier g 0 0 →
          ((R.partitionFunction W : ℤ) : ℂ) = Verlinde.number C h g) ∧
      ∀ (A : Type) [AddCommGroup A] (Φ : Verlinde.ring C h ≃+ A) (g b p m : ℕ)
        (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle (m + 1))),
        Surface.IsOfType W.carrier g b 0 → ∀ (v : ⨂[ℤ]^p A) (σ : Fin (m + 1) → Point C h),
          tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ
              (R.operationOn (Φ.symm.trans ψ).toIntLinearEquiv W v) =
            surfaceValue C h g (fun w => tensorValue
              (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) (fun _ => w) v) σ := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  obtain ⟨Ψ, hΨ⟩ := hm.exists_ringEquiv h
  obtain ⟨R, ψ, h1, h2, h3, h4, h5⟩ := PushPull.exists_verlindeTheory (h := h) hs
  refine ⟨R, Ψ.toAddEquiv.trans ψ, ?_, fun u v => ?_, fun u => ?_, fun g W hW => ?_,
    fun A _ Φ g b p m W hW v σ => ?_⟩
  · rw [← h1]
    exact congrArg ψ (map_one Ψ)
  · exact (congrArg ψ (map_mul Ψ u v)).trans (h2 _ _)
  · refine (h3 (Ψ u)).trans ?_
    rw [Verlinde.LevelWeights.counit_eq_sum, Verlinde.LevelWeights.counit_eq_sum]
    refine (Fintype.sum_equiv (hm.pointEquiv h) _ _ fun σ => ?_).symm
    rw [hm.projectorTrace_eq]
    exact congrArg _ (hΨ u σ).symm
  · rw [← hm.number_eq]
    exact h4 g W hW
  · have hv : ∀ w, (ringValue C' h (hm.pointEquiv h w)).comp
        (Ψ.symm.toAddEquiv.trans Φ).symm.toAddMonoidHom =
          (ringValue C h w).comp Φ.symm.toAddMonoidHom := fun w =>
      AddMonoidHom.ext fun a => hΨ (Φ.symm a) w
    have hψ : (Ψ.symm.toAddEquiv.trans Φ).symm.trans ψ = Φ.symm.trans (Ψ.toAddEquiv.trans ψ) :=
      AddEquiv.ext fun _ => rfl
    have hf : ∀ {k : ℕ} (τ : Fin k → Point C h), tensorValue (fun w => (ringValue C' h w).comp
        (Ψ.symm.toAddEquiv.trans Φ).symm.toAddMonoidHom) (fun i => hm.pointEquiv h (τ i)) =
          tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) τ := fun τ => by
      simp only [tensorValue, hv]
    have key := h5 A (Ψ.symm.toAddEquiv.trans Φ) g b p m W hW v fun i => hm.pointEquiv h (σ i)
    rw [hf, hψ] at key
    rw [key]
    have h0 := LinearMap.congr_fun (hf fun _ : Fin p => σ 0) v
    simp only [surfaceValue, (hm.pointEquiv h).injective.eq_iff, hm.projectorTrace_eq]
    rw [h0]
    rfl

end FurtherProofs.VerlindeRow
