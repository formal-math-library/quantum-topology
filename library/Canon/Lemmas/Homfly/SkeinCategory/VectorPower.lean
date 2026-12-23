/-
The Hecke algebra acts faithfully on few parallel strands of the vector representation.
-/
import Canon.Lemmas.Hecke.Reverse
import Canon.Lemmas.Homfly.SkeinCategory.HeckeEnd
import Canon.Lemmas.SLnSkein.VectorSkein

/-!
# Parallel strands of the vector representation

In the category of strands coloured by the vector representation of quantum `sl(n)` over a field,
with `q = v ^ (2 n)`, the crossing satisfies `v² c - v⁻² c⁻¹ = q - q⁻¹`.  For at most `n` strands
the resulting action of the Hecke algebra on a tensor power is injective.

## Main results

* `Homfly.vector_crossing`: the crossing relation in the form of `Homfly.heckeEnd`.
* `Homfly.heckeEnd_vector_injective`: faithfulness.
-/

open CategoryTheory MonoidalCategory SLnSkein BraidRep
open HeckeAlgebraB.TensorRep (posL posR op)

noncomputable section

namespace Homfly

variable {K : Type} [Field K] {n : ℕ} (v : Kˣ)

/-- The crossing relation of two parallel strands. -/
theorem vector_crossing (x : Bool) :
    (↑((v ^ 2)⁻¹)⁻¹ : K) • (β_ (⟨.gen x⟩ : VectorCat K n v) ⟨.gen x⟩).hom -
      (((v ^ 2)⁻¹ : Kˣ) : K) • (β_ (⟨.gen x⟩ : VectorCat K n v) ⟨.gen x⟩).inv =
      ((qParam n v : K) - (↑(qParam n v)⁻¹ : K)) •
        𝟙 ((⟨.gen x⟩ : VectorCat K n v) ⊗ ⟨.gen x⟩) := by
  rw [inv_inv, qParam, pow_mul]
  exact VectorCat.braiding_skein v x

/-- The tensor power of a strand is the word of parallel strands. -/
def vectorPowIso (x : Bool) :
    ∀ k : ℕ, tensorPow (⟨.gen x⟩ : VectorCat K n v) k ≅ ⟨genPow x k⟩
  | 0 => Iso.refl _
  | k + 1 => whiskerLeftIso _ (vectorPowIso x k)

/-- The generators on a tensor power are the crossings of neighbours. -/
theorem gen_comp_vectorPowIso (x : Bool) : ∀ (k : ℕ) (i : Fin k),
    (gen (⟨.gen x⟩ : VectorCat K n v) k i).hom ≫ (vectorPowIso v x (k + 1)).hom =
      (vectorPowIso v x (k + 1)).hom ≫ VectorCat.neighbourBraiding v x (k + 1) i
  | 0, i => i.elim0
  | k + 1, i => by
    induction i using Fin.cases with
    | zero =>
      exact braidFirst_naturality _ (vectorPowIso v x k).hom
    | succ j =>
      show (⟨.gen x⟩ : VectorCat K n v) ◁ (gen (⟨.gen x⟩ : VectorCat K n v) k j).hom ≫
          (⟨.gen x⟩ : VectorCat K n v) ◁ (vectorPowIso v x (k + 1)).hom =
        (⟨.gen x⟩ : VectorCat K n v) ◁ (vectorPowIso v x (k + 1)).hom ≫
          (⟨.gen x⟩ : VectorCat K n v) ◁ VectorCat.neighbourBraiding v x (k + 1) j
      rw [← MonoidalCategory.whiskerLeft_comp, gen_comp_vectorPowIso x k j,
        MonoidalCategory.whiskerLeft_comp]

/-- The exchange operators scaled by `q⁻¹`, as an action of the Hecke algebra with
`T² = (q - q⁻¹) T + 1`. -/
def scaledRep (q : Kˣ) (k : ℕ) :
    HeckeAlgebraB K ((q : K) - (↑q⁻¹ : K)) 1 k →ₐ[K] Module.End K ((Fin k → Fin n) →₀ K) :=
  HeckeAlgebraB.lift _ _
    (fun i => (↑q⁻¹ : K) • op ((q : K) ^ 2) (q : K) (fun _ : Fin n => (q : K) ^ 2) (posL i) (posR i))
    (fun i => by
      have hq : (q : K) * ↑q⁻¹ = 1 := Units.mul_inv q
      rw [smul_mul_smul_comm, HeckeAlgebraB.TensorRep.gen_quadratic _ _ _ (sq (q : K)).symm
        (fun _ => Or.inl rfl), smul_add, smul_smul, smul_smul, Algebra.algebraMap_eq_smul_one,
        smul_smul, map_one]
      rw [show (↑q⁻¹ : K) * ↑q⁻¹ * (q : K) ^ 2 = 1 by
          linear_combination ((q : K) * ↑q⁻¹ + 1) * hq, one_smul,
        show (↑q⁻¹ : K) * ↑q⁻¹ * ((q : K) ^ 2 - 1) = ((q : K) - ↑q⁻¹) * ↑q⁻¹ by
          linear_combination ((q : K) * ↑q⁻¹) * hq])
    (fun i j h => by
      simp only [smul_mul_smul_comm]
      rw [HeckeAlgebraB.TensorRep.gen_braid _ _ _ (sq (q : K)).symm (fun _ => Or.inl rfl) i j h])
    (fun i j h => by
      simp only [smul_mul_smul_comm]
      rw [HeckeAlgebraB.TensorRep.gen_comm _ _ _ i j h])

/-- For at most `n` strands the scaled action is injective. -/
theorem scaledRep_injective (q : Kˣ) {k : ℕ} (hk : k ≤ n) :
    Function.Injective (scaledRep (n := n) q k) := by
  have hc : ∀ i : Fin n, (fun _ : Fin n => (q : K) ^ 2) i = (q : K) ^ 2 ∨
      (fun _ : Fin n => (q : K) ^ 2) i = -1 := fun _ => Or.inl rfl
  have hs := (sq (q : K)).symm
  let ψ : HeckeAlgebraB K ((q : K) - (↑q⁻¹ : K)) 1 k →ₐ[K]
      HeckeAlgebraB K ((q : K) ^ 2 - 1) ((q : K) ^ 2) k :=
    HeckeAlgebraB.lift _ _ (fun i => (↑q⁻¹ : K) • HeckeAlgebraB.T _ _ i)
      (fun i => by
        have hq : (q : K) * ↑q⁻¹ = 1 := Units.mul_inv q
        rw [smul_mul_smul_comm, HeckeAlgebraB.T_mul_self, smul_add, smul_smul, smul_smul,
          Algebra.algebraMap_eq_smul_one, smul_smul, map_one,
          show (↑q⁻¹ : K) * ↑q⁻¹ * (q : K) ^ 2 = 1 by
            linear_combination ((q : K) * ↑q⁻¹ + 1) * hq, one_smul,
          show (↑q⁻¹ : K) * ↑q⁻¹ * ((q : K) ^ 2 - 1) = ((q : K) - ↑q⁻¹) * ↑q⁻¹ by
            linear_combination ((q : K) * ↑q⁻¹) * hq])
      (fun i j h => by simp only [smul_mul_smul_comm]; rw [HeckeAlgebraB.T_braid _ _ i j h])
      (fun i j h => by simp only [smul_mul_smul_comm]; rw [HeckeAlgebraB.T_comm _ _ i j h])
  have hψ : Function.Injective ψ := by
    let φ : HeckeAlgebraB K ((q : K) ^ 2 - 1) ((q : K) ^ 2) k →ₐ[K]
        HeckeAlgebraB K ((q : K) - (↑q⁻¹ : K)) 1 k :=
      HeckeAlgebraB.lift _ _ (fun i => (q : K) • HeckeAlgebraB.T _ _ i)
        (fun i => by
          have hq : (q : K) * ↑q⁻¹ = 1 := Units.mul_inv q
          rw [smul_mul_smul_comm, HeckeAlgebraB.T_mul_self, smul_add, smul_smul, smul_smul,
            Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, mul_one,
            ← pow_two, show (q : K) ^ 2 * ((q : K) - ↑q⁻¹) = ((q : K) ^ 2 - 1) * q by
              linear_combination (-(q : K)) * hq])
        (fun i j h => by simp only [smul_mul_smul_comm]; rw [HeckeAlgebraB.T_braid _ _ i j h])
        (fun i j h => by simp only [smul_mul_smul_comm]; rw [HeckeAlgebraB.T_comm _ _ i j h])
    have h : φ.comp ψ = AlgHom.id K _ := HeckeAlgebraB.algHom_ext _ _ fun i => by
      simp only [AlgHom.comp_apply, ψ, φ, HeckeAlgebraB.lift_T, map_smul, smul_smul,
        Units.inv_mul, one_smul, AlgHom.id_apply]
    exact Function.LeftInverse.injective (g := φ) fun a => DFunLike.congr_fun h a
  have hcomp : scaledRep (n := n) q k =
      (HeckeAlgebraB.TensorRep.rep _ _ _ hs hc k).comp ψ :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      simp only [scaledRep, AlgHom.comp_apply, ψ, HeckeAlgebraB.lift_T, map_smul,
        HeckeAlgebraB.TensorRep.rep_T]
  intro a b hab
  refine hψ (HeckeAlgebraB.TensorRep.orbit_injective _ _ _ hs hc q.ne_zero (Fin.castLE hk)
    (Fin.castLE_injective hk) ?_)
  rw [HeckeAlgebraB.TensorRep.orbit_apply, HeckeAlgebraB.TensorRep.orbit_apply]
  have := congrArg (fun P : Module.End K ((Fin k → Fin n) →₀ K) =>
    P (HeckeAlgebraB.TensorRep.bas (Fin.castLE hk))) hab
  simpa only [hcomp, AlgHom.comp_apply] using this

/-- The action of the Hecke algebra on parallel strands is given by the reversed scaled exchange
operators. -/
theorem heckeEnd_vector_val (x : Bool) (k : ℕ)
    (h : HeckeAlgebraB K ((qParam n v : K) - (↑(qParam n v)⁻¹ : K)) 1 k) :
    ((vectorPowIso v x k).inv ≫
        heckeEnd ((v ^ 2)⁻¹) _ (⟨.gen x⟩ : VectorCat K n v) (vector_crossing v x) k h ≫
          (vectorPowIso v x k).hom).1.1 =
      powMat v x k (scaledRep (n := n) (qParam n v) k (HeckeAlgebraB.rev _ _ h)) := by
  induction h using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, HeckeAlgebraB.rev_algebraMap, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    show ((vectorPowIso v x k).inv ≫ (r • 𝟙 _) ≫ (vectorPowIso v x k).hom).1.1 = _
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
    show r • 𝟙 _ = powMat v x k (r • 1)
    rw [← powMat_one v x k]
    rfl
  | gen i =>
    rw [heckeEnd_T, HeckeAlgebraB.rev_T, scaledRep, HeckeAlgebraB.lift_T]
    cases k with
    | zero => exact i.elim0
    | succ m =>
      have hn : (vectorPowIso v x (m + 1)).inv ≫
          (rep (⟨.gen x⟩ : VectorCat K n v) (m + 1) (Braid.BraidGroup.σ i)).hom ≫
            (vectorPowIso v x (m + 1)).hom = VectorCat.neighbourBraiding v x (m + 1) i := by
        rw [rep_σ, gen_comp_vectorPowIso, Iso.inv_hom_id_assoc]
      show ((vectorPowIso v x (m + 1)).inv ≫ ((↑((v ^ 2)⁻¹)⁻¹ : K) •
        (rep (⟨.gen x⟩ : VectorCat K n v) (m + 1) (Braid.BraidGroup.σ i)).hom) ≫
          (vectorPowIso v x (m + 1)).hom).1.1 = _
      rw [Linear.smul_comp, Linear.comp_smul, hn]
      show (↑((v ^ 2)⁻¹)⁻¹ : K) • (VectorCat.neighbourBraiding v x (m + 1) i).1.1 = _
      rw [VectorCat.neighbourBraiding_val, posOp]
      show (↑((v ^ 2)⁻¹)⁻¹ : K) • ((↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : K)) •
          powMat v x (m + 1) (op _ _ _ (posL i) (posR i))) =
        (↑(qParam n v)⁻¹ : K) • powMat v x (m + 1) (op _ _ _ (posL i) (posR i))
      rw [smul_smul, ← mul_assoc, inv_inv, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one,
        one_mul]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Preadditive.add_comp, Preadditive.comp_add]
    show _ + _ = powMat v x k (_ + _)
    rw [ha, hb]
    rfl
  | mul a b ha hb =>
    rw [map_mul, HeckeAlgebraB.rev_mul, map_mul, powMat_mul, ← hb, ← ha]
    show ((vectorPowIso v x k).inv ≫ (heckeEnd _ _ _ _ k b ≫ heckeEnd _ _ _ _ k a) ≫
      (vectorPowIso v x k).hom).1.1 = _
    exact congrArg (fun g : (⟨genPow x k⟩ : VectorCat K n v) ⟶ ⟨genPow x k⟩ => g.1.1)
      (show _ = ((vectorPowIso v x k).inv ≫ heckeEnd _ _ _ _ k b ≫ (vectorPowIso v x k).hom) ≫
        (vectorPowIso v x k).inv ≫ heckeEnd _ _ _ _ k a ≫ (vectorPowIso v x k).hom by
          simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- **On at most `n` parallel strands the Hecke algebra acts faithfully.** -/
theorem heckeEnd_vector_injective (x : Bool) {k : ℕ} (hk : k ≤ n) :
    Function.Injective
      (heckeEnd ((v ^ 2)⁻¹) _ (⟨.gen x⟩ : VectorCat K n v) (vector_crossing v x) k) := by
  intro a b hab
  have h := (heckeEnd_vector_val v x k a).symm.trans
    ((congrArg (fun g => ((vectorPowIso v x k).inv ≫ g ≫ (vectorPowIso v x k).hom).1.1) hab).trans
      (heckeEnd_vector_val v x k b))
  refine (Function.LeftInverse.injective (HeckeAlgebraB.rev_rev _ _))
    (scaledRep_injective (qParam n v) hk ?_)
  refine HeckeAlgebraB.TensorRep.hom_ext_bas fun f => Finsupp.ext fun g => ?_
  have h' := congrFun (congrFun h ((powStates v x k).symm g)) ((powStates v x k).symm f)
  simpa [powMat] using h'

end Homfly

end
