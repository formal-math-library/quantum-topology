import Canon.Lemmas.Hecke.MeridianTrace
import Canon.Lemmas.Hecke.IsOcneanuTrace
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Hecke.BraidHom
import Canon.Braid.Stabilisation
import Canon.Braid.ExponentSum
import Canon.Homfly.SkeinTower
import Mathlib.Tactic.FieldSimp

/-!
# The skein algebra in Hecke coordinates, and the value of a closed braid

For units `x`, `v`, `s` of a field, with `z = s - s⁻¹` and `t = s²`, the skein algebra
`x⁻¹ σ - x σ⁻¹ = z` maps to the Hecke algebra `(T - t)(T + 1) = 0` by `σ i ↦ x s⁻¹ T i`
(`Homfly.skeinToHecke`).  The framed HOMFLY value of a closed braid on `n` strands is `δ ^ n` times
the Ocneanu trace of its image, with `δ = (v⁻¹ - v) / z` and parameter `s z / (1 - v²)`
(`Homfly.skeinTrace`, `Homfly.skeinTrace_ofBraid`).

The braid `Homfly.linkingBraid m k` of `k` parallel strands that go once around the first `m + 1`
strands acts on this value through the meridian element (`Homfly.skeinTrace_mul_linkingBraid`).
-/

namespace Homfly

open HeckeAlgebraB Braid

variable {K : Type*} [Field K] (x v s : Kˣ)

/-- The algebra `(T - s²)(T + 1) = 0` on `n` strands. -/
abbrev SqHecke (s : Kˣ) (n : ℕ) : Type _ :=
  HeckeAlgebraB K (((s ^ 2 : Kˣ) : K) - 1) ((s ^ 2 : Kˣ) : K) n

/-- The image `x s⁻¹ T i` of an Artin generator, as a unit. -/
noncomputable def skeinGen (n : ℕ) (i : Fin (n - 1)) : (SqHecke s n)ˣ where
  val := ((x * s⁻¹ : Kˣ) : K) • T _ _ i
  inv := ((((x * s⁻¹)⁻¹ * (s ^ 2)⁻¹ : Kˣ)) : K) •
    (T _ _ i - (((s ^ 2 : Kˣ) : K) - 1) • (1 : SqHecke s n))
  val_inv := by
    rw [smul_mul_smul_comm, mul_sub, T_mul_self, mul_smul_comm, mul_one, add_sub_cancel_left,
      Algebra.algebraMap_eq_smul_one, smul_smul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel_left, inv_mul_cancel, Units.val_one, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, sub_mul, T_mul_self, smul_mul_assoc, one_mul, add_sub_cancel_left,
      Algebra.algebraMap_eq_smul_one, smul_smul, ← Units.val_mul, ← Units.val_mul,
      mul_right_comm _ (s ^ 2)⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The homomorphism from braids to the units of the Hecke algebra sending `σ i` to
`x s⁻¹ T i`. -/
noncomputable def skeinBraidHom (n : ℕ) : BraidGroup n →* (SqHecke s n)ˣ :=
  BraidGroup.lift (skeinGen x s n)
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, skeinGen, smul_mul_smul_comm]
      rw [T_comm _ _ i j h]))
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, skeinGen, smul_mul_smul_comm]
      rw [T_braid _ _ i j h.symm]))

/-- The algebra map from the skein algebra to the Hecke algebra with `σ i ↦ x s⁻¹ T i`. -/
noncomputable def skeinToHecke (n : ℕ) :
    SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n →ₐ[K] SqHecke s n :=
  SkeinAlgebra.lift (x : K)⁻¹ ((s : K) - (s : K)⁻¹)
    ((Units.coeHom _).comp (skeinBraidHom x s n)) fun i => by
    simp only [MonoidHom.comp_apply, map_inv, skeinBraidHom, BraidGroup.lift_σ,
      Units.coeHom_apply]
    show (x : K)⁻¹ • (((x * s⁻¹ : Kˣ) : K) • T _ _ i) - ((x : K)⁻¹)⁻¹ •
      (((((x * s⁻¹)⁻¹ * (s ^ 2)⁻¹ : Kˣ)) : K) •
        (T _ _ i - (((s ^ 2 : Kˣ) : K) - 1) • (1 : SqHecke s n))) = _
    simp only [smul_smul, smul_sub, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc, ← sub_smul, add_eq_left.2]
    · congr 1
      field_simp
    · rw [show (x : K)⁻¹ * ((x : K) * (s : K)⁻¹) -
          (x : K) * (((x : K) * (s : K)⁻¹)⁻¹ * ((s : K) ^ 2)⁻¹) = 0 by field_simp; ring, zero_smul]

/-- The image of a braid. -/
theorem skeinToHecke_ofBraid (n : ℕ) (β : BraidGroup n) :
    skeinToHecke x s n (SkeinAlgebra.ofBraid _ _ β) = (skeinBraidHom x s n β : SqHecke s n) := by
  rw [skeinToHecke, SkeinAlgebra.lift_ofBraid]
  rfl

/-- The image of an Artin generator. -/
theorem skeinBraidHom_σ (n : ℕ) (i : Fin (n - 1)) :
    (skeinBraidHom x s n (BraidGroup.σ i) : SqHecke s n) = ((x * s⁻¹ : Kˣ) : K) • T _ _ i := by
  rw [skeinBraidHom, BraidGroup.lift_σ]
  rfl

/-- The image of the inverse of an Artin generator. -/
theorem skeinBraidHom_σ_inv (n : ℕ) (i : Fin (n - 1)) :
    ((skeinBraidHom x s n (BraidGroup.σ i))⁻¹ : (SqHecke s n)ˣ).val =
      ((((x * s⁻¹)⁻¹ * (s ^ 2)⁻¹ : Kˣ)) : K) •
        (T _ _ i - (((s ^ 2 : Kˣ) : K) - 1) • (1 : SqHecke s n)) := by
  rw [skeinBraidHom, BraidGroup.lift_σ]
  rfl

/-- The map to the Hecke algebra is surjective. -/
theorem skeinToHecke_surjective (n : ℕ) : Function.Surjective (skeinToHecke x s n) := by
  intro y
  induction y using HeckeAlgebraB.induction_on with
  | scalar r => exact ⟨algebraMap K _ r, AlgHom.commutes _ r⟩
  | gen i =>
    refine ⟨((x * s⁻¹ : Kˣ) : K)⁻¹ • SkeinAlgebra.ofBraid _ _ (BraidGroup.σ i), ?_⟩
    rw [map_smul, skeinToHecke_ofBraid, skeinBraidHom_σ, inv_smul_smul₀ (Units.ne_zero _)]
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hb
    exact ⟨u + w, map_add _ _ _⟩
  | mul a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hb
    exact ⟨u * w, map_mul _ _ _⟩

/-- The image of a braid with one more straight strand. -/
theorem skeinBraidHom_inclSucc (n : ℕ) (β : BraidGroup n) :
    (skeinBraidHom x s (n + 1) (BraidGroup.inclSucc n β) : SqHecke s (n + 1)) =
      HeckeAlgebraB.incl _ _ (Nat.le_succ n) (skeinBraidHom x s n β : SqHecke s n) := by
  have h : (Units.coeHom _).comp ((skeinBraidHom x s (n + 1)).comp (BraidGroup.inclSucc n)) =
      (HeckeAlgebraB.incl (((s ^ 2 : Kˣ) : K) - 1) ((s ^ 2 : Kˣ) : K)
        (Nat.le_succ n) : SqHecke s n →* SqHecke s (n + 1)).comp
        ((Units.coeHom _).comp (skeinBraidHom x s n)) :=
    BraidGroup.monoidHom_ext fun i => by
      show (skeinBraidHom x s (n + 1) (BraidGroup.inclSucc n (BraidGroup.σ i)) : SqHecke s _) =
        HeckeAlgebraB.incl _ _ (Nat.le_succ n) (skeinBraidHom x s n (BraidGroup.σ i) : SqHecke s n)
      rw [BraidGroup.inclSucc, BraidGroup.lift_σ, skeinBraidHom_σ, skeinBraidHom_σ, map_smul,
        incl_T]
      rfl
  exact DFunLike.congr_fun h β

/-- The map to the Hecke algebra commutes with the maps that add strands. -/
theorem skeinToHecke_incl {m n : ℕ} (h : m ≤ n)
    (u : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) m) :
    skeinToHecke x s n (SkeinAlgebra.incl _ _ h u) =
      HeckeAlgebraB.incl _ _ h (skeinToHecke x s m u) := by
  have e : (skeinToHecke x s n).comp (SkeinAlgebra.incl _ _ h) =
      (HeckeAlgebraB.incl _ _ h).comp (skeinToHecke x s m) :=
    SkeinAlgebra.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid,
        MonoidHom.comp_apply, BraidGroup.lift_σ, skeinToHecke_ofBraid, skeinToHecke_ofBraid,
        skeinBraidHom_σ, skeinBraidHom_σ, map_smul, incl_T]
  exact DFunLike.congr_fun e u

/-- The factor `(v⁻¹ - v) / (s - s⁻¹)` of a circle without crossings. -/
noncomputable def circleValue : K := ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)

/-- The parameter `s z / (1 - v²)` of the trace in Hecke coordinates. -/
noncomputable def heckeParam : K := (s : K) * ((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)

/-- The value of the closure of an element of the skein algebra of braids: `δ ^ n` times the
Ocneanu trace of its image in the Hecke algebra. -/
noncomputable def skeinTrace (n : ℕ) :
    SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n →ₗ[K] K :=
  circleValue v s ^ n • (Induced.family (heckeParam v s) n).comp (skeinToHecke x s n).toLinearMap

/-- The value, unfolded. -/
theorem skeinTrace_apply (n : ℕ) (u : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    skeinTrace x v s n u =
      circleValue v s ^ n * Induced.family (heckeParam v s) n (skeinToHecke x s n u) := rfl

/-- The rescaling `T ↦ s⁻¹ T` from the relation `T² = z T + 1`. -/
noncomputable def rescaleT (n : ℕ) :
    HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 n →ₐ[K] SqHecke s n :=
  HeckeAlgebraB.lift _ _ (fun i => (s : K)⁻¹ • T _ _ i)
    (fun i => by
      rw [smul_mul_smul_comm, T_mul_self, smul_add, smul_smul, smul_smul,
        Algebra.algebraMap_eq_smul_one, smul_smul, map_one]
      congr 1
      · congr 1
        simp only [Units.val_pow_eq_pow_val]
        field_simp
      · rw [show (s : K)⁻¹ * (s : K)⁻¹ * ((s ^ 2 : Kˣ) : K) = 1 by
          simp only [Units.val_pow_eq_pow_val]; field_simp, one_smul])
    (fun i j h => by simp only [smul_mul_smul_comm]; rw [T_braid _ _ i j h])
    (fun i j h => by simp only [smul_mul_smul_comm]; rw [T_comm _ _ i j h])

/-- The rescaling commutes with the tower maps. -/
theorem rescaleT_incl {m n : ℕ} (h : m ≤ n)
    (u : HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 m) :
    rescaleT s n (HeckeAlgebraB.incl _ _ h u) =
      HeckeAlgebraB.incl _ _ h (rescaleT s m u) := by
  have e : (rescaleT s n).comp (HeckeAlgebraB.incl _ _ h) =
      (HeckeAlgebraB.incl _ _ h).comp (rescaleT s m) :=
    algHom_ext _ _ fun i => by simp [rescaleT, incl_T, lift_T]
  exact DFunLike.congr_fun e u

/-- The trace in Hecke coordinates is the Ocneanu trace with parameter `z / (1 - v²)` for the
relation `T² = z T + 1`. -/
theorem isOcneanuTrace_family_rescaleT :
    IsOcneanuTrace ((s : K) - (s : K)⁻¹) 1 (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2))
      (fun n => (Induced.family (heckeParam v s) n).comp (rescaleT s n).toLinearMap) := by
  refine IsOcneanuTrace.of_markov (fun n => ?_) (fun n u => ?_) fun n u w => ?_
  · show Induced.family _ n (rescaleT s n 1) = 1
    rw [map_one, Induced.family_one]
  · show Induced.family _ _ (rescaleT s _ _) = Induced.family _ n (rescaleT s n u)
    rw [rescaleT_incl, Induced.family_incl]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [map_mul (rescaleT s (n + 2)), map_mul (rescaleT s (n + 2)), rescaleT_incl, rescaleT_incl, map_mul (rescaleT s (n + 1)),
      show rescaleT s (n + 2) (T _ _ (n := n + 2) (Fin.last n)) =
        (s : K)⁻¹ • T _ _ (n := n + 2) (Fin.last n) from lift_T _ _ _ _ _ _ _,
      mul_smul_comm, smul_mul_assoc, map_smul, Induced.family_mid, smul_eq_mul, heckeParam,
      ← mul_assoc]
    congr 1
    field_simp

/-- **The value of a closed braid.**  For any Ocneanu trace `tr` for the relation `T² = z T + 1`
with parameter `z / (1 - v²)` the value of a braid of exponent sum `e` on `n` strands is
`δ ^ n x ^ e tr (β)`. -/
theorem skeinTrace_ofBraid [Invertible (1 : K)]
    {tr : ∀ n, HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 n →ₗ[K] K}
    (htr : IsOcneanuTrace ((s : K) - (s : K)⁻¹) 1 (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)) tr)
    (n : ℕ) (β : BraidGroup n) :
    skeinTrace x v s n (SkeinAlgebra.ofBraid _ _ β) = circleValue v s ^ n *
      (x : K) ^ Multiplicative.toAdd (BraidGroup.exponentSum n β) *
        tr n (braidHom ((s : K) - (s : K)⁻¹) 1 n β) := by
  let e : BraidGroup n →* SqHecke s n :=
    { toFun := fun γ => (x : K) ^ Multiplicative.toAdd (BraidGroup.exponentSum n γ) •
        rescaleT s n (braidHom ((s : K) - (s : K)⁻¹) 1 n γ)
      map_one' := by simp
      map_mul' := fun γ γ' => by
        rw [map_mul (BraidGroup.exponentSum n), map_mul (braidHom _ _ n), map_mul (rescaleT s n), toAdd_mul, zpow_add₀ (Units.ne_zero x),
          smul_mul_smul_comm] }
  have he : (Units.coeHom _).comp (skeinBraidHom x s n) = e := BraidGroup.monoidHom_ext fun i => by
    show (skeinBraidHom x s n (BraidGroup.σ i) : SqHecke s n) = e (BraidGroup.σ i)
    show _ = (x : K) ^ Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.σ i)) •
      rescaleT s n (braidHom ((s : K) - (s : K)⁻¹) 1 n (BraidGroup.σ i))
    have hb : braidHom ((s : K) - (s : K)⁻¹) 1 n (BraidGroup.σ i) = T _ _ i := by
      simp [braidHom, braidUnitHom, unitT]
    rw [skeinBraidHom_σ, hb, rescaleT, lift_T, smul_smul]
    simp [BraidGroup.exponentSum]
  have hβ : (skeinBraidHom x s n β : SqHecke s n) = e β := DFunLike.congr_fun he β
  rw [skeinTrace_apply, skeinToHecke_ofBraid, hβ, htr.eq (isOcneanuTrace_family_rescaleT v s),
    mul_assoc]
  show _ * Induced.family _ n ((x : K) ^ _ • _) = _
  rw [map_smul, smul_eq_mul]
  rfl

/-- The braid `σ_(m-1) ⋯ σ_0 σ_0 ⋯ σ_(m-1)` on `m + 1` strands, in which the last strand goes once
around the others. -/
def jmBraid : (m : ℕ) → BraidGroup (m + 1)
  | 0 => 1
  | m + 1 => BraidGroup.σ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩ *
      BraidGroup.inclSucc (m + 1) (jmBraid m) *
        BraidGroup.σ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩

/-- The braid in which the last of `m + k + 2` strands goes once around the first `m + 1`, passing
the strands between by conjugation with `σ_(m+k) ⋯ σ_(m+1)`. -/
def encirclingBraid (m : ℕ) : (k : ℕ) → BraidGroup (m + k + 1 + 1)
  | 0 => jmBraid (m + 1)
  | k + 1 => BraidGroup.σ (n := m + k + 1 + 1 + 1) ⟨m + k + 1, by omega⟩ *
      BraidGroup.inclSucc (m + k + 1 + 1) (encirclingBraid m k) *
        (BraidGroup.σ (n := m + k + 1 + 1 + 1) ⟨m + k + 1, by omega⟩)⁻¹

/-- The braid in which `k` parallel strands go once around the first `m + 1` strands. -/
def linkingBraid (m : ℕ) : (k : ℕ) → BraidGroup (m + k + 1)
  | 0 => 1
  | k + 1 => BraidGroup.inclSucc (m + k + 1) (linkingBraid m k) * encirclingBraid m k

/-- The image of `jmBraid m`. -/
theorem skeinBraidHom_jmBraid : ∀ m : ℕ,
    (skeinBraidHom x s (m + 1) (jmBraid m) : SqHecke s (m + 1)) =
      ((x * s⁻¹ : Kˣ) : K) ^ (2 * m) • jmMul _ _ m
  | 0 => by simp [jmBraid]
  | m + 1 => by
    rw [jmBraid, map_mul, map_mul, Units.val_mul, Units.val_mul, skeinBraidHom_σ,
      skeinBraidHom_inclSucc, skeinBraidHom_jmBraid m, jmMul_succ, map_smul, smul_mul_smul_comm,
      smul_mul_smul_comm]
    congr 1
    ring

/-- The image of an encircling braid. -/
theorem skeinBraidHom_encirclingBraid (m : ℕ) : ∀ k : ℕ,
    (skeinBraidHom x s (m + k + 1 + 1) (encirclingBraid m k) : SqHecke s (m + k + 1 + 1)) =
      ((x * s⁻¹ : Kˣ) : K) ^ (2 * (m + 1)) • Induced.encircling m k
  | 0 => skeinBraidHom_jmBraid x s (m + 1)
  | k + 1 => by
    have hi : m + k + 1 < m + k + 1 + 1 := Nat.lt_succ_self _
    show (skeinBraidHom x s (m + k + 1 + 1 + 1) _ : SqHecke s (m + k + 1 + 1 + 1)) = _
    rw [encirclingBraid, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul,
      skeinBraidHom_σ, skeinBraidHom_inclSucc x s (m + k + 1 + 1), skeinBraidHom_encirclingBraid m k,
      Induced.encircling, skeinBraidHom_σ_inv, map_smul, smul_mul_smul_comm, smul_mul_smul_comm,
      Induced.genInv, mul_smul_comm, smul_smul, Induced.gen_of_lt hi]
    have hc : ∀ c u : Kˣ, (c : K) * (c : K) ^ (2 * (m + 1)) * ((c⁻¹ * u : Kˣ) : K) =
        (c : K) ^ (2 * (m + 1)) * (u : K) := fun c u => by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rw [hc]
    rfl

/-- The image of the linking braid. -/
theorem skeinBraidHom_linkingBraid (m : ℕ) : ∀ k : ℕ,
    (skeinBraidHom x s (m + k + 1) (linkingBraid m k) : SqHecke s (m + k + 1)) =
      ((x * s⁻¹ : Kˣ) : K) ^ (2 * (m + 1) * k) • Induced.linkingProd m k
  | 0 => by simp [linkingBraid, Induced.linkingProd]
  | k + 1 => by
    show (skeinBraidHom x s (m + k + 1 + 1) _ : SqHecke s (m + k + 1 + 1)) = _
    rw [linkingBraid, map_mul, Units.val_mul, skeinBraidHom_inclSucc x s (m + k + 1),
      skeinBraidHom_linkingBraid m k, skeinBraidHom_encirclingBraid, map_smul, smul_mul_smul_comm,
      ← pow_add]
    rfl

/-- **Parallel strands around a closed braid.**  The value of an element on `m + 1` strands times
the linking braid of `k` strands is `δ ^ (m + 1)` times the trace of its image times the `k`-th
power of the scaled meridian element. -/
theorem skeinTrace_mul_linkingBraid (m k : ℕ)
    (u : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) (m + 1)) :
    skeinTrace x v s (m + k + 1)
        (SkeinAlgebra.incl _ _ (by omega) u * SkeinAlgebra.ofBraid _ _ (linkingBraid m k)) =
      circleValue v s ^ (m + 1) * (circleValue v s * ((x * s⁻¹ : Kˣ) : K) ^ (2 * (m + 1))) ^ k *
        Induced.trGen (heckeParam v s) m
          (skeinToHecke x s (m + 1) u * Induced.meridian (heckeParam v s) m ^ k) := by
  rw [skeinTrace_apply, map_mul, skeinToHecke_incl, skeinToHecke_ofBraid,
    skeinBraidHom_linkingBraid, mul_smul_comm, map_smul, smul_eq_mul, ← Induced.upIter_eq_incl]
  show _ * (_ * Induced.trGen (heckeParam v s) (m + k) _) = _
  rw [Induced.trGen_mul_linkingProd, mul_pow, ← pow_mul, show m + k + 1 = m + 1 + k by omega,
    pow_add]
  ring

end Homfly
