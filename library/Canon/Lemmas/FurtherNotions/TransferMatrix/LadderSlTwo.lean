/-
Ladder modules over the Borel algebra of quantum affine sl(2).
-/
import Canon.Lemmas.FurtherTheory.QuantumAffine.NodeZeroSlTwo
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo
import Canon.Lemmas.GarsideBaxter.Loop.SerreKill
import Canon.Lemmas.QuantumAffine.Borel.Universal

/-!
# Ladder modules over the Borel algebra for `sl(2)`

For `q` not a root of unity the representations of the `q`-oscillator algebra, in which `e_1 e_0`
and `e_0 e_1` are combinations of `1` and `k⁻¹`, are representations of the Borel algebra.  On a
basis of eigenvectors of `k` they are ladders; the positive prefundamental modules are examples.

## Main statements

* `FurtherNotions.TransferMatrix.exists_oscillatorRep`: representations of the `q`-oscillator algebra.
* `FurtherNotions.TransferMatrix.exists_ladderRep`: ladders.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.CartanDatum (slTwo)

namespace FurtherNotions.TransferMatrix

/-- The cubic Serre relation. -/
theorem qSerre_three_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] {v : ℂˣ} {x y t : A}
    {α β c : ℂ} (hc : c = (v : ℂ) ^ 2 ∨ c * (v : ℂ) ^ 2 = 1) (hxy : x * y = α • 1 + β • t)
    (hyx : y * x = α • 1 + (c * β) • t) (ht : t * x = c • (x * t)) :
    qSerre ℂ v 3 x y = 0 := by
  have h2 : t * x ^ 2 = c ^ 2 • (x ^ 2 * t) := by
    rw [pow_two, ← mul_assoc, ht, smul_mul_assoc, mul_assoc, ht, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_two]
  have e0 : x ^ 3 * y = α • x ^ 2 + β • (x ^ 2 * t) := by
    rw [pow_succ, mul_assoc, hxy]; simp [mul_add]
  have e1 : x ^ 2 * y * x = α • x ^ 2 + (c * β) • (x ^ 2 * t) := by
    rw [mul_assoc, hyx]; simp [mul_add]
  have e2 : x * y * x ^ 2 = α • x ^ 2 + (c ^ 2 * β) • (x ^ 2 * t) := by
    rw [hxy, add_mul, smul_mul_assoc, smul_mul_assoc, h2, smul_smul, one_mul, mul_comm β]
  have e3 : y * x ^ 3 = α • x ^ 2 + (c ^ 3 * β) • (x ^ 2 * t) := by
    rw [pow_succ' x 2, ← mul_assoc, hyx, add_mul, smul_mul_assoc, smul_mul_assoc, h2, smul_smul,
      one_mul]
    congr 2; ring
  have hv := v.ne_zero
  have hb : qBinomial v 3 1 = (v : ℂ) ^ 2 + 1 + ((v : ℂ) ^ 2)⁻¹ ∧
      qBinomial v 3 2 = (v : ℂ) ^ 2 + 1 + ((v : ℂ) ^ 2)⁻¹ ∧ qBinomial v 3 3 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [qBinomial, zpow_ofNat, zpow_neg] <;> field_simp <;> ring_nf
  rw [qSerre]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb.1, hb.2.1, hb.2.2]
  simp only [zero_add, pow_zero, one_mul, mul_one, Nat.sub_zero, pow_one, e0, e1, e2, e3,
    Nat.sub_self, show qBinomial v 3 0 = (1 : ℂ) from rfl, show 3 - 1 = 2 from rfl,
    show 3 - 2 = 1 from rfl]
  have hc' : (1 - c) * (1 - c * (v : ℂ) ^ 2) * (1 - c * ((v : ℂ) ^ 2)⁻¹) = 0 := by
    obtain rfl | h := hc
    · rw [mul_inv_cancel₀ (pow_ne_zero 2 hv), sub_self, mul_zero]
    · rw [h, sub_self, mul_zero, zero_mul]
  have hp : 1 - ((v : ℂ) ^ 2 + 1 + ((v : ℂ) ^ 2)⁻¹) * c +
      ((v : ℂ) ^ 2 + 1 + ((v : ℂ) ^ 2)⁻¹) * c ^ 2 - c ^ 3 = 0 := by
    have h := mul_inv_cancel₀ (pow_ne_zero 2 hv)
    linear_combination hc' + (c ^ 3 - c ^ 2) * h
  linear_combination (norm := module) (β * hp) • (x ^ 2 * t)

/-- A power of a unit that scales an element scales it by the power. -/
theorem zpow_mul_of_mul {A : Type*} [Ring A] [Algebra ℂ A] {K : Aˣ} {x : A} {c : ℂˣ}
    (h : (K : A) * x = (c : ℂ) • (x * K)) (n : ℤ) :
    ((K ^ n : Aˣ) : A) * x = ((c ^ n : ℂˣ) : ℂ) • (x * ((K ^ n : Aˣ) : A)) := by
  have hc : Commute (Units.map (algebraMap ℂ A).toMonoidHom c) K :=
    Units.ext (Algebra.commutes (c : ℂ) (K : A))
  have h' : SemiconjBy x (Units.map (algebraMap ℂ A).toMonoidHom c * K : Aˣ) (K : A) := by
    rw [SemiconjBy, h, Algebra.smul_def]
    exact Algebra.left_comm x (c : ℂ) K
  have h2 := (h'.units_zpow_right n).eq
  rw [hc.mul_zpow, ← map_zpow] at h2
  rw [← h2, Algebra.smul_def]
  exact Algebra.left_comm x _ _

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {e₀ : borel slTwo q}
  {f₀ : QuantumLoop slTwo q} (hp : IsNodeZeroPair slTwo q e₀ f₀)
include hq hp

/-- **Representations of the q-oscillator algebra are representations of the Borel algebra.** -/
theorem exists_oscillatorRep {A : Type*} [Ring A] [Algebra ℂ A] {E F : A} {K : Aˣ} {α β : ℂ}
    (hE : (K : A) * E = ((q ^ 2 : ℂˣ) : ℂ) • (E * K))
    (hF : (K : A) * F = (((q ^ 2)⁻¹ : ℂˣ) : ℂ) • (F * K))
    (hEF : E * F = α • 1 + β • ((K⁻¹ : Aˣ) : A))
    (hFE : F * E = α • 1 + (((q : ℂ) ^ 2)⁻¹ * β) • ((K⁻¹ : Aˣ) : A)) :
    ∃ φ : borel slTwo q →ₐ[ℂ] A,
      (∀ s : ℤˣ, φ (Borel.k _ q s 0) = ((K ^ (s : ℤ) : Aˣ) : A)) ∧
        φ (Borel.e _ q 0) = E ∧ φ e₀ = F := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hind := GarsideBaxter.SlTwo.slTwo_isIndecomposable
  have hθ : slTwo.highestRoot = ![1] := CartanDatum.typeA1_highestRoot
  have hga : ∀ (μ : Fin 1 → ℤ) (o : Option (Fin 1)),
      ((K ^ μ 0 : Aˣ) : A) * (o.elim F fun _ => E) =
        ((q ^ slTwo.form μ (slTwo.toWeight
          (Loop.nodeRoot slTwo o)) : ℂˣ) : ℂ) • ((o.elim F fun _ => E) * ((K ^ μ 0 : Aˣ) : A)) := by
    intro μ o
    have hd : (slTwo.d 0 : ℤ) = 1 := rfl
    have h2 := slTwo.cartan_diag 0
    obtain _ | i := o
    · have hf : slTwo.form μ (slTwo.toWeight
          (Loop.nodeRoot slTwo none)) = -2 * μ 0 := by
        simp [Loop.nodeRoot, hθ, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot, hd,
          h2]
        ring
      rw [hf, zpow_mul, zpow_neg]
      exact zpow_mul_of_mul hF (μ 0)
    · have hf : slTwo.form μ (slTwo.toWeight
          (Loop.nodeRoot slTwo (some i))) = 2 * μ 0 := by
        simp [Loop.nodeRoot, Fin.eq_zero i, CartanDatum.form, CartanDatum.toWeight,
          CartanDatum.simpleRoot, hd, h2]
        ring
      rw [hf, zpow_mul]
      exact zpow_mul_of_mul hE (μ 0)
  have hd : ∀ o, (CartanDatum.affineExtension hC hind).d o = 1 := by
    rintro (_ | i)
    · have h : slTwo.rootNorm slTwo.highestRoot = 2 := by
        rw [slTwo, CartanDatum.typeA1_highestRoot]
        decide
      show slTwo.affineScale none = 1
      rw [CartanDatum.affineScale, h]
      rfl
    · rfl
  have h2 : slTwo.toWeight slTwo.highestRoot 0 = 2 := by
    simp [hθ, CartanDatum.toWeight, CartanDatum.simpleRoot, slTwo.cartan_diag]
  have hc : ∀ a b : Option (Fin 1), a ≠ b →
      (CartanDatum.affineExtension hC hind).serreExp a b = 3 := by
    have h1 : (CartanDatum.affineExtension hC hind).cartan (some 0) none = -2 := by
      show -slTwo.toWeight slTwo.highestRoot 0 = -2
      rw [h2]
    have h1' : (CartanDatum.affineExtension hC hind).cartan none (some 0) = -2 := by
      have := (CartanDatum.affineExtension hC hind).symm none (some 0)
      rwa [hd, hd, Nat.cast_one, one_mul, one_mul, h1] at this
    rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · rw [Fin.eq_zero j, CartanDatum.serreExp, h1']
      rfl
    · rw [Fin.eq_zero i, CartanDatum.serreExp, h1]
      rfl
    · exact absurd (congrArg some (Subsingleton.elim i j)) h
  have hq2 : ((q : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 q.ne_zero
  have hKE : ((K⁻¹ : Aˣ) : A) * E = (((q ^ 2)⁻¹ : ℂˣ) : ℂ) • (E * ((K⁻¹ : Aˣ) : A)) := by
    simpa using zpow_mul_of_mul hE (-1)
  have hKF : ((K⁻¹ : Aˣ) : A) * F = ((q ^ 2 : ℂˣ) : ℂ) • (F * ((K⁻¹ : Aˣ) : A)) := by
    simpa using zpow_mul_of_mul hF (-1)
  have hs : ∀ a b : Option (Fin 1), a ≠ b →
      qSerre ℂ (q ^ (CartanDatum.affineExtension hC hind).d a)
        ((CartanDatum.affineExtension hC hind).serreExp a b) (a.elim F fun _ => E)
          (b.elim F fun _ => E) = 0 := by
    intro a b h
    rw [hd, hc a b h, pow_one]
    obtain _ | i := a <;> obtain _ | j := b
    · exact absurd rfl h
    · refine qSerre_three_eq_zero (c := (q : ℂ) ^ 2) (.inl rfl) hFE ?_ hKF
      rw [Option.elim_some, Option.elim_none, hEF, ← mul_assoc]
      simp [hq2]
    · exact qSerre_three_eq_zero (c := ((q : ℂ) ^ 2)⁻¹) (.inr (inv_mul_cancel₀ hq2)) hEF hFE
        (by simpa using hKE)
    · exact absurd (congrArg some (Subsingleton.elim i j)) h
  obtain ⟨φ, hφk, hφe⟩ := Loop.exists_borelHom hC hind hp hq
    (fun o : Option (Fin 1) => o.elim F fun _ => E)
    (fun μ => ((K ^ μ 0 : Aˣ) : A)) (by simp) (fun μ ν => by simp [zpow_add]) hga
    fun x hx => GarsideBaxter.eval_eq_zero_of_qSerre
      (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)) hs hx
  refine ⟨φ, fun s => ?_, hφe (some 0), hφe none⟩
  rw [← Loop.kBorel_single, hφk]
  simp

omit hq hp in
variable (q) in
/-- The eigenvalue of `e_0 e_1` at height `n`. -/
noncomputable def stepValue (n : ℤ) : ℂ :=
  ((q : ℂ) - ((q ^ (-1 - 2 * n) : ℂˣ) : ℂ)) / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2

/-- **Ladders.** The Borel algebra acts on a space with a basis `δ_j` of heights `n_j` by
`k δ_j = q^{2 n_j} δ_j`, `e_1 δ_j = x_j δ_{up j}` and `e_0 δ_j = y_j δ_{dn j}`. -/
theorem exists_ladderRep {ι : Type*} (n : ι → ℤ) (up dn : ι → ι) (x y : ι → ℂ)
    (hup : ∀ j, n (up j) = n j + 1 ∧ dn (up j) = j)
    (hdn : ∀ j, y j = 0 ∨ n (dn j) = n j - 1 ∧ up (dn j) = j)
    (hxy : ∀ j, x j * y (up j) = stepValue q (n j))
    (hyx : ∀ j, y j * x (dn j) = stepValue q (n j - 1)) :
    ∃ φ : borel slTwo q →ₐ[ℂ] Module.End ℂ (ι →₀ ℂ), ∀ j,
      (∀ s : ℤˣ, φ (Borel.k _ q s 0) (Finsupp.single j 1) =
        ((q ^ (2 * s * n j) : ℂˣ) : ℂ) • Finsupp.single j 1) ∧
      φ (Borel.e _ q 0) (Finsupp.single j 1) = x j • Finsupp.single (up j) 1 ∧
      φ e₀ (Finsupp.single j 1) = y j • Finsupp.single (dn j) 1 := by
  set D : ℤ → Module.End ℂ (ι →₀ ℂ) := fun t =>
    Finsupp.lsum ℂ fun j => ((q ^ (2 * t * n j) : ℂˣ) : ℂ) • Finsupp.lsingle j with hD
  set E : Module.End ℂ (ι →₀ ℂ) := Finsupp.lsum ℂ fun j => x j • Finsupp.lsingle (up j) with hE
  set F : Module.End ℂ (ι →₀ ℂ) := Finsupp.lsum ℂ fun j => y j • Finsupp.lsingle (dn j) with hF
  have hDj (t j) :
      D t (Finsupp.single j 1) = ((q ^ (2 * t * n j) : ℂˣ) : ℂ) • Finsupp.single j 1 := by
    simp [hD]
  have hEj (j) : E (Finsupp.single j 1) = x j • Finsupp.single (up j) 1 := by simp [hE]
  have hFj (j) : F (Finsupp.single j 1) = y j • Finsupp.single (dn j) 1 := by simp [hF]
  have hDD (t t') (h : t + t' = 0) : D t * D t' = 1 := by
    refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply, hDj, map_smul,
      smul_smul, ← Units.val_mul, ← zpow_add, Module.End.one_apply]
    rw [show 2 * t' * n j + 2 * t * n j = 0 by linear_combination 2 * n j * h, zpow_zero,
      Units.val_one, one_smul]
  have hext {S T : Module.End ℂ (ι →₀ ℂ)}
      (h : ∀ j, S (Finsupp.single j 1) = T (Finsupp.single j 1)) : S = T :=
    Finsupp.lhom_ext' fun j => LinearMap.ext_ring (h j)
  have hKE : D 1 * E = ((q ^ 2 : ℂˣ) : ℂ) • (E * D 1) := hext fun j => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hDj, hEj, map_smul, smul_smul, (hup j).1]
    congr 1
    have h : q ^ (2 * 1 * (n j + 1)) = q ^ 2 * q ^ (2 * 1 * n j) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [h, Units.val_mul]
    ring
  have hKF : D 1 * F = (((q ^ 2)⁻¹ : ℂˣ) : ℂ) • (F * D 1) := hext fun j => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hDj, hFj, map_smul, smul_smul]
    obtain h | ⟨h, -⟩ := hdn j
    · simp [h]
    · congr 1
      have h' : q ^ (2 * 1 * n (dn j)) = (q ^ 2)⁻¹ * q ^ (2 * 1 * n j) := by
        rw [← zpow_natCast, ← zpow_neg, ← zpow_add, h]
        congr 1
        push_cast
        ring
      rw [h', Units.val_mul]
      ring
  have hs (n : ℤ) : stepValue q n = q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2 +
      ((q : ℂ) ^ 2)⁻¹ * (-q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2) * ((q ^ (-2 * n) : ℂˣ) : ℂ) := by
    have : ((q ^ (-1 - 2 * n) : ℂˣ) : ℂ) = (q : ℂ)⁻¹ * ((q ^ (-2 * n) : ℂˣ) : ℂ) := by
      rw [show -1 - 2 * n = -1 + -2 * n by ring, zpow_add, Units.val_mul, zpow_neg_one,
        Units.val_inv_eq_inv_val]
    rw [stepValue, this]
    have := q.ne_zero
    field_simp
    ring
  have hEF : E * F = (q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2) • 1 +
      (-q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2) • D (-1) := hext fun j => by
    have h : stepValue q (n j - 1) = q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2 +
        -q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2 * ((q ^ (2 * -1 * n j) : ℂˣ) : ℂ) := by
      have : ((q ^ (-2 * (n j - 1)) : ℂˣ) : ℂ) = (q : ℂ) ^ 2 * ((q ^ (2 * -1 * n j) : ℂˣ) : ℂ) := by
        rw [show -2 * (n j - 1) = (2 : ℕ) + 2 * -1 * n j by push_cast; ring, zpow_add,
          zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
      rw [hs, this]
      have := q.ne_zero
      field_simp
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, hDj, hFj, hEj,
      map_smul, smul_smul, Module.End.one_apply, ← add_smul, ← h, ← hyx]
    obtain h | ⟨-, h⟩ := hdn j
    · simp [h]
    · rw [h]
  have hFE : F * E = (q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2) • 1 +
      (((q : ℂ) ^ 2)⁻¹ * (-q / ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2)) • D (-1) := hext fun j => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, hDj, hFj, hEj,
      map_smul, smul_smul, Module.End.one_apply, hxy, hs, ← add_smul, (hup j).2]
    rfl
  let K : (Module.End ℂ (ι →₀ ℂ))ˣ := ⟨D 1, D (-1), hDD _ _ (by norm_num), hDD _ _ (by norm_num)⟩
  obtain ⟨φ, hk, he, hf⟩ := exists_oscillatorRep hq hp (E := E) (F := F) (K := K) hKE hKF hEF hFE
  refine ⟨φ, fun j => ⟨fun s => ?_, by rw [he, hEj], by rw [hf, hFj]⟩⟩
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [hk]; exact hDj _ _
  · rw [hk, Units.val_neg, Units.val_one, zpow_neg_one]; exact hDj _ _

end FurtherNotions.TransferMatrix
