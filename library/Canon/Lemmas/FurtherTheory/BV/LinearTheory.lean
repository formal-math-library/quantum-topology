/-
The linear part of a classical theory as a local L∞ algebra.
-/
import Canon.Lemmas.FurtherTheory.BV.LocalFunctional
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading

/-!
# The linear part of a classical theory

The fields, pairing and differential of a classical theory form a local L∞ algebra with the
differential as its only bracket.  Its Chevalley–Eilenberg differential is the derivation of the
differential, and its bracket of observables is the antibracket of the pairing.  That the pairing
functional of the differential is symmetric is the skewness of the differential.

## Main definitions

* `BVTheory.ClassicalTheory.linearTheory`: the local L∞ algebra.

## Main results

* `BVTheory.IsFieldOperator.isDiffOpOfOrder_applyAt`: operators in one place are differential.
* `BVTheory.ClassicalTheory.isSymmetric_pairingFunctional_linearBracket`: the symmetry.
* `BVTheory.ClassicalTheory.ceDifferential_linearTheory`: its differential.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {d : ℤ} {A : FieldOp E}

/-- An operator of order `r` applied in one place has order `r` on the power. -/
theorem IsFieldOperator.isDiffOpOfOrder_applyAt [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (hA : IsFieldOperator d A) {r : ℕ} (hr : IsDiffOpOfOrder (𝓡 n) r A) (d' : ℤ) (i : Fin k) :
    IsDiffOpOfOrder (powModel n k) r (applyAt d' A i : Kernel E k → Kernel E k) := by
  refine ⟨fun s hs => hA.isSmoothKernel_applyAt d' i hs,
    fun s t hs ht => hA.applyAt_add d' i hs ht, fun c s hs => hA.applyAt_smul d' i c hs,
    fun fs hlen hf s hs => ?_⟩
  have key : ∀ (fs : List ((Fin k → M) → ℝ)) (s : Kernel E k) (x : Fin k → M)
      (α : Fin k → Fin E.size), iteratedCommutator fs (applyAt d' A i) s x α =
        (-1 : ℝ) ^ (d' * ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j)) *
          iteratedCommutator (fs.map fun f w => f (update x i w)) A (slotField i x α s) (x i)
            (α i) := fun fs => by
    induction fs with
    | nil => exact fun s x α => applyAt_eq A i s x α
    | cons f fs ih =>
      intro s x α
      simp only [List.map_cons]
      show iteratedCommutator fs (applyAt d' A i : Kernel E k → Kernel E k) (f • s) x α -
          f x * iteratedCommutator fs (applyAt d' A i : Kernel E k → Kernel E k) s x α =
        _ * (iteratedCommutator _ A ((fun w => f (update x i w)) • slotField i x α s) (x i) (α i) -
          f (update x i (x i)) * iteratedCommutator _ A (slotField i x α s) (x i) (α i))
      rw [ih, ih, update_eq_self, show slotField i x α (f • s) =
        (fun w => f (update x i w)) • slotField i x α s from rfl]
      ring
  funext x α
  rw [key, hr.iteratedCommutator_eq_zero _ (by simpa using hlen) (fun g hg => ?_) _
    (IsSmoothKernel.contMDiff_slotField hs i x α)]
  · simp
  · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
    exact (hf f hf').comp ((contMDiff_update i).comp (contMDiff_const.prodMk contMDiff_id))

namespace ClassicalTheory

variable [MeasurableSpace M] (T : ClassicalTheory n M)

/-- The differential as the only bracket. -/
def linearBracket : (k : ℕ) → MultiOp T.bundle k
  | 1 => fun s => T.differential fun y b => s (fun _ => y) fun _ => b
  | _ => 0

/-- There are no other brackets. -/
theorem linearBracket_of_ne (hk : k ≠ 1) : T.linearBracket k = 0 := by
  rcases k with _ | _ | k <;> first | rfl | exact absurd rfl hk

/-- The linear bracket is the differential. -/
theorem toFieldOp_linearBracket : (T.linearBracket 1).toFieldOp = T.differential := rfl

/-- An array of one argument as a map to the fields. -/
theorem contMDiff_oneArgument {s : Kernel T.bundle 1} (hs : IsSmoothKernel s) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ fun y b => s (fun _ => y) fun _ => b :=
  contMDiff_pi_space.2 fun b => (contMDiff_pi_space.1 hs fun _ => b).comp
    (contMDiff_pow_iff.2 fun _ => contMDiff_id)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- The brackets are polydifferential. -/
theorem isPolyDifferentialOperator_linearBracket (k : ℕ) :
    IsPolyDifferentialOperator (T.linearBracket k) := by
  rcases eq_or_ne k 1 with rfl | hk
  · obtain ⟨r, hr⟩ := T.isEllipticComplex.isFieldOperator.isDiffOp
    let R : Kernel T.bundle 1 →ₗ[ℝ] (M → Fin T.bundle.size → ℝ) :=
      { toFun := fun s y b => s (fun _ => y) fun _ => b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Q : (M → Fin T.bundle.size → ℝ) →ₗ[ℝ] ((Fin 1 → M) → Fin T.bundle.size → ℝ) :=
      { toFun := fun w y => w (y 0)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine HasFiniteOrder.isPolyDifferentialOperator ⟨fun s => Q (T.differential (R s)),
      ⟨r, hr.pullback R Q (fun f y => f fun _ => y)
      (fun s hs => T.contMDiff_oneArgument hs) (fun w hw => hw.comp (contMDiff_pow_apply 0))
      (fun f hf => hf.comp (contMDiff_pow_iff.2 fun _ => contMDiff_id)) (fun f s => rfl)
      fun f w => ?_⟩, fun s _ x => rfl⟩
    funext y b
    simp [Q, show (fun _ => y 0) = y from funext fun i => by rw [Subsingleton.elim i 0]]
  · refine HasFiniteOrder.isPolyDifferentialOperator ⟨fun _ _ => 0,
      ⟨0, fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
        fun c _ _ => (smul_zero c).symm, fun fs _ _ u _ => ?_⟩, fun s _ x => ?_⟩
    · exact congrFun (iteratedCommutator_zero_op fs) u
    · rw [T.linearBracket_of_ne hk]
      rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- The square of the coderivation is the square of the differential. -/
theorem coderivationSquare_linearBracket (m : ℕ) {s : Kernel T.bundle m} (hs : IsSmoothKernel s) :
    coderivationSquare T.linearBracket m s = 0 := by
  have hzero : ∀ j, T.linearBracket j 0 = 0 := fun j => by
    simpa using (T.isPolyDifferentialOperator_linearBracket j).map_smul 0
      (isSmoothKernel_zero (E := T.bundle) (k := j))
  simp only [coderivationSquare]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hab
  rcases eq_or_ne a 1 with rfl | ha
  swap
  · rw [T.linearBracket_of_ne ha]
    exact hzero _
  rcases eq_or_ne b 0 with rfl | hb
  swap
  · rw [T.linearBracket_of_ne (k := 1 + b) (by omega)]
    rfl
  set t := reindex π (castKernel (Finset.mem_antidiagonal.mp hab).symm s)
  have ht : IsSmoothKernel t := (hs.castKernel _).reindex π
  show T.differential (fun y c => applyFirst (T.linearBracket 1) t (fun _ => y) fun _ => c) = 0
  have e : (fun y c => applyFirst (T.linearBracket 1) t (fun _ => y) fun _ => c) =
      T.differential fun y c => t (fun _ => y) fun _ => c := by
    funext y c
    show T.differential _ y c = _
    refine congrFun (congrFun (congrArg T.differential (funext fun w => funext fun d => ?_)) y) c
    exact congrArg₂ t (funext fun i => Fin.addCases (fun j => Fin.append_left _ _ j)
        (fun j => j.elim0) i)
      (funext fun i => Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => j.elim0) i)
  rw [e]
  exact T.isEllipticComplex.apply_apply _ (T.contMDiff_oneArgument ht)

/-- **The pairing functional of the differential is symmetric**: the differential is skew. -/
theorem isSymmetric_pairingFunctional_linearBracket (k : ℕ) :
    IsSymmetric (pairingFunctional T.density T.pairing (T.linearBracket k)) := by
  intro π s hs
  rcases eq_or_ne k 1 with rfl | hk
  swap
  · simp [pairingFunctional, applyFirst, T.linearBracket_of_ne hk]
  rcases eq_or_ne π 1 with rfl | hπ
  · refine congrArg _ (funext fun x => funext fun α => ?_)
    simp [reindex, koszulSign_one]
  obtain rfl : π = Equiv.swap 0 1 := by
    revert hπ π
    decide
  have := T.isSmoothPositiveDensity.isLocallyFiniteMeasure
  have hQ := T.isEllipticComplex.isFieldOperator
  obtain ⟨r, hr⟩ := hQ.isDiffOp
  set σ : Equiv.Perm (Fin (1 + 1)) := Equiv.swap 0 1
  let C : Kernel T.bundle (1 + 1) →ₗ[ℝ] ((Fin (1 + 1) → M) → ℝ) :=
    { toFun := fun w y => ∑ a, ∑ b, T.pairing (y 0) a b * w y (Fin.append ![a] ![b])
      map_add' := fun v w => funext fun y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => funext fun y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring }
  let S : Kernel T.bundle (1 + 1) →ₗ[ℝ] Kernel T.bundle (1 + 1) :=
    { toFun := reindex σ
      map_add' := fun v w => funext fun y => funext fun α => by simp [reindex, mul_add]
      map_smul' := fun c w => funext fun y => funext fun α => by
        simp [reindex, mul_left_comm] }
  let C' : Kernel T.bundle (1 + 1) →ₗ[ℝ] ((Fin (1 + 1) → M) → ℝ) :=
    { toFun := fun w y => C w (y ∘ σ.symm)
      map_add' := fun v w => funext fun y => by simp
      map_smul' := fun c w => funext fun y => by simp }
  have hC : ∀ w, IsSmoothKernel w → ContMDiff (powModel n (1 + 1)) 𝓘(ℝ, ℝ) ∞ (C w) := fun w hw =>
    show ContMDiff (powModel n (1 + 1)) 𝓘(ℝ, ℝ) ∞
      fun y => ∑ a, ∑ b, T.pairing (y 0) a b * w y (Fin.append ![a] ![b]) from
    contMDiff_finsetSum fun a _ => contMDiff_finsetSum fun b _ =>
      ((T.contMDiff_pairing a b).comp (contMDiff_pow_apply _)).mul (contMDiff_pi_space.1 hw _)
  have hC' : ∀ w, IsSmoothKernel w → ContMDiff (powModel n (1 + 1)) 𝓘(ℝ, ℝ) ∞ (C' w) :=
    fun w hw => (hC w hw).comp (contMDiff_pow_comp _)
  have hCT : ∀ (f : (Fin (1 + 1) → M) → ℝ) w, C (f • w) = f • C w := fun f w => by
    funext y
    simp only [C, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply', Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  set i₀ : Fin (1 + 1) := Fin.castAdd 1 0
  have hA := hQ.isDiffOpOfOrder_applyAt hr 1 i₀
  -- the difference of the two sides as one operator
  have h1 : IsDiffOpOfOrder (powModel n (1 + 1)) r
      fun w : Kernel T.bundle (1 + 1) => C' (applyAt 1 T.differential i₀ (S w)) :=
    hA.pullback S C' (fun f y => f (y ∘ σ)) (fun w hw => IsSmoothKernel.reindex hw σ) hC'
      (fun f hf => hf.comp (contMDiff_pow_comp _))
      (fun f w => funext fun y => funext fun α => by simp [S, reindex, mul_left_comm])
      fun f w => funext fun y => by simp [C', hCT, Function.comp_def]
  have h2 : IsDiffOpOfOrder (powModel n (1 + 1)) r
      fun w : Kernel T.bundle (1 + 1) => (-C)
        (applyAt 1 T.differential i₀ ((LinearMap.id : Kernel T.bundle (1 + 1) →ₗ[ℝ] _) w)) :=
    hA.pullback LinearMap.id (-C) id (fun w hw => hw) (fun w hw => (hC w hw).neg) (fun f hf => hf)
      (fun f w => rfl) fun f w => by simp [hCT]
  have hD := h1.add h2
  have hval : ∀ w : Kernel T.bundle (1 + 1),
      pairingFunctional T.density T.pairing (T.linearBracket 1) w =
        ∫ x, C (applyAt 1 T.differential i₀ w) (fun _ => x) ∂T.density := fun w => by
    rw [pairingFunctional, applyFirst_eq_applyAt, toFieldOp_linearBracket]
    rfl
  have hint : ∀ {w : Kernel T.bundle (1 + 1)}, IsTestKernel w →
      Integrable (fun x => C (applyAt 1 T.differential i₀ w) fun _ => x) T.density :=
    fun {w} hw => by
    have hw' := hQ.isTestKernel_applyAt 1 i₀ hw
    refine ((hC _ hw'.1).comp (contMDiff_pow_iff.2 fun _ => contMDiff_id)
      ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro
        (hw'.2.image (continuous_apply i₀)) fun x hx => ?_)
    have h0 : applyAt 1 T.differential i₀ w (fun _ => x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨fun _ => x, h, rfl⟩
    simp [C, h0]
  have hswap : ∀ {w : Kernel T.bundle (1 + 1)}, IsTestKernel w → IsTestKernel (reindex σ w) :=
    fun {w} hw => by
      refine ⟨hw.1.reindex σ, (hw.2.image (contMDiff_pow_comp (n := n) (r := ∞)
        σ.symm).continuous).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun z hz => ⟨z ∘ σ, subset_tsupport _ fun h0 => hz (funext fun α => by
          simp [reindex, h0]), by ext i; simp⟩) ?_)⟩
      exact (hw.2.image (contMDiff_pow_comp (n := n) (r := ∞) σ.symm).continuous).isClosed
  have hdiff : ∀ {w : Kernel T.bundle (1 + 1)}, IsTestKernel w →
      ∫ x, (C' (applyAt 1 T.differential i₀ (S w)) +
          (-C) (applyAt 1 T.differential i₀ ((LinearMap.id : Kernel T.bundle (1 + 1) →ₗ[ℝ] _) w)))
          (fun _ => x) ∂T.density =
        pairingFunctional T.density T.pairing (T.linearBracket 1) (reindex σ w) -
          pairingFunctional T.density T.pairing (T.linearBracket 1) w := fun {w} hw => by
    rw [hval, hval, ← integral_sub (hint (hswap hw)) (hint hw)]
    exact integral_congr_ae (.of_forall fun x => (sub_eq_add_neg _ _).symm)
  refine sub_eq_zero.1 ((hdiff hs).symm.trans (integral_diag_eq_zero_of_forall_firstTensor
    T.isSmoothPositiveDensity hD (fun f c w hf hfc hw => ?_) hs))
  rw [hdiff (isTestKernel_firstTensor hf hfc c hw), sub_eq_zero]
  -- on a product both sides are pairings with the differential
  classical
  set u : M → Fin T.bundle.size → ℝ := fun z b => if b = c then f z else 0
  set v : M → Fin T.bundle.size → ℝ := fun z b => w (fun _ => z) fun _ => b
  set v' : M → Fin T.bundle.size → ℝ := fun z b =>
    (-1 : ℝ) ^ (T.bundle.degree b * T.bundle.degree c) * v z b
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u := contMDiff_pi_space.2 fun b => by
    by_cases h : b = c <;> simp [u, h, hf, contMDiff_const]
  have huc : HasCompactSupport u := HasCompactSupport.intro hfc fun z hz => by
    funext b
    simp [u, image_eq_zero_of_notMem_tsupport hz]
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v := T.contMDiff_oneArgument hw.1
  have hvc : HasCompactSupport v :=
    HasCompactSupport.intro (hw.2.image (continuous_apply (0 : Fin 1))) fun z hz => by
      funext b
      simp [v, show w (fun _ => z) = 0 from
        image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, rfl⟩]
  have hv' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v' :=
    contMDiff_pi_space.2 fun b => contMDiff_const.mul (contMDiff_pi_space.1 hv b)
  have hskew := T.pairing_differential (T.bundle.degree c) u v hu huc hv hvc fun z b hb => by
    simp [u, show b ≠ c from fun h => hb (by rw [h])]
  have harg : ∀ (a b : Fin T.bundle.size) (x : M) (g : Kernel T.bundle (1 + 1)),
      applyAt 1 T.differential i₀ g (fun _ => x) (Fin.append ![a] ![b]) =
        T.differential (fun z d => g (Fin.append ![z] fun _ : Fin 1 => x) (Fin.append ![d] ![b]))
          x a
      := fun a b x g => by
    rw [← toFieldOp_linearBracket, ← applyFirst_eq_applyAt]
    show T.differential _ x a = _
    refine congrFun (congrFun (congrArg T.differential (funext fun z => funext fun d => ?_)) x) a
    refine congrArg₂ g (congrArg₂ Fin.append (funext fun i => by
      rw [Subsingleton.elim i 0]; rfl) rfl) (congrArg₂ Fin.append (funext fun i => by
      rw [Subsingleton.elim i 0]; rfl) (funext fun i => Fin.append_right ![a] ![b] i))
  have hsmul : ∀ (t : ℝ) {g : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g → ∀ x a,
        T.differential (fun z d => t * g z d) x a = t * T.differential g x a := fun t g hg x a =>
    congrFun (congrFun (hr.map_smul t g hg) x) a
  -- the product as it stands
  have hleft : pairingFunctional T.density T.pairing (T.linearBracket 1) (firstTensor f c w) =
      pairingIntegral T.density T.pairing (T.differential u) v := by
    rw [hval, pairingIntegral]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [C, LinearMap.coe_mk, AddHom.coe_mk, harg]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e : (fun z d => firstTensor f c w (Fin.append ![z] fun _ : Fin 1 => x)
        (Fin.append ![d] ![b])) = fun z d => v x b * u z d := by
      funext z d
      have hb : (fun _ : Fin 1 => b) = ![b] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      simp only [firstTensor, Function.comp_def, Fin.append_left, Fin.append_right,
        Matrix.cons_val_zero]
      by_cases hd : d = c <;> simp [u, v, hd, hb, mul_comm]
    rw [e, hsmul _ hu]
    ring
  -- the exchanged product
  have hright : pairingFunctional T.density T.pairing (T.linearBracket 1)
      (reindex σ (firstTensor f c w)) =
        pairingIntegral T.density T.pairing (T.differential v') u := by
    rw [hval, pairingIntegral]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [C, LinearMap.coe_mk, AddHom.coe_mk, harg]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e : (fun z d => reindex σ (firstTensor f c w) (Fin.append ![z] fun _ : Fin 1 => x)
        (Fin.append ![d] ![b])) = fun z d => u x b * v' z d := by
      funext z d
      have hσ : ∀ {β : Type u} (p q : Fin 1 → β), Fin.append p q ∘ σ = Fin.append q p :=
        fun p q => by funext i; fin_cases i <;> rfl
      have hσ' : Fin.append ![d] ![b] ∘ σ = Fin.append ![b] ![d] := by
        funext i; fin_cases i <;> rfl
      have hd' : (fun _ : Fin 1 => d) = ![d] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      have hsign : koszulSign σ (Fin.append ![d] ![b]) =
          (-1 : ℝ) ^ (T.bundle.degree d * T.bundle.degree b) := by
        simp [koszulSign, σ, Fin.prod_univ_succ, Fin.append, Fin.addCases, mul_comm]
      show koszulSign σ _ * _ = _
      rw [hsign, hσ, hσ']
      by_cases hb : b = c
      · subst hb
        simp only [firstTensor, Function.comp_def, Fin.append_left, Fin.append_right,
          Matrix.cons_val_zero]
        simp [u, v', v, hd']
        ring
      · simp only [firstTensor, Function.comp_def, Fin.append_left, Fin.append_right,
          Matrix.cons_val_zero]
        simp [u, hb]
    rw [e, hsmul _ hv']
    ring
  rw [hleft, hright, hskew]
  rw [pairingIntegral, pairingIntegral, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [u, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : T.bundle.degree a + T.bundle.degree c = 1
  swap
  · simp [T.pairing_eq_zero x a c ha, T.pairing_eq_zero x c a (by omega)]
  have hva : T.differential v' x a = (-1 : ℝ) ^ T.bundle.degree c * T.differential v x a := by
    rw [← hsmul _ hv]
    have hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞
        fun z d => (-1 : ℝ) ^ T.bundle.degree c * v z d :=
      contMDiff_pi_space.2 fun b => contMDiff_const.mul (contMDiff_pi_space.1 hv b)
    have hg' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞
        ((-1 : ℝ) • fun z d => (-1 : ℝ) ^ T.bundle.degree c * v z d) :=
      (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul hg
    have hd : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞
        (v' + (-1 : ℝ) • fun z d => (-1 : ℝ) ^ T.bundle.degree c * v z d) := hv'.add hg'
    have h0 := hQ.apply_eq_zero _ hd a x fun z d hd' => by
      have hsq : (-1 : ℝ) ^ (T.bundle.degree d * T.bundle.degree c) =
          (-1 : ℝ) ^ T.bundle.degree c := neg_one_zpow_congr (by
        rw [show T.bundle.degree d = -T.bundle.degree c by omega]
        push_cast
        generalize (T.bundle.degree c : ZMod 2) = t
        revert t
        decide)
      simp only [v', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq]
      ring
    rw [hr.map_add _ _ hv' hg',
      hr.map_smul _ _ hg] at h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  have hW : T.pairing x c a = -T.pairing x a c :=
    congrFun (congrFun (T.pairing_transpose x) a) c
  rw [hva, hW]
  ring

/-- The fields, pairing and differential as a local L∞ algebra. -/
@[reducible]
def linearTheory : LInfinityTheory n M where
  toPairedBundle := T.toPairedBundle
  bracket := T.linearBracket
  bracket_zero := rfl
  isPolyDifferentialOperator := T.isPolyDifferentialOperator_linearBracket
  bracket_projectKernel k s hs := by
    rcases eq_or_ne k 1 with rfl | hk
    · show T.differential _ = T.differential _
      rw [← T.isEllipticComplex.isFieldOperator.apply_projectField _ (T.contMDiff_oneArgument hs)]
      refine congrArg T.differential (funext fun y => funext fun b => ?_)
      simp only [FieldBundle.projectKernel, FieldBundle.projectField, Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin T.bundle.size)) _ _ fun β => ?_
      rw [Fin.prod_univ_one]
      exact congrArg (fun γ => _ * s _ γ) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
    · simp [T.linearBracket_of_ne hk]
  projectField_bracket k s hs := by
    rcases eq_or_ne k 1 with rfl | hk
    · exact T.isEllipticComplex.isFieldOperator.projectField_apply _ (T.contMDiff_oneArgument hs)
    · rw [T.linearBracket_of_ne hk]
      funext x a
      simp [FieldBundle.projectField]
  bracket_eq_zero k s hs x a h := by
    rcases eq_or_ne k 1 with rfl | hk
    · exact T.isEllipticComplex.isFieldOperator.apply_eq_zero _ (T.contMDiff_oneArgument hs) a x
        fun y c hc => h _ _ (by simpa [FieldBundle.wordDegree] using hc)
    · simp [T.linearBracket_of_ne hk]
  bracket_reindex k π s _ := by
    rcases eq_or_ne k 1 with rfl | hk
    · obtain rfl : π = 1 := Subsingleton.elim _ _
      refine congrArg _ (funext fun x => funext fun α => ?_)
      simp [reindex, koszulSign_one]
    · simp [T.linearBracket_of_ne hk]
  coderivationSquare_eq_zero m _ hs := T.coderivationSquare_linearBracket m hs
  isEllipticComplex := T.isEllipticComplex
  isSymmetric_pairing := T.isSymmetric_pairingFunctional_linearBracket

/-- **The differential of the linear part** is the derivation of `Q`. -/
theorem ceDifferential_linearTheory {U : Set M} {p : ℤ} {O : Jet T.bundle}
    (hO : IsClassicalObservable U p O) (m : ℕ) :
    T.linearTheory.ceDifferential O m = opDerivationSmooth T.differential (O m) := by
  funext w
  by_cases hw : IsSmoothKernel w
  swap
  · exact (onSmooth_of_not _ hw).trans (if_neg hw).symm
  rw [T.linearTheory.ceDifferential_apply O hw, opDerivationSmooth_apply _ _ hw]
  have hzero : ∀ {a b : ℕ} (h : a + b = m), a ≠ 1 → ∀ π : Equiv.Perm (Fin (a + b)),
      O (1 + b) (T.linearTheory.ceArray h π w) = 0 := fun {a b} h ha π => by
    have e : T.linearTheory.ceArray h π w = 0 := by
      rw [LInfinityTheory.ceArray, show T.linearTheory.bracket a = 0 from T.linearBracket_of_ne ha]
      rfl
    rw [e, (hO.isDistribution _).map_zero]
  obtain rfl | ⟨l, rfl⟩ : m = 0 ∨ ∃ l, m = 1 + l := by
    rcases m with _ | l
    exacts [Or.inl rfl, Or.inr ⟨l, Nat.add_comm l 1⟩]
  · refine (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_).trans
      (by simp [opDerivation])
    have := Finset.mem_antidiagonal.mp p.2
    exact hzero _ (by omega) π
  · rw [Finset.sum_eq_single ⟨(1, l), Finset.mem_antidiagonal.2 rfl⟩ (fun p _ hp => ?_)
      (fun hnot => absurd (Finset.mem_univ _) hnot)]
    · exact T.linearTheory.sum_shuffles_ceArray hO hw
    · obtain ⟨⟨a, b⟩, hab⟩ := p
      refine Finset.sum_eq_zero fun π _ =>
        hzero _ (fun ha : a = 1 => hp (Subtype.ext (Prod.ext ha ?_))) π
      have := Finset.mem_antidiagonal.mp hab
      show b = l
      omega

end ClassicalTheory

end BVTheory
