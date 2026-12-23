/-
The existence of ghost vacua.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Charge
import Canon.Lemmas.FurtherNotions.Ghost.Contraction

/-!
# Existence of ghost vacua

The tuples of expansions of functions on a pointed curve meet the power series in the combinations
of finitely many tuples `χ`, the locally constant functions, and up to both every tuple is a
combination of finitely many polar parts `p`, by its residues against power series `ω`, the
holomorphic one-forms.  Then a linear form on the Fock space vanishes on the images of these
functions, and on those of all one-forms orthogonal to them, and is one at the vector with the zero
modes of all `p` and `χ`.

## Main definitions

* `FurtherNotions.Ghost.IsCurveData`: what is used of the functions and one-forms.
* `FurtherNotions.Ghost.zeroModes`: the vector with the zero modes.

## Main results

* `FurtherNotions.Ghost.IsCurveData.exists_form`: the linear form.
-/

noncomputable section

open FarTopology.ConformalBlocks.Connection (monomialAt residueSum)
open CFT.InsertionData (powerTuples monomialTuples)

namespace FurtherNotions.Ghost

variable {ι : Type*} [Fintype ι]

/-- The functions `E` at the points, with polar parts `p` dual to the one-forms `ω` and locally
constant functions `χ`, one for each of the points `q`. -/
structure IsCurveData (E : Submodule ℂ (ι → LaurentSeries ℂ)) {g h : ℕ}
    (p ω : Fin g → ι → LaurentSeries ℂ) (χ : Fin h → ι → LaurentSeries ℂ) (q : Fin h → ι) :
    Prop where
  polarPart_eq : ∀ i, polarPart (p i) = p i
  form_mem : ∀ j, ω j ∈ powerTuples ι
  residue_form : ∀ j, ∀ f ∈ E, residueSum f (ω j) = 0
  dual : ∀ i j, residueSum (p i) (ω j) = if i = j then 1 else 0
  reduction : ∀ y, y - ∑ i, residueSum y (ω i) • p i ∈ E ⊔ powerTuples ι
  constant_mem : ∀ k, χ k ∈ E ⊓ powerTuples ι
  le_span : E ⊓ powerTuples ι ≤ Submodule.span ℂ (Set.range χ)
  coeff_constant : ∀ k j, (χ k (q j)).coeff 0 = if k = j then 1 else 0

/-- The vector with the zero modes of the polar parts `p` and of the points `q`. -/
def zeroModes {g h : ℕ} (p : Fin g → ι → LaurentSeries ℂ) (q : Fin h → ι) : Fock ι :=
  (List.ofFn fun i => functionMode (p i)).prod
    ((List.ofFn fun k => cMode (q k) 0).prod (vacuum ι))

variable {E : Submodule ℂ (ι → LaurentSeries ℂ)} {g h : ℕ}
  {p ω : Fin g → ι → LaurentSeries ℂ} {χ : Fin h → ι → LaurentSeries ℂ} {q : Fin h → ι}

/-- A generalised inverse of a linear map of vector spaces. -/
theorem exists_comp_comp_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (T : V →ₗ[ℂ] W) : ∃ S : W →ₗ[ℂ] V, ∀ v, T (S (T v)) = T v := by
  obtain ⟨S, hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨S', hS'⟩ := S.exists_extend
  refine ⟨S', fun v => ?_⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hS (T.rangeRestrict v))
  have h' := LinearMap.congr_fun hS' (T.rangeRestrict v)
  change S' (T v) = S (T.rangeRestrict v) at h'
  rw [h']
  exact h

/-- Two tuples of polar parts have no residues. -/
theorem residueSum_polarPart_polarPart (f w : ι → LaurentSeries ℂ) :
    residueSum (polarPart f) (polarPart w) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_polarPart, coeff_polarPart]
  split_ifs
  · omega
  all_goals simp

/-- A map which takes operators to products with vectors takes their product to that of the
vectors. -/
theorem map_ofFn_prod {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    {Ψ : V →ₗ[ℂ] ExteriorAlgebra ℂ M} {n : ℕ} {A : Fin n → Module.End ℂ V} {y : Fin n → M}
    (h : ∀ i v, Ψ (A i v) = ExteriorAlgebra.ι ℂ (y i) * Ψ v) (v : V) :
    Ψ ((List.ofFn A).prod v) = ((List.ofFn y).map (ExteriorAlgebra.ι ℂ)).prod * Ψ v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.map_cons, List.prod_cons,
      Module.End.mul_apply, h, ih fun i => h _, mul_assoc]

namespace IsCurveData

/-- A linear choice of functions with given polar parts, zero at the dual polar parts. -/
theorem exists_section (h : IsCurveData E p ω χ q) :
    ∃ σ : (ι → LaurentSeries ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ, (∀ y, σ y ∈ E) ∧
      (∀ y ∈ powerTuples ι, σ y = 0) ∧ (∀ f ∈ E, σ f - f ∈ powerTuples ι) ∧ ∀ i, σ (p i) = 0 := by
  set T : E →ₗ[ℂ] (ι → LaurentSeries ℂ) ⧸ powerTuples ι := (powerTuples ι).mkQ.comp E.subtype
  obtain ⟨S, hS⟩ := exists_comp_comp_eq (V := E) (W := (ι → LaurentSeries ℂ) ⧸ powerTuples ι) T
  set r : (ι → LaurentSeries ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ :=
    LinearMap.id - ∑ i, (residueSum.flip (ω i)).smulRight (p i)
  have hr : ∀ y, r y = y - ∑ i, residueSum y (ω i) • p i := fun y => by simp [r]
  refine ⟨E.subtype ∘ₗ S ∘ₗ (powerTuples ι).mkQ ∘ₗ r, fun y => (S _).2, fun y hy => ?_,
    fun f hf => ?_, fun i => ?_⟩
  · have h0 : r y = y := by
      rw [hr, Finset.sum_eq_zero fun i _ => by
        rw [FarTopology.ConformalBlocks.Connection.residueSum_eq_zero_of_mem hy (h.form_mem i)]
        exact zero_smul ℂ (p i), sub_zero]
    change (S ((powerTuples ι).mkQ (r y)) : ι → LaurentSeries ℂ) = 0
    rw [h0, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero]
    rfl
  · have h0 : r f = f := by
      rw [hr, Finset.sum_eq_zero fun i _ => by
        rw [h.residue_form i f hf]
        exact zero_smul ℂ (p i), sub_zero]
    change (S ((powerTuples ι).mkQ (r f)) : ι → LaurentSeries ℂ) - f ∈ _
    rw [h0]
    exact (Submodule.Quotient.eq _).1 (hS ⟨f, hf⟩)
  · have h0 : r (p i) = 0 := by
      rw [hr, Finset.sum_eq_single i (fun j _ hj => by
        rw [h.dual, if_neg hj.symm]
        exact zero_smul ℂ (p j)) (by simp), h.dual, if_pos rfl]
      exact sub_eq_zero.2 (one_smul ℂ (p i)).symm
    change (S ((powerTuples ι).mkQ (r (p i))) : ι → LaurentSeries ℂ) = 0
    rw [h0, map_zero, map_zero]
    rfl

/-- **The existence of ghost vacua.** -/
theorem exists_form (H : IsCurveData E p ω χ q) : ∃ e : Module.Dual ℂ (Fock ι),
    (∀ f ∈ E, ∀ v, e (functionMode f v) = 0) ∧
      (∀ w, (∀ f ∈ E, residueSum f w = 0) → ∀ v, e (formMode w v) = 0) ∧
        e (zeroModes p q) = 1 := by
  classical
  obtain ⟨σ, hσE, hσ0, hσ, hσp⟩ := H.exists_section
  let K := ι → LaurentSeries ℂ
  let reg : K →ₗ[ℂ] K := LinearMap.id - polarPart
  have hreg : ∀ y, reg y ∈ powerTuples ι := sub_polarPart_mem
  have hsplit : ∀ f w : K, residueSum f w =
      residueSum (reg f) (polarPart w) + residueSum (reg w) (polarPart f) := fun f w => by
    have hf : f = reg f + polarPart f := (sub_add_cancel f (polarPart f)).symm
    have hw : w = reg w + polarPart w := (sub_add_cancel w (polarPart w)).symm
    conv_lhs => rw [hf, hw]
    simp only [map_add, LinearMap.add_apply]
    rw [FarTopology.ConformalBlocks.Connection.residueSum_eq_zero_of_mem (hreg f) (hreg w),
      residueSum_polarPart_polarPart, add_zero, zero_add, residueSum_comm (polarPart f), add_comm]
  let F : K →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (K × K)) := wedgeContract ∘ₗ
    (LinearMap.inl ℂ K K ∘ₗ polarPart).prod ((LinearMap.snd ℂ K K).dualMap ∘ₗ residueSum ∘ₗ reg)
  let G : K →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (K × K)) := wedgeContract ∘ₗ
    (LinearMap.inr ℂ K K ∘ₗ polarPart).prod ((LinearMap.fst ℂ K K).dualMap ∘ₗ residueSum ∘ₗ reg)
  obtain ⟨Ψ, hΨ0, hΨb, hΨc⟩ := exists_fockMap (F := F) (G := G) (v₀ := 1)
    (fun f g => (wedgeContract_mul_add _ _ _ _).trans (by
      change (residueSum (reg f) 0 + residueSum (reg g) 0) • (1 : Module.End ℂ _) = 0
      rw [map_zero, map_zero, add_zero, zero_smul]))
    (fun f g => (wedgeContract_mul_add _ _ _ _).trans (by
      change (residueSum (reg f) 0 + residueSum (reg g) 0) • (1 : Module.End ℂ _) = 0
      rw [map_zero, map_zero, add_zero, zero_smul]))
    (fun f w => (wedgeContract_mul_add _ _ _ _).trans (by
      rw [hsplit]
      rfl))
    (fun f hf => by
      change ExteriorAlgebra.ι ℂ ((polarPart f, 0) : K × K) * 1 +
        CliffordAlgebra.contractLeft _ 1 = 0
      rw [polarPart_eq_zero hf, Prod.mk_zero_zero, map_zero, zero_mul, zero_add]
      exact CliffordAlgebra.contractLeft_one _ _)
    (fun f hf => by
      change ExteriorAlgebra.ι ℂ ((0, polarPart f) : K × K) * 1 +
        CliffordAlgebra.contractLeft _ 1 = 0
      rw [polarPart_eq_zero hf, Prod.mk_zero_zero, map_zero, zero_mul, zero_add]
      exact CliffordAlgebra.contractLeft_one _ _)
  let β : LinearMap.BilinForm ℂ (K × K) :=
    (residueSum ∘ₗ reg ∘ₗ σ).compl₁₂ (LinearMap.fst ℂ K K) (LinearMap.snd ℂ K K)
  have hB : (β - β.flip).IsAlt := fun m => by
    change β m m - β m m = 0
    exact sub_self _
  let d : Fin (g + h) → Module.Dual ℂ (K × K) :=
    Fin.append (fun j => residueSum (ω j) ∘ₗ LinearMap.fst ℂ K K)
      fun k => residueSum (χ k) ∘ₗ LinearMap.snd ℂ K K
  let y : Fin (g + h) → K × K :=
    Fin.append (fun i => (p i, 0)) fun k => (0, monomialAt (q k) (-1))
  have hdl : ∀ j, d j ∈ Submodule.span ℂ {d' | d' ∈ (List.ofFn d).reverse} := fun j =>
    Submodule.subset_span (List.mem_reverse.2 ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩))
  have hl : ∀ m : K × K, (∀ j, residueSum (ω j) m.1 = 0) → (∀ k, residueSum (χ k) m.2 = 0) →
      ∀ d' ∈ (List.ofFn d).reverse, d' m = 0 := fun m h1 h2 d' hd' => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_reverse.1 hd')
    refine Fin.addCases (fun j => ?_) (fun k => ?_) j
    · simp only [d, Fin.append_left]
      exact h1 j
    · simp only [d, Fin.append_right]
      exact h2 k
  refine ⟨zeroModeForm hB (List.ofFn d).reverse ∘ₗ Ψ, fun f hf v => ?_, fun w hw v => ?_, ?_⟩
  · change zeroModeForm hB _ (Ψ (functionMode f v)) = 0
    rw [hΨb]
    refine zeroModeForm_wedgeContract hB (hl _ (fun j => ?_) fun k => map_zero _) ?_ _
    · have h0 := H.residue_form j f hf
      rw [hsplit, polarPart_eq_zero (H.form_mem j), map_zero, zero_add] at h0
      change residueSum (ω j) (polarPart f) = 0
      rw [← h0]
      change _ = residueSum (ω j - polarPart (ω j)) (polarPart f)
      rw [polarPart_eq_zero (H.form_mem j), sub_zero]
    · have h0 : f - σ f ∈ Submodule.span ℂ (Set.range χ) := H.le_span
        ⟨E.sub_mem hf (hσE f), by rw [← neg_sub]; exact Submodule.neg_mem _ (hσ f hf)⟩
      have h1 := Submodule.mem_map_of_mem (f := (LinearMap.snd ℂ K K).dualMap ∘ₗ residueSum) h0
      have h2 := (Submodule.map_span_le _ _ (Submodule.span ℂ {d' | d' ∈ (List.ofFn d).reverse})).2
        (by
          rintro _ ⟨k, rfl⟩
          have h := hdl (Fin.natAdd g k)
          simp only [d, Fin.append_right] at h
          exact h) h1
      have h3 : σ (polarPart f) = σ f := by
        have h := hσ0 _ (sub_polarPart_mem f)
        rwa [map_sub, sub_eq_zero, eq_comm] at h
      have h4 : reg f - reg (σ f) = f - σ f := by
        have h := polarPart_eq_zero (hσ f hf)
        rw [map_sub, sub_eq_zero] at h
        change f - polarPart f - (σ f - polarPart (σ f)) = f - σ f
        rw [h]
        abel
      convert h2 using 1
      refine LinearMap.ext fun m => ?_
      change residueSum (reg f) m.2 - (residueSum (reg (σ (polarPart f))) m.2 -
        residueSum (reg (σ m.1)) 0) = residueSum (f - σ f) m.2
      rw [map_zero, sub_zero, h3, ← h4]
      exact (LinearMap.congr_fun (map_sub residueSum (reg f) (reg (σ f))) m.2).symm
  · change zeroModeForm hB _ (Ψ (formMode w v)) = 0
    rw [hΨc]
    refine zeroModeForm_wedgeContract hB (hl _ (fun j => map_zero _) fun k => ?_) ?_ _
    · have h0 := hw (χ k) (H.constant_mem k).1
      rw [hsplit, polarPart_eq_zero (H.constant_mem k).2, map_zero, add_zero] at h0
      change residueSum (χ k) (polarPart w) = 0
      rw [← h0]
      change _ = residueSum (χ k - polarPart (χ k)) (polarPart w)
      rw [polarPart_eq_zero (H.constant_mem k).2, sub_zero]
    · let lam : K →ₗ[ℂ] ℂ := residueSum (reg w) + residueSum.flip (polarPart w) ∘ₗ reg ∘ₗ σ
      have hlam : ∀ y, lam y = residueSum (reg w) y + residueSum (reg (σ y)) (polarPart w) :=
        fun y => rfl
      have h0 : E ⊔ powerTuples ι ≤ LinearMap.ker lam := by
        refine sup_le (fun f hf => ?_) fun f hf => ?_
        · have h1 := hw (σ f) (hσE f)
          have h2 := polarPart_eq_zero (hσ f hf)
          rw [map_sub, sub_eq_zero] at h2
          have h3 : residueSum (reg w) f = residueSum (reg w) (polarPart f) := by
            have h := FarTopology.ConformalBlocks.Connection.residueSum_eq_zero_of_mem (hreg w)
              (sub_polarPart_mem f)
            rwa [map_sub, sub_eq_zero] at h
          rw [hsplit, h2] at h1
          rw [LinearMap.mem_ker, hlam, h3, add_comm, h1]
        · rw [LinearMap.mem_ker, hlam, hσ0 f hf, map_zero, map_zero, LinearMap.zero_apply, add_zero,
            FarTopology.ConformalBlocks.Connection.residueSum_eq_zero_of_mem (hreg w) hf]
      have h1 : ∀ y, lam y = ∑ j, lam (p j) * residueSum (ω j) y := fun y => by
        have h := LinearMap.mem_ker.1 (h0 (H.reduction y))
        rw [map_sub, sub_eq_zero, map_sum] at h
        rw [h]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm, residueSum_comm]
      have h2 : (LinearMap.fst ℂ K K).dualMap (residueSum (reg w)) -
          (β - β.flip) (0, polarPart w) = ∑ j, lam (p j) • d (Fin.castAdd h j) := by
        refine LinearMap.ext fun m => ?_
        change residueSum (reg w) m.1 - (residueSum (reg (σ 0)) m.2 -
          residueSum (reg (σ m.1)) (polarPart w)) = _
        rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, zero_sub, sub_neg_eq_add, ← hlam,
          h1, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by simp only [d, Fin.append_left]; rfl
      have h3 := Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) =>
        Submodule.smul_mem _ (lam (p j)) (hdl (Fin.castAdd h j))
      rw [← h2] at h3
      exact h3
  · have hy : ∀ j, σ (y j).1 = 0 := fun j => by
      refine Fin.addCases (fun i => ?_) (fun k => ?_) j
      · simp only [y, Fin.append_left]
        exact hσp i
      · simp only [y, Fin.append_right]
        exact map_zero σ
    have hβ : ∀ i j, β (y i) (y j) = 0 := fun i j => by
      change residueSum (reg (σ (y i).1)) (y j).2 = 0
      rw [hy, map_zero, map_zero, LinearMap.zero_apply]
    have h0 := zeroModeForm_prod hB y d (fun i j => ?_) fun i j => by
      change β (y i) (y j) - β (y j) (y i) = 0
      rw [hβ, hβ, sub_zero]
    · rw [← h0]
      change zeroModeForm hB _ (Ψ (zeroModes p q)) = _
      congr 1
      rw [zeroModes, map_ofFn_prod (y := fun i => ((p i, 0) : K × K)),
        map_ofFn_prod (y := fun k => ((0, monomialAt (q k) (-1)) : K × K)), hΨ0, mul_one,
        List.ofFn_fin_append, List.map_append, List.prod_append]
      · intro k v
        have hw : polarPart (monomialAt (q k) (-1)) = monomialAt (q k) (-1) := by
          funext i
          ext n
          rw [coeff_polarPart, monomialAt]
          rcases eq_or_ne i (q k) with rfl | hi
          · rw [Pi.single_eq_same, HahnSeries.coeff_single]
            by_cases hn : n = -1
            · rw [if_pos hn, if_pos (by omega)]
            · rw [if_neg hn, ite_self]
          · simp [hi]
        have h1 := hΨc (monomialAt (q k) (-1)) v
        rw [formMode_monomialAt, neg_add_cancel] at h1
        rw [h1]
        change ExteriorAlgebra.ι ℂ ((0, polarPart (monomialAt (q k) (-1))) : K × K) * Ψ v +
          CliffordAlgebra.contractLeft ((LinearMap.fst ℂ K K).dualMap (residueSum
            (monomialAt (q k) (-1) - polarPart (monomialAt (q k) (-1))))) (Ψ v) = _
        rw [hw, sub_self, map_zero, map_zero, map_zero, LinearMap.zero_apply, add_zero]
      · intro i v
        rw [hΨb]
        change ExteriorAlgebra.ι ℂ ((polarPart (p i), 0) : K × K) * Ψ v +
          CliffordAlgebra.contractLeft ((LinearMap.snd ℂ K K).dualMap (residueSum
            (p i - polarPart (p i)))) (Ψ v) = _
        rw [H.polarPart_eq, sub_self, map_zero, map_zero, map_zero, LinearMap.zero_apply, add_zero]
    · refine Fin.addCases (fun a => ?_) (fun k => ?_) i <;>
        refine Fin.addCases (fun b => ?_) (fun k' => ?_) j
      · simp only [d, y, Fin.append_left]
        change residueSum (ω a) (p b) = _
        rw [residueSum_comm, H.dual]
        simp [eq_comm]
      · simp only [d, y, Fin.append_left, Fin.append_right]
        change residueSum (ω a) 0 = _
        rw [map_zero, if_neg fun he => absurd (congrArg Fin.val he) (by
          rw [Fin.val_castAdd, Fin.val_natAdd]
          omega)]
      · simp only [d, y, Fin.append_left, Fin.append_right]
        change residueSum (χ k) 0 = _
        rw [map_zero, if_neg fun he => absurd (congrArg Fin.val he) (by
          rw [Fin.val_castAdd, Fin.val_natAdd]
          omega)]
      · simp only [d, y, Fin.append_right]
        change residueSum (χ k) (monomialAt (q k') (-1)) = _
        rw [residueSum_comm, FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, sub_self,
          H.coeff_constant]
        simp

end IsCurveData

end FurtherNotions.Ghost
