/-
A symmetric form on the Borel algebra of a quantum loop algebra.
-/
import Canon.Lemmas.FurtherTheory.QuantumAffine.OppositeBorel

/-!
# A form on the Borel algebra

Lusztig's form on the words in the nodes of the affine diagram, rescaled letter by letter, gives a
symmetric form on `U_q(𝔟)`, for which the multiplication is adjoint to the coproduct.

## Main statements

* `FurtherNotions.QuasiRMatrix.exists_borelForm`: the form exists.
* `FurtherNotions.QuasiRMatrix.borelForm_symm`: it is symmetric.
* `FurtherNotions.QuasiRMatrix.borelForm_mul`: the form of a product.
-/

open Module TensorProduct Finsupp
open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop FurtherTheory

namespace FurtherNotions.QuasiRMatrix

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The pairing of tensors, factor by factor. -/
noncomputable def tensorForm {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : A ⊗[ℂ] A →ₗ[ℂ] B ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (TensorProduct.map₂ P P).compr₂ (LinearMap.mul' ℂ ℂ)

/-- The pairing of two pure tensors is the product of the pairings of their factors. -/
@[simp]
theorem tensorForm_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a a' : A) (b b' : B) :
    tensorForm P (a ⊗ₜ a') (b ⊗ₜ b') = P a b * P a' b' := rfl

/-- A form that vanishes on the kernel of a surjection comes from its target. -/
theorem exists_form_of_surjective {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
    [Module ℂ M] (L : V →ₗ[ℂ] M) (hL : Function.Surjective L) (F : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hl : ∀ p p', L p = 0 → F p p' = 0) (hr : ∀ p p', L p' = 0 → F p p' = 0) :
    ∃ B : M →ₗ[ℂ] M →ₗ[ℂ] ℂ, ∀ p p', B (L p) (L p') = F p p' := by
  obtain ⟨S, hS⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  have hS' : ∀ p, L (S (L p) - p) = 0 := fun p => by
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hS (L p)
  refine ⟨F.compl₁₂ S S, fun p p' => ?_⟩
  rw [LinearMap.compl₁₂_apply, ← sub_eq_zero, ← sub_add_sub_cancel _ (F p (S (L p'))),
    ← LinearMap.sub_apply, ← map_sub, ← map_sub, hl _ _ (hS' _), hr _ _ (hS' _), add_zero]

section form

variable {e₀ : borel C q} {f₀ : QuantumLoop C q} (hp : IsNodeZeroPair C q e₀ f₀)

include hp in
/-- The Borel algebra is spanned by the words in the `e_o` times the monomials in the `k_i`. -/
theorem span_words_eq_top (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    Submodule.span ℂ (Set.range fun p : List (Option I) × (I → ℤ) =>
      Words.evalRev (nodeE C q e₀) (single p.1 (1 : ℂ)) * kBorel C q p.2) = ⊤ := by
  refine eq_top_iff.2 fun b _ => ?_
  have hb := borel_le_wordSpan hp hC hq b.2
  have h : wordSpan C q e₀ ≤ (Submodule.span ℂ (Set.range fun p : List (Option I) × (I → ℤ) =>
      Words.evalRev (nodeE C q e₀) (single p.1 (1 : ℂ)) * kBorel C q p.2)).map
        (borel C q).val.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨w, μ⟩, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨(w.reverse, μ), rfl⟩, ?_⟩
    simp only [Words.evalRev_single, List.reverse_reverse, one_smul]
    rfl
  obtain ⟨b', hb', h'⟩ := Submodule.mem_map.1 (SetLike.le_def.1 h hb)
  exact Subtype.ext h' ▸ hb'

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)

include hp hq in
/-- A form on the Borel algebra from the form on the words, scaled by weight. -/
theorem exists_borelForm (s : Multiset (Option I) → ℂ) :
    ∃ B : borel C q →ₗ[ℂ] borel C q →ₗ[ℂ] ℂ, ∀ u μ x ν,
      B (Words.evalRev (nodeE C q e₀) u * kBorel C q μ)
          (Words.evalRev (nodeE C q e₀) x * kBorel C q ν) =
        ((q ^ C.form μ (C.toWeight ν) : ℂˣ) : ℂ) *
          Words.form q (C.affineExtension hC hind) (Words.scale s u) x := by
  classical
  let D := C.affineExtension hC hind
  let L : ((I → ℤ) →₀ (List (Option I) →₀ ℂ)) →ₗ[ℂ] borel C q :=
    Finsupp.lsum ℂ fun ν => (LinearMap.mulRight ℂ (kBorel C q ν)).comp
      (Words.evalRev (nodeE C q e₀))
  let F : ((I → ℤ) →₀ (List (Option I) →₀ ℂ)) →ₗ[ℂ] ((I → ℤ) →₀ (List (Option I) →₀ ℂ)) →ₗ[ℂ] ℂ :=
    Finsupp.lsum ℂ fun μ => LinearMap.flip (Finsupp.lsum ℂ fun ν =>
      ((q ^ C.form μ (C.toWeight ν) : ℂˣ) : ℂ) •
        LinearMap.flip (Words.form q D ∘ₗ Words.scale s))
  have hL1 : ∀ u μ, L (single μ u) = Words.evalRev (nodeE C q e₀) u * kBorel C q μ := fun u μ => by
    simp [L]
  have hF1 : ∀ u μ x ν, F (single μ u) (single ν x) = ((q ^ C.form μ (C.toWeight ν) : ℂˣ) : ℂ) *
      Words.form q D (Words.scale s u) x := fun u μ x ν => by
    simp [F]
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_words_eq_top hp hC hq, Submodule.span_le]
    rintro _ ⟨⟨w, μ⟩, rfl⟩
    exact ⟨single μ (single w 1), hL1 _ _⟩
  have hker : ∀ p, L p = 0 → ∀ μ, p μ ∈ Words.radical q D := by
    intro p hL μ
    by_cases hμ : μ ∈ p.support
    · have h := mem_radical_of_sum_eval_nodeE_eq_zero hC hind hp hq p.support
        (fun ν => Words.rev (p ν)) ?_ hμ
      · simpa using Words.rev_mem_radical q D h
      · rw [← hL, Finsupp.lsum_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp [Words.evalRev_eq_eval_rev]
    · rw [Finsupp.notMem_support_iff.1 hμ]
      exact zero_mem _
  have hl : ∀ p p', L p = 0 → F p p' = 0 := by
    intro p p' h
    have h' := hker p h
    rw [← p.sum_single, ← p'.sum_single, Finsupp.sum, Finsupp.sum]
    simp only [map_sum, LinearMap.sum_apply, hF1]
    refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun μ _ => ?_
    rw [(Words.mem_radical q D).1 (Words.scale_mem_radical q D s (h' _)), mul_zero]
  have hr : ∀ p p', L p' = 0 → F p p' = 0 := by
    intro p p' h
    have h' := hker p' h
    rw [← p.sum_single, ← p'.sum_single, Finsupp.sum, Finsupp.sum]
    simp only [map_sum, LinearMap.sum_apply, hF1]
    refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun μ _ => ?_
    rw [Words.form_symm, (Words.mem_radical q D).1 (h' _), mul_zero]
  obtain ⟨B, hB⟩ := exists_form_of_surjective (V := (I → ℤ) →₀ (List (Option I) →₀ ℂ)) L hsurj F
    hl hr
  exact ⟨B, fun u μ x ν => by rw [← hL1, ← hL1, hB, hF1]⟩

include hp hq hC in
/-- A property of sums, multiples and words times monomials holds on the Borel algebra. -/
theorem borel_induction {p : borel C q → Prop} (hadd : ∀ a b, p a → p b → p (a + b))
    (hsmul : ∀ (c : ℂ) a, p a → p (c • a))
    (hw : ∀ w μ, p (Words.evalRev (nodeE C q e₀) (single w (1 : ℂ)) * kBorel C q μ))
    (b : borel C q) : p b := by
  have hb : b ∈ (⊤ : Submodule ℂ (borel C q)) := trivial
  rw [← span_words_eq_top hp hC hq] at hb
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨w, μ⟩, rfl⟩ := hx; exact hw w μ
  | zero => simpa using hsmul 0 _ (hw [] 0)
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

variable {hC hind} {s : Option I → ℂ} {B : borel C q →ₗ[ℂ] borel C q →ₗ[ℂ] ℂ}
  (hB : ∀ u μ x ν, B (Words.evalRev (nodeE C q e₀) u * kBorel C q μ)
      (Words.evalRev (nodeE C q e₀) x * kBorel C q ν) =
    ((q ^ C.form μ (C.toWeight ν) : ℂˣ) : ℂ) *
      Words.form q (C.affineExtension hC hind) (Words.scale (fun ν => (ν.map s).prod) u) x)
include hp hq hB

/-- The form is symmetric. -/
theorem borelForm_symm (a b : borel C q) : B a b = B b a := by
  refine borel_induction hp hC hq (p := fun a => B a b = B b a)
    (fun a a' h h' => by simp only [map_add, LinearMap.add_apply, h, h'])
    (fun c a h => by simp only [map_smul, LinearMap.smul_apply, h]) (fun w μ => ?_) a
  refine borel_induction hp hC hq (p := fun b => B _ b = B b _)
    (fun a a' h h' => by simp only [map_add, LinearMap.add_apply, h, h'])
    (fun c a h => by simp only [map_smul, LinearMap.smul_apply, h]) (fun w' ν => ?_) b
  rw [hB, hB, C.form_toWeight_comm, Words.scale_single, Words.scale_single]
  by_cases h : (w : Multiset (Option I)) = w'
  · rw [h, Words.form_symm, mul_one, ← Finsupp.smul_single_one w (Multiset.map s w').prod,
      ← Finsupp.smul_single_one w' (Multiset.map s w').prod, map_smul, map_smul,
      LinearMap.smul_apply]
  · rw [Words.form_eq_zero_of_wt_ne q _ (Words.single_mem_wt w _) (Words.single_mem_wt w' _) h,
      Words.form_eq_zero_of_wt_ne q _ (Words.single_mem_wt w' _) (Words.single_mem_wt w _)
        (Ne.symm h)]

/-- The form of a product is the form of the factors with the coproduct. -/
theorem borelForm_mul {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q} (hΔ : IsBorelCoproduct e₀ Δ)
    (a b x : borel C q) : B (a * b) x = tensorForm B (a ⊗ₜ b) (Δ x) := by
  refine borel_induction hp hC hq (p := fun a => B (a * b) x = tensorForm B (a ⊗ₜ b) (Δ x))
    (fun a a' h h' => by simp only [add_mul, add_tmul, map_add, LinearMap.add_apply, h, h'])
    (fun c a h => by
      simp only [smul_mul_assoc, ← smul_tmul', map_smul, LinearMap.smul_apply, h])
    (fun v μ => ?_) a
  refine borel_induction hp hC hq (p := fun b => B (_ * b) x = tensorForm B (_ ⊗ₜ b) (Δ x))
    (fun a a' h h' => by simp only [mul_add, tmul_add, map_add, LinearMap.add_apply, h, h'])
    (fun c a h => by simp only [mul_smul_comm, tmul_smul, map_smul, LinearMap.smul_apply, h])
    (fun v' μ' => ?_) b
  refine borel_induction hp hC hq (p := fun x => B _ x = tensorForm B _ (Δ x))
    (fun a a' h h' => by simp only [map_add, h, h'])
    (fun c a h => by simp only [map_smul, h]) (fun w ν => ?_) x
  have H : IsHopfSetting (C.affineExtension hC hind) e₀ f₀ Δ :=
    ⟨hC, hq, hp, hΔ, affineExtension_pairing_eq hC hind⟩
  let R := nodeLattice H.pairing_eq
  have hform : ∀ (μ : I → ℤ) (w : List (Option I)), C.form μ (C.toWeight (Words.rootSum R w)) =
      (w.map fun o => C.form μ (C.toWeight (nodeRoot C o))).sum := fun μ w => by
    induction w with
    | nil => simp [Words.rootSum, CartanDatum.form, CartanDatum.toWeight]
    | cons o w ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← C.form_add_right, ← C.toWeight_add]
      rfl
  have key : ∀ t : (List (Option I) →₀ ℂ) ⊗[ℂ] (List (Option I) →₀ ℂ),
      tensorForm B ((Words.evalRev (nodeE C q e₀) (single v (1 : ℂ)) * kBorel C q μ) ⊗ₜ
          (Words.evalRev (nodeE C q e₀) (single v' (1 : ℂ)) * kBorel C q μ'))
        (Words.evalPair R (nodeE C q e₀) (kBorel C q) t * (kBorel C q ν ⊗ₜ kBorel C q ν)) =
      ((q ^ (C.form μ (C.toWeight (Words.rootSum R v')) + C.form (μ + μ') (C.toWeight ν)) : ℂˣ) :
          ℂ) * ((v.map s).prod * (v'.map s).prod *
        Words.formPair (q := q) (C := C.affineExtension hC hind) (single v' 1) (single v 1) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
    | tmul a b =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b b' hb hb' => simp only [tmul_add, map_add, add_mul, mul_add, hb, hb']
      | single u c =>
        have hu : (u.reverse.map (nodeE C q e₀)).prod =
            Words.evalRev (nodeE C q e₀) (single u (1 : ℂ)) := by simp
        rw [Words.evalPair_tmul_single, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          mul_assoc, ← kBorel_add, map_smul, tensorForm_tmul, hu, hB, hB, Words.scale_single,
          Words.scale_single, Words.formPair_tmul]
        by_cases huv : (u : Multiset (Option I)) = v'
        · have hsum : Words.rootSum R u = Words.rootSum R v' :=
            ((Multiset.coe_eq_coe.1 huv).map _).sum_eq
          have hs (w : List (Option I)) (x : List (Option I) →₀ ℂ) :
              Words.form q (C.affineExtension hC hind)
                (single w (((w : Multiset (Option I)).map s).prod * 1)) x = (w.map s).prod *
                  Words.form q (C.affineExtension hC hind) x (single w 1) := by
            rw [mul_one, ← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, Words.form_symm]
            simp
          rw [hs, hs, hsum, C.toWeight_add, C.form_add_right, C.form_add_left, ← add_assoc,
            ← Finsupp.smul_single_one u c, map_smul, LinearMap.smul_apply, zpow_add, zpow_add,
            zpow_add]
          simp only [Units.val_mul, smul_eq_mul]
          ring
        · rw [Words.form_eq_zero_of_wt_ne q _ (Words.single_mem_wt v' _) (Words.single_mem_wt u _)
              (Ne.symm huv), Words.form_eq_zero_of_wt_ne q _ (Words.single_mem_wt u _)
              (Words.single_mem_wt v' _) huv]
          simp
  have hmul : Words.evalRev (nodeE C q e₀) (single v (1 : ℂ)) * kBorel C q μ *
      (Words.evalRev (nodeE C q e₀) (single v' (1 : ℂ)) * kBorel C q μ') =
        ((q ^ C.form μ (C.toWeight (Words.rootSum R v')) : ℂˣ) : ℂ) •
          (Words.evalRev (nodeE C q e₀) (single (v' ++ v) (1 : ℂ)) * kBorel C q (μ + μ')) := by
    rw [mul_assoc, ← mul_assoc (kBorel C q μ), Words.evalRev_single, Words.evalRev_single,
      Words.evalRev_single, one_smul, one_smul, one_smul,
      smul_prod_of_commutation (kBorel_mul_nodeE hp) μ v'.reverse, hform, List.reverse_append,
      List.map_append, List.prod_append, kBorel_add, smul_mul_assoc, mul_smul_comm,
      ((List.reverse_perm v').map _).sum_eq]
    simp only [mul_assoc]
  rw [H.coproduct_evalRev_mul, key, hmul, map_smul, LinearMap.smul_apply, hB,
    ← Words.form_concat, Words.scale_single, mul_one,
    ← Finsupp.smul_single_one (v' ++ v)
      (((v' ++ v : List (Option I)) : Multiset (Option I)).map s).prod,
    map_smul, LinearMap.smul_apply, Words.form_symm, zpow_add, Units.val_mul]
  simp only [Words.prependL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, smul_eq_mul,
    Multiset.map_coe, Multiset.prod_coe, List.map_append, List.prod_append]
  ring

end form

end FurtherNotions.QuasiRMatrix
