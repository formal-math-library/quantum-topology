/-
The modified 6j-symbols of the quantum group of `sl(2)` at the sixth root of unity.
-/
import Canon.Lemmas.ComplementaryLemmas.SimpleFamily
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.RecouplingTetrahedron
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Splits

/-!
# Modified 6j-symbols of the modules `V_α` at `r = 3`

Let `q = exp (π i / 3)` and let `d` be the modified dimension with
`d(V_α) = 1 / ({α - 1} {α - 2})` for `α ∉ ℤ`
(`QuantumGroup.SemiRestricted.WeightRep.exists_isRelativeSpherical_three`). The tetrahedron with the
colours `V_i, …, V_n` has standard vectors at its vertices
(`QuantumGroup.SemiRestricted.WeightRep.IsStandard`): the standard embeddings
`V_m ⟶ V_k ⊗ V_l` and `V_k ⟶ V_i ⊗ V_j`, and the vectors dual to the standard embeddings
`V_n ⟶ V_j ⊗ V_l` and `V_m ⟶ V_i ⊗ V_n`. At them the modified 6j-symbol is

* `{n+1} {n+2}` for `k = i + j + 2`, `l = n - j - 2`, `m = n + i + 2`;
* `{j+2} {n+1}` for `k = i + j`, `l = n - j - 2`, `m = n + i`;
* `{i+2} {n+2}` for `k = i + j`, `l = n - j`, `m = n + i + 2`;
* `-(q^(i+j-n) + q^(i-j+n) + q^(i+j+n) + q^(-i-j+n) + q^(-i+j-n) + q^(-i-j-n))` for `k = i + j`,
  `l = n - j`, `m = n + i`.
-/

open CategoryTheory MonoidalCategory TensorProduct RelativeModular PivotalCategoryB
open TetrahedralLabelling CGP

namespace QuantumGroup.SemiRestricted.WeightRep

/-- The vectors `x` at the vertices of the tetrahedron with the colours `V_i, …, V_n` are the
standard ones: two are standard embeddings, and two are dual to standard embeddings for the pairing
`d(V)⟨s ≫ g⟩` of the vertices given by the theta graph. -/
structure IsStandard (d : WeightRep 3 → ℂ) (i j k l m n : ℂ)
    (x : ∀ τ, (recoupling (typical 3 i) (typical 3 j) (typical 3 k) (typical 3 l) (typical 3 m)
      (typical 3 n)).multiplicitySpace τ) : Prop where
  /-- The vectors at a vertex correspond under the cyclic isomorphisms. -/
  isSymmetrized : IsSymmetrized _ x
  /-- The embedding of `V_m` into `V_k ⊗ V_l`. -/
  frame_zero : ∃ s : typical 3 m ⟶ typical 3 k ⊗ typical 3 l,
    s.hom.1 (vec m 0) = standardVec k l m ∧
      x (frame 0) = Pivotal.ofSplit ((typical 3 m)ᘁ : WeightRep 3) s
  /-- The embedding of `V_k` into `V_i ⊗ V_j`. -/
  frame_one : ∃ s : typical 3 k ⟶ typical 3 i ⊗ typical 3 j,
    s.hom.1 (vec k 0) = standardVec i j k ∧
      x (frame 1) = Pivotal.ofSplit ((typical 3 k)ᘁ : WeightRep 3) s
  /-- The dual of the embedding of `V_m` into `V_i ⊗ V_n`. -/
  frame_two : ∃ (s : typical 3 m ⟶ typical 3 i ⊗ typical 3 n)
    (g : typical 3 i ⊗ typical 3 n ⟶ typical 3 m), s.hom.1 (vec m 0) = standardVec i n m ∧
      d (typical 3 m) • (s ≫ g) = 𝟙 _ ∧ x (frame 2) =
        Pivotal.ofJoin ((typical 3 i)ᘁ : WeightRep 3) ((typical 3 n)ᘁ : WeightRep 3) g
  /-- The dual of the embedding of `V_n` into `V_j ⊗ V_l`. -/
  frame_three : ∃ (s : typical 3 n ⟶ typical 3 j ⊗ typical 3 l)
    (g : typical 3 j ⊗ typical 3 l ⟶ typical 3 n), s.hom.1 (vec n 0) = standardVec j l n ∧
      d (typical 3 n) • (s ≫ g) = 𝟙 _ ∧ x (frame 3 * turn * turn) =
        Pivotal.ofJoin ((typical 3 j)ᘁ : WeightRep 3) ((typical 3 l)ᘁ : WeightRep 3) g

variable {d : WeightRep 3 → ℂ} {i j k l m n : ℂ}

variable {I₀ : ObjectProperty (WeightRep 3)}

/-- The modified 6j-symbol at standard vectors is the factor of the recoupling. -/
theorem IsStandard.modifiedSixJ_eq {x} (hx : IsStandard d i j k l m n x) (hI : I₀ (typical 3 m))
    (hm : ∀ z : ℤ, m ≠ z) {v : ℂ}
    (h : ∀ (s₁ : typical 3 m ⟶ typical 3 k ⊗ typical 3 l)
      (s₂ : typical 3 k ⟶ typical 3 i ⊗ typical 3 j) (g : typical 3 j ⊗ typical 3 l ⟶ typical 3 n)
      (s₄ : typical 3 m ⟶ typical 3 i ⊗ typical 3 n), s₁.hom.1 (vec m 0) = standardVec k l m →
      s₂.hom.1 (vec k 0) = standardVec i j k →
      d (typical 3 n) • g.hom.1 (standardVec j l n) = vec n 0 →
      s₄.hom.1 (vec m 0) = standardVec i n m →
      s₁ ≫ s₂ ▷ typical 3 l ≫ (α_ _ _ _).hom ≫ typical 3 i ◁ g = v • s₄) :
    (recoupling (typical 3 i) (typical 3 j) (typical 3 k) (typical 3 l) (typical 3 m)
      (typical 3 n)).modifiedSixJ ℂ I₀ d x = v := by
  obtain ⟨s₁, h₁, e₀⟩ := hx.frame_zero
  obtain ⟨s₂, h₂, e₁⟩ := hx.frame_one
  obtain ⟨s₄, g₄, h₄, hg₄, e₂⟩ := hx.frame_two
  obtain ⟨s₃, g₃, h₃, hg₃, e₃⟩ := hx.frame_three
  rw [hx.isSymmetrized.modifiedSixJ_recoupling s₁ s₂ g₃ g₄ e₀ e₁ e₂ e₃ hI]
  have hg : d (typical 3 n) • g₃.hom.1 (standardVec j l n) = vec n 0 := by
    rw [← h₃]
    exact congrArg (fun f : typical 3 n ⟶ typical 3 n => f.hom.1 (vec n 0)) hg₃
  have hc : s₁ ≫ s₂ ▷ typical 3 l ≫ (α_ _ _ _).hom ≫ typical 3 i ◁ g₃ ≫ g₄ = v • (s₄ ≫ g₄) := by
    have := congrArg (· ≫ g₄) (h s₁ s₂ g₃ s₄ h₁ h₂ hg h₄)
    simpa only [Category.assoc, Linear.smul_comp] using this
  have hid := (isSimple_typical (r := 3) (by norm_num) hm).id_ne_zero
  have hd : d (typical 3 m) ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hg₄
    exact hid hg₄.symm
  have hs : s₄ ≫ g₄ = (d (typical 3 m))⁻¹ • 𝟙 _ := by
    rw [← hg₄, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [hc, hs, smul_smul, TensorCat.endScalar_smul_id ℂ hid, mul_left_comm, mul_inv_cancel₀ hd,
    mul_one]

/-- `{c - 1} = -{c + 2}`. -/
theorem qBrace_sub_one (c : ℂ) : qBrace 3 (c - 1) = -qBrace 3 (c + 2) := by
  rw [eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero, ← qBrace_add_cast_self _ three_ne_zero]
  congr 1
  push_cast
  ring

/-- `{c - 2} = -{c + 1}`. -/
theorem qBrace_sub_two (c : ℂ) : qBrace 3 (c - 2) = -qBrace 3 (c + 1) := by
  rw [show c - 2 = c - 1 - 1 by ring, qBrace_sub_one]
  congr 2
  ring

/-- The value of the dual of a standard embedding at the standard vector. -/
theorem eq_smul_vec_zero (hn : ∀ z : ℤ, n ≠ z)
    (hd : d (typical 3 n) = (qBrace 3 (n - 1) * qBrace 3 (n - 2))⁻¹) {u : (typical 3 n).obj.V}
    (hu : d (typical 3 n) • u = vec n 0) :
    u = (qBrace 3 (n + 1) * qBrace 3 (n + 2)) • vec n 0 := by
  have h1 : qBrace 3 (n + 1) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero hn 1
  have h2 : qBrace 3 (n + 2) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero hn 2
  rw [← hu, hd, qBrace_sub_one, qBrace_sub_two, neg_mul_neg, mul_comm (qBrace 3 (n + 2)),
    smul_smul, mul_inv_cancel₀ (mul_ne_zero h1 h2), one_smul]

/-- **The modified 6j-symbol of the highest components.** -/
theorem IsStandard.modifiedSixJ_top {x} (hx : IsStandard d i j k l m n x) (hI : I₀ (typical 3 m))
    (hm : ∀ z : ℤ, m ≠ z) (hn : ∀ z : ℤ, n ≠ z)
    (hd : d (typical 3 n) = (qBrace 3 (n - 1) * qBrace 3 (n - 2))⁻¹) (hijk : k = i + j + 2)
    (hjln : l = n - j - 2) (hinm : m = n + i + 2) :
    (recoupling (typical 3 i) (typical 3 j) (typical 3 k) (typical 3 l) (typical 3 m)
      (typical 3 n)).modifiedSixJ ℂ I₀ d x = qBrace 3 (n + 1) * qBrace 3 (n + 2) := by
  have hn' : n = j + l + 2 := by rw [hjln]; ring
  refine hx.modifiedSixJ_eq hI hm fun s₁ s₂ g s₄ h₁ h₂ hg h₄ =>
    recouple_top s₁ s₂ g s₄ (h₁.trans (standardVec_top ?_)) (h₂.trans (standardVec_top hijk)) ?_
      (h₄.trans (standardVec_top ?_))
  · rw [hinm, hijk, hjln]; ring
  · rw [← standardVec_top hn']
    exact eq_smul_vec_zero hn hd hg
  · rw [hinm]; ring

/-- **The modified 6j-symbol of two highest and two middle components.** -/
theorem IsStandard.modifiedSixJ_mid_top {x} (hx : IsStandard d i j k l m n x)
    (hI : I₀ (typical 3 m)) (hm : ∀ z : ℤ, m ≠ z) (hn : ∀ z : ℤ, n ≠ z)
    (hd : d (typical 3 n) = (qBrace 3 (n - 1) * qBrace 3 (n - 2))⁻¹) (hijk : k = i + j)
    (hjln : l = n - j - 2) (hinm : m = n + i) :
    (recoupling (typical 3 i) (typical 3 j) (typical 3 k) (typical 3 l) (typical 3 m)
      (typical 3 n)).modifiedSixJ ℂ I₀ d x = qBrace 3 (j + 2) * qBrace 3 (n + 1) := by
  have hn' : n = j + l + 2 := by rw [hjln]; ring
  refine hx.modifiedSixJ_eq hI hm fun s₁ s₂ g s₄ h₁ h₂ hg h₄ =>
    recouple_mid_top hn' (by exact_mod_cast qBrace_add_ne_zero hn 2) s₁ s₂ g s₄
      (h₁.trans (standardVec_top ?_)) (h₂.trans (standardVec_mid hijk)) ?_
      (h₄.trans (standardVec_mid ?_))
  · rw [hinm, hijk, hjln]; ring
  · rw [← standardVec_top hn']
    exact eq_smul_vec_zero hn hd hg
  · rw [hinm, add_comm]

/-- **The modified 6j-symbol of two middle and two highest components.** -/
theorem IsStandard.modifiedSixJ_top_mid {x} (hx : IsStandard d i j k l m n x)
    (hI : I₀ (typical 3 m)) (hm : ∀ z : ℤ, m ≠ z) (hn : ∀ z : ℤ, n ≠ z)
    (hd : d (typical 3 n) = (qBrace 3 (n - 1) * qBrace 3 (n - 2))⁻¹) (hijk : k = i + j)
    (hjln : l = n - j) (hinm : m = n + i + 2) :
    (recoupling (typical 3 i) (typical 3 j) (typical 3 k) (typical 3 l) (typical 3 m)
      (typical 3 n)).modifiedSixJ ℂ I₀ d x = qBrace 3 (i + 2) * qBrace 3 (n + 2) := by
  have hn' : n = j + l := by rw [hjln]; ring
  refine hx.modifiedSixJ_eq hI hm fun s₁ s₂ g s₄ h₁ h₂ hg h₄ =>
    recouple_top_mid hn' (by exact_mod_cast qBrace_add_ne_zero hn 1) s₁ s₂ g s₄
      (h₁.trans (standardVec_top ?_)) (h₂.trans (standardVec_mid hijk)) ?_
      (h₄.trans (standardVec_top ?_))
  · rw [hinm, hijk, hjln]; ring
  · rw [← standardVec_mid hn']
    exact eq_smul_vec_zero hn hd hg
  · rw [hinm]; ring

/-- **The modified 6j-symbol of the middle components.** -/
theorem IsStandard.modifiedSixJ_mid {x} (hx : IsStandard d i j k l m n x) (hI : I₀ (typical 3 m))
    (hm : ∀ z : ℤ, m ≠ z) (hn : ∀ z : ℤ, n ≠ z)
    (hd : d (typical 3 n) = (qBrace 3 (n - 1) * qBrace 3 (n - 2))⁻¹) (hijk : k = i + j)
    (hjln : l = n - j) (hinm : m = n + i) :
    (recoupling (typical 3 i) (typical 3 j) (typical 3 k) (typical 3 l) (typical 3 m)
      (typical 3 n)).modifiedSixJ ℂ I₀ d x =
        -(qPow 3 (i + j - n) + qPow 3 (i - j + n) + qPow 3 (i + j + n) + qPow 3 (-(i + j - n)) +
          qPow 3 (-(i - j + n)) + qPow 3 (-(i + j + n))) := by
  have hn' : n = j + l := by rw [hjln]; ring
  refine hx.modifiedSixJ_eq hI hm fun s₁ s₂ g s₄ h₁ h₂ hg h₄ =>
    recouple_mid hijk hn' (by exact_mod_cast qBrace_add_ne_zero hn 1)
      (by exact_mod_cast qBrace_add_ne_zero hn 2) s₁ s₂ g s₄ (h₁.trans (standardVec_mid ?_))
      (h₂.trans (standardVec_mid hijk)) ?_ (h₄.trans (standardVec_mid ?_))
  · rw [hinm, hijk, hjln]; ring
  · rw [← standardVec_mid hn']
    exact eq_smul_vec_zero hn hd hg
  · rw [hinm, add_comm]

/-- The weight modules are a relative spherical category with `d(V_c) = 1 / ({c - 1} {c - 2})`. -/
theorem exists_isRelativeSpherical_three : ∃ d : WeightRep 3 → ℂ,
    IsAmbidextrousSpherical ℂ (hasDegree 3)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) d ∧
      ∀ c : ℂ, (∀ z : ℤ, c ≠ z) → d (typical 3 c) = (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹ := by
  obtain ⟨d, hC, hd⟩ := exists_isRelativeSpherical (r := 3)
  refine ⟨fun V => -d V / 3, .of_ambidextrous hC.unit_simple hC.small hC.grading hC.unit_mem
    hC.generic_semisimple hC.generic_hom_eq_zero
    (fun g hg => (hC.generic_finite g hg).imp fun n ⟨S, hS⟩ => ⟨S, hS.2⟩)
    (fun V hV => div_ne_zero (neg_ne_zero.2 (hC.dim_ne_zero V hV)) three_ne_zero)
    (fun V hV => by rw [hC.dim_rightDual V hV])
    fun V W hV hW f a b ha hb => by
      linear_combination (-1 / 3) * hC.ambidextrous V W hV hW f a b ha hb, fun c hc => ?_⟩
  · have h0 : qBrace 3 c ≠ 0 := by simpa using qBrace_add_ne_zero hc 0
    have h1 : qBrace 3 (c + 1) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero hc 1
    have h2 : qBrace 3 (c + 2) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero hc 2
    have h3 : qBrace 3 ((3 : ℕ) * c) = -(qBrace 3 c * (qBrace 3 (c + 1) * qBrace 3 (c + 2))) := by
      rw [qBrace_add_one, qBrace_add_two, qBrace, qBrace, qPow_neg_eq_inv, qPow_neg_eq_inv,
        show ((3 : ℕ) : ℂ) * c = c + c + c by push_cast; ring, ← qPow_mul_qPow, ← qPow_mul_qPow,
        mul_inv, mul_inv]
      linear_combination (qPow 3 c - (qPow 3 c)⁻¹) * (qPow 3 c + (qPow 3 c)⁻¹) ^ 2 *
        qPow_three_one_sq
    dsimp only
    rw [hd c hc, h3, qBrace_sub_one, qBrace_sub_two]
    push_cast
    field_simp

/-- The modules `V_a` with `a` not an integer are simple, and there is no non-zero morphism between
two of them that are not isomorphic. -/
instance : ComplementaryLemmas.IsSimpleFamily fun a : {a : ℂ // ∀ z : ℤ, a ≠ z} => typical 3 a.1 := by
  obtain ⟨d, hC, -⟩ := exists_isRelativeSpherical_three
  have hs (a : {a : ℂ // ∀ z : ℤ, a ≠ z}) := isGenericSimple_typical a.2
  refine (ComplementaryLemmas.isSimpleFamily_iff hC.unit_simple).2
    ⟨fun a => (hs a).1, fun a b hab f => ?_⟩
  obtain ⟨ha, g, hg, hga⟩ := hs a
  by_cases h : hasDegree 3 g (typical 3 b.1)
  · exact hC.generic_hom_eq_zero g hg _ _ hga h ha (hs b).1 hab f
  · obtain ⟨_, _, _, hgb⟩ := hs b
    exact hC.grading.eq_zero_of_ne hga hgb (fun e => h (e ▸ hgb)) f

end QuantumGroup.SemiRestricted.WeightRep
