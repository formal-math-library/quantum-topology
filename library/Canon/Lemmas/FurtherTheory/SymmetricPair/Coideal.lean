/-
The subalgebras of quantum symmetric pairs for every Cartan datum: the word and the coproduct.
-/
import Canon.Lemmas.FurtherTheory.SymmetricPair.Integrable
import Canon.Lemmas.FurtherTheory.SymmetricPair.Positive

/-!
# The subalgebras `B_{c,s}` of quantum symmetric pairs for every Cartan datum

Let `X` be a set of letters of finite type in a Cartan datum that need not be of finite type.

## Main results

* `FurtherTheory.SymmetricPair.braidImageE_eq_of_isLongestWordIn`: `T_(w_X) (E_i)` does not depend
  on the longest word chosen for `w_X`, for `i ∉ X`.
* `FurtherTheory.SymmetricPair.isRightCoideal_wordSubalgebra`: the subalgebra `B_{c,s}` of an
  admissible pair is a right coideal.

Both are at a parameter that is transcendental over `ℚ`.
-/

open scoped TensorProduct

namespace FurtherTheory.SymmetricPair

open QuantumGroup Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {σ : RatFunc ℚ →+* k} {X : Set I} {w w' : List I}

omit [Fintype I] [DecidableEq I] in
/-- A longest word with letters in `X` comes from a longest word of the restricted datum. -/
theorem exists_map_val_eq (hw : C.IsLongestWordIn X w) :
    ∃ u : List X, u.map Subtype.val = w ∧
      (C.comap Subtype.val Subtype.val_injective).IsLongestWord u := by
  refine ⟨w.attachWith (· ∈ X) hw.1, List.attachWith_map_subtype_val .., ?_⟩
  refine isLongestWord_of_map Subtype.val_injective ?_
  rwa [List.attachWith_map_subtype_val, Subtype.range_coe]

/-- **`T_(w_X) (E_i)` does not depend on the word of `w_X`**, for every Cartan datum and `i ∉ X`, at
a parameter transcendental over `ℚ`. -/
theorem braidImageE_eq_of_isLongestWordIn (hσ : σ RatFunc.X = q) (hw : C.IsLongestWordIn X w)
    (hw' : C.IsLongestWordIn X w') {i : I} (hi : i ∉ X) :
    Uq.braidImageE k q C w i = Uq.braidImageE k q C w' i := by
  classical
  have hq := Uq.pow_ne_one_of_map_X hσ
  obtain ⟨u, rfl, hu⟩ := exists_map_val_eq hw
  obtain ⟨u', rfl, hu'⟩ := exists_map_val_eq hw'
  have hC := hu.isFiniteType
  have hi' : i ∉ Set.range (Subtype.val : X → I) := by rwa [Subtype.range_coe]
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_posSub (sub_mem
    (braidImageE_map_mem_posSub Subtype.val_injective hC hq hi' hu.1)
    (braidImageE_map_mem_posSub Subtype.val_injective hC hq hi' hu'.1))
    fun V _ _ _ _ hV hE hF v => ?_
  rw [sub_smul, sub_eq_zero]
  exact braidImageE_smul_eq Subtype.val_injective hσ hC hV hE hF hu.1 hu'.1
    (CartanDatum.IsLongestWord.wordProd_eq _ hu hu') hi' v

/-- `r_j` kills `T_(w_X) (E_i)` for `j ∈ X` and `i ∉ X`. -/
theorem derRU_braidImageE_eq_zero (hσ : σ RatFunc.X = q) (hw : C.IsLongestWordIn X w) {i j : I}
    (hi : i ∉ X) (hj : j ∈ X) :
    Uq.derRU q (RootDatum.rootLattice C) j (Uq.braidImageE k q C w i) = 0 := by
  classical
  obtain ⟨v, hv⟩ := hw.exists_cons hj
  obtain ⟨u, hu, hu'⟩ := exists_map_val_eq hv
  obtain ⟨a, b, rfl, ha, -⟩ := List.map_eq_cons_iff.1 hu
  rw [braidImageE_eq_of_isLongestWordIn hσ hw hv hi, ← hu, ← ha]
  exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 (braidImageE_map_cons_mem_kerR
    Subtype.val_injective hu'.isFiniteType (Uq.pow_ne_one_of_map_X hσ)
    (by rwa [Subtype.range_coe]) hu'.1)).2

variable {τ : Equiv.Perm I} {c s : {i // i ∉ X} → k}

/-- **`B_{c,s}` is a right coideal subalgebra**, for every Cartan datum and every admissible pair,
at a parameter transcendental over `ℚ`. -/
theorem isRightCoideal_wordSubalgebra (hσ : σ RatFunc.X = q) (hadm : C.IsAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) :
    @Bialgebra.IsRightCoideal k _ _ _ (Uq.bialgebraCop k q (RootDatum.rootLattice C))
      (Uq.wordSubalgebra k q C X τ w c s) := by
  classical
  have hq := Uq.pow_ne_one_of_map_X hσ
  have hX := fun j (hj : j ∈ X) => hadm.thetaWord_single_of_mem hw hj
  set R := RootDatum.rootLattice C
  set B := Uq.wordSubalgebra k q C X τ w c s with hB
  set S := (Algebra.TensorProduct.map B.val (AlgHom.id k (Uq k q R))).range
  have htmul : ∀ a ∈ B, ∀ v : Uq k q R, a ⊗ₜ[k] v ∈ S := fun a ha v =>
    ⟨(⟨a, ha⟩ : B) ⊗ₜ v, by simp⟩
  have hθ : Uq.thetaPositive k q C X τ w ≤ B := by
    refine Algebra.adjoin_mono ?_
    rintro x (⟨j, hj, rfl⟩ | h)
    · exact Or.inl (Or.inl ⟨j, hj, Or.inl rfl⟩)
    · exact Or.inl (Or.inr h)
  suffices key : B ≤ S.comap (Uq.comulOp k q R) from fun b hb => key hb
  have hE : ∀ j ∈ X, Uq.E k q R j ∈ B := fun j hj =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, hj, Or.inl rfl⟩))
  have hF : ∀ j ∈ X, Uq.F k q R j ∈ B := fun j hj =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩))
  have hK : ∀ j ∈ X, ∀ n : ℤ, Uq.K k q R (single j n) ∈ B := fun j hj n =>
    hθ (Uq.K_mem_thetaPositive (by
      rw [← smul_single_one, map_zsmul, hX j hj]))
  refine Algebra.adjoin_le ?_
  rintro x ((⟨j, hj, rfl | rfl | rfl | rfl⟩ | ⟨β, hβ, rfl⟩) | ⟨i, rfl⟩)
  · change Uq.comulOp k q R _ ∈ S
    rw [Uq.comulOp_E]
    exact add_mem (htmul _ (hE j hj) _) (htmul _ (hK j hj 1) _)
  · change Uq.comulOp k q R _ ∈ S
    rw [Uq.comulOp_F]
    exact add_mem (htmul _ (hF j hj) _) (htmul _ (one_mem _) _)
  · change Uq.comulOp k q R _ ∈ S
    rw [Uq.comulOp_K]
    exact htmul _ (hK j hj 1) _
  · change Uq.comulOp k q R _ ∈ S
    rw [Uq.comulOp_K]
    exact htmul _ (hK j hj (-1)) _
  · change Uq.comulOp k q R _ ∈ S
    rw [Uq.comulOp_K]
    exact htmul _ (hθ (Uq.K_mem_thetaPositive hβ)) _
  · have hti : τ i ∉ X := fun h => i.2 ((hadm.apply_mem_iff i).1 h)
    obtain ⟨u, hu, hu'⟩ := exists_map_val_eq hw
    have hti' : τ i ∉ Set.range (Subtype.val : X → I) := by rwa [Subtype.range_coe]
    have hpos := braidImageE_map_mem_posSub (k := k) Subtype.val_injective hu'.isFiniteType hq
      hti' hu'.1
    have hdeg := braidImageE_map_mem_gradedPart (k := k) Subtype.val_injective hu'.isFiniteType hq
      hti' hu'.1
    rw [hu] at hpos hdeg
    set y := Uq.braidImageE k q C w (τ i)
    set μ := C.wordProd w (single (τ i) 1) with hμ
    have hz := Uq.comulOp_sub_mem_parabolicLeg hq (eval_E_eq_zero_iff_mem_radical hq) hti hpos hdeg
      (by rw [C.wordProd_apply_of_not_mem fun h => hti (hw.1 _ h), single_eq_same])
      (fun l hl hne => by
        rw [C.wordProd_apply_of_not_mem fun h => hl (hw.1 _ h), single_eq_of_ne hne])
      fun j hj => derRU_braidImageE_eq_zero hσ hw hti hj
    have hΘ : C.thetaWord τ w (μ + single (i : I) (-1)) = μ + single (i : I) (-1) := by
      have h1 : μ = -C.thetaWord τ w (single (i : I) 1) := by
        rw [CartanDatum.thetaWord_apply, mapDomain_single, neg_neg]
      rw [h1, single_neg, map_add, map_neg, map_neg, hadm.thetaWord_thetaWord hw, add_comm]
    have hS : (Algebra.TensorProduct.map (Uq.thetaPositive k q C X τ w).val
        (AlgHom.id k (Uq k q R))).range ≤ S := by
      rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul a v => exact htmul _ (hθ a.2) v
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    set κ := Uq.K k q R (single (i : I) (-1))
    have hgen : Uq.F k q R i + c i • (y * κ) + s i • κ ∈ B :=
      Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    have hsplit : Uq.comulOp k q R (Uq.F k q R i + c i • (y * κ) + s i • κ) =
        (Uq.F k q R i + c i • (y * κ) + s i • κ) ⊗ₜ[k] κ + 1 ⊗ₜ[k] Uq.F k q R i +
          c i • ((Uq.comulOp k q R y - y ⊗ₜ[k] 1) * κ ⊗ₜ[k] κ) := by
      have hroot : -R.root i = single (i : I) (-1) := by
        rw [LatticeDatum.rootLattice_root, single_neg]
      rw [map_add, map_add, map_smul, map_smul, map_mul, Uq.comulOp_F, Uq.comulOp_K, hroot,
        sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_sub, TensorProduct.add_tmul,
        TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      abel
    change Uq.comulOp k q R _ ∈ S
    rw [hsplit]
    exact add_mem (add_mem (htmul _ hgen _) (htmul _ (one_mem _) _))
      (S.smul_mem (hS (Uq.parabolicLeg_mul_tmul_mem_range hX hΘ hz κ)) _)

end FurtherTheory.SymmetricPair
