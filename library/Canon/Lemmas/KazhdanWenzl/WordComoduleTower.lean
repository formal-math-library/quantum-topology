/-
The tower of Hecke algebras on the tensor powers of the vector comodule of `O_q(SL_n)`.
-/
import Canon.Lemmas.KazhdanWenzl.WordComodule

/-!
# The Hecke tower on the tensor powers of the vector comodule

Let `V` be the vector comodule of `O_q(SL_n)` over a field `k`. The action of the Hecke algebra
with parameter `q ^ 2` on the comodules of words (`QuantumGroup.OqSL.heckeEnd`) is carried to the
left-normed tensor powers `KazhdanWenzl.lpow V m`:

* `QuantumGroup.OqSL.vectorExchange`: the exchange operator of `V ⊗ V`, a map of comodules with
  `e_a ⊗ e_b ↦ q ^ 2 • e_a ⊗ e_a` for `a = b`, `q • e_b ⊗ e_a` for `a < b` and
  `q • e_b ⊗ e_a + (q ^ 2 - 1) • e_a ⊗ e_b` for `a > b`.
* `QuantumGroup.OqSL.lpowHecke`: the algebra homomorphism from the Hecke algebra on `m` strands
  to the endomorphisms of `lpow V m`.
* `QuantumGroup.OqSL.lpowHecke_incl`: an element of the Hecke algebra on `m` strands acts on
  `lpow V (m + 1) = lpow V m ⊗ V` by its action on `lpow V m`, tensored with `V`.
* `QuantumGroup.OqSL.lpowHecke_T_last`: the last generator of the Hecke algebra on `m + 2`
  strands acts on `lpow V (m + 2) = (lpow V m ⊗ V) ⊗ V` by the exchange operator on the last two
  factors, `KazhdanWenzl.lastTwo`.
-/

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory

namespace KazhdanWenzl

/-- Conjugation by an isomorphism `α : X ≅ Y` of a linear category, `f ↦ α⁻¹ ≫ f ≫ α`, as an
isomorphism of the endomorphism algebras. -/
def endConjAlgEquiv (k : Type*) [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y : C} (α : X ≅ Y) : End X ≃ₐ[k] End Y :=
  AlgEquiv.ofLinearEquiv (Linear.homCongr k α α)
    (by
      change (α.inv ≫ 𝟙 X) ≫ α.hom = 𝟙 Y
      simp)
    (fun f g => by
      change (α.inv ≫ (g ≫ f)) ≫ α.hom = ((α.inv ≫ g) ≫ α.hom) ≫ ((α.inv ≫ f) ≫ α.hom)
      simp)

theorem endConjAlgEquiv_apply (k : Type*) [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y : C} (α : X ≅ Y) (f : End X) :
    endConjAlgEquiv k α f = α.inv ≫ f ≫ α.hom := by
  change (α.inv ≫ f) ≫ α.hom = _
  rw [Category.assoc]

end KazhdanWenzl

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-! ### The exchange operator of `V ⊗ V` -/

/-- The comodule of words of length `2` is the tensor square of the vector comodule. -/
noncomputable def wordTwoIso :
    wordComodule q n 2 ≅ vectorComodule q n ⊗ vectorComodule q n :=
  wordSuccIso q n 1 ≪≫ whiskerRightIso (wordOneIso q n) (vectorComodule q n)

/-- The isomorphism of the comodule of words of length `2` with the tensor square of the vector
comodule sends a word to the tensor product of the basis vectors of its two letters. -/
theorem toLinearMap_wordTwoIso_hom_single (L : Fin 2 → Fin n) :
    FDComod.Hom.toLinearMap (wordTwoIso q n).hom (Finsupp.single L (1 : k)) =
      (Pi.single (L 0) 1 : Fin n → k) ⊗ₜ[k] (Pi.single (L 1) 1 : Fin n → k) := by
  change TensorProduct.map (wordOneEquiv n).toLinearMap LinearMap.id
    (wordSuccEquiv n 1 (Finsupp.single L 1)) = _
  rw [wordSuccEquiv_single, TensorProduct.map_tmul, LinearEquiv.coe_coe, wordOneEquiv_single]
  rfl

/-- The exchange operator of the tensor square of the vector comodule: the action of the
generator of the Hecke algebra on two strands on the words of length `2`, carried to `V ⊗ V`. -/
noncomputable def vectorExchange : End (vectorComodule q n ⊗ vectorComodule q n) :=
  (wordTwoIso q n).inv ≫
    heckeEnd q n 2 (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := 2) ⟨0, Nat.one_pos⟩) ≫
      (wordTwoIso q n).hom

theorem matrix_comp_swap (a b : Fin n) :
    (![a, b] : Fin 2 → Fin n) ∘ Equiv.swap 0 1 = ![b, a] := by
  funext i
  fin_cases i <;> simp

/-- The exchange operator on basis vectors: `e_a ⊗ e_b` goes to `q ^ 2 • e_a ⊗ e_a` for `a = b`,
to `q • e_b ⊗ e_a` for `a < b` and to `q • e_b ⊗ e_a + (q ^ 2 - 1) • e_a ⊗ e_b` for `a > b`. -/
theorem toLinearMap_vectorExchange_single (a b : Fin n) :
    FDComod.Hom.toLinearMap (vectorExchange q n)
        ((Pi.single a 1 : Fin n → k) ⊗ₜ[k] (Pi.single b 1 : Fin n → k)) =
      HeckeAlgebraB.TensorRep.alpha ((q : k) ^ 2) (fun _ : Fin n => (q : k) ^ 2) a b •
          ((Pi.single a 1 : Fin n → k) ⊗ₜ[k] (Pi.single b 1 : Fin n → k)) +
        HeckeAlgebraB.TensorRep.beta (q : k) a b •
          ((Pi.single b 1 : Fin n → k) ⊗ₜ[k] (Pi.single a 1 : Fin n → k)) := by
  have h1 : ∀ c d : Fin n, FDComod.Hom.toLinearMap (wordTwoIso q n).hom
      (Finsupp.single ![c, d] (1 : k)) =
        (Pi.single c 1 : Fin n → k) ⊗ₜ[k] (Pi.single d 1 : Fin n → k) := fun c d => by
    rw [toLinearMap_wordTwoIso_hom_single]
    rfl
  have h2 : FDComod.Hom.toLinearMap (wordTwoIso q n).inv
      ((Pi.single a 1 : Fin n → k) ⊗ₜ[k] (Pi.single b 1 : Fin n → k)) =
        Finsupp.single ![a, b] (1 : k) := by
    rw [← h1 a b, ← LinearMap.comp_apply, ← FDComod.toLinearMap_comp, Iso.hom_inv_id]
    rfl
  change FDComod.Hom.toLinearMap (wordTwoIso q n).hom
    (wordRep q n 2 _ (FDComod.Hom.toLinearMap (wordTwoIso q n).inv _)) = _
  rw [h2, HeckeAlgebraB.TensorRep.rep_T]
  have h3 := HeckeAlgebraB.TensorRep.op_bas ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
    (HeckeAlgebraB.TensorRep.posL (n := 2) ⟨0, Nat.one_pos⟩)
    (HeckeAlgebraB.TensorRep.posR (n := 2) ⟨0, Nat.one_pos⟩) ![a, b]
  have e0 : HeckeAlgebraB.TensorRep.posL (n := 2) ⟨0, Nat.one_pos⟩ = 0 := rfl
  have e1 : HeckeAlgebraB.TensorRep.posR (n := 2) ⟨0, Nat.one_pos⟩ = 1 := rfl
  rw [e0, e1, matrix_comp_swap] at h3
  simp only [HeckeAlgebraB.TensorRep.bas, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  rw [e0, e1, h3, map_add, map_smul, map_smul, h1, h1]

/-! ### The last generator -/

/-- Exchanging the last two letters of a word. -/
theorem snoc_snoc_comp_swap {m : ℕ} (I : Fin m → Fin n) (a b : Fin n) :
    (Fin.snoc (Fin.snoc I a : Fin (m + 1) → Fin n) b : Fin (m + 2) → Fin n) ∘
        Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) =
      Fin.snoc (Fin.snoc I b : Fin (m + 1) → Fin n) a := by
  funext p
  cases p using Fin.lastCases with
  | last => simp
  | cast p =>
    cases p using Fin.lastCases with
    | last => simp
    | cast p =>
      have h1 : p.castSucc.castSucc ≠ (Fin.last m).castSucc := by
        intro h
        exact (Fin.castSucc_lt_last p).ne (Fin.castSucc_injective _ h)
      have h2 : p.castSucc.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The isomorphism `W_{m+2} ≅ (W_m ⊗ V) ⊗ V` that splits off the last two letters of a word. -/
noncomputable def wordSuccSuccIso (m : ℕ) :
    wordComodule q n (m + 2) ≅
      (wordComodule q n m ⊗ vectorComodule q n) ⊗ vectorComodule q n :=
  wordSuccIso q n (m + 1) ≪≫ whiskerRightIso (wordSuccIso q n m) (vectorComodule q n)

theorem toLinearMap_wordSuccSuccIso_hom_single (m : ℕ) (I : Fin m → Fin n) (a b : Fin n) :
    FDComod.Hom.toLinearMap (wordSuccSuccIso q n m).hom
        (Finsupp.single (Fin.snoc (Fin.snoc I a : Fin (m + 1) → Fin n) b) (1 : k)) =
      (Finsupp.single I (1 : k) ⊗ₜ[k] (Pi.single a 1 : Fin n → k)) ⊗ₜ[k]
        (Pi.single b 1 : Fin n → k) := by
  change TensorProduct.map (wordSuccEquiv n m).toLinearMap LinearMap.id
    (wordSuccEquiv n (m + 1) (Finsupp.single (Fin.snoc (Fin.snoc I a) b) 1)) = _
  rw [wordSuccEquiv_single_snoc, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    wordSuccEquiv_single_snoc]
  rfl

/-- The last generator of the Hecke algebra on `m + 2` strands acts on the words of length
`m + 2` by the exchange operator on the last two letters: under `W_{m+2} ≅ (W_m ⊗ V) ⊗ V` it is
the exchange operator of `V ⊗ V` placed on the last two factors. -/
theorem heckeEnd_T_last (m : ℕ) :
    heckeEnd q n (m + 2)
        (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 2) ⟨m, Nat.lt_succ_self m⟩) =
      (wordSuccSuccIso q n m).hom ≫
        KazhdanWenzl.lastTwo (vectorExchange q n) (wordComodule q n m) ≫
          (wordSuccSuccIso q n m).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply FDComod.hom_ext
  refine Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_
  obtain ⟨⟨b, L⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 2) => Fin n).surjective L
  obtain ⟨⟨a, I⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).surjective L
  have hL : (Fin.snocEquiv fun _ : Fin (m + 2) => Fin n)
      (b, (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n) (a, I)) =
        Fin.snoc (Fin.snoc I a : Fin (m + 1) → Fin n) b := rfl
  rw [hL]
  have eL : HeckeAlgebraB.TensorRep.posL (n := m + 2) ⟨m, Nat.lt_succ_self m⟩ =
      Fin.castSucc (Fin.last m) := rfl
  have eR : HeckeAlgebraB.TensorRep.posR (n := m + 2) ⟨m, Nat.lt_succ_self m⟩ =
      Fin.last (m + 1) := rfl
  have h3 := HeckeAlgebraB.TensorRep.op_bas ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
    (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
    (Fin.snoc (Fin.snoc I a : Fin (m + 1) → Fin n) b : Fin (m + 2) → Fin n)
  rw [snoc_snoc_comp_swap] at h3
  simp only [HeckeAlgebraB.TensorRep.bas, Fin.snoc_castSucc, Fin.snoc_last] at h3
  have lhs : FDComod.Hom.toLinearMap
      (heckeEnd q n (m + 2)
          (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 2) ⟨m, Nat.lt_succ_self m⟩) ≫
        (wordSuccSuccIso q n m).hom)
        (Finsupp.single (Fin.snoc (Fin.snoc I a : Fin (m + 1) → Fin n) b) (1 : k)) =
      HeckeAlgebraB.TensorRep.alpha ((q : k) ^ 2) (fun _ : Fin n => (q : k) ^ 2) a b •
          ((Finsupp.single I (1 : k) ⊗ₜ[k] (Pi.single a 1 : Fin n → k)) ⊗ₜ[k]
            (Pi.single b 1 : Fin n → k)) +
        HeckeAlgebraB.TensorRep.beta (q : k) a b •
          ((Finsupp.single I (1 : k) ⊗ₜ[k] (Pi.single b 1 : Fin n → k)) ⊗ₜ[k]
            (Pi.single a 1 : Fin n → k)) := by
    change FDComod.Hom.toLinearMap (wordSuccSuccIso q n m).hom (wordRep q n (m + 2) _ _) = _
    rw [HeckeAlgebraB.TensorRep.rep_T, eL, eR, h3, map_add, map_smul, map_smul,
      toLinearMap_wordSuccSuccIso_hom_single, toLinearMap_wordSuccSuccIso_hom_single]
  have rhs : FDComod.Hom.toLinearMap
      ((wordSuccSuccIso q n m).hom ≫
        KazhdanWenzl.lastTwo (vectorExchange q n) (wordComodule q n m))
        (Finsupp.single (Fin.snoc (Fin.snoc I a : Fin (m + 1) → Fin n) b) (1 : k)) =
      HeckeAlgebraB.TensorRep.alpha ((q : k) ^ 2) (fun _ : Fin n => (q : k) ^ 2) a b •
          ((Finsupp.single I (1 : k) ⊗ₜ[k] (Pi.single a 1 : Fin n → k)) ⊗ₜ[k]
            (Pi.single b 1 : Fin n → k)) +
        HeckeAlgebraB.TensorRep.beta (q : k) a b •
          ((Finsupp.single I (1 : k) ⊗ₜ[k] (Pi.single b 1 : Fin n → k)) ⊗ₜ[k]
            (Pi.single a 1 : Fin n → k)) := by
    change (TensorProduct.assoc k _ _ _).symm
      (TensorProduct.map LinearMap.id (FDComod.Hom.toLinearMap (vectorExchange q n))
        (TensorProduct.assoc k _ _ _
          (FDComod.Hom.toLinearMap (wordSuccSuccIso q n m).hom _))) = _
    rw [toLinearMap_wordSuccSuccIso_hom_single, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
      toLinearMap_vectorExchange_single, LinearMap.id_apply, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_add, map_smul, map_smul,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
  exact lhs.trans rhs.symm

/-! ### The Hecke algebra on the tensor powers of the vector comodule -/

/-- The action of the Hecke algebra with parameter `q ^ 2` on the `m`-th left-normed tensor power
of the vector comodule: its action on the comodule of words, carried over by the isomorphism
`QuantumGroup.OqSL.wordLpowIso`. -/
noncomputable def lpowHecke (m : ℕ) :
    HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m →ₐ[k]
      End (KazhdanWenzl.lpow (vectorComodule q n) m) :=
  (KazhdanWenzl.endConjAlgEquiv k (wordLpowIso q n m)).toAlgHom.comp (heckeEnd q n m)

theorem lpowHecke_apply (m : ℕ) (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    lpowHecke q n m h = (wordLpowIso q n m).inv ≫ heckeEnd q n m h ≫ (wordLpowIso q n m).hom :=
  KazhdanWenzl.endConjAlgEquiv_apply k _ _

/-- The tower of Hecke algebras acts compatibly on the tensor powers: an element of the Hecke
algebra on `m` strands, included in the Hecke algebra on `m + 1` strands, acts on
`lpow V (m + 1) = lpow V m ⊗ V` by its action on `lpow V m`, tensored with `V`. -/
theorem lpowHecke_incl (m : ℕ) (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    lpowHecke q n (m + 1)
        (HeckeAlgebraB.incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m) h) =
      lpowHecke q n m h ▷ vectorComodule q n := by
  rw [lpowHecke_apply, lpowHecke_apply, heckeEnd_incl, wordLpowIso_succ]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- The last generator of the Hecke algebra on `m + 2` strands acts on
`lpow V (m + 2) = (lpow V m ⊗ V) ⊗ V` by the exchange operator of `V ⊗ V` placed on the last two
factors. -/
theorem lpowHecke_T_last (m : ℕ) :
    lpowHecke q n (m + 2)
        (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 2) ⟨m, Nat.lt_succ_self m⟩) =
      KazhdanWenzl.lastTwo (vectorExchange q n)
        (KazhdanWenzl.lpow (vectorComodule q n) m) := by
  have hΛ : wordLpowIso q n (m + 2) =
      wordSuccSuccIso q n m ≪≫
        whiskerRightIso (whiskerRightIso (wordLpowIso q n m) (vectorComodule q n))
          (vectorComodule q n) := by
    rw [wordLpowIso_succ, wordLpowIso_succ, wordSuccSuccIso]
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [lpowHecke_apply, heckeEnd_T_last, hΛ]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, KazhdanWenzl.lastTwo_comm, Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.comp_id]

end OqSL

end QuantumGroup
