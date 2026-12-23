/-
Rickard complexes with the blocks in the other order.
-/
import Canon.Lemmas.FoamCategories.Invariance.ReflectRickard

/-!
# The other form of a Rickard complex

`FoamCat.rickardComplexOtherForm` and `FoamCat.rickardComplexInvOtherForm` have the terms of
`T_i 1_λ` and `T_i^{-1} 1_λ` with the two blocks in the other order, the differentials again
being the cups and the caps between the blocks.  At `⟨h_i, λ⟩ = 0` these are the complexes with
`E_i^(s) F_i^(s) 1_λ` in place of `F_i^(s) E_i^(s) 1_λ`.  Over a field the two forms are
isomorphic, so homotopy equivalent.

## Main results

* `FoamCat.nonempty_iso_rickardComplexOtherForm`, `FoamCat.nonempty_iso_rickardComplexInvOtherForm`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Opposite

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Definitions

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (i : I) (lam : X)

/-- The exponents `s` and `|m| + s` for the opposite of the sign of `T_i 1_λ`. -/
theorem neg_rickardSign_mul (m : ℤ) (s : ℕ) :
    ((-rickardSign m : ℤˣ) : ℤ) * m = ((m.natAbs + s : ℕ) : ℤ) - (s : ℤ) := by
  rw [Units.val_neg, neg_mul, rickardSign_mul m s, neg_sub]

/-- The exponents `|m| + s` and `s` for the opposite of the sign of `T_i^{-1} 1_λ`. -/
theorem neg_rickardInvSign_mul (m : ℤ) (s : ℕ) :
    ((-rickardInvSign m : ℤˣ) : ℤ) * m = (s : ℤ) - ((m.natAbs + s : ℕ) : ℤ) := by
  rw [Units.val_neg, neg_mul, rickardInvSign_mul m s, neg_sub]

/-- The terms of `T_i 1_λ` with the blocks in the other order. -/
def rickardOtherTerm : ℤ → ReflectHom k α h Q c C hα hQ0 hQ i lam
  | .ofNat s => blocksObj k α h Q c C hα hQ0 hQ (-rickardSign (h i lam)) i lam
      s ((h i lam).natAbs + s) (neg_rickardSign_mul _ s) (-((C.d i : ℤ) * s))
  | .negSucc _ => reflectZero k α h Q c C hα hQ0 hQ i lam

/-- The cups between these terms. -/
def rickardOtherDiff : ∀ p : ℤ, rickardOtherTerm k α h Q c C hα hQ0 hQ i lam p ⟶
    rickardOtherTerm k α h Q c C hα hQ0 hQ i lam (p + 1)
  | .ofNat s => cupHom k α h Q c C hα hQ0 hQ (neg_rickardSign_mul (h i lam) s) _
      (-((C.d i : ℤ) * (s + 1 : ℕ))) (by push_cast; ring)
  | .negSucc _ => 0

/-- `T_i 1_λ` with the blocks in the other order: with `E_i` on the left at `⟨h_i, λ⟩ = 0`. -/
def rickardComplexOtherForm : CochainComplex (ReflectHom k α h Q c C hα hQ0 hQ i lam) ℤ :=
  CochainComplex.of (rickardOtherTerm k α h Q c C hα hQ0 hQ i lam)
    (rickardOtherDiff k α h Q c C hα hQ0 hQ i lam) fun
    | .ofNat s => cupHom_comp_cupHom k α h Q c C hα hQ0 hQ _ _ _ _ (by push_cast; ring)
        (by push_cast; ring)
    | .negSucc _ => Limits.zero_comp

/-- The terms of `T_i^{-1} 1_λ` with the blocks in the other order. -/
def rickardInvOtherTerm : ℤ → ReflectHom k α h Q c C hα hQ0 hQ i lam
  | .ofNat 0 => blocksObj k α h Q c C hα hQ0 hQ (-rickardInvSign (h i lam)) i lam
      (h i lam).natAbs 0 (neg_rickardInvSign_mul _ 0) 0
  | .ofNat (_ + 1) => reflectZero k α h Q c C hα hQ0 hQ i lam
  | .negSucc s => blocksObj k α h Q c C hα hQ0 hQ (-rickardInvSign (h i lam)) i lam
      ((h i lam).natAbs + (s + 1)) (s + 1) (neg_rickardInvSign_mul _ (s + 1))
      ((C.d i : ℤ) * (s + 1 : ℕ))

/-- The caps between these terms. -/
def rickardInvOtherDiff : ∀ p : ℤ, rickardInvOtherTerm k α h Q c C hα hQ0 hQ i lam p ⟶
    rickardInvOtherTerm k α h Q c C hα hQ0 hQ i lam (p + 1)
  | .ofNat _ => 0
  | .negSucc 0 => capHom k α h Q c C hα hQ0 hQ (neg_rickardInvSign_mul (h i lam) 0) _ 0 (by simp)
  | .negSucc (s + 1) => capHom k α h Q c C hα hQ0 hQ (neg_rickardInvSign_mul (h i lam) (s + 1)) _
      ((C.d i : ℤ) * (s + 1 : ℕ)) (by push_cast; ring)

/-- `T_i^{-1} 1_λ` with the blocks in the other order: with `E_i` on the left at
`⟨h_i, λ⟩ = 0`. -/
def rickardComplexInvOtherForm : CochainComplex (ReflectHom k α h Q c C hα hQ0 hQ i lam) ℤ :=
  CochainComplex.of (rickardInvOtherTerm k α h Q c C hα hQ0 hQ i lam)
    (rickardInvOtherDiff k α h Q c C hα hQ0 hQ i lam) fun
    | .ofNat _ => Limits.zero_comp
    | .negSucc 0 => Limits.comp_zero
    | .negSucc 1 => capHom_comp_capHom k α h Q c C hα hQ0 hQ _ _ _ _ (by push_cast; ring)
        (by push_cast; ring)
    | .negSucc (_ + 2) => capHom_comp_capHom k α h Q c C hα hQ0 hQ _ _ _ _ (by push_cast; ring)
        (by push_cast; ring)

end Definitions

/-- A morphism that is a unit multiple of a conjugate of a second, carried on by a third. -/
theorem smul_conj_square {V : Type*} [Category V] [Preadditive V] {k : Type*} [CommRing k]
    [Linear k V] {A A' B B' P P' : V} {f : A ⟶ B} {cf : A' ⟶ B'} {g : P' ⟶ P} (θ : A ≅ A')
    (θ₁ : B ≅ B') (η : B ≅ P) (η₁ : A ≅ P') {u v : kˣ}
    (hu : θ.inv ≫ f ≫ θ₁.hom = (u : k) • cf) (hv : f ≫ η.hom = (v : k) • (η₁.hom ≫ g)) :
    cf ≫ (θ₁.symm ≪≫ η).hom = ((u⁻¹ * v : kˣ) : k) • ((θ.symm ≪≫ η₁).hom ≫ g) := by
  have e : cf = ((u⁻¹ : kˣ) : k) • (θ.inv ≫ f ≫ θ₁.hom) := by
    rw [hu, smul_smul, Units.inv_mul, one_smul]
  rw [e]
  simp only [Iso.trans_hom, Iso.symm_hom, Linear.smul_comp, Category.assoc,
    Iso.hom_inv_id_assoc, hv, Linear.comp_smul, smul_smul, Units.val_mul]

section Field

variable {k : Type w} [Field k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (i : I) (lam : X)

/-- The two orders of the blocks are isomorphic compatibly with the caps. -/
theorem exists_capOrderIso (ε : ℤˣ) :
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    ∃ Ψ : ∀ (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
        (hab' : ((-ε : ℤˣ) : ℤ) * h i lam = (a : ℤ) - b) (t : ℤ),
        blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t ≅
          blocksObj k α h Q c C hα hQ0 hQ (-ε) i lam b a hab' t,
      ∀ (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
        (hab' : ((-ε : ℤˣ) : ℤ) * h i lam = (a : ℤ) - b) (t t' : ℤ)
        (ht : t - t' = (C.d i : ℤ)), ∃ u : kˣ,
        capHom k α h Q c C hα hQ0 hQ hab t t' ht ≫ (Ψ a b hab hab' t').hom =
          (u : k) • ((Ψ (a + 1) (b + 1) (succ_sub_succ h hab) (succ_sub_succ h hab') t).hom ≫
            capHom k α h Q c C hα hQ0 hQ hab' t t' ht) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  let G := reflectCompleted C hα hQ0 hQ (c := c) lam (lam - h i lam • α i)
  obtain ⟨Φ, hΦ⟩ := exists_orderIso (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα)
    (hQ0 := hQ0) (hQ := hQ) (i := i) (lam := lam) ε
  refine ⟨fun a b hab hab' t =>
    (reflectDivPowIso C hα hQ0 hQ (c := c) _ (add_wtDiv_twoBlock α h hab)
      (t := -t) (t' := t) (neg_add_cancel t)).symm ≪≫
    (G.mapIso (Φ a b hab hab' (-t)).op ≪≫
      reflectDivPowIso C hα hQ0 hQ (c := c) _ (add_wtDiv_twoBlock α h hab')
        (neg_add_cancel t)), fun a b hab hab' t t' ht => ?_⟩
  have ht' : -t' - -t = (C.d i : ℤ) := by rw [← ht]; ring
  refine (hΦ a b hab hab' (-t') (-t) ht').elim fun w hw => ?_
  refine (exists_reflect_step C hα i lam hQ0 hQ (c := c) hab hab' ht' (neg_add_cancel t')
    (neg_add_cancel t) (Φ a b hab hab' (-t')) (Φ (a + 1) (b + 1) (succ_sub_succ h hab)
      (succ_sub_succ h hab') (-t)) w hw).elim fun v hv => ?_
  refine (exists_reflect_cupHom C hα i lam hQ0 hQ (c := c) hab ht' (neg_add_cancel t')
    (neg_add_cancel t) 1).elim fun u hu => ⟨u⁻¹ * v, ?_⟩
  rw [Units.val_one, one_smul] at hu
  exact smul_conj_square _ _ _ _ hu hv

/-- **The two forms of `T_i 1_λ`** are isomorphic. -/
theorem nonempty_iso_rickardComplexOtherForm :
    Nonempty (rickardComplexOtherForm k α h Q c C hα hQ0 hQ i lam ≅
      rickardComplex k α h Q c C hα hQ0 hQ i lam) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  refine nonempty_iso_rickardComplex_of_otherOrder (k := k) (c := c)
    (rickardComplexOtherForm k α h Q c C hα hQ0 hQ i lam)
    (fun _ => isZero_reflectZero k α h Q c C hα hQ0 hQ i lam)
    (neg_rickardSign_mul _) (fun _ => Iso.refl _) fun s => ⟨1, ?_⟩
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [Units.val_one, one_smul, Iso.refl_inv, Iso.refl_hom]
  refine Eq.trans (congrArg divEntry ?_) (rfl : divEntry (cupHom k α h Q c C hα hQ0 hQ
    (neg_rickardSign_mul (h i lam) s) (-((C.d i : ℤ) * s)) (-((C.d i : ℤ) * (s + 1 : ℕ)))
    (by push_cast; ring)) = _)
  exact (Category.id_comp _).trans ((Category.comp_id _).trans
    (CochainComplex.of_d (rickardOtherTerm k α h Q c C hα hQ0 hQ i lam)
      (rickardOtherDiff k α h Q c C hα hQ0 hQ i lam) (Int.ofNat s)))

/-- **The two forms of `T_i^{-1} 1_λ`** are isomorphic. -/
theorem nonempty_iso_rickardComplexInvOtherForm :
    Nonempty (rickardComplexInv k α h Q c C hα hQ0 hQ i lam ≅
      rickardComplexInvOtherForm k α h Q c C hα hQ0 hQ i lam) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  refine (exists_capOrderIso C hα hQ0 hQ (c := c) i lam (rickardInvSign (h i lam))).elim
    fun Ψ hΨ => ?_
  let hz := isZero_reflectZero k α h Q c C hα hQ0 hQ i lam
  refine nonempty_iso_of_units (k := k) _ _ (fun p => match p with
    | .ofNat 0 => Ψ 0 (h i lam).natAbs (rickardInvSign_mul _ 0) (neg_rickardInvSign_mul _ 0) 0
    | .ofNat (_ + 1) => hz.iso hz
    | .negSucc s => Ψ (s + 1) ((h i lam).natAbs + (s + 1)) (rickardInvSign_mul _ (s + 1))
        (neg_rickardInvSign_mul _ (s + 1)) ((C.d i : ℤ) * (s + 1 : ℕ))) fun p => ?_
  rcases p with p | (_ | s)
  · exact ⟨1, hz.eq_of_tgt _ _⟩
  · refine (hΨ 0 (h i lam).natAbs (rickardInvSign_mul _ 0) (neg_rickardInvSign_mul _ 0)
      ((C.d i : ℤ) * (0 + 1 : ℕ)) 0 (by simp)).elim fun v hv => ⟨v, ?_⟩
    exact ((congrArg (· ≫ _) (CochainComplex.of_d (rickardInvTerm k α h Q c C hα hQ0 hQ i lam)
      (rickardInvDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc 0))).trans hv).trans
        (congrArg (fun z => (v : k) • (_ ≫ z))
          (CochainComplex.of_d (rickardInvOtherTerm k α h Q c C hα hQ0 hQ i lam)
            (rickardInvOtherDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc 0)).symm)
  · refine (hΨ (s + 1) ((h i lam).natAbs + (s + 1)) (rickardInvSign_mul _ (s + 1))
      (neg_rickardInvSign_mul _ (s + 1)) ((C.d i : ℤ) * (s + 1 + 1 : ℕ))
      ((C.d i : ℤ) * (s + 1 : ℕ)) (by push_cast; ring)).elim fun v hv => ⟨v, ?_⟩
    exact ((congrArg (· ≫ _) (CochainComplex.of_d (rickardInvTerm k α h Q c C hα hQ0 hQ i lam)
      (rickardInvDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc (s + 1)))).trans hv).trans
        (congrArg (fun z => (v : k) • (_ ≫ z))
          (CochainComplex.of_d (rickardInvOtherTerm k α h Q c C hα hQ0 hQ i lam)
            (rickardInvOtherDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc (s + 1))).symm)

end Field

end FoamCat

end
