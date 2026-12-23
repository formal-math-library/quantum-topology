/-
Complexes with the terms of a Rickard complex in the other order of the blocks.
-/
import Canon.FoamCategories.RickardComplex
import Canon.Lemmas.FoamCategories.Complexes.Rigidity
import Canon.Lemmas.FoamCategories.Invariance.KilledExtremal
import Canon.Lemmas.FoamCategories.Invariance.TwoForms

/-!
# Rickard complexes with the blocks in the other order

A complex with the terms `(-ε, i)^(s) (ε, i)^(n + s) 1_λ` in degree `s ≥ 0`, with `ε` the sign and
`n + s`, `s` the exponents of the terms of `T_i 1_λ`, whose differentials are unit multiples of
the cups is isomorphic to `T_i 1_λ` (`FoamCat.nonempty_iso_rickardComplex_of_otherOrder`).

## Main results

* `FoamCat.nonempty_iso_of_units`, `FoamCat.nonempty_iso_rickardComplex_of_otherOrder`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

/-- Complexes with isomorphic terms whose differentials agree up to units are isomorphic. -/
theorem nonempty_iso_of_units {V : Type*} [Category V] [Preadditive V] {k : Type*} [CommRing k]
    [Linear k V] (C D : CochainComplex V ℤ) (η : ∀ p, C.X p ≅ D.X p)
    (hd : ∀ p, ∃ u : kˣ,
      C.d p (p + 1) ≫ (η (p + 1)).hom = (u : k) • ((η p).hom ≫ D.d p (p + 1))) :
    Nonempty (C ≅ D) := by
  choose c hc using hd
  obtain ⟨u, hu⟩ := exists_int_seq_mul fun p => (c p)⁻¹
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun p =>
    { hom := (u p : k) • (η p).hom
      inv := (((u p)⁻¹ : kˣ) : k) • (η p).inv
      hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul]
      inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul] }) ?_⟩
  rintro p _ (rfl : p + 1 = _)
  simp only [Linear.smul_comp, Linear.comp_smul, hc, smul_smul, ← Units.val_mul]
  rw [hu p, mul_assoc, inv_mul_cancel, mul_one]

/-- Two squares that commute up to units give one. -/
theorem smul_square {V : Type*} [Category V] [Preadditive V] {k : Type*} [CommRing k] [Linear k V]
    {A A' B B' D D' : V} (e : A ≅ B) (e' : A' ≅ B') (d : A ⟶ A') {f : B ⟶ B'} {φ : B ⟶ D}
    {φ' : B' ⟶ D'} {g : D ⟶ D'} {u u' : kˣ} (hd : e.inv ≫ d ≫ e'.hom = (u : k) • f)
    (hf : f ≫ φ' = (u' : k) • (φ ≫ g)) :
    d ≫ e'.hom ≫ φ' = ((u * u' : kˣ) : k) • ((e.hom ≫ φ) ≫ g) := by
  have h := e.hom ≫= (hd =≫ φ')
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Linear.smul_comp, hf, smul_smul,
    Linear.comp_smul, ← Units.val_mul] at h
  rw [h, Category.assoc]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {i : I} {lam : X}

/-- The two orders of the blocks are isomorphic for either sign, compatibly with the cups. -/
theorem exists_orderIso (ε : ℤˣ) :
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    ∃ Φ : ∀ (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
        (hab' : ((-ε : ℤˣ) : ℤ) * h i lam = (a : ℤ) - b) (t : ℤ),
        blocksObj k α h Q c C hα hQ0 hQ (-ε) i lam b a hab' t ≅
          blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t,
      ∀ (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
        (hab' : ((-ε : ℤˣ) : ℤ) * h i lam = (a : ℤ) - b) (t t' : ℤ)
        (ht : t - t' = (C.d i : ℤ)), ∃ u : kˣ,
        cupHom k α h Q c C hα hQ0 hQ hab' t t' ht ≫
            (Φ (a + 1) (b + 1) (succ_sub_succ h hab) (succ_sub_succ h hab') t').hom =
          (u : k) • ((Φ a b hab hab' t).hom ≫ cupHom k α h Q c C hα hQ0 hQ hab t t' ht) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
  have key : ∀ (q s : ℕ) (hab : ((1 : ℤˣ) : ℤ) * h i lam = (s : ℤ) - q)
      (hab' : ((-1 : ℤˣ) : ℤ) * h i lam = (q : ℤ) - s) (t t' : ℤ) (ht : t - t' = (C.d i : ℤ)),
      ∃ u : kˣ, cupHom k α h Q c C hα hQ0 hQ hab t t' ht ≫
          (blocksSwapIso (hα := hα) (hQ0 := hQ0) (hQ := hQ) (c := c) (succ_sub_succ h hab)
            (succ_sub_succ h hab') t').hom =
        (u : k) • ((blocksSwapIso hab hab' t).hom ≫
          cupHom k α h Q c C hα hQ0 hQ hab' t t' ht) := fun q s hab hab' t t' ht => by
    let _ := U.grading k α h Q c C hα hQ0 hQ
    obtain ⟨u, hu⟩ := exists_cupHom_blocksSwap (k := k) (Q := Q) (c := c) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) hab hab' t t' ht
    exact ⟨u, singleEntry_injective hu⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨fun a b hab hab' t => (blocksSwapIso hab hab' t).symm, fun a b hab hab' t t' ht => ?_⟩
    obtain ⟨u, hu⟩ := key a b hab hab' t t' ht
    refine ⟨u⁻¹, ?_⟩
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Linear.smul_comp, Category.assoc, hu,
      Linear.comp_smul, Iso.inv_hom_id_assoc, smul_smul, Units.inv_mul, one_smul]
  · refine ⟨fun a b hab hab' t => blocksSwapIso (q := b) (s := a) hab' hab t,
      fun a b hab hab' t t' ht => ?_⟩
    exact key b a hab' hab t t' ht

/-- **A Rickard complex with the blocks in the other order.** -/
theorem nonempty_iso_rickardComplex_of_otherOrder
    (K : CochainComplex (ReflectHom k α h Q c C hα hQ0 hQ i lam) ℤ)
    (hneg : ∀ s : ℕ, Limits.IsZero (K.X (Int.negSucc s)))
    (hab : ∀ s : ℕ, ((-rickardSign (h i lam) : ℤˣ) : ℤ) * h i lam =
      (((h i lam).natAbs + s : ℕ) : ℤ) - (s : ℤ))
    (e : ∀ s : ℕ, K.X s ≅ blocksObj k α h Q c C hα hQ0 hQ (-rickardSign (h i lam)) i lam s
      ((h i lam).natAbs + s) (hab s) (-((C.d i : ℤ) * s)))
    (hd : ∀ s : ℕ, ∃ u : kˣ,
      divEntry ((e s).inv ≫ K.d (Int.ofNat s) (Int.ofNat (s + 1)) ≫ (e (s + 1)).hom) =
        (u : k) • blocksCup k α h Q c (-rickardSign (h i lam)) i lam s ((h i lam).natAbs + s)
          (hab s)) :
    Nonempty (K ≅ rickardComplex k α h Q c C hα hQ0 hQ i lam) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
  obtain ⟨Φ, hΦ⟩ := exists_orderIso (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα)
    (hQ0 := hQ0) (hQ := hQ) (i := i) (lam := lam) (rickardSign (h i lam))
  let η : ∀ p : ℤ, K.X p ≅ (rickardComplex k α h Q c C hα hQ0 hQ i lam).X p := fun p =>
    match p with
    | .ofNat s => e s ≪≫ Φ _ _ (rickardSign_mul (h i lam) s) (hab s) _
    | .negSucc s => (hneg s).iso (isZero_reflectZero k α h Q c C hα hQ0 hQ i lam)
  refine nonempty_iso_of_units (k := k) K _ η fun p => ?_
  obtain s | s := p
  · have ht : -((C.d i : ℤ) * s) - -((C.d i : ℤ) * (s + 1 : ℕ)) = C.d i := by push_cast; ring
    obtain ⟨u, hu⟩ : ∃ u : kˣ,
        (e s).inv ≫ K.d (Int.ofNat s) (Int.ofNat (s + 1)) ≫ (e (s + 1)).hom =
          (u : k) • cupHom k α h Q c C hα hQ0 hQ (hab s) (-((C.d i : ℤ) * s))
            (-((C.d i : ℤ) * (s + 1 : ℕ))) ht := by
      let _ := U.grading k α h Q c C hα hQ0 hQ
      obtain ⟨u, hu⟩ := hd s
      exact ⟨u, singleEntry_injective hu⟩
    have h3 := hΦ ((h i lam).natAbs + s) s (rickardSign_mul (h i lam) s) (hab s)
      (-((C.d i : ℤ) * s)) (-((C.d i : ℤ) * (s + 1 : ℕ))) ht
    refine h3.elim fun u' hu' => ⟨u * u', ?_⟩
    exact (smul_square (e s) (e (s + 1)) (K.d (Int.ofNat s) (Int.ofNat (s + 1))) hu hu').trans
      (congrArg (fun z => ((u * u' : kˣ) : k) • (((e s).hom ≫ (Φ ((h i lam).natAbs + s) s
        (rickardSign_mul (h i lam) s) (hab s) (-((C.d i : ℤ) * s))).hom) ≫ z))
        (CochainComplex.of_d (rickardTerm k α h Q c C hα hQ0 hQ i lam)
          (rickardDiff k α h Q c C hα hQ0 hQ i lam) (Int.ofNat s)).symm)
  · exact ⟨1, ((hneg s).eq_of_src _ _)⟩

end FoamCat

end
