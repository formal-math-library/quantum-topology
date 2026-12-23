import Canon.Lemmas.GeometricCanonicalBasis.EmptyFlag
import Canon.Lemmas.GeometricCanonicalBasis.FlagBundle
import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.InducedConstant
import Canon.Lemmas.GeometricCanonicalBasis.Sink.FrameTransfer

/-!
# The complexes of complete flags

The complex `L_ν` of a type `ν` of flags whose blocks lie at one vertex each is related to the
complexes `L_w` of complete flags: if a block of dimension `n + 1` is divided into one of dimension
one and one of dimension `n`, then `L_ν` is replaced by the direct sum of its shifts by the degrees
`n, n - 2, …, -n`. The divided monomials `θ_ν` satisfy the same relations.

## Main results

* `exists_flagComplex_iso`: a complex `L_w` of complete flags is a direct sum of shifts of `L_ν`.
-/

universe u

open CategoryTheory Limits QuantumGroup FurtherTheorems.CanonicalBasis

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The shift of a direct sum of shifts of one object. -/
theorem nonempty_shift_biproduct_iso {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] {J : Type}
    [Finite J] (Y : D) {a t : J → ℤ} {b c : ℤ} (h : ∀ j, a j + b = c + t j) :
    Nonempty ((⨁ fun j => Y⟦a j⟧)⟦b⟧ ≅ ⨁ fun j => Y⟦c⟧⟦t j⟧) :=
  ⟨(shiftFunctor D b).mapBiproduct _ ≪≫ biproduct.mapIso fun j =>
    (shiftFunctorAdd' D (a j) b _ rfl).symm.app Y ≪≫
      (shiftFunctorAdd' D c (t j) _ (h j).symm).app Y⟩

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
  {C : CartanDatum I} {d : I → ℕ} {i : I} {a b m m' n : ℕ}

/-- A generator times its `n`-th divided power is the quantum integer `n + 1` times the next
divided power. -/
theorem dividedPower_one_mul (hi : C.d i = 1) (n : ℕ) :
    (dividedPower C (i, 1) * dividedPower C (i, n) : LusztigAlgebraB C) =
      (∑ j : Fin (n + 1), (RatFunc.X : RatFunc ℚ) ^ (-(n - 2 * j) : ℤ)) •
        (dividedPower C (i, n + 1) : LusztigAlgebraB C) := by
  change dividedPowerB _ _ 1 * dividedPowerB _ _ n = _ • dividedPowerB _ _ (n + 1)
  rw [KBinomial.dividedPower_one, hi, pow_one,
    KBinomial.mul_dividedPower IntegrableModule.mk0_X_pow_ne_one]
  congr 1
  have := qInt_natCast (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (n + 1)
  push_cast at this
  rw [this, ← Finset.sum_range_reflect, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Units.val_mk0]
  congr 1
  omega

variable [Finite I]

variable (out inn k ℓ C d) in
/-- The complex of the type `ν'` is a direct sum of shifts of that of the type `ν`, and the divided
monomials are related in the same way. -/
def IsFlagMultiple (ν' : Fin m' → I × ℕ) (ν : Fin m → I × ℕ) : Prop :=
  HasClass (fun _ : Unit => dividedMonomial C ν) (fun _ => flagComplex out inn k ℓ d ν)
    (flagComplex out inn k ℓ d ν') (dividedMonomial C ν')

/-- Isomorphic schemes of flags give isomorphic complexes. -/
theorem nonempty_flagComplex_iso {ν : Fin m → I × ℕ} {ν' : Fin m' → I × ℕ} {κ : Fin m → I → ℕ}
    {κ' : Fin m' → I → ℕ} (hκ : κ = flagType ν) (hκ' : κ' = flagType ν')
    (f : flagScheme out inn k d κ ⟶ flagScheme out inn k d κ') [IsIso f]
    (hf : f ≫ flagMap out inn k d _ = flagMap out inn k d _) :
    Nonempty (flagComplex out inn k ℓ d ν ≅ flagComplex out inn k ℓ d ν') := by
  subst hκ hκ'
  rw [flagComplex, flagComplex, f.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have e := (AdicComplex.pushforwardComp' (ℓ := ℓ) hf).symm.app (AdicComplex.constant ℓ _) ≪≫
    (AdicComplex.pushforward ℓ (flagMap out inn k d (flagType ν'))).mapIso
      (AdicComplex.pushforwardConstantIso f)
  exact ⟨(shiftFunctor _ _).mapIso e⟩

/-- Steps of type zero may be left out. -/
theorem isFlagMultiple_nil (ν₁ : Fin a → I × ℕ) (ν₂ : Fin b → I × ℕ) (i : I) :
    IsFlagMultiple out inn k ℓ C d (Fin.append ν₁ (Fin.append ![] ν₂))
      (Fin.append ν₁ (Fin.append ![(i, 0)] ν₂)) := by
  classical
  have h₁ : dividedMonomial C (Fin.append ν₁ (Fin.append ![] ν₂)) =
      dividedMonomial C (Fin.append ν₁ (Fin.append ![(i, 0)] ν₂)) := by
    rw [dividedMonomial_append, dividedMonomial_append, dividedMonomial_append,
      dividedMonomial_append, dividedMonomial_single]
    congr 2
    exact (KBinomial.dividedPower_zero _ _).symm
  have h₂ : flagType ![(i, 0)] = ![0] := funext fun r => by
    rw [Subsingleton.elim r 0]
    exact Pi.single_zero i
  obtain ⟨f, hf, hf'⟩ := exists_hom_merge out inn k d (flagType ν₁) (κ := flagType ![])
    (flagType ν₂) rfl
  have : IsIso f := hf' (MorphismProperty.isomorphisms _) (isIso_flagMap_zero _ _ _ _)
  obtain ⟨e⟩ := nonempty_flagComplex_iso (ℓ := ℓ) (by rw [flagType_append, flagType_append])
    (by rw [flagType_append, flagType_append, h₂]; rfl) f hf
  rw [IsFlagMultiple, h₁]
  exact hasClass_of_iso (b := ()) e

variable [Finite Ω]

/-- The dimension of the scheme of flags when one step is refined. -/
theorem card_chartIndex_merge (ν₁ : Fin a → I → ℕ) {κ : Fin m → I → ℕ} (ν₂ : Fin b → I → ℕ)
    {c : I → ℕ} (hκ : ∑ r, κ r = c) :
    Nat.card (ChartIndex out inn (Fin.append ν₁ (Fin.append κ ν₂))) +
        Nat.card (ChartIndex out inn ![c]) =
      Nat.card (ChartIndex out inn (Fin.append ν₁ (Fin.append ![c] ν₂))) +
        Nat.card (ChartIndex out inn κ) := by
  have hc : ∑ r, (![c] : Fin 1 → I → ℕ) r = c := Fin.sum_univ_one _
  have h {q : ℕ} {μ : Fin q → I → ℕ} (hμ : ∑ r, μ r = c) :
      ∑ r, Fin.append μ ν₂ r = c + ∑ r, ν₂ r := by
    simp [Fin.sum_univ_add, hμ]
  rw [card_chartIndex_append out inn rfl (h hκ), card_chartIndex_append out inn rfl (h hc),
    card_chartIndex_append out inn hκ rfl, card_chartIndex_append out inn hc rfl]
  omega

/-- The scheme of flags with one step at a vertex without loops is a point. -/
theorem card_chartIndex_single (hi : ∀ a, out a = i → inn a ≠ i) (n : ℕ) :
    Nat.card (ChartIndex out inn (flagType ![(i, n)])) = 0 := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  rw [card_chartIndex]
  simpa [flagType, Pi.single_apply] using fun a h h' => (hi a h h').elim

/-- The dimension of a Grassmannian. -/
theorem card_chartIndex_pair (hi : ∀ a, out a = i → inn a ≠ i) (m n : ℕ) :
    Nat.card (ChartIndex out inn (flagType (Fin.append ![(i, m)] ![(i, n)]))) = m * n := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  rw [flagType_append, card_chartIndex_append out inn rfl rfl, card_chartIndex_single hi,
    card_chartIndex_single hi, inductionShift]
  simpa [flagType, Pi.single_apply] using fun a h h' => (hi a h' h).elim

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- A block of dimension one may be split off. -/
theorem isFlagMultiple_pair (ν₁ : Fin a → I × ℕ) (ν₂ : Fin b → I × ℕ) (hi : C.d i = 1)
    (hloop : ∀ a, out a = i → inn a ≠ i)
    (hd : ∑ r, flagType (Fin.append ν₁ (Fin.append ![(i, n + 1)] ν₂)) r = d) :
    IsFlagMultiple out inn k ℓ C d
      (Fin.append ν₁ (Fin.append (Fin.append ![(i, 1)] ![(i, n)]) ν₂))
      (Fin.append ν₁ (Fin.append ![(i, n + 1)] ν₂)) := by
  classical
  let c : I → ℕ := Pi.single i (n + 1)
  let κ := flagType (Fin.append ![(i, 1)] ![(i, n)])
  let μ := Fin.append (flagType ν₁) (Fin.append ![c] (flagType ν₂))
  let μ' := Fin.append (flagType ν₁) (Fin.append κ (flagType ν₂))
  have h₁ : flagType ![(i, n + 1)] = ![c] := funext fun r => by
    rw [Subsingleton.elim r 0]
    rfl
  have h₂ : μ = flagType (Fin.append ν₁ (Fin.append ![(i, n + 1)] ν₂)) := by
    rw [flagType_append, flagType_append, h₁]
  have h₃ : μ' = flagType (Fin.append ν₁ (Fin.append (Fin.append ![(i, 1)] ![(i, n)]) ν₂)) := by
    rw [flagType_append, flagType_append]
  have hκ' : κ 0 + κ 1 = c :=
    (Pi.single_add (f := fun _ => ℕ) i 1 n).symm.trans (congrArg _ (add_comm 1 n))
  have hκ : ∑ r, κ r = c := (Fin.sum_univ_two _).trans hκ'
  have hsum {p q : ℕ} (x : Fin p → I → ℕ) (y : Fin q → I → ℕ) :
      ∑ r, Fin.append x y r = ∑ r, x r + ∑ r, y r := by
    simp [Fin.sum_univ_add]
  have hd' : ∑ r, μ' r = d := by
    rw [← hd, ← h₂, hsum, hsum, hsum, hsum, hκ, Fin.sum_univ_one]
    rfl
  have hc (a : Ω) : c (inn a) = 0 ∨ c (out a) = 0 := by
    by_contra! h
    simp only [c, ne_eq, Pi.single_apply, ite_eq_right_iff, not_forall, exists_prop] at h
    exact hloop a h.2.1 h.1.1
  have hcard := (card_chartIndex_pair (out := out) (inn := inn) hloop 1 n).trans (one_mul n)
  have h₄ := card_chartIndex_merge (out := out) (inn := inn) (flagType ν₁) (flagType ν₂) hκ
  rw [← h₁, card_chartIndex_single hloop, hcard, h₁] at h₄
  obtain ⟨e₁⟩ := nonempty_iso_flagComplex out inn k ℓ d _ hd h₂
  obtain ⟨e₂⟩ := nonempty_iso_flagComplex out inn k ℓ d _ (h₃ ▸ hd') h₃
  obtain ⟨e₃⟩ := nonempty_flagImage_iso hℓ hc hκ (d := d) (ν₁ := flagType ν₁)
    (ν₂ := flagType ν₂) (fun j => by rw [← hd, ← h₂, Finset.sum_apply])
    (finrank_hom_constant_flagMap hℓ (i := i) (Pi.single_eq_same i 1) hκ' (by simp [c])
      (fun j hj => Pi.single_eq_of_ne hj _) hc hcard)
  obtain ⟨e₄⟩ := nonempty_shift_biproduct_iso (J := Fin (n + 1)) (flagImage ℓ out inn k d μ)
    (a := fun j => -(2 * j)) (b := (Nat.card (ChartIndex out inn μ') : ℤ))
    (c := (Nat.card (ChartIndex out inn μ) : ℤ)) (t := fun j => n - 2 * j) (fun j => by lia)
  have h₅ : dividedMonomial C (Fin.append ν₁ (Fin.append (Fin.append ![(i, 1)] ![(i, n)]) ν₂)) =
      ∑ j : Fin (n + 1), (RatFunc.X : RatFunc ℚ) ^ (-(n - 2 * j) : ℤ) •
        dividedMonomial C (Fin.append ν₁ (Fin.append ![(i, n + 1)] ν₂)) := by
    rw [← Finset.sum_smul, dividedMonomial_append, dividedMonomial_append, dividedMonomial_append,
      dividedMonomial_single, dividedMonomial_single, dividedPower_one_mul hi, smul_mul_assoc,
      mul_smul_comm, dividedMonomial_append, dividedMonomial_append, dividedMonomial_single]
  rw [IsFlagMultiple, h₅]
  exact hasClass_of_iso_biproduct (fun _ => ()) (fun j : Fin (n + 1) => (n - 2 * j : ℤ))
    (e₂ ≪≫ (shiftFunctor _ _).mapIso e₃ ≪≫ e₄ ≪≫
      biproduct.mapIso fun j => (shiftFunctor _ _).mapIso e₁.symm)

/-- **The complexes of complete flags.** Every type `ν` of flags can be refined to a word `w` such
that `L_w` is a direct sum of shifts of `L_ν`. The divided monomials satisfy the same relation. -/
theorem exists_flagComplex_iso (hC : ∀ i, C.d i = 1) (hloop : ∀ a, out a ≠ inn a)
    (ν : Fin m → I × ℕ) (hν : ∑ r, flagType ν r = d) :
    ∃ (n : ℕ) (w : Fin n → I) (p : ℕ) (t : Fin p → ℤ),
      ∑ r, flagType (fun r => (w r, 1)) r = d ∧ p ≠ 0 ∧
      Nonempty (flagComplex out inn k ℓ d (fun r => (w r, 1)) ≅
        ⨁ fun j => (flagComplex out inn k ℓ d ν)⟦t j⟧) ∧
      dividedMonomial C (fun r => (w r, 1)) =
        (∑ j, (RatFunc.X : RatFunc ℚ) ^ (-t j)) • dividedMonomial C ν := by
  classical
  let R (s s' : Σ m, Fin m → I × ℕ) : Prop := IsFlagMultiple out inn k ℓ C d s.2 s'.2
  have trans {s s' s''} (h : R s s') (h' : R s' s'') : R s s'' := HasClass.trans h .id fun _ => h'
  let L : List (I × ℕ) → Σ m, Fin m → I × ℕ := List.equivSigmaTuple
  have hL {p : ℕ} {l₁ l₂ l : List (I × ℕ)} (x : Fin p → I × ℕ)
      (h : l = l₁ ++ (List.ofFn x ++ l₂)) :
      L l = ⟨_, Fin.append l₁.get (Fin.append x l₂.get)⟩ :=
    (Equiv.eq_symm_apply _).1 (h.trans (by
      change _ = List.ofFn _
      simp [List.ofFn_fin_append]))
  let W (l : List (I × ℕ)) : I → ℕ := (l.map fun p => Pi.single p.1 p.2).sum
  have hW {p : ℕ} (x : Fin p → I × ℕ) : ∑ r, flagType x r = W (List.ofFn x) := by
    simp [W, List.map_ofFn, List.sum_ofFn, flagType]
  have key (l : List (I × ℕ)) : ∀ u : List I, W (u.map (·, 1) ++ l) = d →
      ∃ w : List I, W (w.map (·, 1)) = d ∧ R (L (w.map (·, 1))) (L (u.map (·, 1) ++ l)) := by
    induction l with
    | nil =>
      intro u hu
      rw [List.append_nil] at hu ⊢
      exact ⟨u, hu, hasClass_of_iso (b := ()) (Iso.refl _)⟩
    | cons p l ih =>
      obtain ⟨i, n⟩ := p
      induction n with
      | zero =>
        intro u hu
        obtain ⟨w, hw, hw'⟩ := ih u (by simpa [W] using hu)
        refine ⟨w, hw, trans hw' ?_⟩
        rw [hL (l₁ := u.map (·, 1)) (l₂ := l) (l := u.map (·, 1) ++ l) ![] (by simp),
          hL (l₁ := u.map (·, 1)) (l₂ := l) ![(i, 0)] (by simp)]
        exact isFlagMultiple_nil _ _ _
      | succ n ihn =>
        intro u hu
        obtain ⟨w, hw, hw'⟩ := ihn (u ++ [i]) (by
          rw [← hu]
          simp [W, Pi.single_add, add_assoc, add_left_comm])
        refine ⟨w, hw, trans hw' ?_⟩
        rw [hL (l₁ := u.map (·, 1)) (l₂ := l) (Fin.append ![(i, 1)] ![(i, n)])
            (by rw [List.ofFn_fin_append]; simp),
          hL (l₁ := u.map (·, 1)) (l₂ := l) ![(i, n + 1)] (by simp)]
        exact isFlagMultiple_pair hℓ _ _ (hC i) (fun a h h' => hloop a (h.trans h'.symm)) (by
          rw [hW, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_get, List.ofFn_get, ← hu]
          simp)
  obtain ⟨w, hw, h⟩ := key (List.ofFn ν) [] (by rw [← hν, hW]; rfl)
  have hw' : w.map (·, 1) = List.ofFn fun r => (w.get r, 1) :=
    (congrArg (List.map (·, 1)) (List.ofFn_get w)).symm.trans List.map_ofFn
  have hL' {p : ℕ} (x : Fin p → I × ℕ) : L (List.ofFn x) = ⟨p, x⟩ :=
    List.equivSigmaTuple.apply_symm_apply ⟨p, x⟩
  rw [List.map_nil, List.nil_append, hw', hL', hL'] at h
  rw [hw', ← hW] at hw
  obtain ⟨p, b, t, ⟨e⟩, ht⟩ := h
  refine ⟨_, w.get, p, t, hw, ?_, ⟨e⟩, ht.trans (Finset.sum_smul).symm⟩
  rintro rfl
  have h₀ := (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2
    (biproduct.hom_ext _ _ fun j => j.elim0)) e)
  have := (nonempty_flagScheme_iff out inn k d (flagType fun r => (w.get r, 1))).2 fun i => by
    rw [← hw, Finset.sum_apply]
  exact not_isZero_pushforward_constant (flagMap out inn k d (flagType fun r => (w.get r, 1)))
    ((IsZero.iff_id_eq_zero _).2 ((shiftFunctor _ _).map_injective (h₀.eq_of_src _ _)))

end ComparisonTheorems.GeometricCanonicalBasis
