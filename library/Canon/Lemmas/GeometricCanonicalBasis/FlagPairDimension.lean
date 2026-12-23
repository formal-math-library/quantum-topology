import Canon.Lemmas.GeometricCanonicalBasis.CellDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagGood
import Canon.Lemmas.GeometricCanonicalBasis.FlagLine
import Canon.Lemmas.GeometricCanonicalBasis.PairPaving
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Canon.Lemmas.GeometricCanonicalBasis.WordPaving

/-!
# Morphisms between direct images from schemes of flags

The pairs of stable flags of two given types in one representation form a scheme that is paved by
affine spaces. The cells of this paving count the morphisms between the direct images of the
constant sheaves from the two schemes of flags. In particular there are no morphisms of odd degree.

If the representation is a vector space at one vertex, one of the types consists of one step and the
other one is that of the subspaces of codimension one, then we find the cohomology of a projective
space.

## Main definitions

* `flagImage`: the direct image of the constant sheaf from a scheme of flags.

## Main results

* `finrank_hom_flagImage`: the morphisms between these direct images.
* `finrank_hom_constant_flagMap`: the cohomology of a projective space.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Place

variable {μ : Fin 2 → ℕ} {N : ℕ}

/-- A flag with a first block of dimension one is given by the place of this block. -/
theorem exists_place_eq_ite (hμ : μ 0 = 1) (p : BlockPlacement (level (μ := μ)) (Fin N)) :
    ∃ x : Fin N, ∀ y, p.1 y = if y = x then 0 else 1 := by
  let j₀ : Σ r, Fin (μ r) := ⟨0, ⟨0, by omega⟩⟩
  refine ⟨p.equiv j₀, fun y => ?_⟩
  obtain ⟨j, rfl⟩ := p.equiv.surjective y
  rw [p.apply_equiv]
  obtain ⟨r, a⟩ := j
  fin_cases r
  · rw [if_pos]
    · rfl
    · congr 2
      exact Fin.ext (by have := a.2; simp at this ⊢; omega)
  · rw [if_neg]
    · rfl
    · exact fun h => by simpa [j₀] using congrArg Sigma.fst (p.equiv.injective h)

/-- The first block can have every place. -/
theorem exists_blockPlacement_eq (hμ : μ 0 = 1) (hN : μ 0 + μ 1 = N) (x : Fin N) :
    ∃ p : BlockPlacement (level (μ := μ)) (Fin N), ∀ y, p.1 y = if y = x then 0 else 1 := by
  let e : (Σ r, Fin (μ r)) ≃ Fin N :=
    finSigmaFinEquiv.trans (finCongr (by rw [Fin.sum_univ_two, hN]))
  obtain ⟨x₀, h₀⟩ := exists_place_eq_ite hμ ⟨_, e, rfl⟩
  refine ⟨⟨_, e.trans (Equiv.swap x₀ x), rfl⟩, fun y => ?_⟩
  exact (h₀ (Equiv.swap x₀ x y)).trans (by simp [Equiv.swap_apply_eq_iff])

end Place

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {d : I → ℕ} {i : I} {m m' : ℕ}

/-- The cells of a projective space. -/
theorem exists_cellIndex_equiv {ν : Fin 1 → I → ℕ} {κ : Fin 2 → I → ℕ} (h : κ 0 i = 1)
    (hν : ν 0 = d) (hκ : κ 0 + κ 1 = d) (hd : ∀ j, j ≠ i → d j = 0)
    (hΩ : ∀ a, d (inn a) = 0 ∨ d (out a) = 0) (e : ∀ i, (Σ r, Fin (κ r i)) ≃ Fin (d i)) :
    ∃ x : FlagPlacement d κ × FlagPlacement d ν ≃ Fin (d i),
      ∀ p, Nat.card (CellIndex out inn e p.1.equiv p.2.equiv) = x p := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  have h₀ {j : I} (q : BlockPlacement (level (μ := fun r => ν r j)) (Fin (d j))) (y) :
      q.1 y = 0 := by
    obtain ⟨b, rfl⟩ := q.equiv.surjective y
    rw [q.apply_equiv, level, Fin.val_eq_zero]
  choose x hx using fun p : FlagPlacement d κ × FlagPlacement d ν => exists_place_eq_ite h (p.1 i)
  have hinj : Function.Injective x := fun p q hpq => by
    refine Prod.ext (funext fun j => Subtype.ext (funext fun y => ?_))
      (funext fun j => Subtype.ext (funext fun y => ?_))
    · by_cases hj : j = i
      · subst hj
        rw [hx, hx, hpq]
      · exact (hd j hj ▸ y).elim0
    · rw [h₀, h₀]
  have hsurj : Function.Surjective x := fun y => by
    obtain ⟨q, hq⟩ := exists_blockPlacement_eq (μ := fun r => κ r i) h (congrFun hκ i) y
    let p : FlagPlacement d κ × FlagPlacement d ν := ⟨fun j => if hj : j = i then hj ▸ q else
      ⟨_, e j, rfl⟩, fun j => ⟨_, Fintype.equivFinOfCardEq (by simp [← hν]), rfl⟩⟩
    by_contra! hp
    have h₁ := hx p y
    rw [if_neg (hp p).symm] at h₁
    exact zero_ne_one ((by simp [p, hq] : (p.1 i).1 y = 0).symm.trans h₁)
  refine ⟨.ofBijective x ⟨hinj, hsurj⟩, fun p => ?_⟩
  have hΩ' (a : Ω) (f : Fin (d (inn a)) → Fin (d (out a)) → ℤ) : ∑ y, ∑ z, f y z = 0 := by
    rcases hΩ a with h | h
    · exact Fintype.sum_eq_zero _ fun y => (h ▸ y).elim0
    · exact Fintype.sum_eq_zero _ fun y => Fintype.sum_eq_zero _ fun z => (h ▸ z).elim0
  have := card_cellIndex_eq_sum (out := out) (inn := inn) (e := e) (σ' := p.1.equiv)
    (σ := p.2.equiv) (P := fun j => (p.2 j).1) (P' := fun j => (p.1 j).1)
    (Q := fun j y => level ((e j).symm y)) (fun j => (p.2 j).apply_equiv)
    (fun j => (p.1 j).apply_equiv) (fun j y => by simp)
  simp_rw [h₀, hΩ', lt_self_iff_false, false_and, if_false, Finset.sum_const_zero, add_zero] at this
  rw [Fintype.sum_eq_single i fun j hj => Fintype.sum_eq_zero _ fun y => (hd j hj ▸ y).elim0,
    Fintype.sum_eq_single (x p) fun y hy => Fintype.sum_eq_zero _ fun z => ?_] at this
  · have key (z : Fin (d i)) : (0 < if z = x p then 0 else 1) ∧ z < x p ↔ z < x p :=
      and_iff_right_of_imp fun h => by rw [if_neg h.ne]; exact one_pos
    simp_rw [hx p, if_true, key, Finset.sum_boole] at this
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio] at this
    exact_mod_cast this
  · rw [hx p, hx p, if_neg hy, if_neg]
    split_ifs <;> omega

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
/-- The direct image of the constant sheaf from the scheme of flags. -/
noncomputable abbrev flagImage (out inn : Ω → I) (k : Type u) [Field k] (d : I → ℕ)
    (ν : Fin m → I → ℕ) : AdicComplex ℓ (repSpace out inn k d) :=
  (AdicComplex.pushforward ℓ (flagMap out inn k d ν)).obj (AdicComplex.constant ℓ _)

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- **Morphisms between direct images from schemes of flags.** -/
theorem finrank_hom_flagImage (ν : Fin m → I → ℕ) (ν' : Fin m' → I → ℕ)
    {e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)}
    (he : ∀ i, Monotone fun b => level ((e i).symm b)) (n : ℤ) :
    FiniteDimensional (PadicAlgCl ℓ)
        (flagImage ℓ out inn k d ν ⟶ (flagImage ℓ out inn k d ν')⟦n⟧) ∧
      Module.finrank (PadicAlgCl ℓ)
        (flagImage ℓ out inn k d ν ⟶ (flagImage ℓ out inn k d ν')⟦n⟧) =
      Nat.card {p : FlagPlacement d ν' × FlagPlacement d ν //
        2 * (Nat.card (ChartIndex out inn ν') -
          Nat.card (CellIndex out inn e p.1.equiv p.2.equiv) : ℤ) = n} := by
  have := isProper_flagMap out inn k d ν'
  obtain ⟨ψ, hψ, h⟩ := exists_pairPaving
    (IsPullback.of_hasPullback (flagMap out inn k d ν) (flagMap out inn k d ν')) he
  refine finrank_hom_pushforward_constant hℓ (IsPullback.of_hasPullback _ _)
    (isGood_flagMap hℓ ν) (repSpace out inn k d ↘ Spec (.of k)) hψ (fun p => ?_) n
  obtain ⟨φ, hφ, hover, -, hfac⟩ := exists_flagChart (out := out) (inn := inn) (k := k) p.1.equiv
  obtain ⟨g, hg⟩ := hfac (ψ p ≫ pullback.snd _ _) _ (h p).2.snd
  refine ⟨inferInstance, inferInstance, φ, g, hφ, hg, ?_⟩
  rw [← hover, ← Category.assoc, hg, ← (h p).1, Category.assoc (ψ p ≫ pullback.snd _ _)]

/-- Between the direct images of two flag varieties there are no nonzero morphisms of odd degree. -/
theorem hom_flagImage_eq_zero {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}
    (hν' : ∀ i, ∑ r, ν' r i = d i) {n : ℤ} (hn : Odd n)
    (f : flagImage ℓ out inn k d ν ⟶ (flagImage ℓ out inn k d ν')⟦n⟧) : f = 0 := by
  choose e he using fun i => exists_monotone_level (hν' i)
  obtain ⟨_, h⟩ := finrank_hom_flagImage (out := out) (inn := inn) hℓ ν ν' he n
  have : IsEmpty {p : FlagPlacement d ν' × FlagPlacement d ν //
      2 * (Nat.card (ChartIndex out inn ν') -
        Nat.card (CellIndex out inn e p.1.equiv p.2.equiv) : ℤ) = n} :=
    ⟨fun p => Int.not_even_iff_odd.2 hn (p.2 ▸ even_two_mul _)⟩
  rw [Nat.card_of_isEmpty, Module.finrank_zero_iff] at h
  exact Subsingleton.elim _ _

/-- **The cohomology of a projective space.** -/
theorem finrank_hom_constant_flagMap {κ : Fin 2 → I → ℕ} {n : ℕ} (h : κ 0 i = 1)
    (hκ : κ 0 + κ 1 = d) (hn : d i = n + 1) (hd : ∀ j, j ≠ i → d j = 0)
    (hΩ : ∀ a, d (inn a) = 0 ∨ d (out a) = 0) (hcard : Nat.card (ChartIndex out inn κ) = n)
    (m : ℤ) : Module.finrank (PadicAlgCl ℓ) (AdicComplex.constant ℓ (Spec (.of k)) ⟶
      ((AdicComplex.pushforward ℓ (flagMap out inn k d κ ≫ (repSpace out inn k d ↘ _))).obj
        (AdicComplex.constant ℓ _))⟦m⟧) = Nat.card {j : Fin (n + 1) // (2 * j : ℤ) = m} := by
  choose e he using fun j => exists_monotone_level (μ := fun r => κ r j) (n := d j) (by
    rw [Fin.sum_univ_two, ← hκ]; rfl)
  obtain ⟨x, hx⟩ := exists_cellIndex_equiv (d := d) (ν := ![d]) h rfl hκ hd hΩ e
  have := isIso_flagMap out inn k d ![d] rfl
  have := isIso_repSpace_over (k := k) hΩ
  let s := repSpace out inn k d ↘ Spec (.of k)
  let S := AdicComplex.pushforward ℓ s
  let φ := (LinearEquiv.ofBijective (S.mapLinearMap (PadicAlgCl ℓ)
    (X := flagImage ℓ out inn k d ![d]) (Y := (flagImage ℓ out inn k d κ)⟦m⟧))
    ⟨S.map_injective, S.map_surjective⟩).trans (Linear.homCongr _
      ((AdicComplex.pushforwardComp ℓ _ s).app _ ≪≫ AdicComplex.pushforwardConstantIso _)
      ((S.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso
        ((AdicComplex.pushforwardComp ℓ _ s).app _)))
  refine φ.finrank_eq.symm.trans ((finrank_hom_flagImage hℓ _ _ he m).2.trans
    (Nat.card_congr ((x.trans ((finCongr hn).trans Fin.revPerm)).subtypeEquiv fun p => ?_)))
  have := (x p).2
  rw [hx, hcard]
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, finCongr_apply, Fin.val_cast]
  lia

end ComparisonTheorems.GeometricCanonicalBasis
