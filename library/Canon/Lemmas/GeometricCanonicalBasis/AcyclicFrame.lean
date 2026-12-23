import Canon.Lemmas.GeometricCanonicalBasis.ActionSummands
import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.FrameDimension
import Canon.Lemmas.GeometricCanonicalBasis.FullFlagFrame
import Canon.Lemmas.GeometricCanonicalBasis.IdempotentComplete

/-!
# Frames of quivers without oriented cycles

Let the complexes `L_w` of complete flags, for a quiver without oriented cycles, be inverse images
of complexes on a scheme `Y` on which the algebra of the quiver acts. Then they are direct sums of
shifts of complexes `M b`, for the members `b` of Lusztig's canonical basis, and these complexes are
a frame.

## Main results

* `exists_iso_flagComplex`: the complexes `M b`.
* `isFrame_of_iso_flagComplex`: they are a frame.
-/

universe u w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry QuantumGroup LusztigAlgebraB KLRAlgebra

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Monomials

variable {I : Type*} (C : CartanDatum I)

/-- The product of divided powers for a sequence of pairs `(i, 1)` is a monomial. -/
theorem dividedMonomial_one {m : ℕ} (w : Fin m → I) : dividedMonomial C (fun r => (w r, 1)) =
    LusztigAlgebraB.mk C (LusztigFree.word (List.ofFn w)) := by
  rw [dividedMonomial_eq, ← coe_integralWord, ← prod_dividedPower_simpleWord, simpleWord]
  simp only [List.map_ofFn, Function.comp_def]

variable {C} in
/-- If a monomial is a sum of multiples of members of the canonical basis by powers of `q`, it is
also the sum with the inverse powers, since both are fixed by the bar involution. -/
theorem mk_word_eq_sum_neg {w : List I} {n : ℕ} {b : Fin n → LusztigAlgebraB C} {s : Fin n → ℤ}
    (hb : ∀ j, b j ∈ canonicalBasis C)
    (h : LusztigAlgebraB.mk C (LusztigFree.word w) = ∑ j, (RatFunc.X : RatFunc ℚ) ^ s j • b j) :
    LusztigAlgebraB.mk C (LusztigFree.word w) = ∑ j, (RatFunc.X : RatFunc ℚ) ^ (-s j) • b j := by
  have h1 := congrArg (bar C) h
  rw [bar_mk, LusztigFree.bar_word, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bar_smul, ratFuncBar_X_zpow, bar_eq_of_mem_canonicalBasis C (hb j)]

end Monomials

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : CartanDatum I} {d : I → ℕ}

open Classical in
/-- **The complexes of complete flags and the canonical basis.** Let the complexes `L_i` of complete
flags of dimension vector `d` be shifted inverse images of complexes on a scheme `Y`. Let the dots
and crossings of the algebra of a quiver without oriented cycles act on morphisms to these complexes
that are given by polynomials. If `Y` can be chosen such that the polynomials act faithfully up to
any given degree, the `L_i` are direct sums of shifts of complexes `M b` with the multiplicities of
the members `b` of the canonical basis in the monomials of the sequences `i`. -/
theorem exists_iso_flagComplex [hd : Fact (∀ i, C.pairing i i = 2)] {O : Type*} [LinearOrder O]
    {Γ : Quiver.{w} I} {r : I → O} (hr : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → r i < r j)
    (hΓ : ∀ i j, i ≠ j →
      C.pairing i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ))
    {ν : Multiset I} (hν : Multiset.toFinsupp ν = Finsupp.equivFunOnFinite.symm d)
    (hY : ∀ D : ℕ, ∃ (Y : Scheme.{u}) (f : repSpace out inn k d ⟶ Y) (c : ℤ) (E : AdicComplex ℓ Y)
      (L : Seq ν → AdicComplex ℓ Y)
      (φ : ∀ i, MvPolynomial (Fin (Multiset.card ν)) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
        ∀ n : ℤ, ShiftedHom E (L i) n) (N : I → ℕ), IsQuiverAction φ Γ C.pairing ∧
      (∀ i f, f.totalDegree ≤ D → φ i f = 0 → f = 0) ∧
      (∀ (i j : Seq ν) (t : ℤ), Module.Finite (PadicAlgCl ℓ) (ShiftedHom (L i) (L j) t) ∧
        Module.finrank (PadicAlgCl ℓ) (ShiftedHom (L i) (L j) t) ≤
          Nat.card (flagCells C.pairing N i j t)) ∧
      ∀ i, Nonempty (((AdicComplex.pullback ℓ f).obj (L i))⟦c⟧ ≅
        flagComplex out inn k ℓ d fun a => (i a, 1))) :
    ∃ M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d), ∀ {m : ℕ} (w : Fin m → I),
      ∑ r, flagType (fun r => (w r, 1)) r = d →
        ∃ (n : ℕ) (b : Fin n → CanonicalMember C d) (s : Fin n → ℤ),
          Nonempty (flagComplex out inn k ℓ d (fun r => (w r, 1)) ≅ ⨁ fun r => (M (b r))⟦s r⟧) ∧
          dividedMonomial C (fun r => (w r, 1)) =
            ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • ((b r).1 : LusztigAlgebraB C) := by
  obtain ⟨D, hD⟩ := exists_iso_of_isQuiverAction (K := PadicAlgCl ℓ) Γ r hr hΓ ν
  obtain ⟨Y, f, c, E, L, φ, N, hφ, hinj, hfin, hL⟩ := hY D
  obtain ⟨M, hM⟩ := hD φ N hφ hinj hfin
  let F := AdicComplex.pullback ℓ f
  have hmem (b : LusztigAlgebraB C) :
      b ∈ canonicalBasis C ∧ b ∈ weightSpace C (Multiset.toFinsupp ν) ↔
        b ∈ canonicalBasis C ∧ b ∈ weightSpace C (Finsupp.equivFunOnFinite.symm d) := by rw [hν]
  refine ⟨fun b => (F.obj (M ⟨b.1, (hmem _).2 b.2⟩))⟦c⟧, fun {m} w hw => ?_⟩
  have hwν : Finset.univ.val.map w = ν := by
    refine Multiset.toFinsupp.injective (hν ▸ Finsupp.ext fun i => ?_)
    refine Eq.trans ?_ (congrFun hw i)
    rw [Multiset.toFinsupp_apply, Multiset.count_map]
    simp [flagType, Pi.single_apply, Finset.card_def, Finset.sum_apply]
  obtain rfl : m = Multiset.card ν := by
    rw [← hwν, Multiset.card_map]
    exact (Finset.card_fin m).symm
  obtain ⟨n, b, s, ⟨e⟩, hb⟩ := hM ⟨w, hwν⟩
  refine ⟨n, fun j => ⟨(b j).1, (hmem _).1 (b j).2⟩, s, ⟨?_⟩, ?_⟩
  · exact (hL ⟨w, hwν⟩).some.symm ≪≫ (shiftFunctor _ c).mapIso (F.mapIso e ≪≫ F.mapBiproduct _) ≪≫
      (shiftFunctor _ c).mapBiproduct _ ≪≫ biproduct.mapIso fun j =>
        (shiftFunctor _ c).mapIso ((F.commShiftIso (s j)).app _) ≪≫ shiftComm _ _ _
  · rw [dividedMonomial_one]
    exact mk_word_eq_sum_neg (fun j => (b j).2.1) hb

open Classical in
/-- A family of complexes `M b` is a frame if the complexes of complete flags are direct sums of
shifts of the `M b` as the canonical basis predicts, if the dimensions of the spaces of morphisms
between them are the numbers of cells of pairs of flags, and if every `L_ν` has a complex of
complete flags that is a direct sum of shifts of `L_ν` as the divided powers predict. -/
theorem isFrame_of_iso_flagComplex (hC : ∀ i, C.d i = 1)
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
    (hM : ∀ {m : ℕ} (w : Fin m → I), ∑ r, flagType (fun r => (w r, 1)) r = d →
      ∃ (n : ℕ) (b : Fin n → CanonicalMember C d) (s : Fin n → ℤ),
        Nonempty (flagComplex out inn k ℓ d (fun r => (w r, 1)) ≅ ⨁ fun r => (M (b r))⟦s r⟧) ∧
        dividedMonomial C (fun r => (w r, 1)) =
          ∑ r, (RatFunc.X : RatFunc ℚ) ^ (-s r) • ((b r).1 : LusztigAlgebraB C))
    (hdim : ∀ {n : ℕ} (w w' : Fin n → I),
      ∑ r, flagType (fun r => (w r, 1)) r = d → ∑ r, flagType (fun r => (w' r, 1)) r = d →
      ∀ t : ℤ, Module.Finite (PadicAlgCl ℓ) (flagComplex out inn k ℓ d (fun r => (w r, 1)) ⟶
          (flagComplex out inn k ℓ d fun r => (w' r, 1))⟦t⟧) ∧
        Module.finrank (PadicAlgCl ℓ) (flagComplex out inn k ℓ d (fun r => (w r, 1)) ⟶
          (flagComplex out inn k ℓ d fun r => (w' r, 1))⟦t⟧) =
            Nat.card (flagCells C.pairing d w w' t))
    (hdiv : ∀ {m : ℕ} (ν : Fin m → I × ℕ), ∑ r, flagType ν r = d →
      ∃ (n : ℕ) (w : Fin n → I) (p : ℕ) (t : Fin p → ℤ),
        ∑ r, flagType (fun r => (w r, 1)) r = d ∧ p ≠ 0 ∧
        Nonempty (flagComplex out inn k ℓ d (fun r => (w r, 1)) ≅
          ⨁ fun j => (flagComplex out inn k ℓ d ν)⟦t j⟧) ∧
        dividedMonomial C (fun r => (w r, 1)) =
          (∑ j, (RatFunc.X : RatFunc ℚ) ^ (-t j)) • dividedMonomial C ν) : IsFrame C M := by
  have := Fintype.ofFinite I
  obtain ⟨h1, h2, h3⟩ := hom_of_finrank_eq_natCard_flagCells (PadicAlgCl ℓ) hC (d := d)
    (B := {b | b ∈ canonicalBasis C ∧ b ∈ weightSpace C (Finsupp.equivFunOnFinite.symm d)})
    (fun b hb => hb.1) (fun b hb => hb.2) M rfl
    (fun w => flagComplex out inn k ℓ d fun r => (w r, 1))
    (fun w hw => dividedMonomial_one C w ▸ hM w hw) hdim
  exact isFrame_of_fullFlags (fun {b b' n} f => h1 b b' n f) (fun {b} f => h2 b f) h3 hM hdiv

end ComparisonTheorems.GeometricCanonicalBasis
