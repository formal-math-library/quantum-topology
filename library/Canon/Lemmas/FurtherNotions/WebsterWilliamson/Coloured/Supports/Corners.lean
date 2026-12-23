import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LocalForm
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.FreeValues
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Minors

/-!
# Sections with support in the matrices of given ranks

Let square matrices on a space deform freely. On the closed subspace where their first columns are
zero, the matrices of given ranks are the zeros of bordered minors, which have free values. This
gives a bound for the degrees of the sections of constant sheaves with support there.

## Main definition

* `WebsterWilliamson.columnFunctions φ J`: the entries of the first columns.

## Main results

* `WebsterWilliamson.DeformFreely.haveFreeValues`: the bordered minors have free values.
* `FurtherNotions.WebsterWilliamson.isZero_restriction_closedPart_columns`: the degrees.
-/

open CategoryTheory DerivedCategory Limits Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

section

variable {k : Type} [CommRing k] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)]

variable {ι : Type} {m : ι → ℕ} (φ : ∀ t, Map T (matrixStack (m t) k))

/-- The entries of the first columns of the matrices. -/
def columnFunctions (J : ι → ℕ) : Set (SemiInvariant T) :=
  {c | ∃ t i, ∃ j : Fin (m t), (j : ℕ) < J t ∧ .ofSubsingleton
    (fun _ _ _ x ↦ matrixStack.points _ ((φ t).onPoints x) i j)
      (fun _ _ _ _ _ _ g x ↦ congr($((φ t).onPoints_mapPoint g x) i j).symm) = c}

variable {a : ι → ℕ} (r s : ∀ t, Fin (a t) → Fin (m t))

/-- The bordered minor of one of the matrices. -/
def borderedFunction (b : Σ t, Fin (m t) × Fin (m t)) : SemiInvariant T :=
  .ofSubsingleton (fun A _ _ x ↦ (matrixStack.points A ((φ b.1).onPoints x)).borderedMinor (r b.1)
    (s b.1) b.2.1 b.2.2) fun _ B _ _ _ _ g x ↦ (map_borderedMinor _ _ _ g.toRingHom _ _).trans <|
      congrArg (fun M : Matrix (Fin _) (Fin _) B ↦ M.borderedMinor _ _ _ _)
        ((φ b.1).onPoints_mapPoint g x).symm

/-- The product of the determinants of square blocks of the matrices. -/
def minorFunction [Fintype ι] : SemiInvariant T :=
  .ofSubsingleton (fun _ _ _ x ↦
    ∏ t, ((matrixStack.points _ ((φ t).onPoints x)).submatrix (r t) (s t)).det)
      fun _ B _ _ _ _ g x ↦ (map_prod g _ _).trans <| Finset.prod_congr rfl fun t _ ↦
        (g.toRingHom.map_det _).trans <| congrArg (fun M : Matrix (Fin _) (Fin _) B ↦
          (M.submatrix (r t) (s t)).det) ((φ t).onPoints_mapPoint g x).symm

end

variable {k : Type} [Field k] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {ι : Type} [Fintype ι]
  {m : ι → ℕ} {φ : ∀ t, Map T (matrixStack (m t) k)} {a : ι → ℕ} {r s : ∀ t, Fin (a t) → Fin (m t)}

/-- **Bordered minors have free values** where the square blocks are invertible, if the matrices
deform freely, also for matrices whose first columns are zero. -/
theorem DeformFreely.haveFreeValues (h : DeformFreely φ) {V : OpenPart T}
    (hV : V.1 ≤ (minorFunction φ r s).openPart.1) (J : ι → ℕ) :
    HaveFreeValues V (columnFunctions φ J) fun b : {b : Σ t, Fin (m t) × Fin (m t) //
      b.2.1 ∉ Set.range (r b.1) ∧ b.2.2 ∉ Set.range (s b.1) ∧ J b.1 ≤ b.2.2} ↦
        borderedFunction φ r s b := by
  classical
  intro A _ _ I hI x hx hJ v hv
  have h₁ (t) : IsUnit ((matrixStack.points _ ((φ t).onPoints x)).submatrix (r t) (s t)).det :=
    (IsUnit.prod_univ_iff.1 (hV _ _ _ hx)) t
  choose N hN hN' hN'' using fun t ↦ exists_borderedMinor_eq ⟨2, hI⟩ (h₁ t)
    (K := {j | (j : ℕ) < J t}) (fun i j hj ↦ hJ _ ⟨t, i, j, hj, rfl⟩)
    (v := fun i j ↦ if h : i ∉ Set.range (r t) ∧ j ∉ Set.range (s t) ∧ J t ≤ j then
      v ⟨⟨t, i, j⟩, h⟩ else 0) fun i hi j hj hj' ↦ by
        rw [dif_pos ⟨hi, hj, not_lt.1 hj'⟩]
        exact hv ⟨⟨t, i, j⟩, hi, hj, not_lt.1 hj'⟩
  obtain ⟨y, hy, hy'⟩ := h hI x N fun t ↦ (hN t).symm
  refine ⟨y, hy, ?_, fun ⟨⟨t, i, j⟩, hi, hj, hj'⟩ ↦ ?_⟩
  · rintro _ ⟨t, i, j, hj, rfl⟩
    exact congr($(hy' t) i j).trans (hN' t i j hj)
  · refine (congrArg (fun M : Matrix (Fin _) (Fin _) A ↦ M.borderedMinor _ _ _ _) (hy' t)).trans
      ((hN'' t i hi j hj (not_lt.2 hj')).trans (dif_pos ⟨hi, hj, hj'⟩))

end WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

/-- The number of the places outside `a` rows and `a` columns and outside the first columns. -/
theorem le_natCard_places {ι : Type*} [Fintype ι] {m a : ι → ℕ} (r s : ∀ t, Fin (a t) → Fin (m t))
    (J : ι → ℕ) : ∑ t, (m t - a t) * (m t - a t - J t) ≤
      Nat.card {b : Σ t, Fin (m t) × Fin (m t) // b.2.1 ∉ Set.range (r b.1) ∧
        b.2.2 ∉ Set.range (s b.1) ∧ J b.1 ≤ b.2.2} := by
  classical
  have h₁ {m a : ℕ} (r : Fin a → Fin m) (J : ℕ) :
      m - a - J ≤ Nat.card {j : Fin m // j ∉ Set.range r ∧ J ≤ j} := by
    have h : Finset.univ.filter (fun j : Fin m ↦ j ∉ Set.range r ∧ J ≤ j) =
        (Finset.univ.image r ∪ Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < J)ᶜ := by
      ext j
      simp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h, Finset.card_compl, Fintype.card_fin,
      Nat.sub_sub]
    refine Nat.sub_le_sub_left ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) m
    · exact Finset.card_image_le.trans_eq (Finset.card_fin a)
    · exact (Finset.card_le_card_of_injOn Fin.val
        (fun j hj ↦ Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hj).2))
          Fin.val_injective.injOn).trans_eq (Finset.card_range J)
  let e : {b : Σ t, Fin (m t) × Fin (m t) // b.2.1 ∉ Set.range (r b.1) ∧
        b.2.2 ∉ Set.range (s b.1) ∧ J b.1 ≤ b.2.2} ≃ Σ t, {i // i ∉ Set.range (r t) ∧ 0 ≤ i.1} ×
          {j // j ∉ Set.range (s t) ∧ J t ≤ j} :=
    { toFun b := ⟨b.1.1, ⟨b.1.2.1, b.2.1, zero_le⟩, b.1.2.2, b.2.2⟩
      invFun b := ⟨⟨b.1, b.2.1, b.2.2⟩, b.2.1.2.1, b.2.2.2⟩ }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [Nat.card_prod]
  exact Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul (h₁ (r t) 0) (h₁ (s t) (J t))

open _root_.WebsterWilliamson QuotientStack Charts _root_.StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {ι : Type} [Fintype ι]
  {m : ι → ℕ} {φ : ∀ t, Map T (matrixStack (m t) k)} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type}
  [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O]

/-- **Semi-purity for matrices of given ranks.** Let square matrices of sizes `m t` on a space
deform freely, and let them have the ranks `a t` on a closed subspace. On the closed subspace where
their first `J t` columns are zero, the sections of the constant sheaf with support there lie in
degrees at least twice the sum of the numbers `(m t - a t) * (m t - a t - J t)`. -/
theorem isZero_restriction_closedPart_columns (h : DeformFreely φ) (J a : ι → ℕ) {q : Oˣ}
    (hq : (q : O) = Nat.card k) (u : Oˣ) {U V : OpenPart T}
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : T.Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ t, (matrixStack.points L ((φ t).onPoints x)).rank = a t) {j : ℤ}
    (hj : j < 2 * (∑ t, (m t - a t) * (m t - a t - J t) : ℕ)) :
    IsZero ((Charts.restriction F O V).obj ((Plus.homologyFunctor _ j).obj
      ((closedPart F O U true).obj ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ O) (scalarAut _ u) (columnFunctions φ J)))))) := by
  refine isZero_restriction_of_cover (T := {V' | V'.1 ≤ U.1 ∨ V'.1 ≤ V.1 ∧
    ∃ r s : ∀ t, Fin (a t) → Fin (m t), V'.1 ≤ (minorFunction φ r s).openPart.1})
      (fun L _ _ x hx ↦ ?_) ?_
  · by_cases hxU : x ∈ U.1 L
    · exact ⟨U, .inl le_rfl, hxU⟩
    choose r s hrs using fun t ↦ exists_isUnit_submatrix (hU L x hx hxU t)
    obtain ⟨V', hV'⟩ := OpenPart.exists_inter V (minorFunction φ r s).openPart
    refine ⟨V', .inr ⟨fun A _ _ y hy ↦ ((hV' A y).1 hy).1, r, s, fun A _ _ y hy ↦
      ((hV' A y).1 hy).2⟩, (hV' L x).2 ⟨hx, IsUnit.prod_univ_iff.2 fun t ↦ ?_⟩⟩
    exact (isUnit_iff_isUnit_det _).1 (hrs t)
  · rintro V' (hV' | ⟨hV', r, s, hrs⟩)
    · obtain ⟨τ, η, hτ⟩ := exists_isLocalisation_closedPart (F := F) (R := O) U
      exact (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
        (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_true_iff _).1 (hτ.2.2 _) j) p
          (hV' _ _ _ hp)
    · refine isZero_restriction_closedPart_of_haveFreeValues (h.haveFreeValues hrs J) hq u
        (fun L _ _ x hx hxU b ↦ ?_) (hj.trans_le ?_)
      · exact borderedMinor_eq_zero ((isUnit_iff_isUnit_det _).2 ((IsUnit.prod_univ_iff.1
          (hrs _ _ _ hx)) b.1.1)) (hU L x (hV' _ _ _ hx) hxU _).le _ _
      · exact_mod_cast Nat.mul_le_mul_left 2 (le_natCard_places r s J)

end FurtherNotions.WebsterWilliamson
