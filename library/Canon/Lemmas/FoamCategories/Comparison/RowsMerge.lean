/-
Two Koszul factors as one.
-/
import Canon.Lemmas.FoamCategories.Comparison.RowsFactor

/-!
# Two Koszul factors as one

The tensor product of two Koszul factorizations is the Koszul factorization of all their rows, so
two first factors that are such factorizations can be replaced by one.

* `FoamCat.Koszul.rowPair`: the sets of all rows and the pairs of sets of rows.
* `FoamCat.Koszul.differential_append`: the differential of all rows.
* `FoamCat.ColouredKR.sameTotal_merge`: the replacement, in both directions.
-/

namespace FoamCat.Koszul

variable {R : Type*} [CommRing R] {c₁ c₂ : ℕ}

/-- A set of rows of each family as one set of all rows. -/
def rowPair (c₁ c₂ : ℕ) :
    Finset (Fin c₁) × Finset (Fin c₂) ≃ Finset (Fin (c₁ + c₂)) :=
  Finset.sumEquiv.symm.toEquiv.trans finSumFinEquiv.finsetCongr

/-- The rows of the first family in a pair. -/
theorem castAdd_mem_rowPair {S : Finset (Fin c₁)} {T : Finset (Fin c₂)} {r : Fin c₁} :
    Fin.castAdd c₂ r ∈ rowPair c₁ c₂ (S, T) ↔ r ∈ S := by
  simp [rowPair, ← finSumFinEquiv_apply_left]

/-- The rows of the second family in a pair. -/
theorem natAdd_mem_rowPair {S : Finset (Fin c₁)} {T : Finset (Fin c₂)} {r : Fin c₂} :
    Fin.natAdd c₁ r ∈ rowPair c₁ c₂ (S, T) ↔ r ∈ T := by
  simp [rowPair, ← finSumFinEquiv_apply_right]

/-- The size of a pair. -/
theorem card_rowPair (S : Finset (Fin c₁)) (T : Finset (Fin c₂)) :
    (rowPair c₁ c₂ (S, T)).card = S.card + T.card := by
  simp [rowPair]

/-- The sum over a pair. -/
theorem sum_rowPair {M : Type*} [AddCommMonoid M] (f : Fin c₁ → M) (g : Fin c₂ → M)
    (S : Finset (Fin c₁)) (T : Finset (Fin c₂)) :
    ∑ r ∈ rowPair c₁ c₂ (S, T), Fin.append f g r = ∑ r ∈ S, f r + ∑ r ∈ T, g r := by
  simp [rowPair, Finset.sum_disjSum]

/-- Sets of rows are equal when they agree on both families. -/
theorem finset_ext_rows {U V : Finset (Fin (c₁ + c₂))}
    (h₁ : ∀ r, Fin.castAdd c₂ r ∈ U ↔ Fin.castAdd c₂ r ∈ V)
    (h₂ : ∀ r, Fin.natAdd c₁ r ∈ U ↔ Fin.natAdd c₁ r ∈ V) : U = V :=
  Finset.ext fun r => Fin.addCases h₁ h₂ r

/-- **The differential of all rows** on a pair. -/
theorem differential_append (a₁ b₁ : Fin c₁ → R) (a₂ b₂ : Fin c₂ → R)
    (y : Finset (Fin (c₁ + c₂)) →₀ R) (y₁ : Finset (Fin c₁) →₀ R) (y₂ : Finset (Fin c₂) →₀ R)
    (S : Finset (Fin c₁)) (T : Finset (Fin c₂))
    (h₁ : ∀ S', y₁ S' = y (rowPair c₁ c₂ (S', T))) (h₂ : ∀ T', y₂ T' = y (rowPair c₁ c₂ (S, T'))) :
    differential (Fin.append a₁ a₂) (Fin.append b₁ b₂) y (rowPair c₁ c₂ (S, T)) =
      differential a₁ b₁ y₁ S + (-1) ^ S.card * differential a₂ b₂ y₂ T := by
  have hne : ∀ (r : Fin c₁) (q : Fin c₂), Fin.natAdd c₁ q ≠ Fin.castAdd c₂ r := fun r q e => by
    have := congrArg Fin.val e
    simp at this
    omega
  have hins₁ : ∀ r, insert (Fin.castAdd c₂ r) (rowPair c₁ c₂ (S, T)) =
      rowPair c₁ c₂ (insert r S, T) := fun r => finset_ext_rows
    (fun q => by simp [castAdd_mem_rowPair])
    fun q => by simp [natAdd_mem_rowPair, hne]
  have hins₂ : ∀ r, insert (Fin.natAdd c₁ r) (rowPair c₁ c₂ (S, T)) =
      rowPair c₁ c₂ (S, insert r T) := fun r => finset_ext_rows
    (fun q => by simp [castAdd_mem_rowPair, (hne q r).symm])
    fun q => by simp [natAdd_mem_rowPair]
  have her₁ : ∀ r, (rowPair c₁ c₂ (S, T)).erase (Fin.castAdd c₂ r) =
      rowPair c₁ c₂ (S.erase r, T) := fun r => finset_ext_rows
    (fun q => by simp [castAdd_mem_rowPair])
    fun q => by simp [natAdd_mem_rowPair, hne]
  have her₂ : ∀ r, (rowPair c₁ c₂ (S, T)).erase (Fin.natAdd c₁ r) =
      rowPair c₁ c₂ (S, T.erase r) := fun r => finset_ext_rows
    (fun q => by simp [castAdd_mem_rowPair, (hne q r).symm])
    fun q => by simp [natAdd_mem_rowPair]
  have hlt : (∀ q r : Fin c₁, Fin.castAdd c₂ q < Fin.castAdd c₂ r ↔ q < r) ∧
      (∀ q r : Fin c₂, Fin.natAdd c₁ q < Fin.natAdd c₁ r ↔ q < r) ∧
      (∀ (q : Fin c₁) (r : Fin c₂), Fin.castAdd c₂ q < Fin.natAdd c₁ r) ∧
      ∀ (q : Fin c₂) (r : Fin c₁), ¬Fin.natAdd c₁ q < Fin.castAdd c₂ r := by
    refine ⟨fun q r => Iff.rfl, fun q r => ?_, fun q r => ?_, fun q r => ?_⟩ <;>
      rw [Fin.lt_def] <;> simp <;> omega
  have hfilter₁ : ∀ (A : Finset (Fin c₁)) (B : Finset (Fin c₂)) (r : Fin c₁),
      (placeSign (rowPair c₁ c₂ (A, B)) (Fin.castAdd c₂ r) : R) = placeSign A r := fun A B r => by
    rw [placeSign, placeSign, show (rowPair c₁ c₂ (A, B)).filter (· < Fin.castAdd c₂ r) =
      rowPair c₁ c₂ (A.filter (· < r), ∅) from finset_ext_rows
        (fun q => by simp [castAdd_mem_rowPair, hlt])
        (fun q => by simp [natAdd_mem_rowPair, hlt]), card_rowPair]
    simp
  have hfilter₂ : ∀ (A : Finset (Fin c₁)) (B : Finset (Fin c₂)) (r : Fin c₂),
      (placeSign (rowPair c₁ c₂ (A, B)) (Fin.natAdd c₁ r) : R) =
        (-1) ^ A.card * placeSign B r := fun A B r => by
    rw [placeSign, placeSign, show (rowPair c₁ c₂ (A, B)).filter (· < Fin.natAdd c₁ r) =
      rowPair c₁ c₂ (A, B.filter (· < r)) from finset_ext_rows
        (fun q => by simp [castAdd_mem_rowPair, hlt])
        (fun q => by simp [natAdd_mem_rowPair, hlt]), card_rowPair, pow_add]
  simp only [differential_eq, raising, lowering, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Fin.sum_univ_add, Fin.append_left, Fin.append_right, wedge_apply, contract_apply,
    castAdd_mem_rowPair, natAdd_mem_rowPair, hins₁, hins₂, her₁, her₂, hfilter₁, hfilter₂,
    ← h₁, ← h₂, mul_add, Finset.mul_sum]
  have e₁ : ∀ r, ((-1 : R) ^ S.card * (if r ∈ T then placeSign (T.erase r) r * y₂ (T.erase r)
      else 0)) = if r ∈ T then (-1) ^ S.card * placeSign (T.erase r) r * y₂ (T.erase r) else 0 :=
    fun r => by split_ifs <;> ring
  have e₂ : ∀ r, ((-1 : R) ^ S.card * (if r ∈ T then 0
      else placeSign (insert r T) r * y₂ (insert r T))) =
      if r ∈ T then 0 else (-1) ^ S.card * placeSign (insert r T) r * y₂ (insert r T) :=
    fun r => by split_ifs <;> ring
  simp only [← mul_left_comm (a₂ _), ← mul_left_comm (b₂ _), e₁, e₂]
  abel

end FoamCat.Koszul

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ : Type} [CommRing k] {wt : σ → ℤ} {γ : ℤ} {c₁ c₂ : ℕ} {L : List (Factor k σ)}
  {G₁ G₂ G : Factor k σ} {a₁ b₁ : Fin c₁ → MvPolynomial σ k}
  {a₂ b₂ : Fin c₂ → MvPolynomial σ k}

/-- **Two first factors that are Koszul factorizations are one.** -/
theorem sameTotal_merge {e₁ : G₁.Gen ≃ Finset (Fin c₁)} {e₂ : G₂.Gen ≃ Finset (Fin c₂)}
    {e : G.Gen ≃ Finset (Fin (c₁ + c₂))}
    (h₁ : IsKoszulHead (listFamily (G₁ :: G₂ :: L)) a₁ b₁ e₁)
    (h₂ : IsKoszulHead (listFamily (G₂ :: L)) a₂ b₂ e₂)
    (h : IsKoszulHead (listFamily (G :: L)) (Fin.append a₁ a₂) (Fin.append b₁ b₂) e)
    (hq : ∀ S T, G.qDegree (e.symm (rowPair c₁ c₂ (S, T))) =
      G₁.qDegree (e₁.symm S) + G₂.qDegree (e₂.symm T)) :
    SameTotal wt wt γ (listFamily (G₁ :: G₂ :: L)) (listFamily (G :: L)) ∧
      SameTotal wt wt γ (listFamily (G :: L)) (listFamily (G₁ :: G₂ :: L)) := by
  classical
  let κ : (∀ i, (listFamily (G₁ :: G₂ :: L) i).Gen) ≃ ∀ i, (listFamily (G :: L) i).Gen :=
    (joinEquiv (F := listFamily (G₁ :: G₂ :: L)) e₁).symm.trans <|
      ((joinEquiv (F := listFamily (G₂ :: L)) e₂).symm.prodCongr (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
      ((Equiv.refl _).prodCongr ((Equiv.prodComm _ _).trans (rowPair c₁ c₂))).trans
        (joinEquiv (F := listFamily (G :: L)) e)
  have hκ : ∀ g S T, κ (join (F := listFamily (G₁ :: G₂ :: L)) e₁
      (join (F := listFamily (G₂ :: L)) e₂ g T) S) =
        join (F := listFamily (G :: L)) e g (rowPair c₁ c₂ (S, T)) := fun g S T => by
    simp only [κ, Equiv.trans_apply]
    rw [show join (F := listFamily (G₁ :: G₂ :: L)) e₁
        (join (F := listFamily (G₂ :: L)) e₂ g T) S =
      joinEquiv (F := listFamily (G₁ :: G₂ :: L)) e₁
        (join (F := listFamily (G₂ :: L)) e₂ g T, S) from rfl, Equiv.symm_apply_apply,
      show join (F := listFamily (G₂ :: L)) e₂ g T =
        joinEquiv (F := listFamily (G₂ :: L)) e₂ (g, T) from rfl]
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
      Equiv.prodAssoc_apply, Equiv.prodComm_apply, Equiv.refl_apply, Equiv.trans_apply]
    rfl
  let π : Total (listFamily (G₁ :: G₂ :: L)) ≃ₗ[MvPolynomial σ k] Total (listFamily (G :: L)) :=
    Finsupp.domLCongr κ
  have hπ : ∀ x g S T, π x (join (F := listFamily (G :: L)) e g (rowPair c₁ c₂ (S, T))) =
      x (join (F := listFamily (G₁ :: G₂ :: L)) e₁
        (join (F := listFamily (G₂ :: L)) e₂ g T) S) := fun x g S T => by
    rw [← hκ]
    exact congrArg x (κ.symm_apply_apply _)
  have hcoord : ∀ x S T, coordAt (F := listFamily (G :: L)) e (rowPair c₁ c₂ (S, T)) (π x) =
      coordAt (F := listFamily (G₂ :: L)) e₂ T
        (coordAt (F := listFamily (G₁ :: G₂ :: L)) e₁ S x) := fun x S T =>
    Finsupp.ext fun g => hπ x g S T
  refine sameTotal_and_symm (π.toLinearMap.restrictScalars k) (fun x => ?_)
    (fun x => ?_) ?_ π.bijective
  · refine (peel (F := listFamily (G :: L)) e).injective (Finsupp.ext fun g => Finsupp.ext
      fun U => ?_)
    obtain ⟨⟨S, T⟩, rfl⟩ := (rowPair c₁ c₂).surjective U
    refine ((hπ _ g S T).trans ?_).trans ((peel_totalD h _ _).1 g).symm
    refine ((peel_totalD h₁ x S).1 (join (F := listFamily (G₂ :: L)) e₂ g T)).trans ?_
    refine (congrArg (fun z => _ + _ * z)
      ((peel_totalD h₂ (coordAt (F := listFamily (G₁ :: G₂ :: L)) e₁ S x) T).1 g)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (differential_append a₁ b₁ a₂ b₂ (peel (F := listFamily (G :: L)) e (π x) g)
        (peel (F := listFamily (G₁ :: G₂ :: L)) e₁ x (join (F := listFamily (G₂ :: L)) e₂ g T))
        (peel (F := listFamily (G₂ :: L)) e₂
          (coordAt (F := listFamily (G₁ :: G₂ :: L)) e₁ S x) g) S T
        (fun S' => (hπ x g S' T).symm) fun T' => (hπ x g S T').symm)
      (congrArg₂ (fun m y => (-1 : MvPolynomial σ k) ^ m *
        totalD (fun i : Fin L.length => listFamily (G :: L) i.succ) y g)
        (card_rowPair S T) (hcoord x S T))).symm
    rw [mul_add, pow_add, mul_assoc, add_assoc]
    rfl
  · refine (peel (F := listFamily (G :: L)) e).injective (Finsupp.ext fun g => Finsupp.ext
      fun U => ?_)
    obtain ⟨⟨S, T⟩, rfl⟩ := (rowPair c₁ c₂).surjective U
    change coordAt (F := listFamily (G :: L)) e _ (π (totalDelta _ x)) g =
      coordAt (F := listFamily (G :: L)) e _ (totalDelta _ (π x)) g
    rw [(peel_totalD h _ _).2, hcoord, hcoord, (peel_totalD h₁ x S).2]
    exact congrArg (fun y => y g) (peel_totalD h₂ _ T).2
  · intro ε i j x hx w
    obtain ⟨g, U, rfl⟩ : ∃ g U, w = join (F := listFamily (G :: L)) e g U :=
      ⟨_, _, ((joinEquiv (F := listFamily (G :: L)) e).apply_symm_apply w).symm⟩
    obtain ⟨⟨S, T⟩, rfl⟩ := (rowPair c₁ c₂).surjective U
    have hw := hx (join (F := listFamily (G₁ :: G₂ :: L)) e₁
      (join (F := listFamily (G₂ :: L)) e₂ g T) S)
    obtain ⟨p₁, p₂, p₃⟩ := sum_join h₁ (join (F := listFamily (G₂ :: L)) e₂ g T) S
    obtain ⟨q₁, q₂, q₃⟩ := sum_join h₂ g T
    obtain ⟨r₁, r₂, r₃⟩ := sum_join h g (rowPair c₁ c₂ (S, T))
    have hv := hπ x g S T
    refine ⟨fun hne => hv.trans (hw.1 fun hc => hne ⟨?_, ?_⟩), ?_⟩
    · refine Eq.trans ?_ hc.1
      refine r₁.trans (Eq.trans ?_ ((p₁.trans (congrArg (_ + ·) q₁)).symm))
      rw [card_rowPair, Nat.cast_add, add_assoc]
      rfl
    · exact (r₂.trans ((p₂.trans q₂).symm)).trans hc.2
    · change IsWeightedHomogeneous wt (π x _) _
      rw [hv]
      convert hw.2 using 2
      refine r₃.trans (Eq.trans ?_ (p₃.trans (congrArg (_ + ·) q₃)).symm)
      exact ((congrArg (· + _) (hq S T)).trans (add_assoc _ _ _))

end FoamCat.ColouredKR
