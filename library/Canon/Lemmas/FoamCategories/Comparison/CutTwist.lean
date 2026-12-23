/-
An alphabet between two links cut by twists.
-/
import Canon.Lemmas.FoamCategories.Comparison.LinkFactor

/-!
# Two links with a zero end

Two links of alphabets of `n` elementary symmetric functions, one to `0` and one from `0`, are
twisted to a link between the alphabets and `n` rows `(0, 0)`.

* `FoamCat.ColouredKR.sameTotal_append`: two first factors as one.
* `FoamCat.ColouredKR.sameTotal_twist_pair`: twists of the rows of two first factors.
* `FoamCat.ColouredKR.mem_of_telescopingQuotient_mem`: a link generates its alphabets.
* `FoamCat.ColouredKR.sameTotal_cut`: **the cut**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ : Type} [Field k] {wt : σ → ℤ} {γ : ℤ}

/-- Twists of two families of rows are twists of all their rows. -/
theorem twistsTo_append {D : ℤ} {c₁ c₂ : ℕ} {d₁ : Fin c₁ → ℤ} {d₂ : Fin c₂ → ℤ}
    {a₁ b₁ a₁' b₁' : Fin c₁ → MvPolynomial σ k} {a₂ b₂ a₂' b₂' : Fin c₂ → MvPolynomial σ k}
    (h : TwistsTo wt D (Sum.elim d₁ d₂) (Sum.elim (Sum.elim a₁ a₂) (Sum.elim b₁ b₂))
      (Sum.elim (Sum.elim a₁' a₂') (Sum.elim b₁' b₂'))) :
    TwistsTo wt D (Fin.append d₁ d₂) (Sum.elim (Fin.append a₁ a₂) (Fin.append b₁ b₂))
      (Sum.elim (Fin.append a₁' a₂') (Fin.append b₁' b₂')) := by
  refine h.embed finSumFinEquiv.toEmbedding ?_ ?_ ?_ fun z hz => (hz ?_).elim
  · rintro (i | i) <;> simp
  · funext z
    rcases z with (i | i) | (i | i) <;> simp
  · funext z
    rcases z with (i | i) | (i | i) <;> simp
  · rcases z with i | i
    · exact ⟨Sum.inl (finSumFinEquiv.symm i), by simp⟩
    · exact ⟨Sum.inr (finSumFinEquiv.symm i), by simp⟩

/-- **Two first factors of rows are one factor of all their rows**, in both directions. -/
theorem sameTotal_append {c₁ c₂ : ℕ} {s₁ s₂ : ℤ} {d₁ : Fin c₁ → ℤ} {d₂ : Fin c₂ → ℤ}
    {a₁ b₁ : Fin c₁ → MvPolynomial σ k} {a₂ b₂ : Fin c₂ → MvPolynomial σ k}
    (L : List (Factor k σ)) :
    SameTotal wt wt γ
        (listFamily (Factor.ofRows γ s₁ d₁ a₁ b₁ :: Factor.ofRows γ s₂ d₂ a₂ b₂ :: L))
        (listFamily (Factor.ofRows γ (s₁ + s₂) (Fin.append d₁ d₂) (Fin.append a₁ a₂)
          (Fin.append b₁ b₂) :: L)) ∧
      SameTotal wt wt γ
        (listFamily (Factor.ofRows γ (s₁ + s₂) (Fin.append d₁ d₂) (Fin.append a₁ a₂)
          (Fin.append b₁ b₂) :: L))
        (listFamily (Factor.ofRows γ s₁ d₁ a₁ b₁ :: Factor.ofRows γ s₂ d₂ a₂ b₂ :: L)) := by
  obtain ⟨e₁, h₁, q₁⟩ := isKoszulHead_ofRows (γ := γ) (F := listFamily
    (Factor.ofRows γ s₁ d₁ a₁ b₁ :: Factor.ofRows γ s₂ d₂ a₂ b₂ :: L)) (m := L.length + 1) rfl
  obtain ⟨e₂, h₂, q₂⟩ := isKoszulHead_ofRows (γ := γ) (F := listFamily
    (Factor.ofRows γ s₂ d₂ a₂ b₂ :: L)) (m := L.length) rfl
  obtain ⟨e, he, q⟩ := isKoszulHead_ofRows (γ := γ) (F := listFamily
    (Factor.ofRows γ (s₁ + s₂) (Fin.append d₁ d₂) (Fin.append a₁ a₂) (Fin.append b₁ b₂) :: L))
    (m := L.length) rfl
  refine sameTotal_merge h₁ h₂ he fun S T => ?_
  refine (q _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (q₁ S) (q₂ T)).symm
  have e₀ : ∀ r, Fin.append d₁ d₂ r - γ = Fin.append (d₁ · - γ) (d₂ · - γ) r := fun r => by
    induction r using Fin.addCases <;> simp
  simp only [rowsDegree, e₀, sum_rowPair]
  ring

/-- **Twists of the rows of two first factors keep the homology**, in both directions. -/
theorem sameTotal_twist_pair {c₁ c₂ : ℕ} {s₁ s₂ : ℤ} {d₁ : Fin c₁ → ℤ} {d₂ : Fin c₂ → ℤ}
    {a₁ b₁ a₁' b₁' : Fin c₁ → MvPolynomial σ k} {a₂ b₂ a₂' b₂' : Fin c₂ → MvPolynomial σ k}
    (L : List (Factor k σ))
    (h : TwistsTo wt (2 * γ) (Sum.elim d₁ d₂) (Sum.elim (Sum.elim a₁ a₂) (Sum.elim b₁ b₂))
      (Sum.elim (Sum.elim a₁' a₂') (Sum.elim b₁' b₂'))) :
    SameTotal wt wt γ
        (listFamily (Factor.ofRows γ s₁ d₁ a₁ b₁ :: Factor.ofRows γ s₂ d₂ a₂ b₂ :: L))
        (listFamily (Factor.ofRows γ s₁ d₁ a₁' b₁' :: Factor.ofRows γ s₂ d₂ a₂' b₂' :: L)) ∧
      SameTotal wt wt γ
        (listFamily (Factor.ofRows γ s₁ d₁ a₁' b₁' :: Factor.ofRows γ s₂ d₂ a₂' b₂' :: L))
        (listFamily (Factor.ofRows γ s₁ d₁ a₁ b₁ :: Factor.ofRows γ s₂ d₂ a₂ b₂ :: L)) := by
  let G := fun (A B : Fin (c₁ + c₂) → MvPolynomial σ k) =>
    Factor.ofRows γ (s₁ + s₂) (Fin.append d₁ d₂) A B
  have twisted : ∀ {A B A' B' : Fin (c₁ + c₂) → MvPolynomial σ k},
      TwistsTo wt (2 * γ) (Fin.append d₁ d₂) (Sum.elim A B) (Sum.elim A' B') →
        SameTotal wt wt γ (listFamily (G A B :: L)) (listFamily (G A' B' :: L)) := by
    intro A B A' B' ht
    obtain ⟨e, he, q⟩ := isKoszulHead_ofRows (γ := γ) (F := listFamily (G A B :: L))
      (m := L.length) rfl
    obtain ⟨e', he', q'⟩ := isKoszulHead_ofRows (γ := γ) (F := listFamily (G A' B' :: L))
      (m := L.length) rfl
    exact sameTotal_twist he he' q q' ht
  exact ⟨(sameTotal_append L).1.trans ((twisted (twistsTo_append h)).trans (sameTotal_append L).2),
    (sameTotal_append L).1.trans
      ((twisted (twistsTo_append h.symm)).trans (sameTotal_append L).2)⟩

variable [CharZero k] {n : ℕ}

/-- An ideal that contains the entries of a link between alphabets of `n` functions contains the
alphabets. -/
theorem mem_of_telescopingQuotient_mem {A : Type*} [CommRing A] [Algebra k A] {I : Ideal A}
    {u v : Fin n → A}
    (hl : ∀ j, telescopingQuotient k (powerSumInElementary k n n) u v j ∈ I)
    (hr : ∀ j, u j - v j ∈ I) (i : Fin n) : u i ∈ I := by
  obtain ⟨i, hi⟩ := i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    let q := Ideal.Quotient.mkₐ k I
    let l : Fin n := ⟨n - 1 - i, by omega⟩
    have huv : q ∘ v = q ∘ u := funext fun j => (Ideal.Quotient.eq.2 (hr j)).symm
    have hd : aeval (q ∘ u) (pderiv l (powerSumInElementary k n n)) = 0 := by
      rw [← telescopingQuotient_self,
        show telescopingQuotient k (powerSumInElementary k n n) (q ∘ u) (q ∘ u) l =
          q (telescopingQuotient k (powerSumInElementary k n n) u v l) by
            rw [map_telescopingQuotient, huv]]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hl l)
    have h := Ideal.mem_map_of_mem (aeval (q ∘ u) : MvPolynomial (Fin n) k →ₐ[k] A ⧸ I)
      (pderiv_powerSumInElementary_sub_mem k (r := n) (N := n) ⟨i, hi⟩ l
        (by simp only [l]; omega))
    rw [Ideal.map_span, Ideal.span_eq_bot.2 ?_, Ideal.mem_bot] at h
    swap
    · rintro _ ⟨_, ⟨i', hi', rfl⟩, rfl⟩
      rw [aeval_X]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (ih i' (Fin.lt_def.1 hi') i'.isLt)
    have hu : IsUnit ((-1) ^ (n + 1) * ((n + 1 : ℕ) : A ⧸ I)) := by
      refine ((isUnit_one.neg).pow _).mul ?_
      rw [← map_natCast (algebraMap k (A ⧸ I))]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))).map _
    rw [map_sub, hd, zero_sub, neg_eq_zero, map_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast, aeval_X, hu.mul_right_eq_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h

/-- Two alphabets of free `n`-edges, one to `0` and one from `0`: their rows are those of their
link and rows `(0, 0)`. -/
theorem twistsTo_cut :
    TwistsTo (MarkedWeb.varDegree (c := fun _ : Fin 2 => n)) (2 * ((n : ℤ) + 1))
      (TurnPair.rowDeg n)
      (Sum.elim
        (Sum.elim
          (telescopingQuotient k (powerSumInElementary k n n) (fun j => X ⟨0, j⟩) 0)
          (telescopingQuotient k (powerSumInElementary k n n) 0 fun j => X ⟨1, j⟩))
        (Sum.elim (fun j => X ⟨0, j⟩) fun j => -X ⟨1, j⟩) :
          _ → MvPolynomial (Σ _ : Fin 2, Fin n) k)
      (Sum.elim
        (Sum.elim 0 (telescopingQuotient k (powerSumInElementary k n n)
          (fun j => X ⟨0, j⟩) fun j => X ⟨1, j⟩))
        (Sum.elim 0 fun j => X ⟨0, j⟩ - X ⟨1, j⟩)) := by
  classical
  have hP := isWeightedHomogeneous_powerSumInElementary k n n
  have hX : ∀ (s : Fin 2) (j : Fin n), IsWeightedHomogeneous
      (MarkedWeb.varDegree (c := fun _ : Fin 2 => n))
      (X ⟨s, j⟩ : MvPolynomial (Σ _ : Fin 2, Fin n) k) (2 * (((j : ℕ) : ℤ) + 1)) :=
    fun s j => isWeightedHomogeneous_X k _ _
  set S : Finset ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) :=
    Finset.univ.image fun j => Sum.inr (Sum.inl j) with hS
  set f : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → MvPolynomial (Σ _ : Fin 2, Fin n) k :=
    Sum.elim
      (Sum.elim 0 (telescopingQuotient k (powerSumInElementary k n n)
        (fun j => X ⟨0, j⟩) fun j => X ⟨1, j⟩))
      (Sum.elim (fun j => X ⟨0, j⟩) fun j => X ⟨0, j⟩ - X ⟨1, j⟩) with hf
  have hfd : ∀ z, IsWeightedHomogeneous (MarkedWeb.varDegree (c := fun _ : Fin 2 => n)) (f z)
      (entryDegree (2 * ((n : ℤ) + 1)) (TurnPair.rowDeg n) z) := by
    rintro ((j | j) | (j | j))
    · exact isWeightedHomogeneous_zero k _ _
    · exact isWeightedHomogeneous_telescopingQuotient hP (hX 0) (hX 1) j
    · exact hX 0 j
    · exact (hX 0 j).sub (hX 1 j)
  have hup := TwistsTo.updates hfd S (fun x hx => ?_) (S := (↑S)ᶜ) (fun x hx h => h hx) 0
      (fun x _ => isWeightedHomogeneous_zero k _ _) fun x hx => ?_
  · refine (TurnPair.twistsTo_free (k := k) (n := n)).trans ?_
    convert hup using 1
    funext z
    rcases z with (j | j) | (j | j) <;> simp [hS, hf]
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨rfl, by simp [hS]⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Pi.zero_apply, sub_zero, show f (Sum.inr (Sum.inl j)) = X ⟨0, j⟩ by simp [hf]]
    have key : ∀ I : Ideal (MvPolynomial (Σ _ : Fin 2, Fin n) k),
        (∀ i, f (Sum.inl (Sum.inr i)) ∈ I) → (∀ i, f (Sum.inr (Sum.inr i)) ∈ I) →
          (X ⟨0, j⟩ : MvPolynomial (Σ _ : Fin 2, Fin n) k) ∈ I := fun I h₁ h₂ =>
      mem_of_telescopingQuotient_mem (k := k)
        (A := MvPolynomial (Σ _ : Fin 2, Fin n) k) (I := I) (u := fun i => X ⟨0, i⟩)
        (v := fun i => X ⟨1, i⟩) (fun i => by simpa [hf] using h₁ i)
        (fun i => by simpa [hf] using h₂ i) j
    exact key _ (fun i => Ideal.subset_span ⟨Sum.inl (Sum.inr i), by simp [hS], rfl⟩)
      fun i => Ideal.subset_span ⟨Sum.inr (Sum.inr i), by simp [hS], rfl⟩

/-- **The cut.**  A link between two alphabets of `n` functions beside `n` zero rows is a link to
`0` and a link from `0`. -/
theorem sameTotal_cut {u v : Fin n → MvPolynomial σ k}
    (hu : ∀ i, IsWeightedHomogeneous wt (u i) (2 * (((i : ℕ) : ℤ) + 1)))
    (hv : ∀ i, IsWeightedHomogeneous wt (v i) (2 * (((i : ℕ) : ℤ) + 1)))
    (s₁ s₂ : ℤ) (L : List (Factor k σ)) :
    SameTotal wt wt ((n : ℤ) + 1)
        (listFamily (Factor.link n s₁ (0 : Fin n → MvPolynomial σ k) 0 ::
          Factor.link n s₂ u v :: L))
        (listFamily (Factor.link n s₁ u 0 :: Factor.link n s₂ 0 v :: L)) ∧
      SameTotal wt wt ((n : ℤ) + 1)
        (listFamily (Factor.link n s₁ u 0 :: Factor.link n s₂ 0 v :: L))
        (listFamily (Factor.link n s₁ (0 : Fin n → MvPolynomial σ k) 0 ::
          Factor.link n s₂ u v :: L)) := by
  let φ : MvPolynomial (Σ _ : Fin 2, Fin n) k →ₐ[k] MvPolynomial σ k :=
    aeval fun x => ![u, v] x.1 x.2
  have hφd : ∀ x : Σ _ : Fin 2, Fin n, IsWeightedHomogeneous wt (![u, v] x.1 x.2)
      (MarkedWeb.varDegree x) := by
    rintro ⟨s, j⟩
    fin_cases s
    · exact hu j
    · exact hv j
  have h := (twistsTo_cut (k := k) (n := n)).map (w' := wt) φ.toRingHom
    fun p j hp => isWeightedHomogeneous_aeval hφd hp
  have e₀ : φ ∘ (fun j : Fin n => X ⟨0, j⟩) = u := funext fun j => by simp [φ]
  have e₁ : φ ∘ (fun j : Fin n => X ⟨1, j⟩) = v := funext fun j => by simp [φ]
  have ez : φ ∘ (0 : Fin n → MvPolynomial (Σ _ : Fin 2, Fin n) k) = 0 :=
    funext fun _ => map_zero φ
  have h' : TwistsTo wt (2 * ((n : ℤ) + 1)) (TurnPair.rowDeg n)
      (Sum.elim
        (Sum.elim (telescopingQuotient k (powerSumInElementary k n n) u 0)
          (telescopingQuotient k (powerSumInElementary k n n) 0 v))
        (Sum.elim (fun i => u i - (0 : Fin n → MvPolynomial σ k) i)
          fun i => (0 : Fin n → MvPolynomial σ k) i - v i))
      (Sum.elim
        (Sum.elim (telescopingQuotient k (powerSumInElementary k n n) 0 0)
          (telescopingQuotient k (powerSumInElementary k n n) u v))
        (Sum.elim (fun i => (0 : Fin n → MvPolynomial σ k) i -
          (0 : Fin n → MvPolynomial σ k) i) fun i => u i - v i)) := by
    convert h using 1 <;> funext z <;> rcases z with (j | j) | (j | j) <;>
      simp [map_telescopingQuotient, e₀, e₁, ez, TurnPair.telescopingQuotient_powerSum_zero] <;>
      simp [φ]
  have hd : TurnPair.rowDeg n = Sum.elim (fun i : Fin n => 2 * (((i : ℕ) : ℤ) + 1))
      (fun i : Fin n => 2 * (((i : ℕ) : ℤ) + 1)) :=
    funext fun r => by rcases r with i | i <;> rfl
  rw [hd] at h'
  exact ⟨(sameTotal_twist_pair L h').2, (sameTotal_twist_pair L h').1⟩

end FoamCat.ColouredKR
