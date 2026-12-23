/-
The inverses of the sideways crossings and of the maps rho hold in foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweKLR

/-!
# The inversion relations in foams

A sideways crossing of two colours is the exchange of the rungs and one of one colour the
sideways move; between two uprights labelled `1` the latter is invertible, and over other labels
one of its two sides is the zero object.  Where the labels differ by `1` a digon is cut with its
sign, where they differ by `2` by neck cutting, and the values of the dotted bubbles make the
creations and annihilations of the inverse orthogonal.

* `FoamCat.Sl2.foamImage_sigma_sub_mem`: the sideways crossings.
* `FoamCat.Sl2.create_two_dots_annihilate`: a bubble with two dots in a sheet labelled `2`.
* `FoamCat.Sl2.foamImage_invRel_mem`: the inversion relations.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)}

/-- The zero object absorbs every ladder. -/
theorem wordAct_none (w : List (Rung m)) :
    wordAct Rung.act w (none : Option (Labels m)) = none := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [wordAct_cons, ih, Rung.act_none]

/-- A digon along `a` needs a positive label at its target and at most `1` at its source. -/
theorem wordAct_digon_eq_none {a : Step m} {ℓ : Labels m}
    (h : (ℓ a.target : ℕ) = 0 ∨ (ℓ a.source : ℕ) = 2) :
    wordAct Rung.act [.single a, .single a.reverse] (some ℓ) = none := by
  have : (Rung.single a.reverse).act (some ℓ) = none := by
    rw [Rung.act, dif_neg]
    simp only [Rung.step, Rung.label, a.source_reverse, a.target_reverse]
    omega
  rw [wordAct_cons, wordAct_cons, wordAct_nil, this, Rung.act_none]

/-- Where a digon exists it brings the labels back. -/
theorem wordAct_digon {a : Step m} {ℓ : Labels m} (h₁ : 1 ≤ (ℓ a.target : ℕ))
    (h₂ : (ℓ a.source : ℕ) ≤ 1) :
    wordAct Rung.act [.single a, .single a.reverse] (some ℓ) = some ℓ := by
  have hr : ∃ ℓ', (Rung.single a.reverse).act (some ℓ) = some ℓ' := by
    refine Option.isSome_iff_exists.1 ?_
    rw [Rung.act, dif_pos]
    · rfl
    simp only [Rung.step, Rung.label, a.source_reverse, a.target_reverse]
    omega
  obtain ⟨ℓ', hr⟩ := hr
  have := act_single_reverse hr
  rw [Step.reverse_reverse] at this
  rw [wordAct_cons, wordAct_cons, wordAct_nil, hr, this]

/-- The two ends of an elementary foam with nothing beside it. -/
theorem foamCell_nil_mem {lo hi : List (Rung m)} (p : Piece m lo hi) :
    foamCell x [] p [] ∈ foamCells x lo hi :=
  foamCell_mem_of_eq (List.append_nil _) (List.append_nil _)

variable [FoamRelations m]

/-- A sum of multiples by `s = ±1` of a relation. -/
theorem smul_sub_one_mem {u : List (Rung m)} {c : Cell m} {s : ℤ} (hs : s * s = 1)
    (h : c - s • 1 ∈ foamIdeal x u u) : s • c - 1 ∈ foamIdeal x u u := by
  have h' := Submodule.smul_mem _ s h
  have e : s • (c - s • (1 : Cell m)) = s • c - 1 := by
    rw [smul_sub, smul_smul, hs, one_smul]
  rwa [e] at h'

/-- The sideways crossing of two colours is the exchange, that of one colour the sideways
move. -/
theorem foamImage_sigma_sub_mem (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1)) :
    foamImage x (KacMoody.sigma ℤ (slRoot m) lam i j) -
        (if i = j then sideways x (upStep i)
          else foamCell x [] (.exchange (upStep i) (downStep j)) []) ∈
      foamIdeal x [.single (upStep i), .single (downStep j)]
        [.single (downStep j), .single (upStep i)] := by
  have hd : downStep j = (upStep j).reverse := rfl
  simp only [KacMoody.sigma, map_mul, foamImage_unit, foamImage_cross, foamImage_counit,
    List.map_cons, List.map_nil]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, pass, if_pos rfl]
    unfold sideways
    convert (foamIdeal x [.single (upStep i), .single (downStep i)]
      [.single (downStep i), .single (upStep i)]).zero_mem using 1
    exact sub_self _
  rw [if_neg h, pass, if_neg (upStep_ne (Ne.symm h))]
  exact mem_of_listed (Or.inl (.exchange_rotate (upStep j) (upStep i) (Ne.symm h)))
    (sub_mem (mul_mem_cells (mul_mem_cells
      (foamCell_mem_of_eq (t := [.single (upStep j).reverse, .single (upStep j),
        .single (upStep i), .single (upStep j).reverse]) rfl (by simp [Piece.cod, Step.reverse]))
      (foamCell_mem_of_eq (t := [.single (upStep j).reverse, .single (upStep i),
        .single (upStep j), .single (upStep j).reverse]) (by simp [Piece.dom, Step.reverse])
        (by simp [Piece.cod, Step.reverse])))
      (foamCell_mem_of_eq (by simp [Piece.dom, Step.reverse]) rfl)) (foamCell_mem_of_eq rfl rfl))

section Digon

variable {a : Step m} {ℓ : Labels m}

/-- A dotted creation at either rung is the same. -/
theorem create_dot_comm (a : Step m) :
    foamCell x [] (.create a) [] * foamCell x [] (.rungDot a) [.single a.reverse] -
        foamCell x [] (.create a) [] * foamCell x [.single a] (.rungDot a.reverse) [] ∈
      foamIdeal x [] [.single a, .single a.reverse] :=
  mem_of_listed (Or.inl (.rungDot_create a))
    (sub_mem
      (mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse]) rfl rfl)
        (foamCell_mem_of_eq rfl rfl))
      (mul_mem_cells (foamCell_mem_of_eq (t := [.single a, .single a.reverse]) rfl rfl)
        (foamCell_mem_of_eq rfl rfl)))

/-- **A bubble with one dot at each rung in a sheet labelled `2` vanishes.** -/
theorem create_two_dots_annihilate (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [.single a] (.rungDot a.reverse) [] *
        foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] *
        foamCell (some ℓ) [] (.annihilate a) [] ∈ foamIdeal (some ℓ) [] [] := by
  set w : List (Rung m) := [.single a, .single a.reverse]
  set C := foamCell (some ℓ) [] (.create a) []
  set A := foamCell (some ℓ) [] (.annihilate a) []
  set f := foamCell (some ℓ) [] (.rungDot a) [.single a.reverse]
  set g := foamCell (some ℓ) [.single a] (.rungDot a.reverse) []
  set P := foamCell (some ℓ) [] .param w
  set P₀ := foamCell (some ℓ) [] .param []
  have hC : C ∈ foamCells (some ℓ) [] w := foamCell_mem_of_eq rfl rfl
  have hA : A ∈ foamCells (some ℓ) w [] := foamCell_mem_of_eq rfl rfl
  have hf : f ∈ foamCells (some ℓ) w w := foamCell_mem_of_eq rfl rfl
  have h1 : C * f - C * g ∈ foamIdeal (some ℓ) [] w := create_dot_comm a
  have h2 : f * f - P ∈ foamIdeal (some ℓ) w w := by
    have h := whisk_mem_ideal (R := FoamRelations.rel) [] [Rung.single a.reverse] (a := some ℓ)
      (rungDot_sq (x := wordAct Rung.act [Rung.single a.reverse] (some ℓ)) a)
    rw [map_sub, map_mul, whisk_foamCell, whisk_foamCell] at h
    exact h
  have h3 : P₀ * C - C * P ∈ foamIdeal (some ℓ) [] w :=
    param_interchange hC
  have h4 : C * A ∈ foamIdeal (some ℓ) [] [] :=
    FoamRelations.bubble_two a rfl hs ht
  have key : C * g * f * A =
      -((C * f - C * g) * (f * A)) + C * (f * f - P) * A - (P₀ * C - C * P) * A +
        P₀ * (C * A) := by
    noncomm_ring
  rw [key]
  exact add_mem (sub_mem (add_mem (neg_mem (mul_mem_ideal_of_mem_cells h1 (mul_mem_cells hf hA)))
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC h2) hA))
    (mul_mem_ideal_of_mem_cells h3 hA))
    (mul_mem_ideal_of_mem_cells' (foamCell_mem_of_eq rfl rfl) h4)

/-- Three facts at a digon on a sheet labelled `2`: the undotted bubble vanishes and the bubble
with a dot at either rung is the sign. -/
theorem digon_two_bubbles (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.annihilate a) [] ∈
        foamIdeal (some ℓ) [] [] ∧
      foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] *
          foamCell (some ℓ) [] (.annihilate a) [] - digonSign a ℓ • 1 ∈
        foamIdeal (some ℓ) [] [] ∧
      foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [.single a] (.rungDot a.reverse) [] *
          foamCell (some ℓ) [] (.annihilate a) [] - digonSign a ℓ • 1 ∈
        foamIdeal (some ℓ) [] [] := by
  have hA : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have h := FoamRelations.bubble_dot a rfl hs ht
  refine ⟨FoamRelations.bubble_two a rfl hs ht, h, ?_⟩
  have h' := sub_mem h (mul_mem_ideal_of_mem_cells (create_dot_comm (x := some ℓ) a) hA)
  convert h' using 1
  noncomm_ring

end Digon

open KacMoody in
/-- **The inversion relations hold in foams.** -/
theorem foamImage_invRel_mem {lam : Fin (m - 1) → ℤ} (hx : IsOver x lam) {s t : List (Step m)}
    {ρ : ACell m} (hρ : ρ ∈ invRel ℤ (slRoot m) (slCoroot m) lam s t) (hc : ρ ∈ aCells lam s t) :
    foamImage x ρ ∈ foamIdeal x (singles s) (singles t) := by
  have hc' := foamImage_mem_cells (x := x) hc
  rcases x with _ | ℓ
  · exact mem_foamIdeal_of_none (Or.inl (wordAct_none _)) hc'
  have hd : ∀ i, ((ℓ (upStep i).target : ℕ) : ℤ) - (ℓ (upStep i).source : ℕ) =
      slCoroot m i lam := fun i => by
    rw [show slCoroot m i lam = lam i from rfl, ← hx ℓ rfl i]
    simp [Step.gap, Step.target, Step.source]
  have hdt : ∀ i : Fin (m - 1), (downStep i).target = (upStep i).source :=
    fun i => (upStep i).target_reverse
  have hds : ∀ i : Fin (m - 1), (downStep i).source = (upStep i).target :=
    fun i => (upStep i).source_reverse
  have hsig := fun i j => foamImage_sigma_sub_mem (x := some ℓ) lam i j
  have hone : ∀ w : List (Rung m), (1 : Cell m) ∈ foamCells (some ℓ) w w := one_mem_cells _
  have hbound : ∀ k : Fin m, (ℓ k : ℕ) ≤ 2 := fun k => by have := (ℓ k).isLt; omega
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, p, n, hpn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, p, n, hpn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · simp only [map_sub, map_mul, map_one, foamImage_psi, if_neg hij, List.map_cons, List.map_nil]
    have h1 := foamCell_nil_mem (x := some ℓ) (.exchange (upStep i) (downStep j))
    have h2 := foamCell_nil_mem (x := some ℓ) (.exchange (downStep j) (upStep i))
    have h := mem_of_isotopy (IsotopyRelation.exchange_inverse (x := some ℓ) (upStep i)
      (downStep j) hij (fun e => absurd e.1 (by decide : (1 : ℤˣ) ≠ -1)) ·)
      (sub_mem (mul_mem_cells h1 h2) (hone _))
    have hs := hsig i j
    rw [if_neg hij] at hs
    convert add_mem h (mul_mem_ideal_of_mem_cells hs h2) using 1
    noncomm_ring
  · simp only [map_sub, map_mul, map_one, foamImage_psi, if_neg hij, List.map_cons, List.map_nil]
    have h1 := foamCell_nil_mem (x := some ℓ) (.exchange (upStep i) (downStep j))
    have h2 := foamCell_nil_mem (x := some ℓ) (.exchange (downStep j) (upStep i))
    have h := mem_of_isotopy (IsotopyRelation.exchange_inverse (x := some ℓ) (downStep j)
      (upStep i) (Ne.symm hij) (fun e => absurd e.1 (by decide : (-1 : ℤˣ) ≠ 1)) ·)
      (sub_mem (mul_mem_cells h2 h1) (hone _))
    have hs := hsig i j
    rw [if_neg hij] at hs
    convert add_mem h (mul_mem_ideal_of_mem_cells' h2 hs) using 1
    noncomm_ring
  · by_cases hnone : (ℓ (upStep i).target : ℕ) = 0 ∨ (ℓ (upStep i).source : ℕ) = 2
    · exact mem_foamIdeal_of_none (Or.inl (wordAct_digon_eq_none hnone)) hc'
    rw [not_or] at hnone
    have := hbound (upStep i).target
    have := hbound (upStep i).source
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, foamImage_psi,
      foamImage_phi, foamImage_dot, foamImage_counit, if_true, List.map_cons, List.map_nil]
    set σ := foamImage (some ℓ) (sigma ℤ (slRoot m) lam i i)
    have hh := hsig i i
    rw [if_pos rfl] at hh
    have hside : sideways (some ℓ) (downStep i) ∈ foamCells (some ℓ)
        [.single (downStep i), .single (upStep i)] [.single (upStep i), .single (downStep i)] :=
      sideways_mem_cells (downStep i)
    have hσ : σ ∈ foamCells (some ℓ) [.single (upStep i), .single (downStep i)]
        [.single (downStep i), .single (upStep i)] := by
      have := add_mem (ideal_le_cells _ _ _ hh) (sideways_mem_cells (x := some ℓ) (upStep i))
      rwa [sub_add_cancel] at this
    by_cases hpos : (slCoroot m i lam).toNat = 0
    · have h11 : ℓ (upStep i).source = 1 ∧ ℓ (upStep i).target = 1 := by
        have := hd i
        constructor <;> apply Fin.ext <;> simp <;> omega
      have hsq := FoamRelations.square (upStep i) rfl h11.1 h11.2
      have hs := mul_mem_ideal_of_mem_cells hh hside
      rw [Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)]
      rw [show (upStep i).reverse = downStep i from rfl] at hsq
      convert add_mem hsq hs using 1
      noncomm_ring
    have hFE : wordAct Rung.act [.single (downStep i), .single (upStep i)] (some ℓ) = none := by
      have := hd i
      exact wordAct_digon_eq_none (a := downStep i) (by rw [hdt, hds]; omega)
    refine (?_ : _ ∈ foamIdeal (m := m) _ _ _)
    rw [add_sub_assoc]
    refine add_mem (mul_mem_ideal_of_mem_cells (mem_foamIdeal_of_none (Or.inr hFE) hσ) hside) ?_
    have hd' := hd i
    obtain hd1 | hd2 : (slCoroot m i lam).toNat = 1 ∨ (slCoroot m i lam).toNat = 2 := by omega
    · rw [← Fin.sum_congr' _ hd1.symm, Fin.sum_univ_one]
      simp only [Fin.val_cast, Fin.val_zero, pow_zero, one_mul, digonCreate,
        Option.elim, if_neg (show ¬(ℓ (upStep i).target : ℕ) = ℓ (upStep i).source + 2 by omega)]
      rw [mul_smul_comm]
      exact smul_sub_one_mem (digonSign_mul_self _ _)
        (FoamRelations.tube (upStep i) rfl (by omega))
    · rw [← Fin.sum_congr' _ hd2.symm, Fin.sum_univ_two]
      simp only [Fin.val_cast, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, digonCreate,
        Option.elim, if_pos (show (ℓ (upStep i).target : ℕ) = ℓ (upStep i).source + 2 by omega),
        ↓reduceIte, one_ne_zero]
      have hrel := smul_sub_one_mem (digonSign_mul_self (upStep i) ℓ)
        (FoamRelations.neck (upStep i) rfl (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
      simp only [show (upStep i).reverse = downStep i from rfl] at hrel ⊢
      convert hrel using 1
      simp only [mul_smul_comm, mul_neg, neg_mul, mul_assoc, smul_add, smul_neg, neg_neg]
  · have hr : (upStep i : Step m) = (downStep i).reverse := by simp [Step.reverse]
    by_cases hnone : (ℓ (downStep i).target : ℕ) = 0 ∨ (ℓ (downStep i).source : ℕ) = 2
    · have := wordAct_digon_eq_none hnone
      rw [← hr] at this
      exact mem_foamIdeal_of_none (Or.inl this) hc'
    rw [not_or, hdt, hds] at hnone
    have := hbound (upStep i).target
    have := hbound (upStep i).source
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, foamImage_psi,
      foamImage_chi, foamImage_dot, foamImage_unit, if_true, List.map_cons, List.map_nil]
    set σ := foamImage (some ℓ) (sigma ℤ (slRoot m) lam i i)
    have hh := hsig i i
    rw [if_pos rfl] at hh
    have hside : sideways (some ℓ) (downStep i) ∈ foamCells (some ℓ)
        [.single (downStep i), .single (upStep i)] [.single (upStep i), .single (downStep i)] := by
      simpa only [← hr] using sideways_mem_cells (x := some ℓ) (downStep i)
    have hσ : σ ∈ foamCells (some ℓ) [.single (upStep i), .single (downStep i)]
        [.single (downStep i), .single (upStep i)] := by
      have := add_mem (ideal_le_cells _ _ _ hh) (sideways_mem_cells (x := some ℓ) (upStep i))
      rwa [sub_add_cancel] at this
    by_cases hpos : (-slCoroot m i lam).toNat = 0
    · have h11 : ℓ (downStep i).source = 1 ∧ ℓ (downStep i).target = 1 := by
        have := hd i
        rw [hdt, hds]
        constructor <;> apply Fin.ext <;> simp <;> omega
      have hsq := FoamRelations.square (downStep i) rfl h11.1 h11.2
      have hs := mul_mem_ideal_of_mem_cells' hside hh
      rw [Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)]
      rw [← hr] at hsq
      convert add_mem hsq hs using 1
      noncomm_ring
    have hEF : wordAct Rung.act [.single (upStep i), .single (downStep i)] (some ℓ) = none := by
      have := hd i
      exact wordAct_digon_eq_none (a := upStep i) (by omega)
    rw [add_sub_assoc]
    refine add_mem (mul_mem_ideal_of_mem_cells (mem_foamIdeal_of_none (Or.inr hEF) hside) hσ) ?_
    have hd' := hd i
    obtain hd1 | hd2 : (-slCoroot m i lam).toNat = 1 ∨ (-slCoroot m i lam).toNat = 2 := by omega
    · rw [← Fin.sum_congr' _ hd1.symm, Fin.sum_univ_one]
      simp only [Fin.val_cast, Fin.val_zero, pow_zero, mul_one, digonAnnihilate, Option.elim,
        hdt, hds,
        if_neg (show ¬(ℓ (upStep i).source : ℕ) = ℓ (upStep i).target + 2 by omega)]
      rw [smul_mul_assoc]
      have h := smul_sub_one_mem (digonSign_mul_self (downStep i) ℓ)
        (FoamRelations.tube (downStep i) rfl (by rw [hdt, hds]; omega))
      simp only [← hr] at h
      exact h
    · rw [← Fin.sum_congr' _ hd2.symm, Fin.sum_univ_two]
      simp only [Fin.val_cast, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
        digonAnnihilate, Option.elim, hdt, hds,
        if_pos (show (ℓ (upStep i).source : ℕ) = ℓ (upStep i).target + 2 by omega),
        ↓reduceIte, one_ne_zero]
      have hrel := smul_sub_one_mem (digonSign_mul_self (downStep i) ℓ)
        (FoamRelations.neck (downStep i) rfl (Fin.ext (by rw [hds]; simp; omega))
          (Fin.ext (by rw [hdt]; simp; omega)))
      simp only [← hr, foamCell_rungDot_congr hr.symm] at hrel
      convert hrel using 1
      simp only [smul_mul_assoc, mul_neg, neg_mul, mul_assoc, smul_add, neg_neg, ← hr]
      abel
  · refine mem_foamIdeal_of_none (Or.inl ?_) hc'
    have := n.isLt
    have := hd i
    have := wordAct_digon_eq_none (ℓ := ℓ) (a := downStep i) (by
      rw [hdt, hds]
      have := hbound (upStep i).target
      have := hbound (upStep i).source
      omega)
    simpa [Step.reverse] using this
  · refine mem_foamIdeal_of_none (Or.inr ?_) hc'
    have := n.isLt
    have := hd i
    have := wordAct_digon_eq_none (ℓ := ℓ) (a := downStep i) (by
      rw [hdt, hds]
      have := hbound (upStep i).target
      have := hbound (upStep i).source
      omega)
    simpa [Step.reverse] using this
  · have h2 : (ℓ (upStep i).target : ℕ) = ℓ (upStep i).source + 2 := by
      have := hd i
      have := hbound (upStep i).target
      have hp := p.isLt
      have hn := n.isLt
      have : (p : ℕ) ≠ n := fun e => hpn (Fin.ext e)
      omega
    have hs : ℓ (upStep i).source = 0 := Fin.ext (by
      have := hbound (upStep i).target
      simp
      omega)
    have ht : ℓ (upStep i).target = 2 := Fin.ext (by
      have := hbound (upStep i).target
      simp
      omega)
    obtain ⟨hz, -, -⟩ := digon_two_bubbles hs ht
    have htd := create_two_dots_annihilate hs ht
    have hn : ((p : ℕ) = 1 ∧ (n : ℕ) = 0) ∨ ((p : ℕ) = 0 ∧ (n : ℕ) = 1) := by
      have := hd i
      have := hbound (upStep i).target
      have := p.isLt
      have := n.isLt
      have : (p : ℕ) ≠ n := fun e => hpn (Fin.ext e)
      omega
    simp only [map_mul, map_pow, foamImage_phi, foamImage_dot, foamImage_counit, List.map_cons,
      List.map_nil, digonCreate, Option.elim, if_pos h2]
    simp only [show (upStep i).reverse = downStep i from rfl] at htd
    rcases hn with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, if_pos e']
      convert neg_mem (Submodule.smul_mem _ (digonSign (upStep i) ℓ) htd) using 1
      simp only [smul_mul_assoc, mul_assoc, mul_neg, neg_mul,
          pow_one]
    · rw [e, if_neg (by omega)]
      convert neg_mem (Submodule.smul_mem _ (digonSign (upStep i) ℓ) hz) using 1
      simp only [smul_mul_assoc, neg_mul,
          pow_zero, mul_one]
  · have hd' := hd i
    have := hbound (upStep i).target
    have := n.isLt
    simp only [map_sub, map_mul, map_one, map_pow, foamImage_phi, foamImage_dot, foamImage_counit,
      List.map_cons, List.map_nil, digonCreate, Option.elim]
    by_cases h2 : (ℓ (upStep i).target : ℕ) = ℓ (upStep i).source + 2
    · obtain ⟨-, hf, hg⟩ := digon_two_bubbles (a := upStep i) (ℓ := ℓ)
        (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      simp only [show (upStep i).reverse = downStep i from rfl] at hf hg
      rw [if_pos h2]
      by_cases hn : (n : ℕ) = 0
      · rw [if_pos hn, hn]
        convert smul_sub_one_mem (digonSign_mul_self _ _) hg using 1
        simp only [smul_mul_assoc, mul_assoc,
          pow_zero, mul_one]
      · rw [if_neg hn, show (n : ℕ) = 1 by omega]
        convert smul_sub_one_mem (digonSign_mul_self _ _) hf using 1
        simp only [smul_mul_assoc, mul_assoc, mul_neg, neg_mul, neg_neg,
          pow_one]
    · rw [if_neg h2, show (n : ℕ) = 0 by omega]
      convert smul_sub_one_mem (digonSign_mul_self _ _)
        (FoamRelations.bubble (upStep i) (ℓ := ℓ) rfl (by omega)) using 1
      simp only [smul_mul_assoc,
          pow_zero, mul_one]
  · refine mem_foamIdeal_of_none (Or.inl ?_) hc'
    have := n.isLt
    have := hd i
    exact wordAct_digon_eq_none (ℓ := ℓ) (a := upStep i) (by
      have := hbound (upStep i).target
      have := hbound (upStep i).source
      omega)
  · refine mem_foamIdeal_of_none (Or.inr ?_) hc'
    have := n.isLt
    have := hd i
    exact wordAct_digon_eq_none (ℓ := ℓ) (a := upStep i) (by
      have := hbound (upStep i).target
      have := hbound (upStep i).source
      omega)
  · have hr : (upStep i : Step m) = (downStep i).reverse := by simp [Step.reverse]
    have h2 : (ℓ (upStep i).source : ℕ) = ℓ (upStep i).target + 2 := by
      have := hd i
      have := hbound (upStep i).source
      have hp := p.isLt
      have hn := n.isLt
      have : (p : ℕ) ≠ n := fun e => hpn (Fin.ext e)
      omega
    have := hbound (upStep i).source
    obtain ⟨hz, -, -⟩ := digon_two_bubbles (a := downStep i) (ℓ := ℓ)
      (Fin.ext (by rw [hds]; simp; omega)) (Fin.ext (by rw [hdt]; simp; omega))
    have htd := create_two_dots_annihilate (a := downStep i) (ℓ := ℓ)
      (Fin.ext (by rw [hds]; simp; omega)) (Fin.ext (by rw [hdt]; simp; omega))
    have hn : ((p : ℕ) = 1 ∧ (n : ℕ) = 0) ∨ ((p : ℕ) = 0 ∧ (n : ℕ) = 1) := by
      have := hd i
      have := p.isLt
      have := n.isLt
      have : (p : ℕ) ≠ n := fun e => hpn (Fin.ext e)
      omega
    simp only [map_mul, map_pow, foamImage_chi, foamImage_dot, foamImage_unit, List.map_cons,
      List.map_nil, digonAnnihilate, Option.elim, hdt, hds, if_pos h2]
    rcases hn with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, if_pos e', hr]
      convert neg_mem (Submodule.smul_mem _ (digonSign (downStep i) ℓ) htd) using 1
      simp only [mul_smul_comm, mul_assoc, mul_neg, neg_mul, smul_neg,
          pow_one]
    · rw [e, if_neg (by omega)]
      convert neg_mem (Submodule.smul_mem _ (digonSign (downStep i) ℓ) hz) using 1
      simp only [mul_smul_comm, mul_neg,
          pow_zero, mul_one]
  · have hr : (upStep i : Step m) = (downStep i).reverse := by simp [Step.reverse]
    have hd' := hd i
    have := hbound (upStep i).source
    have := n.isLt
    simp only [map_sub, map_mul, map_one, map_pow, foamImage_chi, foamImage_dot, foamImage_unit,
      List.map_cons, List.map_nil, digonAnnihilate, Option.elim, hdt, hds]
    by_cases h2 : (ℓ (upStep i).source : ℕ) = ℓ (upStep i).target + 2
    · obtain ⟨-, hf, hg⟩ := digon_two_bubbles (a := downStep i) (ℓ := ℓ)
        (Fin.ext (by rw [hds]; simp; omega)) (Fin.ext (by rw [hdt]; simp; omega))
      rw [if_pos h2]
      by_cases hn : (n : ℕ) = 0
      · rw [if_pos hn, hn]
        convert smul_sub_one_mem (digonSign_mul_self _ _) hf using 1
        simp only [mul_smul_comm, mul_assoc,
          pow_zero, mul_one]
      · rw [if_neg hn, show (n : ℕ) = 1 by omega, hr]
        convert smul_sub_one_mem (digonSign_mul_self _ _) hg using 1
        simp only [mul_smul_comm, mul_assoc, mul_neg, neg_mul, neg_neg, smul_neg,
          pow_one]
    · rw [if_neg h2, show (n : ℕ) = 0 by omega]
      convert smul_sub_one_mem (digonSign_mul_self _ _)
        (FoamRelations.bubble (downStep i) (ℓ := ℓ) rfl (by rw [hdt, hds]; omega)) using 1
      simp only [mul_smul_comm,
          pow_zero, mul_one]

end FoamCat.Sl2
