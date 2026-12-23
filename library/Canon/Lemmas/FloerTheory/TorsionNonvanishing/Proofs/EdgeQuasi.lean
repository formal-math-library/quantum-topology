/-
Hat vanishing at the two tips makes both edges of one more wound circle quasi-isomorphisms.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Nakayama

/-!
# The edges are quasi-isomorphisms at `U = 1`, `t = 1`

On the part of a torsion generator the discs are split by their exponent at the new unit: zero,
or one, and then from type r to type m; none goes from m to r.  At one tip the discs of exponent
zero have the multiplicity at the base point moved by a coboundary and the others are never at
level zero; at the other tip this holds for the discs of exponent one, together with those inside
the two types, against those of exponent zero from r to m.  So the level zero at a tip is the
level zero of the cone of one edge, and hat vanishing there gives, by Nakayama in `U`, that the
edge is a quasi-isomorphism at `U = 1`, `t = 1`.

The numbers of discs modulo two are the coefficients at `t = 1`; the statements are about any
finite families of discs with multiplicities.

## Main results

* `FloerTheory.TorsionNonvanishing.isExact_natCard_of_tip`: selected discs, exact at a tip.
* `FloerTheory.TorsionNonvanishing.isExact_cone_exponent_zero`: the edge of exponent zero.
* `FloerTheory.TorsionNonvanishing.isExact_cone_exponent_one`: the edge of exponent one.
-/

open FloerTheory.InfinityTriangle FloerAnalysis.GradedTower Matrix

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {G : Type*} [Fintype G]

/-- Renaming the generators keeps exactness. -/
theorem IsExact.submatrix {A : Type*} [CommRing A] {G' : Type*} [Fintype G'] {D : Matrix G G A}
    (h : IsExact D) (e : G' ≃ G) : IsExact (D.submatrix e e) := fun z hz => by
  have he : ∀ x : G → A, D.submatrix e e *ᵥ (x ∘ e) = (D *ᵥ x) ∘ e := fun x => by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  have hz' : z = (z ∘ e.symm) ∘ e := by
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  rw [hz', he] at hz
  obtain ⟨w, hw⟩ := h _ (e.surjective.injective_comp_right hz)
  exact ⟨w ∘ e, by rw [he, hw, ← hz']⟩

variable {D : G → G → Type*} [∀ x y, Finite (D x y)] {m mT : ∀ x y, D x y → ℤ} {M s : G → ℤ}

/-- **Selected discs, exact at a tip.**  Let the selected discs be graded at the base point and
have the multiplicity at the tip moved by `s x - s y`, the others never zero there.  If the discs
of level zero at the tip form an exact complex then so do the selected discs of all levels. -/
theorem isExact_natCard_of_tip (sel : ∀ x y, D x y → Prop)
    (hdeg : ∀ x y t, sel x y t → M x - M y + 2 * m x y t = 1) (hpos : ∀ x y t, 0 ≤ m x y t)
    (hTpos : ∀ x y t, 0 ≤ mT x y t) (hsel : ∀ x y t, sel x y t → mT x y t = m x y t + s x - s y)
    (hother : ∀ x y t, ¬ sel x y t → mT x y t ≠ 0) {N : Matrix G G (ZMod 2)}
    (hN : ∀ y x, N y x = Nat.card {t // sel x y t}) (hsq : N * N = 0)
    (hhat : IsExact (Matrix.of fun y x => (Nat.card {t // mT x y t = 0} : ZMod 2))) :
    IsExact N := by
  classical
  let c : G → G → ℤ → ZMod 2 := fun x y n => Nat.card {t // sel x y t ∧ m x y t = n}
  have hne : ∀ x y n, c x y n ≠ 0 → ∃ t, sel x y t ∧ m x y t = n := fun x y n h => by
    by_contra hno
    have : IsEmpty {t // sel x y t ∧ m x y t = n} := ⟨fun t => hno ⟨t.1, t.2⟩⟩
    exact h (by simp [c])
  have H : IsGradedBy c M :=
    { eq_zero_of_neg := fun x y n hn => by
        by_contra h
        obtain ⟨t, -, rfl⟩ := hne x y n h
        exact absurd (hpos x y t) (by omega)
      degree_eq := fun x y n h => by
        obtain ⟨t, ht, rfl⟩ := hne x y n h
        exact hdeg x y t ht }
  have hT : ∀ x y n, c x y n ≠ 0 → 0 ≤ n + s x - s y := fun x y n h => by
    obtain ⟨t, ht, rfl⟩ := hne x y n h
    exact (hTpos x y t).trans_eq (hsel x y t ht)
  have hfold : foldedMatrix c = N := Matrix.ext fun y x => by
    have := Fintype.ofFinite (D x y)
    have hc : ∀ n, c x y n =
        (((Finset.univ.filter (sel x y)).filter fun t => m x y t = n).card : ZMod 2) := fun n => by
      simp only [c, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    rw [hN, Nat.card_eq_fintype_card, Fintype.card_subtype, foldedMatrix, Matrix.of_apply,
      finsum_eq_sum_of_support_subset _ (s := (Finset.univ.filter (sel x y)).image (m x y))
        fun n hn => ?_,
      Finset.card_eq_sum_card_fiberwise fun t ht => Finset.mem_image_of_mem (m x y) ht]
    · push_cast
      exact Finset.sum_congr rfl fun n _ => hc n
    · obtain ⟨t, ht, rfl⟩ := hne x y n hn
      simpa using ⟨t, ht, rfl⟩
  rw [← hfold] at hsq ⊢
  refine isExact_foldedMatrix H s hT hsq ?_
  have hlevel : ∀ x y, c x y (s y - s x) = (Nat.card {t // mT x y t = 0} : ZMod 2) := fun x y => by
    refine congrArg (Nat.cast (R := ZMod 2))
      (Nat.card_congr (Equiv.subtypeEquivRight fun t => ⟨fun h => ?_, fun h => ?_⟩))
    · have := hsel x y t h.1
      omega
    · have ht : sel x y t := by_contra fun h' => hother x y t h' h
      exact ⟨ht, by have := hsel x y t ht; omega⟩
  simpa only [hlevel] using hhat

variable {I J : Type*} [Fintype I] [Fintype J] (e : I ⊕ J ≃ G) {f : ∀ x y, D x y → Bool}
  {N₀ N₁ : Matrix G G (ZMod 2)}

/-- **The edge of exponent zero**: its cone is exact at `t = 1` when the hat complex at the tip
where the discs of exponent one have positive level is exact. -/
theorem isExact_cone_exponent_zero (hdeg : ∀ x y t, M x - M y + 2 * m x y t = 1)
    (hpos : ∀ x y t, 0 ≤ m x y t) (hTpos : ∀ x y t, 0 ≤ mT x y t)
    (hzero : ∀ x y t, f x y t = false → mT x y t = m x y t + s x - s y)
    (hone : ∀ x y t, f x y t = true → mT x y t ≠ 0)
    (hN₀ : ∀ y x, N₀ y x = Nat.card {t // f x y t = false})
    (hback : ∀ i j, N₀ (e (.inl i)) (e (.inr j)) = 0) {a : Matrix I I (ZMod 2)}
    {b : Matrix J J (ZMod 2)} {v : Matrix J I (ZMod 2)}
    (ha : a = N₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
    (hb : b = N₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))
    (hv : v = N₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl))
    (haa : a * a = 0) (hbb : b * b = 0) (hbv : b * v = v * a)
    (hhat : IsExact (Matrix.of fun y x => (Nat.card {t // mT x y t = 0} : ZMod 2))) :
    IsExact (cone a b v) := by
  have hsub : cone a b v = N₀.submatrix e e := by
    subst ha hb hv
    ext (i | i) (j | j) <;> simp [cone, hback]
  have hsq : N₀ * N₀ = 0 := by
    have h := cone_mul_self haa hbb hbv
    rw [hsub, submatrix_mul_equiv] at h
    exact Matrix.ext fun y x => by simpa using congrFun (congrFun h (e.symm y)) (e.symm x)
  rw [hsub]
  exact (isExact_natCard_of_tip (fun x y t => f x y t = false) (fun x y t _ => hdeg x y t) hpos
    hTpos hzero (fun x y t h => hone x y t (by simpa using h)) hN₀ hsq hhat).submatrix e

/-- **The edge of exponent one**: its cone is exact at `t = 1` when the hat complex at the tip
where the discs of exponent zero from r to m have positive level is exact. -/
theorem isExact_cone_exponent_one (hdeg : ∀ x y t, M x - M y + 2 * m x y t = 1)
    (hpos : ∀ x y t, 0 ≤ m x y t) (hTpos : ∀ x y t, 0 ≤ mT x y t)
    (hflag : ∀ x y t, f x y t = true → (e.symm x).isLeft ∧ (e.symm y).isRight)
    (hzero : ∀ x y t, f x y t = false → (e.symm x).isLeft → (e.symm y).isRight → mT x y t ≠ 0)
    (hone : ∀ x y t, (f x y t = true ∨ ¬((e.symm x).isLeft ∧ (e.symm y).isRight)) →
      mT x y t = m x y t + s x - s y)
    (hN₀ : ∀ y x, N₀ y x = Nat.card {t // f x y t = false})
    (hN₁ : ∀ y x, N₁ y x = Nat.card {t // f x y t = true})
    (hback : ∀ i j, N₀ (e (.inl i)) (e (.inr j)) = 0) {a : Matrix I I (ZMod 2)}
    {b : Matrix J J (ZMod 2)} {h : Matrix J I (ZMod 2)}
    (ha : a = N₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
    (hb : b = N₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))
    (hh : h = N₁.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl))
    (haa : a * a = 0) (hbb : b * b = 0) (hbh : b * h = h * a)
    (hhat : IsExact (Matrix.of fun y x => (Nat.card {t // mT x y t = 0} : ZMod 2))) :
    IsExact (cone a b h) := by
  set sel : ∀ x y, D x y → Prop := fun x y t =>
    f x y t = true ∨ ¬((e.symm x).isLeft ∧ (e.symm y).isRight)
  set N : Matrix G G (ZMod 2) := Matrix.of fun y x => (Nat.card {t // sel x y t} : ZMod 2)
  have hsub : cone a b h = N.submatrix e e := by
    -- off the block from r to m the selected discs are those of exponent zero
    have h₀ : ∀ y x, ¬((e.symm x).isLeft ∧ (e.symm y).isRight) → N y x = N₀ y x := fun y x h' => by
      refine (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_))).trans
        (hN₀ y x).symm
      exact ⟨fun _ => Bool.eq_false_iff.2 fun ht => h' (hflag x y t ht), fun _ => .inr h'⟩
    have h₁ : ∀ y x, (e.symm x).isLeft → (e.symm y).isRight → N y x = N₁ y x := fun y x hx hy => by
      refine (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_))).trans
        (hN₁ y x).symm
      exact ⟨fun ht => ht.resolve_right (not_not_intro ⟨hx, hy⟩), .inl⟩
    subst ha hb hh
    ext (i | i) (j | j) <;> simp [cone, h₀, h₁, hback]
  have hsq : N * N = 0 := by
    have h := cone_mul_self haa hbb hbh
    rw [hsub, submatrix_mul_equiv] at h
    exact Matrix.ext fun y x => by simpa using congrFun (congrFun h (e.symm y)) (e.symm x)
  rw [hsub]
  exact (isExact_natCard_of_tip sel (fun x y t _ => hdeg x y t) hpos hTpos hone
    (fun x y t ht => by
      obtain ⟨h', hxy⟩ := not_or.1 ht
      obtain ⟨hx, hy⟩ := not_not.1 hxy
      exact hzero x y t (Bool.eq_false_iff.2 h') hx hy) (fun _ _ => rfl) hsq hhat).submatrix e

end FloerTheory.TorsionNonvanishing
