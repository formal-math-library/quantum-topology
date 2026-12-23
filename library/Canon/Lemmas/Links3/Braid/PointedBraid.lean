import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Braid.Cable.Relations
import Canon.Lemmas.TensorCat.Pointed

/-!
# Positive permutation braids in the pointed category of a bicharacter

In the braided category of a bicharacter `b`, in which the braiding of two objects is a scalar, the
positive permutation braid of `π` acts by the product of the scalars `b(x_i, x_j)` over the pairs of
places that `π` reverses.

## Main results

* `Published3.PointedBraid.scalar_braidMor_positivePermBraid`
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed Garside.Perm

namespace Published3.PointedBraid

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- An equality of objects has the scalar `1`. -/
theorem scalar_eqToHom {x y : Pointed b} (h : x = y) : scalar (eqToHom h) = 1 := by
  subst h
  rfl

/-- The exchange of two neighbours of a list is the scalar of their degrees. -/
theorem scalar_crossAt : ∀ (i : ℕ) (l : List (Pointed b)) (h : i + 1 < l.length),
    scalar (Anyon.crossAt i l).hom = b.toFun (l[i]).deg (l[i + 1]).deg
  | 0, x :: y :: l, _ => by
    change scalar ((α_ x y (Anyon.chargeTensor l)).inv ≫ (β_ x y).hom ▷ Anyon.chargeTensor l ≫
      (α_ y x (Anyon.chargeTensor l)).hom) = _
    simp
  | i + 1, x :: l, h => scalar_crossAt i l (by simpa using h)
  | 0, [_], h => absurd h (by simp)
  | 0, [], h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)

/-- A braid generator acts by the scalar of the two neighbours that it exchanges. -/
theorem scalar_braidMor_σ {m : ℕ} (i : Fin m) (X Y : Fin (m + 1) → Pointed b)
    (h : ∀ k, Y (Braid.BraidGroup.toPerm (m + 1) (Braid.BraidGroup.σ i) k) = X k) :
    scalar (Anyon.braidMor (Braid.BraidGroup.σ (n := m + 1) i) X Y h) =
      b.toFun (X i.castSucc).deg (X i.succ).deg := by
  obtain ⟨e, he⟩ := Anyon.braidMor_σ (N := m + 1) i X Y h
  rw [he, scalar_comp, scalar_eqToHom, mul_one, scalar_crossAt _ _ (by simp), List.getElem_ofFn,
    List.getElem_ofFn]
  rfl

/-- If `i` comes before `i + 1` in the inverse of `v`, then exchanging the values `i` and `i + 1`
after `v` adds the pair of the places of `i` and `i + 1` to the inversions. -/
theorem inversions_adjSwap_mul {m : ℕ} {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.castSucc < v⁻¹ i.succ) :
    inversions (adjSwap i * v) = insert (v⁻¹ i.castSucc, v⁻¹ i.succ) (inversions v) := by
  ext ⟨x, y⟩
  simp only [mem_inversions, Finset.mem_insert, Prod.mk.injEq, Equiv.Perm.coe_mul,
    Function.comp_apply]
  constructor
  · rintro ⟨hxy, hlt⟩
    by_cases hp : v x = i.castSucc ∧ v y = i.succ
    · left
      rw [← hp.1, ← hp.2]
      simp
    · right
      refine ⟨hxy, ?_⟩
      have h1 := adjSwap_lt_adjSwap (i := i) hlt (fun hq => hp ⟨?_, ?_⟩)
      · simpa using h1
      · rw [← adjSwap_adjSwap i (v x), hq.2, adjSwap_succ]
      · rw [← adjSwap_adjSwap i (v y), hq.1, adjSwap_castSucc]
  · rintro (⟨rfl, rfl⟩ | ⟨hxy, hlt⟩)
    · exact ⟨h, by simp⟩
    · refine ⟨hxy, adjSwap_lt_adjSwap hlt fun hq => ?_⟩
      rw [← hq.1, ← hq.2] at h
      simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at h
      exact lt_asymm h hxy

/-- The permutation of the braid of a positive word. -/
theorem toPerm_word {m : ℕ} (w : List (Fin m)) : Braid.BraidGroup.toPerm (m + 1)
    (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod = wordPerm w := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => by
    simp [Braid.BraidGroup.toPerm, adjSwap]
    rfl)

/-- The braid of a reduced word acts by the product of the scalars of the pairs that its
permutation reverses. -/
theorem scalar_braidMor_word {m : ℕ} (w : List (Fin m)) (hw : IsReduced w)
    (X Y : Fin (m + 1) → Pointed b)
    (h : ∀ k, Y (Braid.BraidGroup.toPerm (m + 1)
      (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod k) = X k) :
    scalar (Anyon.braidMor (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod X Y h) =
      ∏ p ∈ inversions (wordPerm w), (b.toFun (X p.1).deg (X p.2).deg : R) := by
  induction w generalizing Y with
  | nil =>
    obtain rfl : Y = X := funext fun k => by simpa using h k
    have h1 : inversions (wordPerm ([] : List (Fin m))) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact invCount_one
    rw [h1, Finset.prod_empty]
    exact congrArg scalar (Anyon.braidMor_one Y _)
  | cons i w ih =>
    have hd : (wordPerm w)⁻¹ i.castSucc < (wordPerm w)⁻¹ i.succ := by
      by_contra hcon
      have h1 : (wordPerm w)⁻¹ i.succ < (wordPerm w)⁻¹ i.castSucc :=
        lt_of_le_of_ne (not_lt.1 hcon) fun e => by
          simpa [Fin.ext_iff] using (wordPerm w)⁻¹.injective e
      have h2 := invCount_adjSwap_mul_of_gt h1
      have h3 : invCount (adjSwap i * wordPerm w) = w.length + 1 := by
        simpa [Garside.Perm.IsReduced] using hw
      have h4 := invCount_wordPerm_le w
      omega
    have hZ : ∀ k, (X ∘ (wordPerm w).symm) (Braid.BraidGroup.toPerm (m + 1)
        (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod k) = X k := fun k => by
      rw [toPerm_word]
      simp
    have hY : ∀ k, Y (Braid.BraidGroup.toPerm (m + 1) (Braid.BraidGroup.σ (n := m + 1) i) k) =
        (X ∘ (wordPerm w).symm) k := fun k => by
      have h1 := h ((wordPerm w).symm k)
      rw [List.map_cons, List.prod_cons, map_mul, toPerm_word] at h1
      simpa using h1
    have key := Anyon.braidMor_mul (Braid.BraidGroup.σ (n := m + 1) i)
      (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod X (X ∘ (wordPerm w).symm) Y hZ hY h
    refine (congrArg scalar key).trans ?_
    rw [scalar_comp, ih hw.of_cons _ hZ, scalar_braidMor_σ, wordPerm_cons,
      inversions_adjSwap_mul hd, Finset.prod_insert, mul_comm]
    · rfl
    · rw [mem_inversions]
      rintro ⟨-, h2⟩
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h2
      exact lt_asymm h2 Fin.castSucc_lt_succ

/-- The positive permutation braid of `π` acts by the product of the scalars of the pairs that `π`
reverses. -/
theorem scalar_braidMor_positivePermBraid {n : ℕ} (π : Equiv.Perm (Fin n)) (X Y : Fin n → Pointed b)
    (h : ∀ k, Y (Braid.BraidGroup.toPerm n (Hecke.positivePermBraid π) k) = X k) :
    scalar (Anyon.braidMor (Hecke.positivePermBraid π) X Y h) =
      ∏ p ∈ inversions π, (b.toFun (X p.1).deg (X p.2).deg : R) := by
  cases n with
  | zero =>
    obtain rfl : Y = X := Subsingleton.elim _ _
    obtain rfl : π = 1 := Subsingleton.elim _ _
    have h1 : inversions (1 : Equiv.Perm (Fin 0)) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact invCount_one
    rw [h1, Finset.prod_empty]
    exact congrArg scalar (Anyon.braidMor_one Y _)
  | succ m =>
    obtain ⟨w, rfl, hr⟩ := exists_isReduced π
    have h1 : Hecke.positivePermBraid (wordPerm w) =
        (w.map fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i).prod :=
      permBraid_wordPerm (Braid.braidRel_σ m) hr
    rw [Anyon.braidMor_congr h1]
    exact scalar_braidMor_word w hr X Y _

end Published3.PointedBraid
