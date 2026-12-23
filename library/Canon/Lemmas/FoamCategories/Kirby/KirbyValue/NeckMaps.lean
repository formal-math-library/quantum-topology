/-
The neck relation in the values of a multilinear functor.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorUniqueness

/-!
# The neck relation under a multilinear functor

A functor that is linear in each place takes the relation between the dots on two neighbouring
strands to the same relation of its maps of cups, caps and dots.

## Main results

* `FoamCat.KirbyColour.MultilinearFunctor.map_neck`: the relation.
-/

noncomputable section

open CategoryTheory

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

open ShiftedDottedTL

variable {n : ℕ} {k : Type} [Field k]

/-- A generator in one place, under the functor of that place. -/
private theorem map_genAt_eq_line (Φ : MultilinearFunctor k n) {i : Fin n} (g : DottedTLGen)
    (a b : ℕ) {t t' : Fin n → ℤ} {m m' : Fin n → ℕ} (hn : a + g.dom + b = m i)
    (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) (rest : {j : Fin n // j ≠ i} → ShiftedDottedTL k)
    (hr : ∀ j : {j : Fin n // j ≠ i}, rest j = obj k (t j) (m j)) :
    ∃ h₁ h₂, Φ.toFunctor.map (genAt (k := k) i g a b hn hm hd ho) =
      eqToHom h₁ ≫ (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ.toFunctor).map
        (ShiftedDottedTL.gen g a b hn hm hd) ≫ eqToHom h₂ := by
  obtain ⟨h₁, h₂, h⟩ := line_map_gen (t := t) (t' := t') (m := m) (m' := m') i g a b hn hm hd rest
    rfl rfl rfl rfl ho hr
  refine ⟨(congrArg Φ.toFunctor.obj h₁).symm, (congrArg Φ.toFunctor.obj h₂).symm, ?_⟩
  change _ = _ ≫ Φ.toFunctor.map ((Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).map _) ≫ _
  rw [h, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp

/-- **The neck relation**: the dots on the strands `j` and `j + 1` of the place `i` add up to the
two dotted turnbacks. -/
theorem MultilinearFunctor.map_neck (Φ : MultilinearFunctor k n) (t : Fin n → ℤ) (m : Fin n → ℕ)
    (i : Fin n) (j : ℕ) (hj : j ≤ m i) (h₀ : j < addPair m i i) (h₁ : j + 1 < addPair m i i) :
    Φ.toFunctor.map (dotAt t (addPair m i) ⟨i, ⟨j, h₀⟩⟩) +
        Φ.toFunctor.map (dotAt t (addPair m i) ⟨i, ⟨j + 1, h₁⟩⟩) =
      Φ.toFunctor.map (dotAt t (addPair m i) ⟨i, ⟨j, h₀⟩⟩) ≫
          Φ.toFunctor.map (capAt (t - Pi.single i 2) m i j hj) ≫
            Φ.toFunctor.map (cupAt (t - Pi.single i 2) m i j hj) +
        Φ.toFunctor.map (capAt t m i j hj) ≫ Φ.toFunctor.map (cupAt t m i j hj) ≫
          Φ.toFunctor.map (dotAt t (addPair m i) ⟨i, ⟨j, h₀⟩⟩) := by
  have hM : addPair m i i = m i + 2 := by simp [addPair]
  have hMo : ∀ l, l ≠ i → addPair m i l = m l := fun l hl => by simp [addPair, hl]
  have ht : (t - Pi.single i 2 : Fin n → ℤ) i = t i - 2 := by simp
  have hto : ∀ l, l ≠ i → t l = (t - Pi.single i 2 : Fin n → ℤ) l := fun l hl => by simp [hl]
  let rest : {l : Fin n // l ≠ i} → ShiftedDottedTL k := fun l => obj k (t l) (m l)
  have hr : ∀ l : {l : Fin n // l ≠ i}, rest l = obj k (t l) (addPair m i l) := fun l => by
    rw [hMo l l.2]
  have hr' : ∀ l : {l : Fin n // l ≠ i},
      rest l = obj k ((t - Pi.single i 2 : Fin n → ℤ) l) (addPair m i l) := fun l => by
    rw [hMo l l.2, ← hto l l.2]
  have hr'' : ∀ l : {l : Fin n // l ≠ i},
      rest l = obj k ((t - Pi.single i 2 : Fin n → ℤ) l) (m l) := fun l => by rw [← hto l l.2]
  obtain ⟨_, _, e₀⟩ := map_genAt_eq_line Φ (i := i) .dot j (addPair m i i - 1 - j) (t := t)
    (t' := t - Pi.single i 2) (m := addPair m i) (m' := addPair m i)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) (fun l hl => ⟨hto l hl, rfl⟩) rest hr
  obtain ⟨_, _, e₁⟩ := map_genAt_eq_line Φ (i := i) .dot (j + 1) (addPair m i i - 1 - (j + 1))
    (t := t) (t' := t - Pi.single i 2) (m := addPair m i) (m' := addPair m i)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) (fun l hl => ⟨hto l hl, rfl⟩) rest hr
  obtain ⟨_, _, a'⟩ := map_genAt_eq_line Φ (i := i) .cap j (m i - j) (t := t - Pi.single i 2)
    (t' := t - Pi.single i 2) (m := addPair m i) (m' := m)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hMo l hl⟩) rest hr'
  obtain ⟨_, _, u'⟩ := map_genAt_eq_line Φ (i := i) .cup j (m i - j) (t := t - Pi.single i 2)
    (t' := t - Pi.single i 2) (m := m) (m' := addPair m i)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hMo l hl).symm⟩) rest hr''
  obtain ⟨_, _, a⟩ := map_genAt_eq_line Φ (i := i) .cap j (m i - j) (t := t) (t' := t)
    (m := addPair m i) (m' := m)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hMo l hl⟩) rest hr
  obtain ⟨_, _, u⟩ := map_genAt_eq_line Φ (i := i) .cup j (m i - j) (t := t) (t' := t)
    (m := m) (m' := addPair m i)
    (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hMo l hl).symm⟩) rest fun _ => rfl
  have hcut := congrArg (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ.toFunctor).map
    (show (ShiftedDottedTL.gen (k := k) .dot j (addPair m i i - 1 - j) (n := addPair m i i)
        (m := addPair m i i) (t := t i) (s := (t - Pi.single i 2 : Fin n → ℤ) i)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree])) +
      ShiftedDottedTL.gen (k := k) .dot (j + 1) (addPair m i i - 1 - (j + 1))
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) =
      ShiftedDottedTL.gen (m := addPair m i i) (s := (t - Pi.single i 2 : Fin n → ℤ) i) .dot j
          (addPair m i i - 1 - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.degree]) ≫
        ShiftedDottedTL.gen (m := m i) (s := (t - Pi.single i 2 : Fin n → ℤ) i) .cap j (m i - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.degree]) ≫
        ShiftedDottedTL.gen .cup j (m i - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.degree]) +
      ShiftedDottedTL.gen (m := m i) (s := t i) .cap j (m i - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.degree]) ≫
        ShiftedDottedTL.gen (m := addPair m i i) (s := t i) .cup j (m i - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.degree]) ≫
        ShiftedDottedTL.gen .dot j (addPair m i i - 1 - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.degree]) from
      Subtype.ext (DottedTL.neck_cut rfl (by omega) rfl (by omega)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)))
  have := (Φ.linearInEach i rest).1
  rw [Functor.map_add, Functor.map_add, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp] at hcut
  rw [dotAt_eq_genAt t _ ⟨i, ⟨j, h₀⟩⟩, dotAt_eq_genAt t _ ⟨i, ⟨j + 1, h₁⟩⟩,
    capAt_eq_genAt _ _ i j hj, cupAt_eq_genAt _ _ i j hj, capAt_eq_genAt t _ i j hj,
    cupAt_eq_genAt t _ i j hj, e₀, e₁, a', u', a, u]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · rw [← Preadditive.comp_add, ← Preadditive.add_comp, hcut]
    simp
  all_goals first
    | (simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    | simp +contextual [DottedTLGen.degree, addPair]

end FoamCat.KirbyColour

end
