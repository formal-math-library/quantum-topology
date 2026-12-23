import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.TupleLift
import Canon.Lemmas.PrTensor.GradedVect

/-!
# Multilinear functors from maps of cups, caps and dots

Bigraded spaces for the tuples of shifted powers and maps for the generators in each place that
satisfy the interchange laws and the local relations are the values of a multilinear functor.

## Main results

* `FoamCat.GenFamily.IsExact.exists_multilinearFunctor`: the functor of an exact family.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat

namespace KirbyColour

open ShiftedDottedTL

variable {n : ℕ} {k : Type} [Field k]

/-- A functor of tuples linear in each place, as a multilinear functor. -/
def MultilinearFunctor.ofLinearInEach
    (Φ : (Fin n → ShiftedDottedTL k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k))
    (hΦ : LinearInEach Φ) : MultilinearFunctor k n where
  toFunctor := Φ
  map_smul_add i X _ _ c f g p := by
    have := (hΦ i X).1
    have := (hΦ i X).2
    rw [Functor.map_add, Functor.map_smul]
    rfl

/-- A cup in one factor is the generator in that place. -/
theorem cupAt_eq_genAt (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j ≤ m i)
    (hn hm hd ho) : cupAt (k := k) t m i j hj =
      genAt (t := t) (t' := t) (m := m) (m' := addPair m i) i .cup j (m i - j) hn hm hd ho := by
  funext l
  by_cases h : l = i
  · subst h
    rw [genAt_self]
    exact dif_pos rfl
  · rw [genAt_other (h := h)]
    exact dif_neg h

/-- A cap in one factor is the generator in that place. -/
theorem capAt_eq_genAt (t : Fin n → ℤ) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j ≤ m i)
    (hn hm hd ho) : capAt (k := k) t m i j hj =
      genAt (t := t) (t' := t) (m := addPair m i) (m' := m) i .cap j (m i - j) hn hm hd ho := by
  funext l
  by_cases h : l = i
  · subst h
    rw [genAt_self]
    exact dif_pos rfl
  · rw [genAt_other (h := h)]
    exact dif_neg h

/-- A dot on a strand is the generator in the place of the strand. -/
theorem dotAt_eq_genAt (t : Fin n → ℤ) (m : Fin n → ℕ) (a : Parallel m) (hn hm hd ho) :
    dotAt (k := k) t m a =
      genAt (t := t) (t' := t - Pi.single a.1 2) (m := m) (m' := m) a.1 .dot a.2
        (m a.1 - 1 - a.2) hn hm hd ho := by
  obtain ⟨i, j⟩ := a
  funext l
  by_cases h : l = i
  · subst h
    rw [genAt_self]
    exact dif_pos rfl
  · rw [genAt_other (h := h)]
    exact dif_neg h

end KirbyColour

open KirbyColour ShiftedDottedTL in
/-- **An exact family of bigraded spaces and maps is a multilinear functor**: it has these values
at the tuples of powers and these maps at cups, caps and dots. -/
theorem GenFamily.IsExact.exists_multilinearFunctor {n : ℕ} {k : Type} [Field k]
    {F : GenFamily (GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) n} (hF : F.IsExact k) :
    ∃ (Φ : MultilinearFunctor k n) (e : ∀ t m, Φ.toFunctor.obj (powers k t m) ≅ F.obj t m),
      (∀ t m i j, ∀ hj : j ≤ m i, ∀ hn hm hd ho,
        Φ.toFunctor.map (cupAt t m i j hj) ≫ (e t (addPair m i)).hom =
          (e t m).hom ≫ F.gen (t := t) (t' := t) (m := m) (m' := addPair m i) i .cup j (m i - j)
            hn hm hd ho) ∧
      (∀ t m i j, ∀ hj : j ≤ m i, ∀ hn hm hd ho,
        Φ.toFunctor.map (capAt t m i j hj) ≫ (e t m).hom =
          (e t (addPair m i)).hom ≫ F.gen (t := t) (t' := t) (m := addPair m i) (m' := m) i .cap j
            (m i - j) hn hm hd ho) ∧
      ∀ t m, ∀ a : Parallel m, ∀ hn hm hd ho,
        Φ.toFunctor.map (KirbyColour.dotAt t m a) ≫ (e (t - Pi.single a.1 2) m).hom =
          (e t m).hom ≫ F.gen (t := t) (t' := t - Pi.single a.1 2) (m := m) (m' := m) a.1 .dot a.2
            (m a.1 - 1 - a.2) hn hm hd ho := by
  obtain ⟨Φ, hΦ, e, he⟩ := hF.exists_functor
  refine ⟨.ofLinearInEach Φ hΦ, e, fun t m i j hj hn hm hd ho => ?_,
    fun t m i j hj hn hm hd ho => ?_, fun t m a hn hm hd ho => ?_⟩
  · rw [cupAt_eq_genAt t m i j hj hn hm hd ho]
    exact he i .cup j (m i - j) hn hm hd ho
  · rw [capAt_eq_genAt t m i j hj hn hm hd ho]
    exact he i .cap j (m i - j) hn hm hd ho
  · rw [dotAt_eq_genAt t m a hn hm hd ho]
    exact he a.1 .dot a.2 (m a.1 - 1 - a.2) hn hm hd ho

end FoamCat
