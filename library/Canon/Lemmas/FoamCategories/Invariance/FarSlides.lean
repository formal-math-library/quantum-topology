/-
The complex of a crossing passes a word of distant nodes.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarCrossings
import Canon.Lemmas.FoamCategories.Invariance.FarKilled
import Canon.Lemmas.FoamCategories.Invariance.ShiftComposite
import Canon.Lemmas.FoamCategories.Invariance.ThreeSlide
import Canon.Lemmas.FoamCategories.Invariance.WordsIso

/-!
# The complex of a crossing passes a word of distant nodes

Without the unbounded weights the complex of a crossing passes every non-empty word of divided
powers at distant nodes, as it passes each letter and slides compose.

## Main results

* `FoamCat.killedCrossing`: the complex of a crossing without unbounded weights.
* `FoamCat.nonempty_killedCrossing_word_exchange`: the exchange with a word.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex QuantumGroup

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- Reflecting at a node commutes with moving along roots of distant nodes. -/
theorem glReflect_add_wtDiv {i : Fin (m - 1)} {lam mu : Fin m → ℤ}
    {w : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hd : ∀ t ∈ w, IsDistant (glQ k m) (glCartan m) i t.2.1)
    (hl : lam + Udot.wtDiv (glRoot m) w = mu) :
    glReflect i lam + Udot.wtDiv (glRoot m) w = glReflect i mu := by
  have h := apply_eq_of_isDistant (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (hα := fun a b => (ReductiveDatum.gl m).coroot_root a b) hd hl
  simp only [glReflect]
  rw [h, ← hl]
  abel

/-- The complex of a crossing is bounded without the unbounded weights. -/
theorem isBounded_toKilled_crossing (n : ℕ) {N : ℕ} (x y : Strand N) (over : Bool)
    (i : Fin (m - 1)) (lam mu : Fin m → ℤ) (h : glReflect i lam = mu) :
    (((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (glCrossingComplex x y over i lam mu)).IsBounded := by
  subst h
  rw [glCrossingComplex, dif_pos rfl]
  exact ((isBounded_killedRickard n i lam over).preimage
    (add_left_injective (crossingShift x y over)).injOn).subset fun p hp hz =>
      hp ((killedShiftFunctor (k := k) n lam (glReflect i lam) _).map_isZero hz)

variable (k n) in
/-- The complex of a crossing without the unbounded weights. -/
abbrev killedCrossing {N : ℕ} (x y : Strand N) (over : Bool) (i : Fin (m - 1))
    (lam mu : Fin m → ℤ) (h : glReflect i lam = mu) :
    BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) :=
  killedComplex n (glCrossingComplex x y over i lam mu)
    (isBounded_toKilled_crossing n x y over i lam mu h)

variable {N : ℕ} (x y : Strand N) (over : Bool)

/-- The exchange with one divided power. -/
theorem nonempty_killedCrossing_letter_exchange {i : Fin (m - 1)}
    (e : ℤˣ × Fin (m - 1) × ℕ) (hd : IsDistant (glQ k m) (glCartan m) i e.2.1)
    {lam lam' mu mu' : Fin m → ℤ} (h : glReflect i lam = lam') (h' : glReflect i mu = mu')
    (hl : lam + Udot.wtDiv (glRoot m) [e] = mu)
    (hl' : lam' + Udot.wtDiv (glRoot m) [e] = mu') :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex (killedDividedPower k n [e] lam mu hl))
        (killedCrossing k n x y over i mu mu' h')).1
      (hcompComplex (killedCrossing k n x y over i lam lam' h)
        (singleComplex (killedDividedPower k n [e] lam' mu' hl'))).1) := by
  have hw : ∀ t ∈ [e], t.2.1 = e.2.1 := by simp
  have hs : glCrossingShape k x y over i mu = glCrossingShape k x y over i lam := by
    rw [glCrossingShape, glCrossingShape, glRickardShape_eq_of_isDistant (V := [e])
      (fun t ht => by rw [hw t ht]; exact hd) hl over]
  obtain ⟨f⟩ := nonempty_killed_exchange (k := k) (n := n)
    (glCrossingModel (k := k) x y over i h) (glSingleModel e.2.1 [e] hw lam' mu' hl')
    (glSingleModel e.2.1 [e] hw lam mu hl) (hs ▸ glCrossingModel (k := k) x y over i h') hd
    (isBounded_toKilled_crossing n x y over i lam lam' h) (isBounded_toKilled_single n _)
    (isBounded_toKilled_single n _) (isBounded_toKilled_crossing n x y over i mu mu' h')
  have conv : ∀ {a b : Fin m → ℤ} (P : GlCompletedHom (k := k) a b),
      Nonempty (HomotopyEquiv (killedComplex n _ (isBounded_toKilled_single n P)).1
        (singleComplex ((toKilled (k := k) n a b).obj P)).1) := fun {a b} P =>
    haveI : HasZeroObject (killedWeight (k := k) n a ⟶ killedWeight n b) :=
      hasZeroObject_of_hasFiniteBiproducts _
    ⟨.ofIso ((singleMapHomologicalComplex (toKilled n a b) (ComplexShape.up ℤ) 0).app P)⟩
  obtain ⟨a⟩ := conv (glDividedPower [e] lam mu hl)
  obtain ⟨a'⟩ := conv (glDividedPower [e] lam' mu' hl')
  exact ⟨(((hcompComplexHomotopyEquiv (.refl _) a'.symm).trans (.ofIso f)).trans
    (hcompComplexHomotopyEquiv a (.refl _))).symm⟩

/-- **The complex of a crossing passes a non-empty word of distant nodes.** -/
theorem nonempty_killedCrossing_word_exchange {i : Fin (m - 1)} :
    ∀ (w : List (ℤˣ × Fin (m - 1) × ℕ)), w ≠ [] →
      (∀ t ∈ w, IsDistant (glQ k m) (glCartan m) i t.2.1) →
      ∀ {lam lam' mu mu' : Fin m → ℤ} (h : glReflect i lam = lam') (h' : glReflect i mu = mu')
        (hl : lam + Udot.wtDiv (glRoot m) w = mu) (hl' : lam' + Udot.wtDiv (glRoot m) w = mu'),
        Nonempty (HomotopyEquiv (hcompComplex (singleComplex (killedDividedPower k n w lam mu hl))
            (killedCrossing k n x y over i mu mu' h')).1
          (hcompComplex (killedCrossing k n x y over i lam lam' h)
            (singleComplex (killedDividedPower k n w lam' mu' hl'))).1)
  | [], hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [e], _, hd, _, _, _, _, h, h', hl, hl' =>
    nonempty_killedCrossing_letter_exchange x y over e (hd e (by simp)) h h' hl hl'
  | e :: e₁ :: w, _, hd, lam, lam', mu, mu', h, h', hl, hl' => by
    set v := e₁ :: w with hv
    set nu := lam + Udot.wtDiv (glRoot m) v with hnu
    have hdv : ∀ t ∈ v, IsDistant (glQ k m) (glCartan m) i t.2.1 := fun t ht =>
      hd t (List.mem_cons_of_mem _ ht)
    have hnu' : lam' + Udot.wtDiv (glRoot m) v = glReflect i nu := by
      rw [← h]
      exact glReflect_add_wtDiv hdv hnu.symm
    have he : nu + Udot.wtDiv (glRoot m) [e] = mu := by
      rw [hnu, ← hl, show e :: v = [e] ++ v from rfl, wtDiv_append_gl]
      abel
    have he' : glReflect i nu + Udot.wtDiv (glRoot m) [e] = mu' := by
      rw [← hnu', ← hl', show e :: v = [e] ++ v from rfl, wtDiv_append_gl]
      abel
    obtain ⟨c⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) [e] v hnu.symm he hl
    obtain ⟨c'⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) [e] v hnu' he' hl'
    exact nonempty_slide_of_iso c c' (nonempty_slide_comp
      (nonempty_killedCrossing_word_exchange v (by simp [hv]) hdv h rfl hnu.symm hnu')
      (nonempty_killedCrossing_letter_exchange x y over e (hd e (by simp)) rfl h' he he'))

end FoamCat

end
