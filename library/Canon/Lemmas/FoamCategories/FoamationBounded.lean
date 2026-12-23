/-
A foamation makes the Rickard complexes bounded.
-/
import Canon.Lemmas.FoamCategories.Link.CompletedImage
import Canon.Lemmas.FoamCategories.Foamation.Rungs

/-!
# A foamation makes the Rickard complexes bounded

The terms in degrees beyond `n` contain `E_i^(b)` or `F_i^(b)` with `b > n` at the right end,
which leaves the `n`-bounded weights, so their webs are zero.

* `FoamCat.IsFoamation.rickardBounded`: the Rickard complexes have bounded images.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

namespace FoamCat

variable {m n : ℕ}

/-- A web with the vertex that fits no sequence leads to the zero object. -/
theorem wordAct_eq_none_of_mem {w : List WebStep} (h : killStep ∈ w) (o : Option (List ℕ)) :
    wordAct (webAct n) w o = none := by
  induction w with
  | nil => simp at h
  | cons e w ih =>
    rw [wordAct_cons]
    rcases List.mem_cons.1 h with rfl | h
    · cases hw : wordAct (webAct n) w o with
      | none => rfl
      | some l =>
        have key : ∀ (p : ℕ) (l : List ℕ), WebStep.splitLabels 0 p l = none := by
          intro p
          induction p with
          | zero => intro l; cases l <;> simp [WebStep.splitLabels]
          | succ p ih => intro l; cases l <;> simp [WebStep.splitLabels, ih]
        exact key 0 l
    · rw [ih h]
      rfl

/-- More than `n` equal letters leave the `n`-bounded weights. -/
theorem killStep_mem_rungWord_replicate (σ : ℤˣ) (i : Fin (m - 1)) (lam : Fin m → ℤ) {b : ℕ}
    (hb : n < b) : killStep ∈ rungWord n (List.replicate b (σ, i)) lam := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  by_cases hlam : IsBounded n lam
  · rw [List.replicate_succ, rungWord, rungLetter, if_neg]
    · simp
    · rintro ⟨-, h⟩
      have hwt : act (glRoot m) (σ, i) (wordAct (act (glRoot m)) (List.replicate b (σ, i)) lam) =
          lam + ((b + 1 : ℕ) : ℤ) • ((σ : ℤ) • glRoot m i) := by
        clear h hb
        induction b with
        | zero => simp [act]
        | succ b ih =>
          rw [List.replicate_succ, wordAct_cons, ih, act]
          push_cast
          simp [add_smul]
          abel
      rw [hwt] at h
      have h₁ := h ⟨i, by omega⟩
      have h₂ := hlam ⟨i, by omega⟩
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp [glRoot, QuantumGroup.ReductiveDatum.gl, Fin.ext_iff] at h₁ <;>
        omega
  · rw [show List.replicate (b + 1) (σ, i) = List.replicate b (σ, i) ++ [(σ, i)] by
      rw [← List.replicate_succ'], rungWord_append]
    simp [rungWord, rungLetter, hlam]

variable {k : Type u} [CommRing k] {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- A word through more than `n` equal letters at its right end goes to zero. -/
theorem IsFoamation.isZero_map_twoBlock (h : IsFoamation n Φ) {ε : ℤˣ} {i : Fin (m - 1)}
    {lam mu : Fin m → ℤ} {a b : ℕ} (hb : n < b) {w : List (Letter (Fin (m - 1)))}
    (hwe : w = List.replicate a (ε, i) ++ List.replicate b (-ε, i))
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    Limits.IsZero (Φ.map (glWord k w lam mu hw t)) := by
  subst hwe
  obtain ⟨ι, -⟩ := h.images
  refine Limits.IsZero.of_iso ?_ (ι _ lam mu hw t)
  rw [webSum, dif_neg]
  · refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
    funext x
    exact x.elim
  · rintro ⟨h₁, h₂⟩
    refine h₂ (h₁ ▸ wordAct_eq_none_of_mem ?_ _)
    rw [rungWord_append]
    exact List.mem_append_right _ (killStep_mem_rungWord_replicate _ _ _ hb)

/-- A foamation makes the Rickard complexes bounded: their terms in degrees beyond `n` vanish. -/
theorem IsFoamation.rickardBounded (h : IsFoamation n Φ) : RickardBounded Φ := by
  intro i lam inverse t
  have hadd := completedFunctor_additive Φ h.additive lam (glReflect i lam)
  refine (Set.finite_Icc (-(n : ℤ) - 1) (n + 1)).subset fun p hp => ?_
  by_contra hc
  rw [Set.mem_Icc, not_and_or] at hc
  apply hp
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  rcases inverse with - | -
  · obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ : (∃ s : ℕ, p = Int.ofNat s) ∨ ∃ s : ℕ, p = Int.negSucc s := by
      cases p <;> simp
    · refine Idempotents.Karoubi.hom_ext _ _ ?_
      have hz : Limits.IsZero ((completedFunctor Φ lam (glReflect i lam)).obj
          ((glShift lam (glReflect i lam) t).obj ((glRickard i lam false).X (Int.ofNat s)))).X :=
        IsFoamation.isZero_map_twoBlock h (b := s) (by simp at hc; omega)
          (plainWord_twoBlock (rickardSign ((QuantumGroup.ReductiveDatum.gl m).coroot i lam)) i
            (((QuantumGroup.ReductiveDatum.gl m).coroot i lam).natAbs + s) s)
          ((wordAct_plainWord _ _ lam).trans (add_wtDiv_twoBlock _
            (QuantumGroup.ReductiveDatum.gl m).coroot (rickardSign_mul _ s)))
          (divShift (QuantumGroup.glCartan m) (twoBlock
            (rickardSign ((QuantumGroup.ReductiveDatum.gl m).coroot i lam)) i
            (((QuantumGroup.ReductiveDatum.gl m).coroot i lam).natAbs + s) s) +
            -(((QuantumGroup.glCartan m).d i : ℤ) * s) + t)
      exact hz.eq_of_src _ _
    · exact (Functor.map_isZero (completedFunctor Φ lam _)
        ((glShift lam _ t).map_isZero (isZero_reflectZero ..))).eq_of_src _ _
  · obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ : (∃ s : ℕ, p = Int.ofNat s) ∨ ∃ s : ℕ, p = Int.negSucc s := by
      cases p <;> simp
    · obtain ⟨s, rfl⟩ : ∃ c, s = c + 1 := ⟨s - 1, by simp at hc; omega⟩
      exact (Functor.map_isZero (completedFunctor Φ lam _)
        ((glShift lam _ t).map_isZero (isZero_reflectZero ..))).eq_of_src _ _
    · refine Idempotents.Karoubi.hom_ext _ _ ?_
      have hz : Limits.IsZero ((completedFunctor Φ lam (glReflect i lam)).obj
          ((glShift lam (glReflect i lam) t).obj ((glRickard i lam true).X (Int.negSucc s)))).X :=
        IsFoamation.isZero_map_twoBlock h
          (b := ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).natAbs + (s + 1))
          (by simp at hc; omega) (plainWord_twoBlock _ i (s + 1) _)
          ((wordAct_plainWord _ _ lam).trans
            (add_wtDiv_twoBlock _ (QuantumGroup.ReductiveDatum.gl m).coroot
              (rickardInvSign_mul _ (s + 1))))
          (divShift (QuantumGroup.glCartan m) (twoBlock
            (rickardInvSign ((QuantumGroup.ReductiveDatum.gl m).coroot i lam)) i (s + 1)
            (((QuantumGroup.ReductiveDatum.gl m).coroot i lam).natAbs + (s + 1))) +
            ((QuantumGroup.glCartan m).d i : ℤ) * (s + 1 : ℕ) + t)
      exact hz.eq_of_src _ _

end FoamCat
