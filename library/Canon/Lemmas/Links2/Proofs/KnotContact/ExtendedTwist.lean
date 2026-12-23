import Canon.Lemmas.Links2.Proofs.KnotContact.BraidTwist
import Canon.Lemmas.NgDGA.Markov

/-!
# Twists with one strand more

The twist of a braid consists of its action on the cords and of its matrices `Φ^L` and `Φ^R`.
`NgDGA.Twist.extend` adds a strand to any twist, which it leaves alone.  The official extended
representation does so for braids: the new strand is the last one.

* `extend_braidTwist`: the extended twist of a braid is the twist of the braid with one strand more.
* `extend_braidTwist_φ`: its action on the cords is the official extended representation.
* `extend_braidTwist_matrices`: its matrices are the official ones of a word for the braid, read on
  one strand more.
-/

open NgDGA KnotContact Published2.KnotDGA Braid

namespace Published2.Links.KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The twist of a braid, extended by one strand** which becomes the last one, is the twist of the
braid with one strand more. -/
theorem extend_braidTwist (β : BraidGroup n) :
    (braidTwist R n β : Twist R (Fin n)).extend.relabel finSuccEquivLast.symm =
      braidTwist R (n + 1) (BraidGroup.inclSucc n β) :=
  (braidTwist_embed _ _ (fun i => ⟨⟨i.val, by omega⟩, BraidGroup.inclSucc_σ _ i, by simp, by simp⟩)
    β).symm

/-- **The action of the extended twist of a braid** on the cords is the official extended
representation. -/
theorem extend_braidTwist_φ (β : BraidGroup n) (a : CordAlg R (Option (Fin n))) :
    rename R (cordEquiv finSuccEquivLast.symm) ((braidTwist R n β : Twist R (Fin n)).extend.φ a) =
      extendedRepresentation R n β (rename R (cordEquiv finSuccEquivLast.symm) a) := by
  have h := braidTwist_φ (R := R) (BraidGroup.inclSucc n β)
    (rename R (cordEquiv finSuccEquivLast.symm) a)
  rw [← extend_braidTwist] at h
  refine .trans (congrArg _ (congrArg _ ?_)) h
  exact (rename_symm_rename (cordEquiv finSuccEquivLast.symm) a).symm

/-- **The matrices of the extended twist of a braid** are the official matrices `Φ^L` and `Φ^R` of
any word for it, read as a word on one strand more. -/
theorem extend_braidTwist_matrices (w : List (Fin (n - 1) × Bool)) :
    let t : Twist R (Fin n) := braidTwist R n (BraidGroup.mk n (FreeGroup.mk w))
    let w' : List (Fin (n + 1 - 1) × Bool) := w.map fun x => (x.1.castLE (by omega), x.2)
    (t.extend.relabel finSuccEquivLast.symm).L = leftMatrix R (n + 1) w' ∧
      (t.extend.relabel finSuccEquivLast.symm).R' = rightMatrix R (n + 1) w' := by
  intro t w'
  have h : (BraidGroup.inclSucc n).comp (BraidGroup.mk n) =
      (BraidGroup.mk (n + 1)).comp (FreeGroup.map (Fin.castLE (by omega))) :=
    FreeGroup.ext_hom _ _ fun i => by
      simp only [MonoidHom.comp_apply, FreeGroup.map.of]
      exact BraidGroup.inclSucc_σ n i
  have hw : BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w)) =
      BraidGroup.mk (n + 1) (FreeGroup.mk w') := DFunLike.congr_fun h (FreeGroup.mk w)
  rw [extend_braidTwist, hw, braidTwist_mk]
  exact ⟨rfl, rfl⟩

end Published2.Links.KnotContact
