import Canon.Lemmas.Links2.Proofs.KnotContact.KnotAlgebra
import Canon.Published2.KnotDGA.BraidRepresentation

/-!
# The twists of braids

The proof that knot contact homology is an invariant records the action of a braid on the cords
together with the matrices `Φ^L` and `Φ^R` in one object, a twist.  The twist of a crossing,
`NgDGA.swapTwist`, is formed for any two different strands of any set of strands; the official
automorphism of an Artin generator is that of two neighbouring strands.

* `rename_swapVal`: the image of a cord under a crossing.
* `rename_swapTwist`: the twist of a crossing.
* `exists_numbering`: any two different strands become neighbours in some numbering, so that these
  comparisons apply to all crossings of finitely many strands.
* `braidTwist_φ`, `braidTwist_mk_matrices`: the twist of a braid is its official action with the
  official matrices.
-/

noncomputable section

open NgDGA KnotContact Published2.KnotDGA

namespace Published2.Links.KnotContact

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- The bijection of the cords that a bijection of the strands gives. -/
def cordEquiv (e : ι ≃ κ) : OffDiag ι ≃ OffDiag κ :=
  (e.prodCongr e).subtypeEquiv fun _ => e.injective.ne_iff.symm

section Crossing

variable [DecidableEq ι]

/-- Renaming the strands of a cord, which may be trivial. -/
private theorem rename_cord [DecidableEq κ] (e : ι ≃ κ) (i j : ι) :
    rename R (cordEquiv e) (cord R i j) = cord R (e i) (e j) := by
  by_cases h : i = j
  · simp [cord, h]
  · rw [cord_of_ne h, cord_of_ne (e.injective.ne h)]
    exact rename_ι _ _

/-- The image of a cord under a crossing of any two strands. -/
private theorem swapVal_eq {p q : ι} (hpq : p ≠ q) (x : OffDiag ι) :
    swapVal R hpq x = crossingImage R p q x.1.1 x.1.2 := by
  obtain ⟨⟨i, j⟩, hij⟩ := x
  simp only [swapVal, crossingImage, cord, Equiv.swap_apply_def]
  grind

variable {n : ℕ} (e : ι ≃ Fin n) {k : Fin (n - 1)} {p q : ι} (hpq : p ≠ q) (hp : e p = letterFst k)
  (hq : e q = letterSnd k)

include hp hq

/-- **The image of a cord under a crossing** of two strands, which a numbering of the strands makes
neighbours, is its image under the official automorphism of the Artin generator. -/
theorem rename_swapVal (x : OffDiag ι) : rename R (cordEquiv e) (swapVal R hpq x) =
    crossingAutomorphism R k (FreeAlgebra.ι R (cordEquiv e x)) := by
  have h : crossingAutomorphism R k (FreeAlgebra.ι R (cordEquiv e x)) =
      crossingImage R (e p) (e q) (e x.1.1) (e x.1.2) := by
    rw [hp, hq]
    exact FreeAlgebra.lift_ι_apply _ _
  rw [h, swapVal_eq]
  simp only [crossingImage, e.injective.eq_iff, apply_ite (rename R (cordEquiv e)), map_neg,
    map_sub, map_mul, rename_cord]

/-- **The twist of a crossing** of two strands, which a numbering of the strands makes neighbours,
consists of the official automorphism of the Artin generator and of the official matrices `Φ^L` and
`Φ^R` of the word with this one letter. -/
theorem rename_swapTwist :
    (∀ a, rename R (cordEquiv e) ((swapTwist R hpq).φ a) =
        crossingAutomorphism R k (rename R (cordEquiv e) a)) ∧
      (swapTwist R hpq).L.map (rename R (cordEquiv e)) =
        (leftMatrix R n [(k, true)]).submatrix e e ∧
      (swapTwist R hpq).R'.map (rename R (cordEquiv e)) =
        (rightMatrix R n [(k, true)]).submatrix e e := by
  have hk : letterFst k ≠ letterSnd k := hp ▸ hq ▸ e.injective.ne hpq
  have hw : swapTwist R hk = ⟨braidAction R n [(k, true)], leftMatrix R n [(k, true)],
      rightMatrix R n [(k, true)]⟩ := (braidTwist_σ k).symm.trans (braidTwist_mk _)
  have hm (x : CordAlg R ι) : (swapMat p q x).map (rename R (cordEquiv e)) =
      (swapMat (letterFst k) (letterSnd k) (rename R (cordEquiv e) x)).submatrix e e := by
    ext i j
    have hs : (e j = Equiv.swap (letterFst k) (letterSnd k) (e i)) ↔ j = Equiv.swap p q i := by
      rw [← hp, ← hq, e.injective.swap_apply, e.injective.eq_iff]
    rw [swapMat_map, Matrix.submatrix_apply]
    simp only [swapMat, hs]
    simp only [← hp, e.injective.eq_iff]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · induction a using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 x =>
      rw [rename_ι, ← rename_swapVal e hpq hp hq]
      exact congrArg _ (FreeAlgebra.lift_ι_apply _ _)
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  · rw [show leftMatrix R n [(k, true)] = (swapTwist R hk).L from (congrArg Twist.L hw).symm]
    refine (hm _).trans (congrArg (fun x => (swapMat _ _ x).submatrix e e) ?_)
    rw [rename_ι]
    exact congrArg _ (Subtype.ext (Prod.ext hq hp))
  · rw [show rightMatrix R n [(k, true)] = (swapTwist R hk).R' from (congrArg Twist.R' hw).symm]
    refine (hm _).trans (congrArg (fun x => (swapMat _ _ x).submatrix e e) ?_)
    rw [rename_ι]
    exact congrArg _ (Subtype.ext (Prod.ext hp hq))

end Crossing

/-- Any two different strands of a finite set become neighbours in some numbering. -/
theorem exists_numbering [Finite ι] {p q : ι} (hpq : p ≠ q) :
    ∃ (n : ℕ) (k : Fin (n - 1)) (e : ι ≃ Fin n), e p = letterFst k ∧ e q = letterSnd k := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hn : 1 < n := by
    have := Fintype.one_lt_card_iff.2 ⟨e p, e q, e.injective.ne hpq⟩
    rwa [Fintype.card_fin] at this
  let k : Fin (n - 1) := ⟨0, by omega⟩
  have hk : letterFst k ≠ letterSnd k := by simp [letterFst, letterSnd]
  let e' := e.trans (Equiv.swap (e p) (letterFst k))
  have hp : e' p = letterFst k := Equiv.swap_apply_left _ _
  refine ⟨n, k, e'.trans (Equiv.swap (e' q) (letterSnd k)), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (e' q) (letterSnd k) (e' p) = _
  rw [Equiv.swap_apply_of_ne_of_ne (e'.injective.ne hpq) (hp ▸ hk), hp]

section Braid

variable {n : ℕ}

/-- **The action of a braid on the cords** in its twist is the official representation. -/
theorem braidTwist_φ (β : Braid.BraidGroup n) (a : CordAlg R (Fin n)) :
    (braidTwist R n β : Twist R (Fin n)).φ a = braidRepresentation R n β a := by
  let φ : Twist R (Fin n) →* (CordAlg R (Fin n) →ₐ[R] CordAlg R (Fin n)) :=
    ⟨⟨Twist.φ, rfl⟩, fun _ _ => rfl⟩
  have h : (Units.map φ).comp (braidTwist R n) =
      (AlgEquiv.toAlgHomHom R _).toHomUnits.comp (braidRepresentation R n) := by
    refine Braid.BraidGroup.hom_ext fun k => Units.ext (FreeAlgebra.hom_ext (funext fun x => ?_))
    have h1 : (braidTwist R n (Braid.BraidGroup.σ k) : Twist R (Fin n)).φ (FreeAlgebra.ι R x) =
        crossingImage R (letterFst k) (letterSnd k) x.1.1 x.1.2 := by
      rw [braidTwist_σ]
      exact (FreeAlgebra.lift_ι_apply _ _).trans (swapVal_eq _ x)
    have h2 : braidRepresentation R n (Braid.BraidGroup.σ k) (FreeAlgebra.ι R x) =
        crossingImage R (letterFst k) (letterSnd k) x.1.1 x.1.2 := by
      rw [braidRepresentation, Braid.BraidGroup.lift_σ]
      exact FreeAlgebra.lift_ι_apply _ _
    exact h1.trans h2.symm
  exact DFunLike.congr_fun (congrArg Units.val (DFunLike.congr_fun h β)) a

/-- **The matrices of a braid** in its twist are the official matrices `Φ^L` and `Φ^R` of any word
for it. -/
theorem braidTwist_mk_matrices (w : List (Fin (n - 1) × Bool)) :
    (braidTwist R n (wordBraid w) : Twist R (Fin n)).L = leftMatrix R n w ∧
      (braidTwist R n (wordBraid w) : Twist R (Fin n)).R' = rightMatrix R n w := by
  rw [braidTwist_mk]
  exact ⟨rfl, rfl⟩

end Braid

end Published2.Links.KnotContact
