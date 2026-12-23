import Canon.Lemmas.NgDGA.IntegerTame

/-!
# Chain equivalences and stable equivalences of differential free algebras

The proof that knot contact homology is an invariant compares differential free algebras by
`NgDGA.ChainEquiv` and `NgDGA.StableEquiv`, the latter after adding pairs of generators in natural
degrees.  Officially tame isomorphisms are maps, and a stabilisation may add pairs in any integral
degree.

* `chainEquiv_iff`: two algebras are chain equivalent exactly when there is an official tame
  isomorphism between them.
* `stabDeg_eq`: the degrees of the generators after a stabilisation.
* `stableEquiv_iff`: two algebras are stably equivalent exactly when they are officially stable tame
  isomorphic by stabilisations in degrees that are not negative.
-/

noncomputable section

open NgDGA KnotContact

namespace Published2.Links.KnotContact

variable {R : Type*} [CommRing R] {X Y : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
  {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y}

/-- Elementary maps for natural degrees, which may be read as integers. -/
private theorem intElem_intCast {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} :
    IntElem (fun x => (deg x : ℤ)) F ↔ IsElem deg F := by
  simp only [IntElem, IsElem, homog_intCast]

/-- Tame isomorphisms for natural degrees, which may be read as integers. -/
theorem isTameIsomorphism_intCast {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} :
    IsTameIsomorphism (fun x => (deg x : ℤ)) (fun y => (deg' y : ℤ)) D D' F ↔
      IsTameIsomorphism deg deg' D D' F := by
  simp only [IsTameIsomorphism, IsElementaryComposite, IsElementaryAutomorphism, homog_intCast,
    Nat.cast_inj]

/-- Chain equivalence is tame isomorphism for integral degrees. -/
private theorem chainEquiv_iff_intTame : ChainEquiv deg d deg' d' ↔
    IntTame (fun x => (deg x : ℤ)) (signedDer deg d) (fun y => (deg' y : ℤ))
      (signedDer deg' d') := by
  constructor
  · intro h
    obtain ⟨e, he, F, hF, hd⟩ := h.symm
    obtain ⟨l, hl, π, hπ, rfl⟩ := exists_elementary_prod hF
    have hσ (p) : rename R (e.symm.trans π) p = rename R π (rename R e.symm p) := by
      rw [rename_rename]; rfl
    refine ⟨e.symm.trans π, fun x => ?_, l, fun E hE => intElem_intCast.2 (hl E hE), fun p => ?_⟩
    · change (deg' (π (e.symm x)) : ℤ) = deg x
      rw [hπ, ← he, e.apply_symm_apply]
    · rw [hσ, hσ]
      exact (chainEquiv_apply he hF hd p).symm
  · rintro ⟨σ, hσ, l, hl, hd⟩
    have hl' : l.prod ∈ tame R deg' :=
      Submonoid.list_prod_mem _ fun E hE => (intElem_intCast.1 (hl E hE)).mem_tame
    refine ChainEquiv.symm ⟨σ.symm, fun y => ?_, l.prod, hl', fun x => ?_⟩
    · have := hσ (σ.symm y)
      rw [σ.apply_symm_apply, Nat.cast_inj] at this
      exact this.symm
    · rw [Equiv.symm_symm, ← hd, signedDer_ι]

/-- **Chain equivalence is tame isomorphism**: for all differential free algebras with generators in
natural degrees, two of them are chain equivalent exactly when there is an official tame isomorphism
from the first to the second. -/
theorem chainEquiv_iff : ChainEquiv deg d deg' d' ↔
    ∃ F, IsTameIsomorphism deg deg' (signedDer deg d) (signedDer deg' d') F :=
  chainEquiv_iff_intTame.trans
    (intTame_iff.trans (exists_congr fun _ => isTameIsomorphism_intCast))

/-- **The degrees after a stabilisation** by pairs in natural degrees are the official ones, for
pairs indexed by any finite type, numbered by `e`. -/
theorem stabDeg_eq {P : Type*} {m : ℕ} (e : P ≃ Fin m) (deg : X → ℕ) (k : P → ℕ)
    (z : X ⊕ (P ⊕ P)) : (stabDeg deg k z : ℤ) =
      stabilisationDegree deg (fun i => (k (e.symm i) : ℤ)) (Sum.map id (Sum.map e e) z) := by
  rcases z with x | i | i <;> simp [stabDeg, stabilisationDegree]

/-- **Stable equivalence is stable tame isomorphism in natural degrees**: two differential free
algebras are stably equivalent exactly when some official stabilisations of them, by pairs in
degrees that are not negative, are tame isomorphic. -/
theorem stableEquiv_iff : StableEquiv deg d deg' d' ↔
    ∃ (m m' : ℕ) (k : Fin m → ℕ) (k' : Fin m' → ℕ)
      (F : FreeAlgebra R (X ⊕ (Fin m ⊕ Fin m)) →ₐ[R] FreeAlgebra R (Y ⊕ (Fin m' ⊕ Fin m'))),
      IsTameIsomorphism (stabilisationDegree deg fun i => (k i : ℤ))
        (stabilisationDegree deg' fun i => (k' i : ℤ)) (stabilisation deg d fun i => (k i : ℤ))
        (stabilisation deg' d' fun i => (k' i : ℤ)) F := by
  simp only [StableEquiv, stabilisationDegree_intCast, stabilisation_intCast, chainEquiv_iff,
    isTameIsomorphism_intCast]

end Published2.Links.KnotContact
