/-
Symmetries of the toroidal grid and grid homology with signs: cyclic permutations and the
reflection in the diagonal.
-/
import Canon.Lemmas.Grid.GridSymmetry
import Canon.Lemmas.Grid.RectSymmetry
import Canon.Lemmas.Grid.RelabelSigned

/-!
# Grid homology with signs under the symmetries of the torus

A symmetry of the toroidal grid that carries the decorations of a grid diagram `G` to those of a
grid diagram `G'` induces, for all sign assignments and over every ring of coefficients,
isomorphisms of the minus homology groups, semilinear along the renaming of the variables, and of
the grid homology groups with some variables set to zero, compatible with the bigradings.  The
pull-back of a sign assignment of `G'` along the symmetry is a sign assignment up to a change of
signs of the grid states, and any two sign assignments differ by a gauge.

* For a cyclic permutation the symmetry is a translation and the pull-back is a sign assignment;
  the isomorphism already exists for the grid complexes, with their Maslov gradings and Alexander
  filtrations.
* For the reflection in the diagonal, which carries `G` to its transpose, the pull-back twisted
  by the signs of the grid states is a sign assignment; the relabelling then carries cycles onto
  cycles and boundaries onto boundaries.

## Main results

* `Grid.Diagram.exists_minusHomology_addEquiv_of_relabelling`,
  `Grid.Diagram.nonempty_gridHomology_linearEquiv_of_relabelling`: the general statements.
* `Grid.Diagram.exists_linearEquiv_of_finCycle`,
  `Grid.Diagram.exists_minusHomology_addEquiv_of_finCycle`,
  `Grid.Diagram.nonempty_gridHomology_linearEquiv_of_finCycle`: cyclic permutations.
* `Grid.Diagram.exists_minusHomology_addEquiv_of_inv`,
  `Grid.Diagram.nonempty_gridHomology_linearEquiv_of_inv`: the reflection in the diagonal.
-/

namespace Grid

open Equiv

variable {n : ℕ}

namespace Diagram

open MvPolynomial

/-! ### The general statements -/

section Symmetry

variable {G G' : Diagram n} {k : Type*} [CommRing k]

/-- An isomorphism `Φ` of the chains of `G` onto the chains of `G'`, semilinear along the
renaming of the variables by a permutation `σ` of the columns, that carries the cycles of the
differential of the associated graded object of `G` onto those of `G'` and the boundaries onto
the boundaries, induces an isomorphism of the minus homology groups, semilinear along the same
renaming, under which the classes of the cycles in a subgroup `P` of the chains of `G`
correspond to the classes of the cycles in a subgroup `P'` of the chains of `G'` as soon as `Φ`
carries `P` onto `P'`. -/
theorem exists_minusHomology_addEquiv_of_linearEquiv (S S' : EmptyRectB n → ℤˣ) (σ : Perm (Fin n))
    (Φ : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k] (Perm (Fin n) →₀ MvPolynomial (Fin n) k))
    (hsmul : ∀ (p : MvPolynomial (Fin n) k) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      Φ (p • v) = rename σ p • Φ v)
    (hker : ∀ v, G'.minusDifferential k S' (Φ v) = 0 ↔ G.minusDifferential k S v = 0)
    (hrange : ∀ v, Φ v ∈ LinearMap.range (G'.minusDifferential k S') ↔
      v ∈ LinearMap.range (G.minusDifferential k S)) :
    ∃ Ψ : G.minusHomology k S ≃+ G'.minusHomology k S',
      (∀ (p : MvPolynomial (Fin n) k) (ξ : G.minusHomology k S),
        Ψ (p • ξ) = rename σ p • Ψ ξ) ∧
      ∀ (P P' : AddSubgroup (Perm (Fin n) →₀ MvPolynomial (Fin n) k)),
        (∀ v, Φ v ∈ P' ↔ v ∈ P) →
          (endHomologyClasses (G.minusDifferential k S) P).map Ψ.toAddMonoidHom =
            endHomologyClasses (G'.minusDifferential k S') P' := by
  have _ := RingHomInvPair.of_ringEquiv (renameEquiv k σ).toRingEquiv
  have _ := RingHomInvPair.of_ringEquiv_symm (renameEquiv k σ).toRingEquiv
  obtain ⟨e, he⟩ : ∃ e : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₛₗ[
      ((renameEquiv k σ).toRingEquiv : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k)]
      (Perm (Fin n) →₀ MvPolynomial (Fin n) k), ∀ v, e v = Φ v :=
    ⟨{ toFun := Φ
       map_add' := map_add Φ
       map_smul' := fun p v => hsmul p v
       invFun := Φ.symm
       left_inv := Φ.left_inv
       right_inv := Φ.right_inv }, fun v => rfl⟩
  obtain ⟨ε, hε⟩ := exists_semilinearEquiv_endHomology_of_ker_of_range
    (d₁ := G.minusDifferential k S) (d₂ := G'.minusDifferential k S') e
    (fun c => by rw [he]; exact hker c) (fun c => by rw [he]; exact hrange c)
  have key : ∃ Ψ : endHomology (G.minusDifferential k S) ≃+
      endHomology (G'.minusDifferential k S'),
      (∀ (p : MvPolynomial (Fin n) k) (ξ : endHomology (G.minusDifferential k S)),
        Ψ (p • ξ) = rename σ p • Ψ ξ) ∧
      ∀ (P P' : AddSubgroup (Perm (Fin n) →₀ MvPolynomial (Fin n) k)),
        (∀ v, Φ v ∈ P' ↔ v ∈ P) →
          (endHomologyClasses (G.minusDifferential k S) P).map Ψ.toAddMonoidHom =
            endHomologyClasses (G'.minusDifferential k S') P' := by
    refine ⟨ε.toAddEquiv, fun p ξ => ε.map_smulₛₗ p ξ, fun P P' hP => ?_⟩
    have h := hε P P' (fun c => by rw [he]; exact hP c)
    ext ξ'
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact (h ξ).2 hξ
    · intro hξ'
      refine ⟨ε.symm ξ', (h _).1 ?_, ε.apply_symm_apply ξ'⟩
      rw [ε.apply_symm_apply]
      exact hξ'
  exact key

variable {e : Perm (Fin n) ≃ Perm (Fin n)} {σ : Perm (Fin n)}

/-- **A symmetry of the toroidal grid induces an isomorphism of the minus homology groups.**  Let
the relabelling of the grid states along `e` and of the columns along `σ` be compatible with the
gradings of `G` and `G'`, and let `ρ` be a bijection of the empty rectangles that carries a
rectangle from `x` to `y` to a rectangle from `e x` to `e y`, the rectangles without `X` of `G`
to those of `G'`, and the `O` of the column `i` of `G` in a rectangle to the `O` of the column
`σ i` of `G'` in its image.  Let `S'` be a sign assignment whose pull-back along `ρ` is a sign
assignment `T` multiplied by a function `u` of the initial state, where `u` changes by a constant
sign `η` along every empty rectangle.  Then for every sign assignment `S` there is an isomorphism
from the minus homology of `G` with the signs `S` to that of `G'` with the signs `S'`, semilinear
along the renaming of the variables by `σ`, that carries the summand of bidegree `(d, s)` onto
the summand of bidegree `(d, s')` whenever the multi-gradings `s` and `s'` correspond.

The isomorphism of the chains is the relabelling after the change of signs along a gauge between
`S` and `T`; it carries cycles onto cycles and boundaries onto boundaries, because the count of
rectangles with the signs `u · T` is the count with the signs `T` composed, on either side, with a
change of signs of the grid states. -/
theorem exists_minusHomology_addEquiv_of_relabelling (hgr : IsGradedRelabelling G G' e σ)
    (ρ : EmptyRectB n ≃ EmptyRectB n) (hsrc : ∀ r, (ρ r).src = e r.src)
    (htgt : ∀ r, (ρ r).tgt = e r.tgt)
    (hX : ∀ r, (∀ i, (ρ r).rect.chain (i, G'.X i) = 0) ↔ ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ r i, (ρ r).rect.chain (σ i, G'.O (σ i)) = r.rect.chain (i, G.O i))
    (S T S' : SignAssignment n) (u : Perm (Fin n) → ℤˣ) (η : ℤˣ)
    (hu : ∀ r : EmptyRectB n, u r.src = η * u r.tgt)
    (hS : ∀ r, S'.sign (ρ r) = u r.src * T.sign r) :
    ∃ Ψ : G.minusHomology k S.sign ≃+ G'.minusHomology k S'.sign,
      (∀ (p : MvPolynomial (Fin n) k) (ξ : G.minusHomology k S.sign),
        Ψ (p • ξ) = rename σ p • Ψ ξ) ∧
      ∀ (d : ℤ) (s : G.Component → ℚ) (s' : G'.Component → ℚ),
        (∀ i, s' (G'.comp (σ i)) = s (G.comp i)) →
          (G.minusHomologyPiece k S.sign d s).map Ψ.toAddMonoidHom =
            G'.minusHomologyPiece k S'.sign d s' := by
  obtain ⟨f, hf⟩ := S.exists_gauge T
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k]
      (Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      ∀ v, Φ v = relabelChains k e σ (signEquiv n k f v) :=
    ⟨((signEquiv n k f).restrictScalars k).trans (relabelChains k e σ),
      fun v => by rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]⟩
  have hd : G.minusDifferential k S.sign = G.gradedDifferential k S.sign :=
    G.minusDifferential_eq k S.sign (S.isSignFunction k)
  have hd' : G'.minusDifferential k S'.sign = G'.gradedDifferential k S'.sign :=
    G'.minusDifferential_eq k S'.sign (S'.isSignFunction k)
  have h1 : ∀ v, signEquiv n k f (G.gradedDifferential k S.sign v) =
      G.gradedDifferential k T.sign (signEquiv n k f v) := signEquiv_gradedDifferential G hf
  have h2 : ∀ v, relabelChains k e σ (G.gradedDifferential k (fun r => u r.src * T.sign r) v) =
      G'.gradedDifferential k S'.sign (relabelChains k e σ v) :=
    relabelChains_gradedDifferential_of_equiv G k G' e σ ρ _ _ hsrc htgt hX hO hS
  have h3 : ∀ v, G.gradedDifferential k (fun r => u r.src * T.sign r) v =
      G.gradedDifferential k T.sign (signEquiv n k u v) := fun v => by
    have h := signEquiv_gradedDifferential_of_mul G (k := k)
      (S₁ := fun r => u r.src * T.sign r) (S₂ := T.sign) (v := u) (w := fun _ => 1)
      (fun r => by rw [mul_one]) v
    rwa [signEquiv_one] at h
  have h4 : ∀ v, G.gradedDifferential k (fun r => u r.src * T.sign r) v =
      signEquiv n k (fun x => η * u x) (G.gradedDifferential k T.sign v) := fun v => by
    have h := signEquiv_gradedDifferential_of_mul G (k := k) (S₁ := T.sign)
      (S₂ := fun r => u r.src * T.sign r) (v := fun _ => 1) (w := fun x => η * u x)
      (fun r => by rw [one_mul, hu r, mul_comm]) v
    rw [signEquiv_one] at h
    exact h.symm
  have hff : ∀ v, signEquiv n k f (signEquiv n k f v) = v := signEquiv_signEquiv f
  have huu : ∀ v, signEquiv n k u (signEquiv n k u v) = v := signEquiv_signEquiv u
  have hker : ∀ v, G'.minusDifferential k S'.sign (Φ v) = 0 ↔
      G.minusDifferential k S.sign v = 0 := fun v => by
    rw [hd, hd', hΦ, ← h2, map_eq_zero_iff _ (relabelChains k e σ).injective, h4,
      map_eq_zero_iff _ (signEquiv n k _).injective, ← h1,
      map_eq_zero_iff _ (signEquiv n k f).injective]
  have hrange : ∀ v, Φ v ∈ LinearMap.range (G'.minusDifferential k S'.sign) ↔
      v ∈ LinearMap.range (G.minusDifferential k S.sign) := fun v => by
    rw [hd, hd', hΦ]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨signEquiv n k f (signEquiv n k u ((relabelChains k e σ).symm w)), ?_⟩
      apply (signEquiv n k f).injective
      apply (relabelChains k e σ).injective
      rw [h1, hff, ← h3, h2, LinearEquiv.apply_symm_apply, hw]
    · rintro ⟨w, rfl⟩
      refine ⟨relabelChains k e σ (signEquiv n k u (signEquiv n k f w)), ?_⟩
      rw [← h2, h3, huu, h1]
  obtain ⟨Ψ, hΨ, hP⟩ := exists_minusHomology_addEquiv_of_linearEquiv (G := G) (G' := G')
    S.sign S'.sign σ Φ (fun p v => by rw [hΦ, hΦ, map_smul, relabelChains_smul]) hker hrange
  refine ⟨Ψ, hΨ, fun d s s' hs => hP _ _ fun v => ?_⟩
  rw [hΦ]
  exact (hgr.relabelChains_mem_bigradedPiece_iff hs d _).trans
    (signEquiv_mem_bigradedPiece_iff G f d s v)

/-- **A symmetry of the toroidal grid induces isomorphisms of the grid homology groups with some
variables set to zero.**  In the situation of
`Grid.Diagram.exists_minusHomology_addEquiv_of_relabelling`, for every set `Z` of columns of `G`
the grid homology of `G` of bidegree `(d, s)`, with the signs `S` and the variables of the columns
of `Z` set to zero, is isomorphic to the grid homology of `G'` of bidegree `(d, s')`, with the
signs `S'` and the variables of the columns of the image of `Z` under `σ` set to zero, whenever
the multi-gradings `s` and `s'` correspond. -/
theorem nonempty_gridHomology_linearEquiv_of_relabelling (hgr : IsGradedRelabelling G G' e σ)
    (ρ : EmptyRectB n ≃ EmptyRectB n) (hsrc : ∀ r, (ρ r).src = e r.src)
    (htgt : ∀ r, (ρ r).tgt = e r.tgt)
    (hX : ∀ r, (∀ i, (ρ r).rect.chain (i, G'.X i) = 0) ↔ ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ r i, (ρ r).rect.chain (σ i, G'.O (σ i)) = r.rect.chain (i, G.O i))
    (S T S' : SignAssignment n) (u : Perm (Fin n) → ℤˣ) (η : ℤˣ)
    (hu : ∀ r : EmptyRectB n, u r.src = η * u r.tgt)
    (hS : ∀ r, S'.sign (ρ r) = u r.src * T.sign r) (Z : Finset (Fin n)) (d : ℤ)
    {s : G.Component → ℚ} {s' : G'.Component → ℚ}
    (hs : ∀ i, s' (G'.comp (σ i)) = s (G.comp i)) :
    Nonempty (G.gridHomology k S.sign Z d s ≃ₗ[k]
      G'.gridHomology k S'.sign (Z.map σ.toEmbedding) d s') := by
  obtain ⟨f, hf⟩ := S.exists_gauge T
  obtain ⟨E, hE⟩ : ∃ E : ((Perm (Fin n) × (Fin n → ℕ)) →₀ k) ≃ₗ[k]
      ((Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      ∀ c, E c = relabelGenerators k e σ (generatorSignEquiv n k f c) :=
    ⟨(generatorSignEquiv n k f).trans (relabelGenerators k e σ),
      fun c => by rw [LinearEquiv.trans_apply]⟩
  have h1 : ∀ c, generatorSignEquiv n k f (G.blockedBoundary k S.sign Z c) =
      G.blockedBoundary k T.sign Z (generatorSignEquiv n k f c) :=
    generatorSignEquiv_blockedBoundary G hf Z
  have h2 : ∀ c, relabelGenerators k e σ
      (G.blockedBoundary k (fun r => u r.src * T.sign r) Z c) =
      G'.blockedBoundary k S'.sign (Z.map σ.toEmbedding) (relabelGenerators k e σ c) :=
    relabelGenerators_blockedBoundary G k G' e σ ρ _ _ hsrc htgt hX hO hS Z
  have h3 : ∀ c, G.blockedBoundary k (fun r => u r.src * T.sign r) Z c =
      G.blockedBoundary k T.sign Z (generatorSignEquiv n k u c) := fun c => by
    have h := generatorSignEquiv_blockedBoundary_of_mul G (k := k)
      (S₁ := fun r => u r.src * T.sign r) (S₂ := T.sign) (v := u) (w := fun _ => 1)
      (fun r => by rw [mul_one]) Z c
    rwa [generatorSignEquiv_one] at h
  have h4 : ∀ c, G.blockedBoundary k (fun r => u r.src * T.sign r) Z c =
      generatorSignEquiv n k (fun x => η * u x) (G.blockedBoundary k T.sign Z c) := fun c => by
    have h := generatorSignEquiv_blockedBoundary_of_mul G (k := k) (S₁ := T.sign)
      (S₂ := fun r => u r.src * T.sign r) (v := fun _ => 1) (w := fun x => η * u x)
      (fun r => by rw [one_mul, hu r, mul_comm]) Z c
    rw [generatorSignEquiv_one] at h
    exact h.symm
  have hff : ∀ c, generatorSignEquiv n k f (generatorSignEquiv n k f c) = c :=
    generatorSignEquiv_generatorSignEquiv f
  have huu : ∀ c, generatorSignEquiv n k u (generatorSignEquiv n k u c) = c :=
    generatorSignEquiv_generatorSignEquiv u
  have hpiece : ∀ (d : ℤ) (c : (Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      relabelGenerators k e σ c ∈ G'.gradedPiece k (Z.map σ.toEmbedding) d s' ↔
        c ∈ G.gradedPiece k Z d s := hgr.relabelGenerators_mem_gradedPiece_iff hs Z
  have hsign : ∀ (g : Perm (Fin n) → ℤˣ) (d : ℤ) (c : (Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      generatorSignEquiv n k g c ∈ G.gradedPiece k Z d s ↔ c ∈ G.gradedPiece k Z d s :=
    fun g d c => generatorSignEquiv_mem_supported_iff g _ c
  unfold gridHomology
  rw [G.gridBoundary_eq k S.sign Z (S.isSignFunction k),
    G'.gridBoundary_eq k S'.sign _ (S'.isSignFunction k)]
  refine nonempty_linearEquiv_cyclesModBoundaries_of_ker_of_map E (fun c => ?_) (fun c => ?_)
    fun c => ?_
  · rw [hE, ← h2, map_eq_zero_iff _ (relabelGenerators k e σ).injective, h4,
      map_eq_zero_iff _ (generatorSignEquiv n k _).injective, ← h1,
      map_eq_zero_iff _ (generatorSignEquiv n k f).injective]
  · rw [hE, hpiece, hsign]
  · rw [hE, Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨b, hb, hbc⟩
      refine ⟨generatorSignEquiv n k f
        (generatorSignEquiv n k u ((relabelGenerators k e σ).symm b)), ?_, ?_⟩
      · rw [hsign, hsign, ← hpiece, LinearEquiv.apply_symm_apply]
        exact hb
      · apply (generatorSignEquiv n k f).injective
        apply (relabelGenerators k e σ).injective
        rw [h1, hff, ← h3, h2, LinearEquiv.apply_symm_apply, hbc]
    · rintro ⟨b, hb, rfl⟩
      refine ⟨relabelGenerators k e σ (generatorSignEquiv n k u (generatorSignEquiv n k f b)),
        ?_, ?_⟩
      · rw [hpiece, hsign, hsign]
        exact hb
      · rw [← h2, h3, huu, h1]

end Symmetry

/-! ### Cyclic permutations -/

section Cyclic

variable {G G' : Diagram n} {a b : Fin n}

/-- After the rows of a diagram have been permuted by `α` and its columns by `β`, two columns
carry the same component exactly when the columns they come from do. -/
theorem comp_eq_comp_iff_of_mul_mul {α β : Perm (Fin n)} (hO : G'.O = α * G.O * β)
    (hX : G'.X = α * G.X * β) (i j : Fin n) :
    G'.comp i = G'.comp j ↔ G.comp (β i) = G.comp (β j) := by
  have h : G'.next = β⁻¹ * G.next * β⁻¹⁻¹ := by
    unfold next
    rw [hO, hX]
    group
  rw [G'.comp_eq_comp_iff, G.comp_eq_comp_iff, h, Equiv.Perm.sameCycle_conj, inv_inv]

/-- The cyclic permutation of the grid states by `a` rows and `b` columns, with the renaming of
the columns that carries the column `i + b` of `G` to the column `i` of its cyclic permutation
`G'`, is compatible with the gradings of `G` and `G'`. -/
theorem isGradedRelabelling_of_finCycle (hO : G'.O = finCycle a * G.O * finCycle b)
    (hX : G'.X = finCycle a * G.X * finCycle b) :
    IsGradedRelabelling G G' ((Equiv.mulLeft (finCycle a)).trans (Equiv.mulRight (finCycle b)))
      (finCycle b)⁻¹ where
  maslov x := maslov_finCycle G G' a b hO x
  alexander x i := by
    have h := alexander_finCycle G G' a b hO hX x ((finCycle b)⁻¹ i)
    rwa [Perm.inv_def, Equiv.apply_symm_apply] at h
  comp i j := by
    rw [comp_eq_comp_iff_of_mul_mul hO hX, Perm.inv_def, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- The translation of the torus by `a` rows and `b` columns, as a bijection of the empty
rectangles: it is compatible with the cyclic permutation of the grid states, carries the
decorations of `G` to those of its cyclic permutation `G'`, and the pull-back of a sign
assignment along it is a sign assignment. -/
theorem exists_emptyRect_equiv_of_finCycle (hO : G'.O = finCycle a * G.O * finCycle b)
    (hX : G'.X = finCycle a * G.X * finCycle b) (S' : SignAssignment n) :
    ∃ (ρ : EmptyRectB n ≃ EmptyRectB n) (T : SignAssignment n),
      (∀ r, (ρ r).src =
        (Equiv.mulLeft (finCycle a)).trans (Equiv.mulRight (finCycle b)) r.src) ∧
      (∀ r, (ρ r).tgt =
        (Equiv.mulLeft (finCycle a)).trans (Equiv.mulRight (finCycle b)) r.tgt) ∧
      (∀ r, (∀ i, (ρ r).rect.chain (i, G'.X i) = 0) ↔ ∀ i, r.rect.chain (i, G.X i) = 0) ∧
      (∀ r i, (ρ r).rect.chain ((finCycle b)⁻¹ i, G'.O ((finCycle b)⁻¹ i)) =
        r.rect.chain (i, G.O i)) ∧
      ∀ r, S'.sign (ρ r) = T.sign r := by
  have hα := isArcPreserving_finCycle a
  have hγ := (isArcPreserving_finCycle b).inv
  refine ⟨EmptyRectB.relabelEquiv hα hγ, S'.relabel hα hγ, fun r => ?_, fun r => ?_, fun r => ?_,
    fun r i => ?_, fun r => rfl⟩
  · change finCycle a * r.src * (finCycle b)⁻¹⁻¹ = _
    rw [inv_inv]
    rfl
  · change (r.relabel hα hγ).tgt = _
    rw [EmptyRectB.relabel_tgt, inv_inv]
    rfl
  · rw [← ((finCycle b)⁻¹ : Perm (Fin n)).forall_congr_right]
    refine forall_congr' fun i => ?_
    have h1 : G'.X ((finCycle b)⁻¹ i) = finCycle a (G.X i) := by
      rw [hX, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply]
    rw [h1]
    exact (EmptyRectB.relabel_chain hα hγ r i (G.X i)).congr_left
  · have h1 : G'.O ((finCycle b)⁻¹ i) = finCycle a (G.O i) := by
      rw [hO, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply]
    rw [h1]
    exact EmptyRectB.relabel_chain hα hγ r i (G.O i)

variable (k : Type*) [CommRing k]

/-- **A cyclic permutation of a grid diagram induces an isomorphism of the signed grid
complexes.**  Let `G'` be the cyclic permutation of `G` by `a` rows and `b` columns, so that the
column `i` of `G'` is the column `i + b` of `G`, and let `S` and `S'` be sign assignments.  There
is an isomorphism `Φ` of the chains of `G` onto those of `G'`, semilinear along the renaming of
the variable of the column `i + b` as that of the column `i`, that intertwines the differentials
of the grid complexes with the signs `S` and `S'`, and those of their associated graded objects,
and carries the Maslov grading, the Alexander filtration and the bigrading of `G` to those of
`G'`; here a multi-grading `s` of `G` and a multi-grading `s'` of `G'` correspond when `s'` on
the component of the column `i` of `G'` is `s` on the component of the column `i + b` of `G`.

The isomorphism is the translation of the torus, which carries the sign assignment `S'` to a sign
assignment of the grid of `G`, after the change of signs along a gauge between that sign
assignment and `S`. -/
theorem exists_linearEquiv_of_finCycle (hO : G'.O = finCycle a * G.O * finCycle b)
    (hX : G'.X = finCycle a * G.X * finCycle b) (S S' : SignAssignment n) :
    ∃ Φ : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k]
        (Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      (∀ (p : MvPolynomial (Fin n) k) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k),
        Φ (p • v) = rename ⇑(finCycle b)⁻¹ p • Φ v) ∧
      (∀ v, Φ (G.differential k S.sign v) = G'.differential k S'.sign (Φ v)) ∧
      (∀ v, Φ (G.gradedDifferential k S.sign v) = G'.gradedDifferential k S'.sign (Φ v)) ∧
      (∀ d v, Φ v ∈ G'.maslovPiece k d ↔ v ∈ G.maslovPiece k d) ∧
      (∀ (s : G.Component → ℚ) (s' : G'.Component → ℚ),
        (∀ i, s' (G'.comp i) = s (G.comp (finCycle b i))) →
          ∀ v, Φ v ∈ G'.alexanderFiltration k s' ↔ v ∈ G.alexanderFiltration k s) ∧
      ∀ (d : ℤ) (s : G.Component → ℚ) (s' : G'.Component → ℚ),
        (∀ i, s' (G'.comp i) = s (G.comp (finCycle b i))) →
          ∀ v, Φ v ∈ G'.bigradedPiece k d s' ↔ v ∈ G.bigradedPiece k d s := by
  have hgr := isGradedRelabelling_of_finCycle hO hX
  obtain ⟨ρ, T, hsrc, htgt, hXc, hOc, hT⟩ := exists_emptyRect_equiv_of_finCycle hO hX S'
  obtain ⟨f, hf⟩ := S.exists_gauge T
  have hs : ∀ {s : G.Component → ℚ} {s' : G'.Component → ℚ},
      (∀ i, s' (G'.comp i) = s (G.comp (finCycle b i))) →
        ∀ i, s' (G'.comp ((finCycle b)⁻¹ i)) = s (G.comp i) := fun h i => by
    rw [h, Perm.inv_def, Equiv.apply_symm_apply]
  have hinv : ∀ v, signEquiv n k f (signEquiv n k f v) = v := signEquiv_signEquiv f
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k]
      (Perm (Fin n) →₀ MvPolynomial (Fin n) k), ∀ v, Φ v = relabelChains k
        ((Equiv.mulLeft (finCycle a)).trans (Equiv.mulRight (finCycle b))) (finCycle b)⁻¹
          (signEquiv n k f v) :=
    ⟨((signEquiv n k f).restrictScalars k).trans (relabelChains k
      ((Equiv.mulLeft (finCycle a)).trans (Equiv.mulRight (finCycle b))) (finCycle b)⁻¹),
      fun v => by rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]⟩
  refine ⟨Φ, fun p v => ?_, fun v => ?_, fun v => ?_, fun d v => ?_, fun s s' h v => ?_,
    fun d s s' h v => ?_⟩
  · rw [hΦ, hΦ, map_smul, relabelChains_smul]
  · rw [hΦ, hΦ, signEquiv_differential G hf]
    exact relabelChains_differential_of_equiv G k G' _ _ ρ _ _ hsrc htgt hOc hT _
  · rw [hΦ, hΦ, signEquiv_gradedDifferential G hf]
    exact relabelChains_gradedDifferential_of_equiv G k G' _ _ ρ _ _ hsrc htgt hXc hOc hT _
  · rw [hΦ, hgr.relabelChains_mem_maslovPiece_iff]
    refine ⟨fun h1 => ?_, signEquiv_mem_maslovPiece G f⟩
    have h2 := signEquiv_mem_maslovPiece G f h1
    rwa [hinv] at h2
  · rw [hΦ, hgr.relabelChains_mem_alexanderFiltration_iff (hs h)]
    refine ⟨fun h1 => ?_, signEquiv_mem_alexanderFiltration G f⟩
    have h2 := signEquiv_mem_alexanderFiltration G f h1
    rwa [hinv] at h2
  · rw [hΦ, hgr.relabelChains_mem_bigradedPiece_iff (hs h), signEquiv_mem_bigradedPiece_iff]

/-- **A cyclic permutation of a grid diagram induces an isomorphism of the minus homology
groups.**  Let `G'` be the cyclic permutation of `G` by `a` rows and `b` columns, so that the
column `i` of `G'` is the column `i + b` of `G`, and let `S` and `S'` be sign assignments.  There
is an isomorphism from the minus homology of `G` with the signs `S` to that of `G'` with the
signs `S'`, semilinear along the renaming of the variable of the column `i + b` as that of the
column `i`, that carries the summand of bidegree `(d, s)` onto the summand of bidegree `(d, s')`
whenever `s'` on the component of the column `i` of `G'` is `s` on the component of the column
`i + b` of `G`. -/
theorem exists_minusHomology_addEquiv_of_finCycle (hO : G'.O = finCycle a * G.O * finCycle b)
    (hX : G'.X = finCycle a * G.X * finCycle b) (S S' : SignAssignment n) :
    ∃ Ψ : G.minusHomology k S.sign ≃+ G'.minusHomology k S'.sign,
      (∀ (p : MvPolynomial (Fin n) k) (ξ : G.minusHomology k S.sign),
        Ψ (p • ξ) = rename ⇑(finCycle b)⁻¹ p • Ψ ξ) ∧
      ∀ (d : ℤ) (s : G.Component → ℚ) (s' : G'.Component → ℚ),
        (∀ i, s' (G'.comp i) = s (G.comp (finCycle b i))) →
          (G.minusHomologyPiece k S.sign d s).map Ψ.toAddMonoidHom =
            G'.minusHomologyPiece k S'.sign d s' := by
  obtain ⟨ρ, T, hsrc, htgt, hXc, hOc, hT⟩ := exists_emptyRect_equiv_of_finCycle hO hX S'
  obtain ⟨Ψ, hΨ, hP⟩ := exists_minusHomology_addEquiv_of_relabelling (k := k)
    (isGradedRelabelling_of_finCycle hO hX) ρ hsrc htgt hXc hOc S T S' (fun _ => 1) 1
    (fun _ => (mul_one _).symm) (fun r => by rw [hT, one_mul])
  refine ⟨Ψ, hΨ, fun d s s' h => hP d s s' fun i => ?_⟩
  rw [h, Perm.inv_def, Equiv.apply_symm_apply]

/-- **A cyclic permutation of a grid diagram induces isomorphisms of the grid homology groups
with some variables set to zero.**  Let `G'` be the cyclic permutation of `G` by `a` rows and `b`
columns, so that the column `i` of `G'` is the column `i + b` of `G`, and let `S` and `S'` be
sign assignments.  For every set `Z` of columns of `G`, the grid homology of `G` of bidegree
`(d, s)` with the variables of the columns of `Z` set to zero is isomorphic to the grid homology
of `G'` of bidegree `(d, s')` with the variables of the corresponding columns set to zero,
whenever `s'` on the component of the column `i` of `G'` is `s` on the component of the column
`i + b` of `G`. -/
theorem nonempty_gridHomology_linearEquiv_of_finCycle (hO : G'.O = finCycle a * G.O * finCycle b)
    (hX : G'.X = finCycle a * G.X * finCycle b) (S S' : SignAssignment n) (Z : Finset (Fin n))
    (d : ℤ) {s : G.Component → ℚ} {s' : G'.Component → ℚ}
    (hs : ∀ i, s' (G'.comp i) = s (G.comp (finCycle b i))) :
    Nonempty (G.gridHomology k S.sign Z d s ≃ₗ[k]
      G'.gridHomology k S'.sign (Z.map ((finCycle b)⁻¹ : Perm (Fin n)).toEmbedding) d s') := by
  obtain ⟨ρ, T, hsrc, htgt, hXc, hOc, hT⟩ := exists_emptyRect_equiv_of_finCycle hO hX S'
  refine nonempty_gridHomology_linearEquiv_of_relabelling (k := k)
    (isGradedRelabelling_of_finCycle hO hX) ρ hsrc htgt hXc hOc S T S' (fun _ => 1) 1
    (fun _ => (mul_one _).symm) (fun r => by rw [hT, one_mul]) Z d fun i => ?_
  rw [hs, Perm.inv_def, Equiv.apply_symm_apply]

end Cyclic

/-! ### Reflection in the diagonal -/

section Transpose

variable {G G' : Diagram n}

/-- The reflection of the grid states in the diagonal, with the renaming of the columns that
carries the column `i` of `G` to the column of its transpose `G'` through the `O` of the column
`i`, is compatible with the gradings of `G` and `G'`. -/
theorem isGradedRelabelling_of_inv (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹) :
    IsGradedRelabelling G G' (Equiv.inv (Perm (Fin n))) G.O where
  maslov x := maslov_inv G G' hO x
  alexander x i := alexander_inv G G' hO hX x i
  comp i j := comp_eq_comp_iff_of_inv hO hX i j

/-- The reflection of the torus in the diagonal, as a bijection of the empty rectangles: it is
compatible with the reflection of the grid states, carries the decorations of `G` to those of
its transpose `G'`, and the pull-back of a sign assignment `S'` along it is the sign assignment
`S'.transpose` multiplied by the sign of the initial grid state. -/
theorem exists_emptyRect_equiv_of_inv (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (S' : SignAssignment n) :
    ∃ ρ : EmptyRectB n ≃ EmptyRectB n,
      (∀ r, (ρ r).src = Equiv.inv (Perm (Fin n)) r.src) ∧
      (∀ r, (ρ r).tgt = Equiv.inv (Perm (Fin n)) r.tgt) ∧
      (∀ r, (∀ i, (ρ r).rect.chain (i, G'.X i) = 0) ↔ ∀ i, r.rect.chain (i, G.X i) = 0) ∧
      (∀ r i, (ρ r).rect.chain (G.O i, G'.O (G.O i)) = r.rect.chain (i, G.O i)) ∧
      ∀ r, S'.sign (ρ r) = Perm.sign r.src * S'.transpose.sign r := by
  refine ⟨⟨EmptyRectB.transpose, EmptyRectB.transpose, EmptyRectB.transpose_transpose,
    EmptyRectB.transpose_transpose⟩, fun r => rfl, fun r => rfl, fun r => ?_, fun r i => ?_,
    fun r => ?_⟩
  · rw [← G.X.forall_congr_right]
    refine forall_congr' fun i => ?_
    have h1 : G'.X (G.X i) = i := by rw [hX, Perm.inv_def, Equiv.symm_apply_apply]
    rw [h1]
    exact (r.transpose_chain i (G.X i)).congr_left
  · have h1 : G'.O (G.O i) = i := by rw [hO, Perm.inv_def, Equiv.symm_apply_apply]
    rw [h1]
    exact r.transpose_chain i (G.O i)
  · change S'.sign r.transpose = Perm.sign r.src * (Perm.sign r.src * S'.sign r.transpose)
    rw [← mul_assoc, Int.units_mul_self, one_mul]

variable (k : Type*) [CommRing k]

/-- **The reflection of a grid diagram in the diagonal induces an isomorphism of the minus
homology groups.**  Let `G'` be the transpose of `G` and let `S` and `S'` be sign assignments.
There is an isomorphism from the minus homology of `G` with the signs `S` to that of `G'` with
the signs `S'`, semilinear along the renaming of the variable of the column `i` of `G` as that of
the column of `G'` through the same `O`, that carries the summand of bidegree `(d, s)` onto the
summand of bidegree `(d, s')` whenever `s` and `s'` agree on the components of corresponding
columns. -/
theorem exists_minusHomology_addEquiv_of_inv (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (S S' : SignAssignment n) :
    ∃ Ψ : G.minusHomology k S.sign ≃+ G'.minusHomology k S'.sign,
      (∀ (p : MvPolynomial (Fin n) k) (ξ : G.minusHomology k S.sign),
        Ψ (p • ξ) = rename ⇑G.O p • Ψ ξ) ∧
      ∀ (d : ℤ) (s : G.Component → ℚ) (s' : G'.Component → ℚ),
        (∀ i, s' (G'.comp (G.O i)) = s (G.comp i)) →
          (G.minusHomologyPiece k S.sign d s).map Ψ.toAddMonoidHom =
            G'.minusHomologyPiece k S'.sign d s' := by
  obtain ⟨ρ, hsrc, htgt, hXc, hOc, hT⟩ := exists_emptyRect_equiv_of_inv hO hX S'
  exact exists_minusHomology_addEquiv_of_relabelling (k := k) (isGradedRelabelling_of_inv hO hX)
    ρ hsrc htgt hXc hOc S S'.transpose S' (fun x => Perm.sign x) (-1)
    (fun r => by rw [r.sign_tgt, neg_one_mul, neg_neg]) hT

/-- **The reflection of a grid diagram in the diagonal induces isomorphisms of the grid homology
groups with some variables set to zero.**  Let `G'` be the transpose of `G` and let `S` and `S'`
be sign assignments.  For every set `Z` of columns of `G`, the grid homology of `G` of bidegree
`(d, s)` with the variables of the columns of `Z` set to zero is isomorphic to the grid homology
of `G'` of bidegree `(d, s')` with the variables of the columns through the same `O`s set to
zero, whenever `s` and `s'` agree on the components of corresponding columns. -/
theorem nonempty_gridHomology_linearEquiv_of_inv (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (S S' : SignAssignment n) (Z : Finset (Fin n)) (d : ℤ) {s : G.Component → ℚ}
    {s' : G'.Component → ℚ} (hs : ∀ i, s' (G'.comp (G.O i)) = s (G.comp i)) :
    Nonempty (G.gridHomology k S.sign Z d s ≃ₗ[k]
      G'.gridHomology k S'.sign (Z.map G.O.toEmbedding) d s') := by
  obtain ⟨ρ, hsrc, htgt, hXc, hOc, hT⟩ := exists_emptyRect_equiv_of_inv hO hX S'
  exact nonempty_gridHomology_linearEquiv_of_relabelling (k := k)
    (isGradedRelabelling_of_inv hO hX) ρ hsrc htgt hXc hOc S S'.transpose S'
    (fun x => Perm.sign x) (-1) (fun r => by rw [r.sign_tgt, neg_one_mul, neg_neg]) hT Z d hs

end Transpose

end Diagram

end Grid
