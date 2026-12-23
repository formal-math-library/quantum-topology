/-
The type D structure of the reflected code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Polygons
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceGluing
import Canon.Lemmas.BorderedFloer.CurveTwist.Duality

/-!
# The structure of the reflected code

The structure matrix of the reflected and capped code is that of the free module of the dual of
the old structure, read on the capped generators.  So a code glued from it and a second code has
the homology of the morphisms from the dual structure to that of the second code.

## Main statements

* `FloerTheory.DiagonalPiece.exists_typeD`: the structure of the new code.
* `FloerTheory.DiagonalPiece.finrank_hatHomology_eq_morphisms`: the homology of a glued code.
-/

namespace FloerTheory.DiagonalPiece

open scoped Matrix
open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveClassification
  BorderedFloer.CurveTwist BorderedFloer.CodeGluing HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)}

/-- The basis of the free module as generators of the new code. -/
def capBasis (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (z : FreeGen (CurveTwist.dual N)) :
    BorderedGenerators (oldPoint p₀) (low up₀) (up low₀) :=
  ⟨capGenerator z.1.1.1 z.1.2, isBorderedGenerator_capGenerator z.1.1.2 (hi z.1.1 ▸ z.2)⟩

/-- They are all generators, each once. -/
theorem bijective_capBasis (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) :
    Function.Bijective (capBasis hi) := by
  refine ⟨fun z z' e => ?_, fun y => ?_⟩
  · obtain ⟨h₁, h₂⟩ := capGenerator_inj.1 (Subtype.ext_iff.1 e)
    exact Subtype.ext (Prod.ext (Subtype.ext h₁) h₂)
  · obtain ⟨x, q, hx, hq, e⟩ := exists_capGenerator y.2
    exact ⟨⟨(⟨x, hx⟩, q), show N.idem ⟨x, hx⟩ + 1 = q.start by rw [hi]; exact hq⟩, Subtype.ext e⟩

/-- The generators of the new code as the basis of the free module. -/
noncomputable def capEquiv (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) :
    FreeGen (CurveTwist.dual N) ≃ BorderedGenerators (oldPoint p₀) (low up₀) (up low₀) :=
  Equiv.ofBijective (capBasis hi) (bijective_capBasis hi)

variable (h : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀)

include h hup hi hδ in
/-- **The count without labels is the differential of the free module.** -/
theorem labelCount_empty_eq_freeLeft (z z' : FreeGen (CurveTwist.dual N)) :
    labelCount (oldPoint p₀) (edge p₀ edge₀) (marked p₀ P₀) ∅ (capBasis hi z).1
        (capBasis hi z').1 = freeLeft (CurveTwist.dual N) z z' := by
  have hx : generatorIdem low₀ z.1.1.1 + 1 = z.1.2.start := hi z.1.1 ▸ z.2
  have hy : generatorIdem low₀ z'.1.1.1 + 1 = z'.1.2.start := hi z'.1.1 ▸ z'.2
  show labelCount _ _ _ ∅ (capGenerator z.1.1.1 z.1.2) (capGenerator z'.1.1.1 z'.1.2) = _
  rw [labelCount_empty h hup z.1.1.2 z'.1.1.2 hx hy, freeLeft, Matrix.of_apply,
    ← Path.sum_coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases eq_or_ne (z'.1.2.coeff (p.elem * z.1.2.elem)) 0 with h0 | h0
  · rw [h0, zero_mul, mul_zero]
  have h1 : z'.1.2.coeff (p.elem * z.1.2.elem) = 1 := by
    have bit : ∀ i : ZMod 2, i ≠ 0 → i = 1 := by decide
    exact bit _ h0
  obtain ⟨-, -, -, -, -, -, -, -, hstop, hstart⟩ := sideCells_spec _ _ _ h1
  rw [mul_comm]
  refine congrArg (· * _) ?_
  show _ = block (dualMatrix N.δ) p.1.1 p.1.2 z'.1.1 z.1.1
  rw [block_dualMatrix, Matrix.transpose_apply, hδ,
    block_eq_of_label h (pathLabels_spec p).2.2, if_pos]
  have key : ∀ (k : Fin 4) (i : ZMod 2), i + 1 = sideIdem k → sideIdem (Fin.rev k) = i := by
    decide
  exact ⟨key _ _ (hx.trans hstop.symm), key _ _ (hy.trans hstart)⟩

/-- A sum over the paths with the labels of one. -/
theorem sum_pathLabels_eq {q : Path} (hq : ∀ p, pathLabels p = pathLabels q ↔ p = q)
    (F : Path → ZMod 2) : (∑ p, if pathLabels p = pathLabels q then F p else 0) = F q := by
  simp [hq]

include h hup hi in
/-- **A short coefficient is an action of the free module.** -/
theorem block_short (q : Path) {k l : Fin 4} (hne : pathLabels q ≠ ∅)
    (hq : ∀ p, pathLabels p = pathLabels q ↔ p = q)
    (hρ : ∀ J, (TorusAlgebra.ρ J).1 k l = if J = pathLabels q then 1 else 0)
    (hsupp : ∀ π π' : Path, π'.coeff (π.elem * q.elem) ≠ 0 →
      π.stop = sideIdem k ∧ π'.stop = sideIdem l)
    (z z' : FreeGen (CurveTwist.dual N)) :
    block (typeDMatrix (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀)) k l
        (capBasis hi z) (capBasis hi z') =
      freeRight (CurveTwist.dual N) q.elem z z' := by
  have hx : generatorIdem low₀ z.1.1.1 + 1 = z.1.2.start := hi z.1.1 ▸ z.2
  have hy : generatorIdem low₀ z'.1.1.1 + 1 = z'.1.2.start := hi z'.1.1 ▸ z'.2
  have hxy : z.1.1.1 = z'.1.1.1 ↔ z.1.1 = z'.1.1 := Subtype.ext_iff.symm
  rw [block_eq_of_label (isLoopCode h hup) hρ]
  simp only [capBasis, generatorIdem_capGenerator,
    labelCount_nonempty h hup z.1.1.2 z'.1.1.2 hx hy hne, sum_pathLabels_eq hq, freeRight,
    Matrix.of_apply, hxy]
  by_cases he : z.1.1 = z'.1.1
  · simp only [if_pos he]
    refine ite_eq_left_iff.2 fun hn => ?_
    by_contra hne'
    obtain ⟨a, b⟩ := hsupp _ _ (Ne.symm hne')
    exact hn ⟨a.symm, b.symm⟩
  · simp [if_neg he]

include h hup hi hδ in
/-- **The structure matrix of the new code is that of the free module of the dual.** -/
theorem typeDMatrix_submatrix :
    (typeDMatrix (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀)).submatrix
        (capEquiv hi) (capEquiv hi) = (freeModule (CurveTwist.dual N)).typeDδ := by
  set D := typeDMatrix (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀) with hD
  set C := freeModule (CurveTwist.dual N)
  have hN := isLoopCode h hup
  have hdiag : ∀ k : Fin 4, (∀ J, (TorusAlgebra.ρ J).1 k k = if J = ∅ then 1 else 0) →
      (block D k k).submatrix (capEquiv hi) (capEquiv hi) = C.dAt (sideIdem k) := by
    intro k hρ
    ext z z'
    show block D k k (capBasis hi z) (capBasis hi z') = _
    rw [hD, block_eq_of_label hN hρ, labelCount_empty_eq_freeLeft h hup hi hδ]
    simp only [capBasis, generatorIdem_capGenerator]
    show _ = if z.1.2.stop = sideIdem k then freeLeft (CurveTwist.dual N) z z' else 0
    by_cases h0 : freeLeft (CurveTwist.dual N) z z' = 0
    · simp [h0]
    have hst : z.1.2.stop = z'.1.2.stop := C.idem_d z z' h0
    simp only [hst, and_self]
    exact if_congr eq_comm rfl rfl
  have h23 : ∀ p, pathLabels p = pathLabels ⟨(2, 3), by decide⟩ ↔ p = ⟨(2, 3), by decide⟩ := by
    decide +kernel
  have h12 : ∀ p, pathLabels p = pathLabels ⟨(1, 2), by decide⟩ ↔ p = ⟨(1, 2), by decide⟩ := by
    decide +kernel
  have h01 : ∀ p, pathLabels p = pathLabels ⟨(0, 1), by decide⟩ ↔ p = ⟨(0, 1), by decide⟩ := by
    decide +kernel
  have b01 : (block D 0 1).submatrix (capEquiv hi) (capEquiv hi) = C.act₃ :=
    Matrix.ext fun z z' => block_short h hup hi (k := 0) (l := 1)
      ⟨(2, 3), by decide⟩ (by decide +kernel) h23
      (by decide +kernel) (fun π π' e => (stop_eq_of_coeff_ne_zero π π').2.2 e) z z'
  have b12 : (block D 1 2).submatrix (capEquiv hi) (capEquiv hi) = C.act₂ :=
    Matrix.ext fun z z' => block_short h hup hi (k := 1) (l := 2)
      ⟨(1, 2), by decide⟩ (by decide +kernel) h12
      (by decide +kernel) (fun π π' e => (stop_eq_of_coeff_ne_zero π π').2.1 e) z z'
  have b23 : (block D 2 3).submatrix (capEquiv hi) (capEquiv hi) = C.act₁ :=
    Matrix.ext fun z z' => block_short h hup hi (k := 2) (l := 3)
      ⟨(0, 1), by decide⟩ (by decide +kernel) h01
      (by decide +kernel) (fun π π' e => (stop_eq_of_coeff_ne_zero π π').1 e) z z'
  have hsub : ∀ k l, block (D.submatrix (capEquiv hi) (capEquiv hi)) k l =
      (block D k l).submatrix (capEquiv hi) (capEquiv hi) := fun _ _ => rfl
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [hsub, TorusModule.typeDδ, block_ofParts_00, block_ofParts_11, block_ofParts_01,
      block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13, block_ofParts_03]
  · exact hdiag 0 fun J => (coe_ρ_apply J).1
  · exact hdiag 1 fun J => (coe_ρ_apply J).2.1
  · exact b01
  · exact b12
  · exact b23
  · rw [hD, block_02_eq_zero hN]
    rfl
  · rw [hD, block_13_eq_zero hN]
    rfl
  · rw [hD, block_03_eq hN (up_edge h), ← hD, ← Matrix.submatrix_mul_equiv _ _ _ (capEquiv hi),
      ← Matrix.submatrix_mul_equiv _ _ _ (capEquiv hi), b01, b12, b23]

include h hup hi hδ in
/-- **The structure of the new code**, a renaming of the nice structure of the free module. -/
theorem exists_typeD :
    ∃ N' : TypeD (BorderedGenerators (oldPoint p₀) (low up₀) (up low₀)),
      N'.δ = typeDMatrix (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀) ∧
        ∀ x, N'.idem x = generatorIdem (low up₀) x.1 := by
  set C := freeModule (CurveTwist.dual N)
  set e := capEquiv (p₀ := p₀) hi
  have hD := typeDMatrix_submatrix h hup hi hδ
  have hidem : ∀ z, C.idem z = generatorIdem (low up₀) (e z).1 := fun z =>
    generatorIdem_capGenerator.symm
  refine ⟨⟨fun x => generatorIdem (low up₀) x.1,
    typeDMatrix (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀),
    fun a b => ?_, ?_⟩, rfl, fun _ => rfl⟩
  · obtain ⟨z, rfl⟩ := e.surjective a
    obtain ⟨z', rfl⟩ := e.surjective b
    rw [← hidem, ← hidem]
    have key : typeDMatrix (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀)
        (e z) (e z') = C.typeDδ z z' := congrFun (congrFun hD z) z'
    rw [key]
    exact C.typeD.idem_mul_δ_mul_idem z z'
  · refine (Matrix.reindex e.symm e.symm).injective ?_
    simp only [Matrix.reindex_apply, Equiv.symm_symm]
    rw [← Matrix.submatrix_mul_equiv _ _ _ e, hD, C.typeDδ_mul_self]
    rfl

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Renaming the generators of the first structure renames the glued differential. -/
theorem glueTotal_submatrix {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {A : TypeD G} {B : TypeD G'} (e : G ≃ G')
    (hAB : B.δ.submatrix e e = A.δ) (X : TypeD K) (f : Matrix G' K (ZMod 2)) :
    (glueTotal B X f).submatrix e id = glueTotal A X (f.submatrix e id) := by
  have hblock : ∀ k l, (block A.δ k l) = (block B.δ k l).submatrix e e := fun k l => by
    rw [← hAB]
    rfl
  have hleft : ∀ (M : Matrix G' G' (ZMod 2)) (Z : Matrix G' K (ZMod 2)),
      (M.submatrix e e)ᵀ * Z.submatrix e id = (Mᵀ * Z).submatrix e id := fun M Z => by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  have hright : ∀ (Z : Matrix G' K (ZMod 2)) (M : Matrix K K (ZMod 2)),
      Z.submatrix e id * M = (Z * M).submatrix e id := fun Z M => rfl
  simp only [glueTotal, glueMap, innerDiff, LinearMap.coe_mk, AddHom.coe_mk, hblock,
    hleft, hright, Matrix.submatrix_add]
  rw [show ((block B.δ 0 0).submatrix e e + (block B.δ 1 1).submatrix e e) =
    (block B.δ 0 0 + block B.δ 1 1).submatrix e e from rfl, hleft]
  rfl

/-- Renaming the generators of the first structure keeps the glued homology. -/
theorem finrank_glueHomology_congr_renaming {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {A : TypeD G} {B : TypeD G'} (e : G ≃ G')
    (hidem : ∀ x, B.idem (e x) = A.idem x) (hAB : B.δ.submatrix e e = A.δ) (X : TypeD K) :
    Module.finrank (ZMod 2) (homology (glueDiff B X)) =
      Module.finrank (ZMod 2) (homology (glueDiff A X)) := by
  have hmem : ∀ f : Matrix G' K (ZMod 2),
      f ∈ idemPairs B.idem X.idem ↔ f.submatrix e id ∈ idemPairs A.idem X.idem :=
    fun f => ⟨fun hf x y hne => hf (e x) y (by rwa [hidem]), fun hf x y hne => by
      have := hf (e.symm x) y (by rwa [← hidem, e.apply_symm_apply])
      simpa using this⟩
  refine finrank_homology_congr
    ((Matrix.reindexLinearEquiv (ZMod 2) (ZMod 2) e.symm (Equiv.refl K)).ofSubmodules
      (idemPairs B.idem X.idem) (idemPairs A.idem X.idem) ?_) _ _ fun f => Subtype.ext ?_
  · ext f
    refine ⟨?_, fun hf => ⟨f.submatrix e.symm id, (hmem _).2 (by simpa using hf), ?_⟩⟩
    · rintro ⟨f', hf', rfl⟩
      exact (hmem f').1 hf'
    · ext x y
      simp
  · exact glueTotal_submatrix e hAB X f.1

include h hup hi hδ in
/-- **The glued complex of the structure of the new code is the complex of morphisms out of the
dual structure.** -/
theorem finrank_glueHomology_eq_morphisms
    {N' : TypeD (BorderedGenerators (oldPoint p₀) (low up₀) (up low₀))}
    (hN' : N'.δ = typeDMatrix (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀))
    (hi' : ∀ x, N'.idem x = generatorIdem (low up₀) x.1) (X : TypeD K) :
    Module.finrank (ZMod 2) (homology (glueDiff N' X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff (CurveTwist.dual N) X)) := by
  rw [finrank_glueHomology_congr_renaming (A := (freeModule (CurveTwist.dual N)).typeD)
    (capEquiv hi) (fun z => (hi' _).trans generatorIdem_capGenerator)
    (hN' ▸ typeDMatrix_submatrix h hup hi hδ), finrank_glueHomology_freeModule]

include h hup hi hδ in
/-- **The hat homology of a code glued from the reflected code and another one is the homology of
the morphisms from the dual structure.** -/
theorem finrank_hatHomology_eq_morphisms {m₂ n g₂ G : ℕ} {p₂ : Fin m₂}
    {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4} {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2}
    {up₂ : Fin m₂ → Fin (g₂ + 1)} {P₂ : Finset (Fin m₂ × ZMod 4)}
    {e : {p // p ≠ oldPoint p₀} ⊕ {q // q ≠ p₂} ≃ Fin n}
    {a : (Fin (g + 1) ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g + 1 + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
    {edge' : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
    {P : Finset (Fin n × ZMod 4)}
    (H : IsGluedCode (oldPoint p₀) (edge p₀ edge₀) (low up₀) (up low₀) (marked p₀ P₀) p₂ edge₂
      low₂ up₂ P₂ e a b edge' circ P)
    (h₂ : IsLoopCode p₂ edge₂ low₂ P₂) {X : TypeD (BorderedGenerators p₂ low₂ up₂)}
    (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂) (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1)
    {Y : TypeD K} (hY : X.IsHomotopyEquivalent Y) :
    Module.finrank (ZMod 2) (hatHomology edge' circ P) =
      Module.finrank (ZMod 2) (CurvePairing.homology (morphismDiff (CurveTwist.dual N) Y)) := by
  obtain ⟨N', hN', hi'⟩ := exists_typeD h hup hi hδ
  rw [H.finrank_hatHomology_eq_glue (isLoopCode h hup) h₂ (up_edge h) hN' hX hi' hXi hY,
    finrank_glueHomology_eq_morphisms h hup hi hδ hN' hi' Y]

end FloerTheory.DiagonalPiece
