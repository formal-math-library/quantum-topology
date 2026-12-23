/-
Complexes of two red strands and one black strand with one line of cohomology between the red ones.
-/
import Canon.Lemmas.FloerLinks.Webster.Rigidity
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknot

/-!
# One line between two red strands

Two red strands have weight `1`. A complex whose cohomology is one line, with the black strand
between the red ones, is quasi-isomorphic to a shift of the simple module that the cup makes, and
so to a shift of its resolution by three projective modules.

## Main results

* `FurtherNotions.Webster.nonempty_piece_homology_iso`: the pieces of the cohomology of a complex.
* `FurtherNotions.Webster.exists_resolution_of_line`: the resolution.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FurtherNotions.Webster

open FoamCat.Webster

section Homology

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (ls : Fin l → I → ℕ) {ν : Multiset I} (s : StendhalTriple ls ν) (j : ℤ)

/-- The functor of the piece of a module at a triple and a degree is exact. -/
theorem preservesHomology_piece : (piece C Q D ls s j).PreservesHomology := by
  refine ((Functor.exact_tfae _).out 1 2).1 fun S hS => ?_
  have := FloerLinks.Webster.preservesHomology_forget C Q D ls ν
  have h1 := hS.map (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h1 ⊢
  intro y
  refine ⟨fun hy => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := (h1 y.1).1 (congrArg Subtype.val hy)
    have n1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((pieceπ C Q D ls s j).naturality S.f)) x
    have n2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (NatTrans.congr_app (pieceι_pieceπ C Q D ls s j) S.X₂)) y
    exact ⟨(pieceπ C Q D ls s j).app S.X₁ x,
      n1.symm.trans ((congrArg ((pieceπ C Q D ls s j).app S.X₂) hx).trans n2)⟩
  · exact Subtype.ext ((h1 y.1).2 ⟨x.1, congrArg Subtype.val hx⟩)

/-- **The cohomology of a complex at a triple and a degree** is the piece of its cohomology. -/
theorem nonempty_piece_homology_iso (K : Cplx C Q D ls ν) (p : ℤ) :
    Nonempty ((piece C Q D ls s j).obj (K.obj.homology p) ≅
      (cohomology C Q D ls s p j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K)) := by
  have := preservesHomology_piece C Q D ls s j
  exact ⟨((K.obj.sc p).mapHomologyIso (piece C Q D ls s j)).symm⟩

end Homology

section Line

open KLR KLR.CupCap QuantumGroup
open FloerLinks.Webster (IsProjectiveCplx projObj exists_model isZero_of_deg_eq_bot
  nonempty_iso_moduleAt)
open KhovanovStudies.WebsterDiagram

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D] [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- The blocks of two red strands of weight `1` with one black strand. -/
abbrev EndsMod := Mod C Q D (fundamentalEnds (I := I))
  ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))

variable {C D Q i}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- An element of a piece between the red strands or on their right. -/
theorem eq_zero_of_isZero_piece {M : EndsMod C D Q i} {n : ℕ} {j : ℤ}
    (h : IsZero ((piece C Q D _ (endsPos C i n) j).obj M)) {x : M.obj} (hx : x ∈ M.obj.deg j)
    (hxe : TensorProductAlgebra.idem Q _ (endsPos C i n) • x = x) : x = 0 :=
  congrArg Subtype.val ((ModuleCat.isZero_iff_subsingleton.1 h).elim
    (⟨x, hx, hxe⟩ : pieceSubspace C Q D _ (endsPos C i n) j M) 0)

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- An idempotent keeps the degree. -/
theorem idem_smul_mem_deg {M : EndsMod C D Q i} {x : M.obj} {j : ℤ} (hx : x ∈ M.obj.deg j) (n : ℕ) :
    TensorProductAlgebra.idem Q _ (endsPos C i n) • x ∈ M.obj.deg j := by
  have h := M.obj.smul_mem
    (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ (endsPos C i n)) hx
  rwa [zero_add j] at h

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- An element is the sum of its parts between the red strands and on their right. -/
theorem eq_idem_add_idem {M : EndsMod C D Q i} (x : M.obj) :
    x = TensorProductAlgebra.idem Q _ (endsPos C i 1) • x +
      TensorProductAlgebra.idem Q _ (endsPos C i 2) • x := by
  have h : (endsTwoStep C Q i).e • x + (endsTwoStep C Q i).f • x = x :=
    (add_smul _ _ x).symm.trans ((congrArg (· • x) (endsTwoStep C Q i).add_eq_one).trans
      (one_smul _ x))
  exact h.symm

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The parts of an idempotent are fixed by it. -/
theorem idem_smul_idem_smul {M : EndsMod C D Q i} (x : M.obj) (n : ℕ) :
    TensorProductAlgebra.idem Q _ (endsPos C i n) •
        TensorProductAlgebra.idem Q _ (endsPos C i n) • x =
      TensorProductAlgebra.idem Q _ (endsPos C i n) • x :=
  (mul_smul _ _ x).symm.trans (congrArg (· • x) (TensorProductAlgebra.idem_mul_idem Q _ _))

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A module without pieces is zero. -/
theorem isZero_of_isZero_piece {M : EndsMod C D Q i}
    (h1 : ∀ j, IsZero ((piece C Q D _ (endsPos C i 1) j).obj M))
    (h2 : ∀ j, IsZero ((piece C Q D _ (endsPos C i 2) j).obj M)) : IsZero M := by
  refine isZero_of_deg_eq_bot C Q D _ _ M fun j => (AddSubgroup.eq_bot_iff_forall _).2
    fun x hx => ?_
  rw [eq_idem_add_idem x,
    eq_zero_of_isZero_piece (h1 j) (idem_smul_mem_deg hx 1) (idem_smul_idem_smul x 1),
    eq_zero_of_isZero_piece (h2 j) (idem_smul_mem_deg hx 2) (idem_smul_idem_smul x 2), add_zero]

omit [Fintype I] [DecidableEq I] in
/-- **A module with one line between the red strands** is spanned by an element that the crossing
to the right kills. -/
theorem exists_generator {M : EndsMod C D Q i} {c : ℤ}
    (h1 : ∀ j, Module.finrank k ((piece C Q D _ (endsPos C i 1) j).obj M) = if j = c then 1 else 0)
    (h2 : ∀ j, IsZero ((piece C Q D _ (endsPos C i 2) j).obj M)) :
    ∃ x ∈ M.obj.deg c, (endsTwoStep C Q i).e • x = x ∧ x ≠ 0 ∧ (endsTwoStep C Q i).a • x = 0 ∧
      ∀ n, ∃ y : EndsBottom C Q i, y • x = n := by
  have hfin : ∀ j, Module.Finite k ((piece C Q D _ (endsPos C i 1) j).obj M) := fun j =>
    FloerLinks.Webster.finite_pieceSubspace _ j _
  have hz : ∀ j, j ≠ c → IsZero ((piece C Q D _ (endsPos C i 1) j).obj M) := fun j hj =>
    ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := k)).1
      ((h1 j).trans (if_neg hj)))
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 ((h1 c).trans (if_pos rfl))
  have hzero : ∀ j, ∀ n ∈ M.obj.deg j, j ≠ c → n = 0 := fun j n hn hj => by
    rw [eq_idem_add_idem n,
      eq_zero_of_isZero_piece (hz j hj) (idem_smul_mem_deg hn 1) (idem_smul_idem_smul n 1),
      eq_zero_of_isZero_piece (h2 j) (idem_smul_mem_deg hn 2) (idem_smul_idem_smul n 2), add_zero]
  refine ⟨v.1, v.2.1, v.2.2, fun h => hv (Subtype.ext h),
    hzero _ _ (M.obj.smul_mem (blockWord_right_mem_grading C D Q i) v.2.1) ?_, fun n => ?_⟩
  · have := mul_pos (Int.natCast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne D)))
      (Int.natCast_pos.2 (C.d_pos i))
    omega
  · let π := fun j => GradedModule.component M.obj.isInternal j
    have hn : n - π c n = 0 := by
      obtain ⟨S, hS⟩ := GradedModule.exists_sum_component M.obj.isInternal (n - π c n)
      rw [← hS]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = c
      · subst hj
        rw [map_sub, sub_eq_zero]
        exact (GradedModule.component_of_mem _ (GradedModule.component_mem _ _ _)).symm
      · exact hzero j _ (GradedModule.component_mem _ _ _) hj
    obtain ⟨r, hr⟩ := hspan ⟨TensorProductAlgebra.idem Q _ (endsPos C i 1) • π c n,
      idem_smul_mem_deg (GradedModule.component_mem _ _ _) 1, idem_smul_idem_smul _ 1⟩
    refine ⟨algebraMap k _ r, (congrArg Subtype.val hr).trans ?_⟩
    refine Eq.trans ?_ (sub_eq_zero.1 hn).symm
    refine Eq.trans ?_ (eq_idem_add_idem (π c n)).symm
    rw [eq_zero_of_isZero_piece (h2 c) (idem_smul_mem_deg (GradedModule.component_mem _ _ _) 2)
      (idem_smul_idem_smul _ 2), add_zero]

omit [Fintype I] [DecidableEq I] in
/-- **A complex with one line between the red strands** in the bidegree `(0, c)` and no other
cohomology is the simple module of the cup, shifted, and has its resolution. -/
theorem exists_resolution_of_line
    {K : Cplx C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))} {c : ℤ}
    (h1 : ∀ p j, Module.finrank k ((cohomology C Q D _ (endsPos C i 1) p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj K)) = if p = 0 ∧ j = c then 1 else 0)
    (h2 : ∀ p j, IsZero ((cohomology C Q D _ (endsPos C i 2) p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj K))) :
    ∃ R, IsProjectiveCplx R ∧
      R.obj.X 0 = (gradingShift C Q D _ _ 0).obj (projObj C Q D (middleTriple C i)) ∧
      R.obj.X (-1) = (gradingShift C Q D _ _ (D * C.d i)).obj (projObj C Q D (endsPos C i 2)) ∧
      R.obj.X (-2) = (gradingShift C Q D _ _ (D * C.d i + D * C.d i)).obj
        (projObj C Q D (middleTriple C i)) ∧
      (∀ p, p ≠ -2 → p ≠ -1 → p ≠ 0 → IsZero (R.obj.X p)) ∧
      Nonempty ((scaledQuasiIso C Q D _ _).Q.obj K ≅
        (scaledQuasiIso C Q D _ _).Q.obj ((shiftComplex C Q D _ _ (-c) 0).obj R)) := by
  have hex : ∀ p, p ≠ 0 → K.obj.ExactAt p := fun p hp => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine isZero_of_isZero_piece (C := C) (D := D) (Q := Q) (i := i) (fun j => ?_) fun j => ?_
    · obtain ⟨e⟩ := nonempty_piece_homology_iso C Q D _ (endsPos C i 1) j K p
      have : Module.Finite k ((cohomology C Q D _ (endsPos C i 1) p j).obj
        ((scaledQuasiIso C Q D _ _).Q.obj K)) :=
        FloerLinks.Webster.finite_cohomology C Q D _ _ _ _ _
      exact (ModuleCat.isZero_iff_subsingleton.2 ((Module.finrank_zero_iff (R := k)).1
        ((h1 p j).trans (if_neg fun h => hp h.1)))).of_iso e
    · obtain ⟨e⟩ := nonempty_piece_homology_iso C Q D _ (endsPos C i 2) j K p
      exact (h2 p j).of_iso e
  obtain ⟨T, hT, ⟨e⟩, he⟩ := exists_model K (le_refl 0) (fun p hp => hex p (by omega))
    fun p hp => hex p (by omega)
  obtain ⟨e0⟩ := he 0
  have hd : ∀ a b, T.obj.d a b = 0 := fun a b => by
    by_cases hab : a + 1 = b
    · by_cases ha : a = 0
      · exact (hT b (by omega)).eq_of_tgt _ _
      · exact (hT a (by omega)).eq_of_src _ _
    · exact T.obj.shape _ _ hab
  let g : K.obj.homology 0 ≅ T.obj.X 0 := e0 ≪≫
    (ShortComplex.HomologyData.ofZeros (T.obj.sc 0) (hd _ _) (hd _ _)).left.homologyIso
  have hg (n : ℕ) (j : ℤ) : Nonempty ((piece C Q D _ (endsPos C i n) j).obj (T.obj.X 0) ≅
      (cohomology C Q D _ (endsPos C i n) 0 j).obj ((scaledQuasiIso C Q D _ _).Q.obj K)) := by
    obtain ⟨e⟩ := nonempty_piece_homology_iso C Q D _ (endsPos C i n) j K 0
    exact ⟨(piece C Q D _ (endsPos C i n) j).mapIso g.symm ≪≫ e⟩
  obtain ⟨x, hx, hex, hx0, hax, hspan⟩ := exists_generator (M := T.obj.X 0) (c := c)
    (fun j => ((hg 1 j).some.toLinearEquiv.finrank_eq.trans (h1 0 j)).trans
      (if_congr (and_iff_right rfl) rfl rfl)) fun j => (h2 0 j).of_iso (hg 2 j).some
  let K' := (shiftComplex C Q D _ _ c 0).obj T
  obtain ⟨R, φ, hφ, hR, hR0, hR1, hR2, hRz⟩ := exists_simple_resolution (K := K')
    (endsTwoStep C Q i) rfl rfl (blockWord_right_mem_grading C D Q i)
    (blockWord_left_mem_grading C D Q i)
    (fun p hp => (gradingShift C Q D _ _ (-c)).map_isZero (hT (p + 0) (by omega))) (x := x)
    (by
      show x ∈ (T.obj.X 0).obj.deg (0 - -c)
      rwa [zero_sub, neg_neg]) hex hx0 hax hspan
  have : IsIso ((scaledQuasiIso C Q D _ _).Q.map ((shiftComplex C Q D _ _ (-c) 0).map φ)) :=
    Localization.inverts (scaledQuasiIso C Q D _ _).Q (scaledQuasiIso C Q D _ _) _
      (shiftComplex_map_mem_scaledQuasiIso C Q D _ _ _ _ φ hφ)
  have u : (shiftComplex C Q D _ _ (-c) 0).obj K' ≅ T :=
    (FloerLinks.Webster.shiftComplexAdd C Q D _ _ c 0 (-c) 0).app T ≪≫
      eqToIso (by rw [add_neg_cancel, add_zero]) ≪≫
        (FloerLinks.Webster.shiftComplexZero C Q D _ _).app T
  exact ⟨R, hR, hR0, hR1, hR2, hRz, ⟨e ≪≫ (scaledQuasiIso C Q D _ _).Q.mapIso u.symm ≪≫
    (asIso ((scaledQuasiIso C Q D _ _).Q.map ((shiftComplex C Q D _ _ (-c) 0).map φ))).symm⟩⟩

end Line

end FurtherNotions.Webster
