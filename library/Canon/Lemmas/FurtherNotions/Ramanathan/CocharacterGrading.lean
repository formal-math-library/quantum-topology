/-
The grading of a Lie algebra by a cocharacter of a torus.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Conjugate
import Canon.Lemmas.FurtherNotions.Ramanathan.FieldExponential
import Canon.Lemmas.FurtherNotions.Ramanathan.GradedComplement

/-!
# Complements of the negative part of a cocharacter

Let `l` be a cocharacter of the torus of a root decomposition.  It grades the Lie algebra, and the
torus and the roots on which `l` is non-negative span the part of degree at least zero.  Every
subalgebra that is a complement of the span of the other roots is conjugate to this part by a point
of the group, over every field of characteristic zero.

## Main results

* `HopfAlgebra.RootDecomposition.torusRootSpan_comp`: conjugates.
* `HopfAlgebra.RootDecomposition.exists_map_eq_torusRootSpan`: complements.
-/

noncomputable section

open FurtherTheory.KostantSection Module RootPairing WithConv

universe u v

namespace HopfAlgebra.RootDecomposition

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} {Y : Type u}
  [AddCommGroup Y] {R : RootDatum ι X Y} (D : RootDecomposition φ R)

/-- The span of the torus and of root vectors after a conjugation. -/
theorem torusRootSpan_comp (g : H →ₐ[k] k) (S : Set ι) :
    (D.comp (pointConjugationEquiv g)).torusRootSpan S =
      (D.torusRootSpan S).map (lieAdjointRepresentation k H (toConv g)) := by
  have h : (lieAdjointRepresentation k H (toConv g) :
      PointDerivation k H →ₗ[k] PointDerivation k H) =
        (PointDerivation.map (pointConjugationEquiv g : H →ₐc[k] H)).toLinearMap :=
    LinearMap.ext fun ξ ↦ (map_pointConjugationEquiv g ξ).symm
  rw [h, torusRootSpan, torusRootSpan, Submodule.map_sup, rootSpan, rootSpan, Submodule.map_span,
    ← LinearMap.range_comp, ← Set.image_comp]
  congr 1

variable [CharZero k] (l : X →+ ℤ)

/-- The torus and the roots on which a cocharacter is non-negative span the part of degree at least
zero, and the other roots span the part of negative degree. -/
theorem weightPart_eq_torusRootSpan :
    weightPart (k := k) (torusLie φ ((Int.castAddHom k).comp l)) (Set.Ici 0) =
        D.torusRootSpan {i | 0 ≤ l (R.root i)} ∧
      lowerPart (k := k) (torusLie φ ((Int.castAddHom k).comp l)) (-1) =
        D.rootSpan {i | l (R.root i) < 0} ∧
      ⨆ n, weightPiece (k := k) (torusLie φ ((Int.castAddHom k).comp l)) n = ⊤ := by
  set d := torusLie φ ((Int.castAddHom k).comp l)
  have hroot (i : ι) : D.rootVec i ∈ weightPiece (k := k) d (l (R.root i)) := by
    rw [mem_weightPiece, D.lie_torus]
    rfl
  have htorus (m : X →+ k) : torusLie φ m ∈ weightPiece (k := k) d 0 := by
    rw [mem_weightPiece, lie_torusLie_torusLie, Int.cast_zero, zero_smul]
  have h1 : D.torusRootSpan {i | 0 ≤ l (R.root i)} ≤ weightPart (k := k) d (Set.Ici 0) := by
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨m, rfl⟩
      exact weightPiece_le_weightPart d (S := Set.Ici 0) (Set.mem_Ici.2 le_rfl) (htorus m)
    · rintro _ ⟨i, hi, rfl⟩
      exact weightPiece_le_weightPart d (S := Set.Ici 0) hi (hroot i)
  have h2 : D.rootSpan {i | l (R.root i) < 0} ≤ lowerPart (k := k) d (-1) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact weightPiece_le_lowerPart d (Int.le_sub_one_of_lt hi) (hroot i)
  have htop : D.torusRootSpan {i | 0 ≤ l (R.root i)} ⊔ D.rootSpan {i | l (R.root i) < 0} = ⊤ := by
    refine top_le_iff.1 (D.span_eq_top.ge.trans (sup_le (le_sup_of_le_left le_sup_left)
      (Submodule.span_le.2 ?_)))
    rintro _ ⟨i, rfl⟩
    by_cases hi : 0 ≤ l (R.root i)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (D.rootVec_mem_rootSpan hi))
    · exact Submodule.mem_sup_right (D.rootVec_mem_rootSpan (not_le.1 hi))
  have hdis : Disjoint (weightPart (k := k) d (Set.Ici 0)) (lowerPart (k := k) d (-1)) :=
    disjoint_weightPart d (Set.disjoint_left.2 fun n hn hn' ↦ by
      simp only [Set.mem_Ici, Set.mem_Iic] at hn hn'
      omega)
  refine ⟨?_, ?_, ?_⟩
  · exact (eq_of_le_of_inf_le_of_sup_le h1 (hdis.le_bot.trans bot_le)
      (le_top.trans (htop.ge.trans (sup_le_sup_left h2 _)))).symm
  · exact (eq_of_le_of_inf_le_of_sup_le h2 (hdis.symm.le_bot.trans bot_le)
      (le_top.trans (htop.ge.trans (sup_comm _ _ |>.le.trans (sup_le_sup_left h1 _))))).symm
  · refine top_le_iff.1 (htop.ge.trans (sup_le (h1.trans ?_) (h2.trans ?_)))
    · exact iSup₂_le fun n _ ↦ le_iSup (fun n ↦ weightPiece (k := k) d n) n
    · exact iSup₂_le fun n _ ↦ le_iSup (fun n ↦ weightPiece (k := k) d n) n

/-- The torus and the roots on which a cocharacter is non-negative span a complement of the span of
the other roots. -/
theorem isCompl_torusRootSpan_rootSpan :
    IsCompl (D.torusRootSpan {i | 0 ≤ l (R.root i)}) (D.rootSpan {i | l (R.root i) < 0}) := by
  obtain ⟨h1, h2, htop⟩ := D.weightPart_eq_torusRootSpan l
  rw [← h1, ← h2]
  refine ⟨disjoint_weightPart _ (Set.disjoint_left.2 fun n hn hn' ↦ ?_), codisjoint_iff_le_sup.2 ?_⟩
  · simp only [Set.mem_Ici, Set.mem_Iic] at hn hn'
    omega
  · refine htop.ge.trans (iSup_le fun n ↦ ?_)
    by_cases hn : 0 ≤ n
    · exact le_sup_of_le_left (weightPiece_le_weightPart _ (Set.mem_Ici.2 hn))
    · exact le_sup_of_le_right (weightPiece_le_lowerPart _ (by omega))

/-- **Complements of the negative part.** A subalgebra that is a complement of the span of the roots
on which a cocharacter is negative is conjugate to the span of the torus and the other roots. -/
theorem exists_map_eq_torusRootSpan [Algebra.FiniteType k H]
    {q : LieSubalgebra k (PointDerivation k H)}
    (hq : IsCompl q.toSubmodule (D.rootSpan {i | l (R.root i) < 0})) :
    ∃ g : WithConv (H →ₐ[k] k), q.toSubmodule =
      (D.torusRootSpan {i | 0 ≤ l (R.root i)}).map (lieAdjointRepresentation k H g) := by
  obtain ⟨h1, h2, htop⟩ := D.weightPart_eq_torusRootSpan l
  obtain ⟨g, hg⟩ := exists_map_eq_weightPart _ htop (hasExponentials_of_field k H)
    (fun g : WithConv (H →ₐ[k] k) ↦ PointDerivation.adjoint_bracket g.ofConv) (h2 ▸ hq)
  refine ⟨g⁻¹, ?_⟩
  rw [← h1, ← hg, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
    map_one]
  exact (Submodule.map_id _).symm

end HopfAlgebra.RootDecomposition
