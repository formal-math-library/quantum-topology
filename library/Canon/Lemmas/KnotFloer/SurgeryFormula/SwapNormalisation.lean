/-
The Maslov normalisation of a knot complex with the levels exchanged.
-/
import Canon.Lemmas.FloerAnalysis.Grid.BigradedPieceSymmetry
import Canon.Lemmas.FloerAnalysis.SURG.ColumnComplex
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes

/-!
# The normalisation of the row

The columns of a knot complex and of the complex with the levels exchanged have the same
associated graded complexes.  If the first column is a model of the hat complex of a knot and the
second is one up to shifts of the gradings, as the comparison with a grid diagram gives for the
diagram with the basepoints exchanged, the bigraded symmetry makes the shifts zero.  So the row
has the homology of the sphere in degree zero.

## Main definitions and results

* `KnotFloer.SurgeryFormula.knotColumn`: the column of a knot complex as a filtered complex.
* `KnotFloer.SurgeryFormula.hasSphereRow_of_isHatKnotComplex`: the sphere class of the row.
-/

open scoped Manifold

open Metric (sphere)

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp HeegaardFloer GridConcordance FloerAnalysis.Grid

variable {G : Type} (C : KnotComplex G)

/-- The column `i = 0` of a knot complex, filtered by the Alexander grading. -/
def knotColumn : GridConcordance.FilteredComplex :=
  have := C.finite_generator
  FloerAnalysis.Surgery.columnComplex (infinityDifferential C.differential) C.alexander C.maslov
    C.infinityDifferential_sq
    (fun _ _ h => (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1)
    fun p q h => by
      have := (C.mem_support_infinityDifferential (mem_support_iff.2 h)).2
      simp only [infinityGrading] at this
      omega

/-- The differential of the column is the complex at `U = 0`. -/
theorem knotColumn_d : (knotColumn C).d = FloerAnalysis.constantPart C.differential :=
  FloerAnalysis.Counts.ext_entries fun x y =>
    (FloerAnalysis.Surgery.columnDifferential_single _ x y).trans
      (infinityDifferential_single_zero_apply _ x y)

/-- The two columns have the same ranks, the levels and the Maslov grading exchanged. -/
theorem pieceRank_knotColumn_swap (e s : ℤ) :
    pieceRank (knotColumn C.swap) e s = pieceRank (knotColumn C) (e + -2 * s) (-s) := by
  refine (nonempty_gradedPieceHomology_equiv_of_level (C := knotColumn C.swap)
    (C' := knotColumn C) (a := -2 * s) (Equiv.refl G) (fun (x : G) hx => ?_) (fun (x : G) => ?_)
    (fun (x y : G) hx hy => ?_) e).some.finrank_eq
  · change C.maslov x = C.maslov x - 2 * C.alexander x + -2 * s
    have : -C.alexander x = s := hx
    omega
  · change C.alexander x = -s ↔ -C.alexander x = s
    omega
  · have hxy : C.alexander x = C.alexander y := neg_injective (hx.trans hy.symm)
    change FloerAnalysis.Surgery.columnDifferential (infinityDifferential C.differential)
        (single x 1) y = FloerAnalysis.Surgery.columnDifferential
          (infinityDifferential C.swap.differential) (single x 1) y
    rw [FloerAnalysis.Surgery.columnDifferential_single,
      FloerAnalysis.Surgery.columnDifferential_single]
    have h := LinearMap.congr_fun C.levelShift_comp_infinityDifferential
      (single (x, -C.alexander x) 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, levelShift_single] at h
    simp only [neg_add_cancel] at h
    rw [← h, show ((y, 0) : G × ℤ) =
      (fun p : G × ℤ => (p.1, p.2 + C.alexander p.1)) (y, -C.alexander y) by simp]
    refine Eq.trans ?_ (mapDomain_apply (fun p q hpq => ?_) _ _).symm
    · have hz : ∀ a : ℤ, infinityDifferential C.differential (single (x, a) 1) (y, a) =
          (C.differential (single x 1) y).coeff (single 0 0) := fun a => by
        rw [infinityDifferential_single]
        simpa using toInfinity_apply a (C.differential (single x 1)) y 0
      simp only [hxy, neg_add_cancel]
      exact (hz 0).trans (hz _).symm
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hpq
      simp only at h₁ h₂
      exact Prod.ext h₁ (by rw [h₁] at h₂; omega)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A model of the hat complex of a knot has the homology of the sphere in degree zero. -/
theorem isSphereHomology_of_isHatKnotComplex {C : GridConcordance.FilteredComplex}
    (h : IsHatKnotComplex K C) :
    IsKnotFilteredComplex.IsSphereHomology C.d C.maslov := by
  have : Finite C.Generator := C.finite_generator
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h
  refine ⟨c, hc, hdc, hnc, fun v hv => ?_⟩
  have hle : LinearMap.range C.d ⊔ Submodule.span (ZMod 2) {c} ≤ LinearMap.ker C.d :=
    sup_le (LinearMap.range_le_ker_iff.2 C.d_comp_d) (by simpa using hdc)
  have hlt : LinearMap.range C.d < LinearMap.range C.d ⊔ Submodule.span (ZMod 2) {c} :=
    lt_of_le_of_ne le_sup_left fun e =>
      hnc (e.symm.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (h.finrank_ker_d.le.trans (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)))
  obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.1 (heq.symm.le hv :
    v ∈ LinearMap.range C.d ⊔ Submodule.span (ZMod 2) {c})
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · exact Or.inl (by simpa using hr)
  · exact Or.inr (by simpa using hr)

/-- **The row of a knot complex is a sphere line** if its column is a model of the hat complex of
a knot and that of the exchanged complex is one up to shifts. -/
theorem hasSphereRow_of_isHatKnotComplex {C₁ : GridConcordance.FilteredComplex} {μ κ : ℤ}
    (h : IsHatKnotComplex K (knotColumn C)) (h₁ : IsHatKnotComplex K C₁)
    (e : C₁.Equivalent (shiftComplex (knotColumn C.swap) μ κ)) : HasSphereRow C := by
  have hrank : ∀ a b, pieceRank (knotColumn C) (a - μ) (b - κ) = pieceRank (knotColumn C) a b :=
    fun a b => by
      rw [pieceRank_eq_of_equivalent (h.equivalent h₁) a b, pieceRank_eq_of_equivalent e,
        pieceRank_shiftComplex, pieceRank_knotColumn_swap,
        ← pieceRank_neg_of_isHatKnotComplex h (a - μ) (b - κ)]
      ring_nf
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h
  obtain ⟨b₀, a₀, ha₀⟩ := levelSupport_nonempty (knotColumn C) hc hdc hnc
  obtain ⟨rfl, rfl⟩ := eq_zero_of_pieceRank_translate
    (e₀ := a₀) (s₀ := b₀) (Module.finrank_pos (R := ZMod 2)).ne' hrank
  have h₂ : IsHatKnotComplex K (knotColumn C.swap) :=
    ⟨h₁.1, fun n D hD i => (h₁.2 n D hD i).trans
      ((show C₁.Equivalent (knotColumn C.swap) from e.trans (shiftComplex_zero_equivalent _)))⟩
  refine hasSphereRow_of_isSphereHomology C ?_
  rw [← knotColumn_d]
  exact isSphereHomology_of_isHatKnotComplex h₂

end KnotFloer.SurgeryFormula
