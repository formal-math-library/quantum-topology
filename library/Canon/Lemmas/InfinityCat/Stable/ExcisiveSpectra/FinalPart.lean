import Canon.Lemmas.InfinityCat.ArrowsToFinal
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.FullPart

/-!
# Full parts of final vertices

A map restricted to a full part of its source, all of whose vertices are final over it and which
meets the fibre of every vertex, is a trivial fibration.  The example is the source of arrows with
initial target: in a quasicategory with a zero object such an arrow is determined by its source.

## Main results

* `InfinityCat.hasLiftingProperty_fullSubcomplex_of_isFinalOver`: the criterion.
* `InfinityCat.isEquivalence_source_of_initialTarget`: the example.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {Z S D : SSet.{u}}

/-- A map restricted to a full part of final vertices over it that meets every fibre lifts against
the boundary inclusions. -/
theorem hasLiftingProperty_fullSubcomplex_of_isFinalOver {π : Z ⟶ S} {P : Set (Z _⦋0⦌)}
    (hP : ∀ z ∈ P, IsFinalOver π z) (hsurj : ∀ c : S _⦋0⦌, ∃ z ∈ P, π.app _ z = c) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex Z P).ι ≫ π) := by
  refine ⟨fun {σ τ} sq => ?_⟩
  match n with
  | 0 =>
    obtain ⟨z, hz, hzc⟩ := hsurj (SSet.yonedaEquiv τ)
    have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun z => absurd z.2 (by simp [boundary_zero])⟩
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
               fac_left := hom_ext_of_isEmpty_vertex _ _
               fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
    exact (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans hzc)
  | n + 1 =>
    obtain ⟨l, hl, hlπ⟩ := hP _ ((vertex_mem_fullSubcomplex_iff _).1
      (σ.app _ (boundaryVertex n (Fin.last (n + 1)))).2) n (σ ≫ (fullSubcomplex Z P).ι) τ
      (by rw [Category.assoc, sq.w]) rfl
    have hrange : Subcomplex.range l ≤ fullSubcomplex Z P := range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        simp [boundary_obj_eq_univ]
      have e := congrArg (fun φ => φ.app _ ⟨y, hy⟩) hl
      exact e.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
    refine ⟨⟨{ l := Subcomplex.lift l hrange, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← cancel_mono (fullSubcomplex Z P).ι, Category.assoc, Subcomplex.lift_ι, hl]
    · rw [Subcomplex.lift_ι_assoc, hlπ]

/-- In a quasicategory with a zero object an arrow with initial target is determined by its
source. -/
theorem isEquivalence_source_of_initialTarget [Quasicategory D] (hD : ∃ z, IsZeroVertex D z) :
    IsEquivalence ((fullSubcomplex ((ihom (Δ[1] : SSet.{u})).obj D) {g | IsStronglyInitial
        ((evalAt D (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ g)}).ι ≫
      evalAt D (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
  obtain ⟨z, hz⟩ := hD
  have hfin : IsStronglyFinal z := (isStronglyFinal_iff_isHomTerminal z).2 hz.2
  have hini : IsStronglyInitial z := isStronglyInitial_of_isHomInitial hz.1
  have : Quasicategory (fullSubcomplex ((ihom (Δ[1] : SSet.{u})).obj D) {g | IsStronglyInitial
      ((evalAt D (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ g)} : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  refine isEquivalence_of_trivialFibration _
    (hasLiftingProperty_fullSubcomplex_of_isFinalOver (fun g hg => isFinalOver_evalAt_zero ?_)
      fun c => ?_)
  · exact (isStronglyFinal_iff_isHomTerminal _).2
      (isZeroVertex_of_isStronglyInitial ⟨z, hz⟩ hg).2
  · obtain ⟨e⟩ := hfin.nonempty_edge c
    refine ⟨SSet.diagramVertex (SSet.yonedaEquiv.symm e.edge), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, SSet.evalAt_app_diagramVertex, yonedaEquiv_symm_app_one, e.tgt_eq]
      exact hini
    · rw [SSet.evalAt_app_diagramVertex, yonedaEquiv_symm_app_zero, e.src_eq]

end InfinityCat
