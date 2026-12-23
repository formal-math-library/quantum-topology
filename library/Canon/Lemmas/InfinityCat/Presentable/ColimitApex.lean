import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Moving the apex of a colimit cocone

If an invertible edge joins `x` to the apex of a colimit cocone, there is a colimit cocone on the
same diagram with apex `x`: the cocone lifts backwards along the edge to the slice under the
diagram, where strongly initial objects are closed under invertible edges.

## Main results

* `InfinityCat.IsColimitCocone.exists_apex`: the cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A colimit cocone moves backwards along an invertible edge into its apex. -/
theorem IsColimitCocone.exists_apex {K C : SSet.{u}} [Quasicategory C] {h : K ⊗ Δ[1] ⟶ C}
    {x x' : C _⦋0⦌} (hh : IsColimitCocone h x') (e : Edge x x') (he : C.IsInvertibleEdge e.edge) :
    ∃ h' : K ⊗ Δ[1] ⟶ C, ι₀ ≫ h' = ι₀ ≫ h ∧ IsColimitCocone h' x := by
  obtain ⟨hx, -⟩ := id hh
  let v := altSlice.coconeVertexOf h x' rfl hx
  have hv : (altSlice.forget (ι₀ ≫ h)).app _ v = x' := yonedaEquiv_const _
  have hq := altSlice.leftFibrations_forget (ι₀ ≫ h)
  have := hq.innerFibration
  have : Quasicategory (altSlice (ι₀ ≫ h)) := altSlice.quasicategory _
  obtain ⟨ε, hε₀, hεe⟩ := hq.exists_edge_to_of_invertible v e.edge
    (e.tgt_eq.trans hv.symm) he
  have hinv : (altSlice (ι₀ ≫ h)).IsInvertibleEdge ε := hq.isInvertibleEdge_of_map (hεe ▸ he)
  obtain ⟨e', he'⟩ : ∃ e' : Edge ((altSlice (ι₀ ≫ h)).δ 1 ε) v, e'.edge = ε :=
    ⟨Edge.mk ε rfl hε₀, rfl⟩
  obtain ⟨I⟩ := hinv
  have hsi := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x' rfl hx).1 hh
  obtain ⟨h', y, hp', hy, hw⟩ := altSlice.exists_eq_coconeVertexOf ((altSlice (ι₀ ≫ h)).δ 1 ε)
  have hyx : y = x := by
    refine (yonedaEquiv_const y).symm.trans ((congrArg (fun s : (altSlice (ι₀ ≫ h)) _⦋0⦌ =>
      SSet.yonedaEquiv s.1.2) hw.symm).trans ?_)
    refine ((δ_naturality_apply (altSlice.forget (ι₀ ≫ h)) 1 ε)).trans ?_
    rw [hεe]
    exact e.src_eq
  subst hyx
  refine ⟨h', hp', (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h' y hp' hy).2 ?_⟩
  rw [← hw]
  let I' := I.ofEq (hom' := e') he'.symm
  exact hsi.of_invStruct (e := I'.inv)
    { inv := e', homInvId := I'.invHomId, invHomId := I'.homInvId }

end InfinityCat
