import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.Links3.Hyperbolic.SixthRoot
import Canon.Published2.FigureEightShapes
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellCusps
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FigureEightGluing

/-!
# The two regular ideal tetrahedra of the figure-eight knot

The proofs on the Chern–Simons invariant glue the complement of the figure-eight knot from two ideal
tetrahedra, given by vectors at their vertices. After an even renaming of the corners of each
tetrahedron this is the official gluing, and the tetrahedra have the official shape parameters.

## Main results

* `Published3.Links.RegularFigureEight.exists_corners`
-/

noncomputable section

open Equiv.Perm Hyperbolic VolumeConjecture.Expansion
open TuraevViro (tetrahedronEdge)

namespace Published3.Links.RegularFigureEight

/-- In a regular ideal tetrahedron all edges have the same shape parameter. -/
theorem shapeParameter_comp {p : Fin 4 → OnePoint ℂ} (hp : Function.Injective p)
    (h : shapeParameter p ^ 2 = shapeParameter p - 1) {σ : Equiv.Perm (Fin 4)} (hσ : sign σ = 1) :
    shapeParameter (p ∘ σ) = shapeParameter p := by
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one p (hp.ne (by decide)) (hp.ne (by decide))
    (hp.ne (by decide)) (hp.ne (by decide))
  have hσ' := shapeParameter_smul g (p ∘ σ)
  generalize shapeParameter p = w at *
  have h0 : w ≠ 0 := by rintro rfl; norm_num at h
  have h1 : w ≠ 1 := by rintro rfl; norm_num at h
  have h1' : 1 - w ≠ 0 := sub_ne_zero.2 h1.symm
  rw [← hσ']
  refine (congrArg (fun q => shapeParameter (q ∘ σ)) hg).trans
    ((TuraevViro.IdealDeveloping.shapeParameter_idealVertices h0 h1 σ).trans ?_)
  rw [hσ, Units.val_one, zpow_one]
  have he (j : Fin 3) : UpperHalfSpace.edgeParameters w j = w := by
    fin_cases j
    · rfl
    · exact (div_eq_iff h1').2 (by linear_combination h)
    · change 1 - 1 / w = w
      field_simp
      linear_combination -h
  exact he _

/-- The vertices of the two tetrahedra span regular tetrahedra. -/
theorem shapeParameter_vertex (i : Fin 2) :
    shapeParameter (fun k => vectorPoint (FourOne.gluing.vertex i k)) =
      Complex.exp (Real.pi / 3 * Complex.I) := by
  have h := SixthRoot.sq_eq
  have e : (Real.pi * Complex.I / 3 : ℂ) = Real.pi / 3 * Complex.I := by ring
  simp only [FourOne.gluing, e, GluingData.gluing]
  generalize Complex.exp (Real.pi / 3 * Complex.I) = u at *
  have h0 : u ≠ 0 := by rintro rfl; norm_num at h
  have h1 : -1 + u ≠ 0 := fun h1 => h0 (pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [h]
    linear_combination h1)
  have key : (fun k => vectorPoint (GluingData.vectorValue u (FourOne.gluingData.vertex i k))) =
      ![OnePoint.infty, ((0 : ℂ) : OnePoint ℂ), ((![1, u] i : ℂ) : OnePoint ℂ),
        ((![u, u ^ 2] i : ℂ) : OnePoint ℂ)] := by
    funext k
    fin_cases i <;> fin_cases k <;>
      simp [vectorPoint, DecoratedSimplex.pointOf, GluingData.vectorValue, FourOne.gluingData, h0,
        h1, div_eq_iff]
    · linear_combination -h
    · linear_combination -h
    · linear_combination -u * h
  rw [key, shapeParameter_infty]
  fin_cases i
  · simp
  · simp [pow_two, h0]

/-- **The two regular ideal tetrahedra.** The corners of the two tetrahedra of the proofs can be
renamed, keeping the orientations, so that the faces are glued as in the official gluing and all
edges have the official shape parameters. -/
theorem exists_corners : ∃ ρ : Fin 2 → Equiv.Perm (Fin 4), (∀ i, sign (ρ i) = 1) ∧
    (∀ i a, FigureEightKnot.gluing.partner (i, ρ i a) = (FourOne.gluing.neighbour i a,
      ρ (FourOne.gluing.neighbour i a) (FourOne.gluing.perm i a a))) ∧
    (∀ i a b, FigureEightKnot.gluing.vertexMap (i, ρ i a) (ρ i b) =
      ρ (FourOne.gluing.neighbour i a) (FourOne.gluing.perm i a b)) ∧
    ∀ i (σ : Equiv.Perm (Fin 4)), sign σ = 1 →
      shapeParameter (fun k => vectorPoint (FourOne.gluing.vertex i (σ k))) =
        Published2.FigureEightShapes.regular.shape i (FigureEightKnot.edgeLabel i
          (tetrahedronEdge (ρ i (σ 0)) (ρ i (σ 1))
            ((ρ i).injective.ne (σ.injective.ne Fin.zero_ne_one)))) := by
  refine ⟨![⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩], by decide, ?_, ?_, fun i σ hσ => ?_⟩
  · change ∀ i a, _ = (FourOne.gluingData.neighbour i a, _)
    decide
  · decide
  · have hv := FourOne.isMatched.independent i
    have h := SixthRoot.sq_eq
    rw [← shapeParameter_vertex i] at h
    refine (shapeParameter_comp (fun k l hkl => ?_) h hσ).trans (shapeParameter_vertex i)
    by_contra hne
    exact Canon.IdealTetrahedron.vecDet_ne_zero hv hne <|
      (vectorPoint_eq_iff (ne_zero_of_isIndependent hv k) (ne_zero_of_isIndependent hv l)).1 hkl

end Published3.Links.RegularFigureEight
