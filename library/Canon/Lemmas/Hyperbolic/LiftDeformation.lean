/-
Deformations between the lifts of two idealizations.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Links2.IdealTetrahedron
import Canon.Lemmas.Links3.Hyperbolic.HermitianPoint

/-!
# Deformations between the lifts of two idealizations

The convex combinations of the Hermitian matrices of two points of hyperbolic space form a path
between the points, which every Möbius transformation carries along. If two idealizations of maps to
a cusp compactification have the same points at infinity, then the same elements of the group glue
their lifts, and these paths deform the lifts of one into the lifts of the other through lifts that
are glued by the same elements.

## Main statements

* `Hyperbolic.exists_equivariant_path`: paths in hyperbolic space that Möbius transformations
  carry along.
* `Hyperbolic.IdealizationData.exists_deformation`: idealizations with the same points at infinity
  have lifts that deform into each other equivariantly.
-/

open Matrix Published2.HermitianModel Published3.HermitianPoint
open scoped ComplexOrder MatrixGroups

namespace Hyperbolic

/-- Any two points of hyperbolic space are joined by a path that depends continuously on them and
that every Möbius transformation carries to the path between the images of the points. -/
theorem exists_equivariant_path :
    ∃ S : unitInterval → UpperHalfSpace → UpperHalfSpace → UpperHalfSpace,
      (Continuous fun x : unitInterval × UpperHalfSpace × UpperHalfSpace => S x.1 x.2.1 x.2.2) ∧
      (∀ p q, S 0 p q = p) ∧ (∀ p q, S 1 p q = q) ∧
      ∀ (g : SL(2, ℂ)) (s : unitInterval) (p q : UpperHalfSpace),
        g • S s p q = S s (g • p) (g • q) := by
  have hP (s : unitInterval) (p q : UpperHalfSpace) : ((1 - s : ℝ) • HalfSpaceAux.herm p.z p.t +
      (s : ℝ) • HalfSpaceAux.herm q.z q.t).PosDef := by
    rcases s.2.1.eq_or_lt with h | h
    · simpa [← h] using posDef_herm p
    · exact PosDef.posSemidef_add ((posDef_herm p).posSemidef.smul (sub_nonneg.2 s.2.2))
        ((posDef_herm q).smul h)
  have hE {M N : Matrix (Fin 2) (Fin 2) ℂ} (h : M = N) (hM : M.PosDef) (hN : N.PosDef) :
      ofHermitian M hM = ofHermitian N hN := by
    subst h; rfl
  have hC : Continuous fun p : UpperHalfSpace => HalfSpaceAux.herm p.z p.t := by
    have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
    have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
    have h0 (p : UpperHalfSpace) : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;>
    · simp only [HalfSpaceAux.herm, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
      fun_prop (disch := exact h0 _)
  refine ⟨fun s p q => ofHermitian _ (hP s p q), continuous_ofHermitian ?_ fun _ => hP _ _ _,
    fun p q => ?_, fun p q => ?_, fun g s p q => ?_⟩
  · have hs : Continuous fun x : unitInterval × UpperHalfSpace × UpperHalfSpace => (x.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).smul (hC.comp (continuous_fst.comp continuous_snd))).add
      (hs.smul (hC.comp (continuous_snd.comp continuous_snd)))
  · exact (hE (by simp) _ ((posDef_herm p).smul one_pos)).trans
      (ofHermitian_smul_herm p one_pos _)
  · exact (hE (by simp) _ ((posDef_herm q).smul one_pos)).trans
      (ofHermitian_smul_herm q one_pos _)
  · refine (ofHermitian_congr g (hP s p q) (posDef_congr g (hP s p q))).symm.trans (hE ?_ _ _)
    rw [herm_smul_point, herm_smul_point, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]

/-- If two idealizations of maps to the cusp compactification of a hyperbolic manifold have the same
points at infinity, then the lifts of one deform into the lifts of the other, and at every time the
lifts of two tetrahedra that are glued differ there by an element of the group. -/
theorem IdealizationData.exists_deformation {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {K : OrderedGluing} {f f' : K.Space → CuspCompactification Γ} (D : IdealizationData Γ K f)
    (D' : IdealizationData Γ K f') (h : D.point = D'.point) :
    ∃ H : unitInterval → Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace,
      H 0 = D.lift ∧ H 1 = D'.lift ∧
      (∀ t, ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => H p.1 t p.2)
        {p | ∀ i, p.2 ≠ stdSimplex.vertex i}) ∧
      ∀ a : Fin K.numTet × Fin 4, ∃ g : SL(2, ℂ), moebius g ∈ Γ ∧
        ∀ s (x : stdSimplex ℝ (Fin 3)), (∀ j, x ≠ stdSimplex.vertex j) →
          moebius g (H s a.1 (stdSimplex.map a.2.succAbove x)) =
            H s (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x) := by
  obtain ⟨S, hS, h0, h1, hg⟩ := exists_equivariant_path
  refine ⟨fun s t x => S s (D.lift t x) (D'.lift t x), funext₂ fun _ _ => h0 _ _,
    funext₂ fun _ _ => h1 _ _, fun t => ?_, fun a => ?_⟩
  · exact hS.comp_continuousOn (continuousOn_fst.prodMk
      (((D.continuousOn_lift t).comp continuousOn_snd fun _ hp => hp).prodMk
        ((D'.continuousOn_lift t).comp continuousOn_snd fun _ hp => hp)))
  · obtain ⟨g, hgΓ, hl, hp⟩ := D.exists_glue a
    obtain ⟨g', -, hl', hp'⟩ := D'.exists_glue a
    have e : moebius g = moebius g' :=
      Published2.IdealTetrahedron.moebius_eq_of_eq (D.distinct a.1) a.2 fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [hp, h, hp']
    refine ⟨g, hgΓ, fun s x hx => ?_⟩
    rw [moebius_apply, hg, ← moebius_apply, ← moebius_apply, hl x hx, e, hl' x hx]

end Hyperbolic
