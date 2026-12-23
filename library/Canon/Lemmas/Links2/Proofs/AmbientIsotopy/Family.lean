import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Family
import Canon.TangleGeneral.DimensionZero.Proofs.Sections.Lift
import Canon.TangleGeneral.Generation.Proofs.TurnCells.AmbientMove

/-!
# Families of ambient isotopies of the space around tangles

The proofs move families of tangles over an extended simplex by families of isotopies of the
surrounding Euclidean space.  An extended simplex is an affine space, with coordinates in `ℝ ^ l`,
and in these coordinates the families of the proofs are exactly the smooth families of ambient
isotopies `Published2.AmbientIsotopyFamily`.

## Main definitions

* `Published2.Links.AmbientIsotopy.moveEquiv`: the bijection between the two kinds of families.

## Main statements

* `Published2.Links.AmbientIsotopy.moveEquiv_stage`: it keeps the diffeomorphism at each parameter
  and time.
-/

open TangleGeneral.Generation TangleGeneral.DimensionZero HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.AmbientIsotopy

variable {r d l : ℕ}

/-- The point of an extended simplex depends smoothly on its coordinates. -/
theorem contDiff_chart_symm : ContDiff ℝ ∞ fun u : Fin l → ℝ => ((chart l).symm u).1 :=
  contDiff_pi.2 fun j => by
    induction j using Fin.lastCases with
    | last =>
      rw [show (fun u : Fin l → ℝ => ((chart l).symm u).1 (Fin.last l)) = fun u => 1 - ∑ i, u i from
        funext fun u => Fin.snoc_last (α := fun _ => ℝ) _ _]
      exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    | cast i =>
      rw [show (fun u : Fin l → ℝ => ((chart l).symm u).1 i.castSucc) = fun u => u i from
        funext fun u => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _]
      exact contDiff_apply ℝ ℝ i

/-- A map that is smooth in the parameter of an extended simplex, the time and the position is
smooth in the coordinates of the parameter. -/
theorem contMDiff_of_extension {f : ExtSimplex l → ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin d) →
      EuclideanSpace ℝ (Fin r ⊕ Fin d)}
    (hf : ∃ G : (Fin (l + 1) → ℝ) × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) →
      EuclideanSpace ℝ (Fin r ⊕ Fin d),
      ContDiff ℝ ∞ G ∧ ∀ (s : ExtSimplex l) t v, G (s.1, t, v) = f s t v) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Fin l → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d))))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Fin l → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d)))) ∞
      fun p : ℝ × (Fin l → ℝ) × EuclideanSpace ℝ (Fin r ⊕ Fin d) =>
        (p.1, p.2.1, f ((chart l).symm p.2.1) p.1 p.2.2) := by
  obtain ⟨G, hG, hGf⟩ := hf
  refine contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk ?_)
  refine (hG.contMDiff.comp ((contDiff_chart_symm.contMDiff.comp
    (contMDiff_fst.comp contMDiff_snd)).prodMk_space (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd)))).congr fun p => ?_
  exact (hGf _ _ _).symm

/-- The family of ambient isotopies given by a family of isotopies over an extended simplex. -/
def ofMove (φ : AmbientMove r d l) : AmbientIsotopyFamily 𝓘(ℝ, Fin l → ℝ) (Fin l → ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d)) (EuclideanSpace ℝ (Fin r ⊕ Fin d)) where
  total :=
    { track :=
        { toFun := fun p => (p.1, p.2.1, φ.toFun ((chart l).symm p.2.1) p.1 p.2.2)
          invFun := fun p => (p.1, p.2.1, φ.invFun ((chart l).symm p.2.1) p.1 p.2.2)
          left_inv := fun p => by simp only [φ.left_inv]
          right_inv := fun p => by simp only [φ.right_inv]
          contMDiff_toFun := contMDiff_of_extension φ.smooth
          contMDiff_invFun := contMDiff_of_extension φ.smooth_inv }
      fst_track := fun _ => rfl
      track_zero := fun p => Prod.ext rfl (Prod.ext rfl (φ.map_zero _ _)) }
  preservesLevels _ _ := rfl

/-- A smooth map of the product of times, parameters and positions gives a map that is smooth in the
parameter of an extended simplex, the time and the position. -/
theorem exists_extension {T : ℝ × (Fin l → ℝ) × EuclideanSpace ℝ (Fin r ⊕ Fin d) →
      ℝ × (Fin l → ℝ) × EuclideanSpace ℝ (Fin r ⊕ Fin d)}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Fin l → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d))))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Fin l → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d)))) ∞ T) :
    ∃ G : (Fin (l + 1) → ℝ) × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) →
      EuclideanSpace ℝ (Fin r ⊕ Fin d),
      ContDiff ℝ ∞ G ∧ ∀ (s : ExtSimplex l) t v, G (s.1, t, v) = (T (t, chart l s, v)).2.2 := by
  refine ⟨fun y => (T (y.2.1, fun i => y.1 i.castSucc, y.2.2)).2.2, contMDiff_iff_contDiff.1 ?_,
    fun _ _ _ => rfl⟩
  refine contMDiff_snd.comp (contMDiff_snd.comp (hT.comp ?_))
  refine ContMDiff.prodMk (contDiff_fst.comp contDiff_snd).contMDiff
    (ContMDiff.prodMk (ContDiff.contMDiff ?_) (contDiff_snd.comp contDiff_snd).contMDiff)
  exact contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i.castSucc).comp contDiff_fst

/-- The family of isotopies over an extended simplex given by a family of ambient isotopies. -/
def toMove (F : AmbientIsotopyFamily 𝓘(ℝ, Fin l → ℝ) (Fin l → ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d)) (EuclideanSpace ℝ (Fin r ⊕ Fin d))) :
    AmbientMove r d l where
  toFun s t v := (F.member (chart l s)).stage t v
  invFun s t v := ((F.member (chart l s)).stage t).symm v
  smooth := exists_extension F.total.track.contMDiff
  smooth_inv := exists_extension F.total.track.symm.contMDiff
  left_inv s t v := ((F.member (chart l s)).stage t).symm_apply_apply v
  right_inv s t v := ((F.member (chart l s)).stage t).apply_symm_apply v
  map_zero s v := congrArg (· v) (congrArg DFunLike.coe (F.member (chart l s)).stage_zero)

/-- The families of isotopies over an extended simplex are the smooth families of ambient isotopies
with parameters in the coordinate space of the simplex. -/
def moveEquiv : AmbientMove r d l ≃ AmbientIsotopyFamily 𝓘(ℝ, Fin l → ℝ) (Fin l → ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d)) (EuclideanSpace ℝ (Fin r ⊕ Fin d)) where
  toFun := ofMove
  invFun := toMove
  left_inv φ := by
    ext1 <;> funext s t v
    · exact congrArg (φ.toFun · t v) ((chart l).symm_apply_apply s)
    · exact congrArg (φ.invFun · t v) ((chart l).symm_apply_apply s)
  right_inv F := by
    have h : (ofMove (toMove F)).total = F.total :=
      Published2.AmbientIsotopy.ext_stage fun t ⟨s, v⟩ => by
        refine Prod.ext (F.preservesLevels t (s, v)).symm ?_
        change (F.total.track (t, chart l ((chart l).symm s), v)).2.2 = _
        rw [Homeomorph.apply_symm_apply]
        rfl
    generalize ofMove (toMove F) = F' at h ⊢
    cases F
    cases F'
    subst h
    rfl

/-- The bijection keeps the diffeomorphism at each parameter and time. -/
theorem moveEquiv_stage (φ : AmbientMove r d l) (s : ExtSimplex l) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    ((moveEquiv φ).member (chart l s)).stage t v = φ.toFun s t v :=
  congrArg (φ.toFun · t v) ((chart l).symm_apply_apply s)

end Published2.Links.AmbientIsotopy
