/-
Local degrees of chains of Euclidean space: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.CyclesAway
import Canon.Lemmas.Links2.SingularHomology.LocalDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanDegree

/-!
# Local degrees in Euclidean space

The proofs measure a singular chain of `ℝᵐ⁺¹` whose boundary misses a point `a` by the degree of its
boundary on the sphere about `a`.  The identification of the top homology of the sphere with the
integers is chosen there without regard to orientation, once for every dimension.  Up to this one
sign the number is the official local degree.

## Main results

* `Published2.Links.EuclideanDegree.mem_cyclesAwayPoint_iff`: the chains whose boundary misses `a`
  are the official relative cycles.
* `Published2.Links.EuclideanDegree.exists_degreeHom_eq`: the degree at `a` is the official local
  degree, up to a sign that depends only on the dimension.
* `Published2.Links.EuclideanDegree.exists_degreeAt_eq`: the same for all chains.
-/

open Published2.SingularHomology Published2.Links.SingularHomology

noncomputable section

namespace Published2.Links.EuclideanDegree

variable {m : ℕ}

/-- The chains of Euclidean space whose boundary misses the point `a` are the official relative
cycles of the pair of the space and the complement of `a`, with integer coefficients. -/
theorem mem_cyclesAwayPoint_iff (a : EuclideanSpace ℝ (Fin (m + 1)))
    (z : Canon.singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    z ∈ Canon.cyclesAwayPoint a ↔ intEquiv _ _ z ∈ relativeCycles ℤ {a}ᶜ (m + 1) :=
  Canon.isCycleAway_succ.symm.trans isCycleAway_iff

/-- A translation takes the chains whose boundary misses a point to the chains whose boundary misses
the translated point. -/
theorem isCycleAway_translate (v a : EuclideanSpace ℝ (Fin (m + 1)))
    {z : Canon.singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    (hz : Canon.IsCycleAway {a} z) :
    Canon.IsCycleAway {v + a} (Canon.pushChain (ContinuousMap.addLeft v) (m + 1) z) := by
  rw [Canon.isCycleAway_succ, ← Canon.pushChain_singularBoundary]
  obtain ⟨y, hy⟩ := Canon.exists_pushChain_eq (Canon.isCycleAway_succ.1 hz)
  rw [← hy, ← Canon.pushChain_comp]
  exact Canon.pushChain_mem _ (fun p h => p.2 (add_left_cancel h)) _

/-- The degree of the proofs does not change under translations. -/
theorem degreeAt_translate (v a : EuclideanSpace ℝ (Fin (m + 1)))
    {z : Canon.singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    (hz : Canon.IsCycleAway {a} z) :
    Canon.degreeAt (v + a) (Canon.pushChain (ContinuousMap.addLeft v) (m + 1) z) =
      Canon.degreeAt a z := by
  obtain ⟨y, hy⟩ := Canon.exists_pushChain_eq (Canon.isCycleAway_succ.1 hz)
  have hyc : y ∈ Canon.reducedCycles ↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) m :=
    Canon.mem_reducedCycles_of_pushChain
      (by rw [hy]; exact Canon.singularBoundary_mem_reducedCycles z)
  let t : C(↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ↥({v + a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ⟨fun p => ⟨v + p, fun h => p.2 (add_left_cancel h)⟩, by fun_prop⟩
  have ht : Canon.pushChain (Canon.subtypeInclusion _) m (Canon.pushChain t m y) =
      Canon.singularBoundary _ m (Canon.pushChain (ContinuousMap.addLeft v) (m + 1) z) := by
    rw [← Canon.pushChain_singularBoundary, ← hy, ← Canon.pushChain_comp, ← Canon.pushChain_comp]
    rfl
  have hd : (Canon.directionFrom (v + a)).comp t = Canon.directionFrom a :=
    ContinuousMap.ext fun p => Subtype.ext (by simp [Canon.directionFrom, t])
  rw [Canon.degreeAt_eq hz hy hyc,
    Canon.degreeAt_eq (isCycleAway_translate v a hz) ht (Canon.pushChain_mem_reducedCycles _ hyc),
    ← hd, Canon.reducedMap_comp]
  rfl

/-- The affine simplex with barycentre `0` whose edges from the first vertex are the standard
basis. -/
def baseSimplex (m : ℕ) : Canon.SingularSimplex (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
  ⟨fun t => WithLp.toLp 2 fun i => t i.succ - 1 / (((m + 1 : ℕ) : ℝ) + 1),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      ((continuous_apply i.succ).comp continuous_subtype_val).sub continuous_const)⟩

/-- The official simplex around a point is a translate of the simplex around the origin. -/
theorem intEquiv_translate (a : EuclideanSpace ℝ (Fin (m + 1))) :
    intEquiv _ _ (Canon.pushChain (ContinuousMap.addLeft a) (m + 1) (baseSimplex m).toChain) =
      simplexAround a := by
  rw [Canon.pushChain_toChain, intEquiv_toChain]
  rfl

/-- The boundary of the simplex around the origin misses the origin. -/
theorem isCycleAway_baseSimplex (m : ℕ) : Canon.IsCycleAway {0} (baseSimplex m).toChain := by
  rw [Canon.isCycleAway_succ, Canon.singularBoundary_toChain]
  refine sum_mem fun i _ => zsmul_mem (Canon.toChain_mem_chainsOf ?_) _
  rintro _ ⟨t, rfl⟩ (h0 : baseSimplex m (stdSimplex.map i.succAbove t) = 0)
  set u := stdSimplex.map i.succAbove t with hu
  have hi : u i = 0 := by
    simp [hu, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hj : ∀ j : Fin (m + 1), u j.succ = 1 / (((m + 1 : ℕ) : ℝ) + 1) := fun j =>
    sub_eq_zero.1 (congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v j) h0)
  have hs := stdSimplex.sum_eq_one u
  rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  cases i using Fin.cases with
  | zero =>
    rw [hi, zero_add, mul_one_div, div_eq_one_iff_eq hm.ne'] at hs
    linarith
  | succ j =>
    rw [hj, one_div, inv_eq_zero] at hi
    exact hm.ne' hi

/-- **The degree at a point.** In every dimension there is a sign `ε` such that, for all points `a`
and all chains `z` whose boundary misses `a`, the degree of `z` at `a` of the proofs is `ε` times
the official local degree. -/
theorem exists_degreeHom_eq (m : ℕ) :
    ∃ ε : ℤˣ, ∀ (a : EuclideanSpace ℝ (Fin (m + 1))) (z : Canon.cyclesAwayPoint a),
      Canon.degreeHom a z =
        ε * localDegree a ⟨intEquiv _ _ z.1, (mem_cyclesAwayPoint_iff a z.1).1 z.2⟩ := by
  have key : ∀ (a : EuclideanSpace ℝ (Fin (m + 1))) (z : Canon.cyclesAwayPoint a),
      Canon.degreeHom a z = Canon.degreeAt 0 (baseSimplex m).toChain *
        localDegree a ⟨intEquiv _ _ z.1, (mem_cyclesAwayPoint_iff a z.1).1 z.2⟩ := fun a z => by
    set d := localDegree a ⟨intEquiv _ _ z.1, (mem_cyclesAwayPoint_iff a z.1).1 z.2⟩ with hd
    set σ := Canon.pushChain (ContinuousMap.addLeft a) (m + 1) (baseSimplex m).toChain with hσ
    have hz : Canon.IsCycleAway {a} z.1 := Canon.isCycleAway_succ.2 z.2
    have h0 : Canon.degreeAt a σ = Canon.degreeAt 0 (baseSimplex m).toChain := by
      have h := degreeAt_translate a 0 (isCycleAway_baseSimplex m)
      rwa [add_zero] at h
    have hσa : Canon.IsCycleAway {a} σ := by
      have h := isCycleAway_translate a 0 (isCycleAway_baseSimplex m)
      rwa [add_zero] at h
    have h := localDegree_eq_iff.1 hd.symm
    have hn : Canon.IsNullAway {a} (z.1 - d • σ) := by
      rw [isNullAway_iff, map_sub, map_zsmul, intEquiv_translate]
      exact h
    have h1 := Canon.degreeAt_eq_zero_of_isNullAway hn
    have h2 := Canon.degreeAt_add hz (hσa.zsmul (-d))
    rw [Canon.degreeAt_zsmul hσa, h0, neg_zsmul, ← sub_eq_add_neg, h1] at h2
    have h3 : Canon.degreeAt a z.1 = Canon.degreeHom a z := dif_pos hz
    rw [← h3]
    linarith
  obtain ⟨g, -, hg, hg1, -⟩ := Canon.exists_degreeAt_eq_one (m := m) 0 one_pos
  have hu : IsUnit (Canon.degreeAt 0 (baseSimplex m).toChain) := by
    refine IsUnit.of_mul_eq_one _ ((key 0 ⟨g, Canon.isCycleAway_succ.1 hg⟩).symm.trans ?_)
    rw [← hg1]
    exact (dif_pos hg : Canon.degreeAt 0 g = _).symm
  exact ⟨hu.unit, key⟩

/-- **The degree at a point, for all chains.** In every dimension there is a sign `ε` such that, for
all points `a` and all chains `z`, the degree of `z` at `a` of the proofs is `ε` times the official
local degree when `z` is a relative cycle, and `0` when it is not. -/
theorem exists_degreeAt_eq (m : ℕ) :
    ∃ ε : ℤˣ, ∀ (a : EuclideanSpace ℝ (Fin (m + 1)))
      (z : Canon.singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)),
      (∀ h : intEquiv _ _ z ∈ relativeCycles ℤ {a}ᶜ (m + 1),
        Canon.degreeAt a z = ε * localDegree a ⟨intEquiv _ _ z, h⟩) ∧
      (intEquiv _ _ z ∉ relativeCycles ℤ {a}ᶜ (m + 1) → Canon.degreeAt a z = 0) := by
  obtain ⟨ε, hε⟩ := exists_degreeHom_eq m
  refine ⟨ε, fun a z => ⟨fun h => ?_, fun h => dif_neg fun hz => h (isCycleAway_iff.1 hz)⟩⟩
  exact (dif_pos (isCycleAway_iff.2 h)).trans (hε a ⟨z, (mem_cyclesAwayPoint_iff a z).2 h⟩)

end Published2.Links.EuclideanDegree

end
