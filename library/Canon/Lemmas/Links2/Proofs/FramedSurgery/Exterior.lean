/-
The complement of the cores of a framed link in the proofs and the official complement of a link.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Knot.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence

/-!
# The complement of the cores of a framed link

The proofs give a framed link by disjoint oriented tubes and glue the complement of their cores to
the union of the tubes.  The cores are the components of a link in the official sense, and the
complement is the official complement of this link.

## Main definition

* `Published2.Links.FramedLinkExterior.coreLink`: the link of the cores.

## Main result

* `Published2.Links.FramedLinkExterior.complement_coreLink`: the complements agree.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLinkExterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {o : Canon.ManifoldOrientation J M} {ι : Type*} {τ : ι → Circle × ℂ → M} {n : ℕ}

/-- The curve that runs once along the core of a tube has nowhere vanishing velocity. -/
theorem mfderiv_core_ne_zero {K : Set M} {f : Circle × ℂ → M} (h : Canon.IsOrientedTube o K f)
    (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) J (fun s => f (Circle.exp s, 0)) t ≠ 0 := fun h0 => by
  let g : ℝ → Circle × ℂ := fun s => (Circle.exp s, 0)
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g t :=
    (contMDiff_circleExp.mdifferentiable one_ne_zero t).prodMk mdifferentiableAt_const
  have hf := h.isLocalDiffeomorph (g t)
  have e₁ := mfderiv_comp t (hf.mdifferentiableAt (by simp)) hg
  have e₂ := mfderiv_comp t (mdifferentiableAt_fst (x := g t)) hg
  have hz : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g t (1 : ℝ) = 0 :=
    (hf.mfderivToContinuousLinearEquiv (by simp)).injective
      (((DFunLike.congr_fun e₁ (1 : ℝ)).symm.trans (DFunLike.congr_fun h0 (1 : ℝ))).trans
        (map_zero (hf.mfderivToContinuousLinearEquiv (by simp))).symm)
  have hexp := Knot.isLocalDiffeomorphAt_circleExp t
  refine one_ne_zero (α := ℝ) ((hexp.mfderivToContinuousLinearEquiv (by simp)).injective ?_)
  refine ((DFunLike.congr_fun e₂ (1 : ℝ)).trans ?_).trans
    (map_zero (hexp.mfderivToContinuousLinearEquiv (by simp))).symm
  exact (congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) Prod.fst (g t)) hz).trans (map_zero _)

variable [T2Space M]

/-- The link of the cores of a framed link whose tubes are numbered by `e`: its `i`-th component
runs once along the core of the tube of number `i`. -/
def coreLink (h : Canon.IsFramedLinkTubes o τ) (e : Fin n ≃ ι) : Knot.Link J M n where
  toFun i t := τ (e i) (Circle.exp t, 0)
  contMDiff' i := (h.tube (e i)).isLocalDiffeomorph.contMDiff.comp
    (contMDiff_circleExp.prodMk contMDiff_const)
  periodic' i t := congrArg (fun z => τ (e i) (z, 0)) (Circle.periodic_exp t)
  mfderiv_ne_zero' i := mfderiv_core_ne_zero (h.tube (e i))
  injective' i j s t he := by
    obtain hij | hij := eq_or_ne i j
    · subst hij
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
        (congrArg Prod.fst ((h.tube (e i)).isOpenEmbedding.injective he))
      exact ⟨rfl, k, by linarith⟩
    · exact (disjoint_left.1 (h.disjoint (e.injective.ne hij)) (mem_range_self _)
        ⟨_, he.symm⟩).elim

/-- The complement of the cores in the sense of the proofs is the official complement of the link
of the cores, for all framed links and all numberings of their tubes. -/
theorem complement_coreLink (h : Canon.IsFramedLinkTubes o τ) (e : Fin n ≃ ι) :
    (coreLink h e).complement = Canon.TubeGluing.exteriorPart h := by
  refine TopologicalSpace.Opens.ext (congrArg compl ?_)
  rw [Knot.Link.carrier, ← e.surjective.iUnion_comp]
  exact iUnion_congr fun i => Circle.exp_surjective.range_comp fun z => τ (e i) (z, 0)

end Published2.Links.FramedLinkExterior
