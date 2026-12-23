/-
Surgery along framed solid tori in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.Clasper.SurgeryStage

/-!
# Surgery along framed solid tori in the two parts of the library

A tube `T : Knot.Tube L` of a link, read on the circle component by component
(`Knot.Tube.circleTube`), is a framed link `Canon.IsFramedLinkTubes`.  Surgery with coefficient
`0 / 1` along `T` (`Manifold3.IsOrientedDehnSurgery`, which `Clasper.IsTubeSurgery` is made of)
and surgery on that framed link (`Canon.IsFramedSurgery`) have the same results.

## Main results

* `Canon.IsFramedLinkTubes.exists_tube`: every framed link is the circle form of a tube.
-/

noncomputable section

open Module Set Topology Metric Filter
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery

/-- A solid torus on the circle, read on `ℝ × ℂ` with the angle of period `2π`. -/
def Canon.solidTorusCover {M : Type*} (τ : Circle × ℂ → M) (p : ℝ × ℂ) : M :=
  τ (Circle.exp p.1, p.2)

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.Canon

open _root_.Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A framed link on the circle is the circle form of an orientation preserving tube of a link. -/
theorem IsFramedLinkTubes.exists_tube {n : ℕ} {τ : Fin n → Circle × ℂ → M}
    (h : IsFramedLinkTubes o.toOther τ) :
    ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L), T.PreservesOrientation o ∧
      (∀ i, T i = solidTorusCover (τ i)) ∧ T.circleTube = τ := by
  have hloc : ∀ i p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (solidTorusCover (τ i)) p := fun i p =>
    ((Knot.isLocalDiffeomorphAt_circleExp p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)).comp (𝓡 3) M
        (f := Prod.map Circle.exp id) ((h.tube i).isLocalDiffeomorph _)
  have hd : ∀ i p, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (solidTorusCover (τ i)) p) := fun i p =>
    ((hloc i p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hinj : ∀ i j s t w w', solidTorusCover (τ i) (s, w) = solidTorusCover (τ j) (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t w w' e
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne) (mem_range_self (Circle.exp s, w))
        ⟨(Circle.exp t, w'), e.symm⟩
    subst hij
    have e' := (h.tube i).isOpenEmbedding.injective e
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e')
    exact ⟨rfl, congrArg Prod.snd e', k, by linarith⟩
  have hinc : ∀ t : ℝ, ContDiffAt ℝ ∞ (fun s : ℝ => (s, (0 : ℂ))) t := fun t =>
    contDiffAt_id.prodMk contDiffAt_const
  have hloc' : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (solidTorusCover (τ i)) p := fun i p => by
    have h' := hloc i p
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact h'
  let L : Knot.Link (𝓡 3) M n :=
    { toFun := fun i t => solidTorusCover (τ i) (t, 0)
      contMDiff' := fun i t => ((hloc' i (t, 0)).contMDiffAt.comp
        (f := fun s : ℝ => (s, (0 : ℂ))) t (hinc t).contMDiffAt :)
      periodic' := fun i t => congrArg (τ i) (Prod.ext (Circle.periodic_exp t) rfl)
      mfderiv_ne_zero' := fun i t h0 => by
        have hc := mfderiv_comp t ((hloc' i (t, 0)).mdifferentiableAt (by simp))
          ((hinc t).contMDiffAt.mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv (f := fun s : ℝ => (s, (0 : ℂ))),
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℂ))).hasFDerivAt.fderiv] at hc
        have h1 := (DFunLike.congr_fun hc (1 : ℝ)).symm.trans (DFunLike.congr_fun h0 (1 : ℝ))
        have h2 := ((hloc' i (t, 0)).mfderivToContinuousLinearEquiv (by simp)).injective
          (h1.trans (map_zero ((hloc' i (t, 0)).mfderivToContinuousLinearEquiv (by simp))).symm)
        have h3 : ((1 : ℝ) • ((1 : ℝ), (0 : ℂ))) = 0 := h2
        exact one_ne_zero (α := ℝ) (by simpa using congrArg Prod.fst h3)
      injective' := fun i j s t e => ⟨(hinj i j s t 0 0 e).1, (hinj i j s t 0 0 e).2.2⟩ }
  let T : Knot.Tube L :=
    { toFun := fun i => solidTorusCover (τ i)
      contMDiff' := fun i p => (hloc i p).contMDiffAt
      periodic' := fun i t w => congrArg (τ i) (Prod.ext (Circle.periodic_exp t) rfl)
      mfderiv_injective' := hd
      injective' := hinj
      core' := fun i t => rfl }
  have hT : T.circleTube = τ := funext fun i => funext fun p => by
    show τ i (Circle.exp (Complex.arg (p.1 : ℂ)), p.2) = τ i p
    rw [Circle.exp_arg]
  refine ⟨L, T, fun i => ?_, fun i => rfl, hT⟩
  obtain ho | hneg := T.preserves_or_preserves_neg i o Manifold3.stdOrientationRealComplex
  · exact ho
  exfalso
  -- the frames of the circle form would be positive for both orientations
  obtain ⟨_, hfr⟩ := (h.tube i).orientation 0
  obtain ⟨L₁, T₁, hT₁⟩ := Clasper.exists_tube_comp T
    ⟨fun _ : Fin 1 => i, fun a b _ => Subsingleton.elim a b⟩ (j := id) (V := univ)
    (fun _ _ => mem_univ _) (fun _ _ => contMDiffAt_id) (injOn_id _)
    fun _ _ => by rw [mfderiv_id]; exact fun _ _ e => e
  have hT₁' : T₁.PreservesOrientation (-o) := fun k => by rw [hT₁ k]; exact hneg
  obtain ⟨_, hfr'⟩ := (T₁.isOrientedTube_circleTube hT₁' 0).orientation 0
  have e : T₁.circleTube 0 = τ i := by
    funext p
    show T₁ 0 (_, p.2) = _
    rw [hT₁]
    exact congrFun (congrFun hT i) p
  rw [e] at hfr'
  exact hfr.not_neg hfr'

end FurtherProofs.RationalSurgery.Canon
