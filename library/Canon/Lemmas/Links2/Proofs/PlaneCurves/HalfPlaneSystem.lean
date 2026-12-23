/-
Systems of arcs in the half-plane are the official links of arcs, and so are their isotopies.
-/
import Canon.Lemmas.Links2.Proofs.PlaneCurves.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneSystem
import Canon.Published3.ProperLink.Isotopy
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Systems of arcs in the half-plane

`Canon.PlaneCurves.IsArcSystem u` says that the curves `u i` are on `[0, 1]` disjoint smooth
embedded arcs of the closed half-plane that meet the axis in their ends only, at an angle, and that
they are smooth beyond their ends.  The official notion is a link without circles in the half-space
of dimension two, `Clasper.Link (𝓡∂ 2) (EuclideanHalfSpace 2) P 0`.  The deformations
`Canon.PlaneCurves.ArcFamily` of these systems are the official isotopies
`Published3.ProperLink.Isotopic`.

## Main results

* `Published2.Links.PlaneCurves.isArcSystem_iff`: finite systems of arcs are the links of arcs.
* `Published2.Links.PlaneCurves.exists_isArcSystem`: every link of arcs comes from such a system.
* `Published2.Links.PlaneCurves.arcFamily_iff`: the deformations are the isotopies.
-/

open Set Function Clasper Complex
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PlaneCurves

open Canon.PlaneCurves

/-- The Euclidean plane as the complex plane, after a quarter turn. -/
def turn : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ⟨-x 1, x 0⟩
      invFun := fun z => !₂[z.im, -z.re]
      map_add' := fun x y => Complex.ext (by simp [add_comm]) (by simp)
      map_smul' := fun r x => Complex.ext (by simp) (by simp)
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun z => Complex.ext (by simp) (by simp) }

/-- The height of a point after the turn is its first coordinate. -/
theorem turn_im (x : EuclideanSpace ℝ (Fin 2)) : (turn x).im = x 0 := rfl

/-- The half-space of dimension two, turned into the upper half-plane. -/
def halfPlane (x : EuclideanHalfSpace 2) : ℂ :=
  turn x.1

/-- The half-space of dimension two is the region of the plane where the height is not negative. -/
theorem isDrawing_halfPlane : IsDrawing (𝓡∂ 2) halfPlane im where
  contMDiff := turn.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff
  injective := turn.injective.comp Subtype.val_injective
  injective_mfderiv x := by
    have hI := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (mem_extChartAt_source x)
    have e := mfderiv_comp x turn.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) (mem_chart_source _ x))
    rw [mfderiv_eq_fderiv, turn.fderiv] at e
    rw [show halfPlane = turn ∘ extChartAt (𝓡∂ 2) x from rfl, e]
    exact turn.injective.comp hI.injective
  contMDiff_of_comp {E' _ _ H' _ I' X _ _ f} h := by
    have h' := (𝓡∂ 2).contMDiffOn_symm.comp_contMDiff (turn.symm.contDiff.contMDiff.comp h)
      fun x => ⟨f x, (turn.symm_apply_apply _).symm⟩
    convert h' using 1
    funext x
    exact ((congrArg (𝓡∂ 2).symm (turn.symm_apply_apply _)).trans ((𝓡∂ 2).left_inv _)).symm
  range_eq := by
    ext z
    refine ⟨?_, fun hz => ⟨⟨turn.symm z, ?_⟩, turn.apply_symm_apply z⟩⟩
    · rintro ⟨x, rfl⟩
      exact x.2
    · rw [← turn_im, turn.apply_symm_apply]
      exact hz
  mem_boundary_iff x := by
    rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    exact eq_comm
  contDiff := imCLM.contDiff
  exists_curve z w hz hw := by
    have hw' : w.im = 0 := by
      rwa [show fderiv ℝ im z = imCLM from imCLM.fderiv] at hw
    refine ⟨fun s => z + s • w, contDiff_const.add (contDiff_id.smul contDiff_const), by simp, ?_,
      fun s => by simp [hz, hw']⟩
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z).deriv

variable {a : ℕ} {u v : Fin a → ℝ → ℂ}

/-- **Systems of arcs in the half-plane are the official links of arcs**: curves form a system of
arcs exactly when they are smooth beyond the ends of `[0, 1]` and are there the arcs of a link
without circles in the half-space of dimension two. -/
theorem isArcSystem_iff : IsArcSystem u ↔
    (∀ i, ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ (u i) U) ∧
      ∃ (P : Fin a × Bool → EuclideanHalfSpace 2) (γ : Link (𝓡∂ 2) (EuclideanHalfSpace 2) P 0),
        ∀ i t, halfPlane (γ.arc i t) = u i t := by
  have him : (∀ i, ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ (u i) U) →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => (u i s).im) t = (deriv (u i) t).im :=
    fun hu i t ht => by
      obtain ⟨U, hU, hsub, hs⟩ := hu i
      exact (imCLM.hasFDerivAt.comp_hasDerivAt t
        ((hs.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)).hasDerivAt).deriv
  constructor
  · intro h
    have hu := fun i => (h.arc i).smooth
    refine ⟨hu, (isDrawing_halfPlane.exists_link_iff hu).2
      ⟨fun i => (h.arc i).deriv_ne, fun i j s hs t ht e => ?_, fun i => (h.arc i).im_pos,
        fun i t ht => ?_⟩⟩
    · obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (h.disjoint hij) (mem_image_of_mem _ hs) (e ▸ mem_image_of_mem _ ht)
      exact ⟨rfl, (h.arc i).injOn hs ht e⟩
    · rcases ht with rfl | rfl
      · exact ⟨(h.arc i).im_zero, by rw [him hu i 0 (by simp)]; exact (h.arc i).transverse_zero⟩
      · exact ⟨(h.arc i).im_one, by rw [him hu i 1 (by simp)]; exact (h.arc i).transverse_one⟩
  · rintro ⟨hu, hγ⟩
    obtain ⟨hd, hinj, hpos, hend⟩ := (isDrawing_halfPlane.exists_link_iff hu).1 hγ
    refine ⟨fun i => ⟨hu i, hd i, fun s hs t ht e => (hinj i i s hs t ht e).2, hpos i,
      (hend i 0 (Or.inl rfl)).1, (hend i 1 (Or.inr rfl)).1, ?_, ?_⟩, fun i j hij => ?_⟩
    · rw [← him hu i 0 (by simp)]
      exact (hend i 0 (Or.inl rfl)).2
    · rw [← him hu i 1 (by simp)]
      exact (hend i 1 (Or.inr rfl)).2
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
      exact hij (hinj i j s hs t ht e.symm).1

/-- Every link of arcs in the half-space of dimension two comes from a system of arcs. -/
theorem exists_isArcSystem {P : Fin a × Bool → EuclideanHalfSpace 2}
    (γ : Link (𝓡∂ 2) (EuclideanHalfSpace 2) P 0) :
    ∃ u : Fin a → ℝ → ℂ, IsArcSystem u ∧ ∀ i t, halfPlane (γ.arc i t) = u i t := by
  choose u hu hγ using isDrawing_halfPlane.exists_contDiff γ
  exact ⟨u, isArcSystem_iff.2 ⟨fun i => ⟨univ, isOpen_univ, subset_univ _, (hu i).contDiffOn⟩,
    P, γ, hγ⟩, hγ⟩

/-- **Deformations of systems of arcs are the official isotopies relative to the ends**: a family of
systems of arcs with fixed ends leads from one system to another exactly when they are the arcs of
links without circles in the half-space of dimension two that are isotopic relative to the ends. -/
theorem arcFamily_iff (hu : IsArcSystem u) (hv : IsArcSystem v) : ArcFamily u v ↔
    ∃ (P : Fin a × Bool → EuclideanHalfSpace 2) (γ γ' : Link (𝓡∂ 2) (EuclideanHalfSpace 2) P 0),
      (∀ i t, halfPlane (γ.arc i t) = u i t) ∧ (∀ i t, halfPlane (γ'.arc i t) = v i t) ∧
        Published3.ProperLink.Isotopic γ γ' := by
  constructor
  · rintro ⟨F, hF, hFa, hends, hF0, rfl⟩
    obtain ⟨-, P, γ₀, hγ₀⟩ := isArcSystem_iff.1 hu
    have hex : ∀ s, ∃ γ : Link (𝓡∂ 2) (EuclideanHalfSpace 2) P 0,
        ∀ i t, halfPlane (γ.arc i t) = F s i t := fun s => by
      obtain ⟨-, P', γ, hγ⟩ := isArcSystem_iff.1 (hFa s)
      obtain rfl : P' = P := by
        refine funext fun ⟨i, b⟩ => isDrawing_halfPlane.injective ?_
        cases b
        · rw [← γ.arc_zero, ← γ₀.arc_zero, hγ, hγ₀]
          exact (hends s i).1
        · rw [← γ.arc_one, ← γ₀.arc_one, hγ, hγ₀]
          exact (hends s i).2
      exact ⟨γ, hγ⟩
    choose G hG using hex
    refine ⟨P, G 0, G 1, fun i t => ?_, hG 1, G, ⟨fun i => ?_, fun j => j.elim0⟩, rfl, rfl⟩
    · rw [hG, hF0 i t.2]
    · refine isDrawing_halfPlane.contMDiff_of_comp ?_
      rw [show halfPlane ∘ (fun p : ℝ × Icc (0 : ℝ) 1 => (G p.1).arc i p.2) =
        fun p => F p.1 i p.2 from funext fun p => hG _ _ _]
      exact (hF i).contMDiffOn.comp_contMDiff
        (contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
        fun p => ⟨trivial, p.2.2⟩
  · rintro ⟨P, γ, γ', hγ, hγ', G, ⟨hG, -⟩, rfl, rfl⟩
    choose w hw hwG using fun s => exists_isArcSystem (G s)
    have hF : ∀ s i (t : Icc (0 : ℝ) 1),
        (if s = 1 then v else w s) i t = halfPlane ((G s).arc i t) := fun s i t => by
      split_ifs with hs
      exacts [by rw [hs, hγ'], (hwG s i t).symm]
    refine ⟨fun s => if s = 1 then v else w s, fun i => ?_, fun s => ?_, fun s i => ⟨?_, ?_⟩,
      fun i t ht => (hF 0 i ⟨t, ht⟩).trans (hγ i _), if_pos rfl⟩
    · refine ContDiffOn.congr
        (f := fun q => halfPlane ((G q.1).arc i (projIcc 0 1 zero_le_one q.2))) ?_
        fun q hq => (hF q.1 i ⟨q.2, hq.2⟩).trans (by rw [projIcc_of_mem _ hq.2])
      exact ((isDrawing_halfPlane.contMDiff.comp (hG i)).comp_contMDiffOn
        (contDiff_fst.contMDiff.contMDiffOn.prodMk (contMDiffOn_projIcc.comp
          contDiff_snd.contMDiff.contMDiffOn fun (q : ℝ × ℝ) (hq : q ∈ univ ×ˢ Icc 0 1) =>
            hq.2))).contDiffOn
    · beta_reduce
      split_ifs
      exacts [hv, hw s]
    · exact (hF s i 0).trans
        (((congrArg halfPlane ((G s).arc_zero i)).trans
          (congrArg halfPlane ((G 0).arc_zero i)).symm).trans (hγ i 0))
    · exact (hF s i 1).trans
        (((congrArg halfPlane ((G s).arc_one i)).trans
          (congrArg halfPlane ((G 0).arc_one i)).symm).trans (hγ i 1))

end Published2.Links.PlaneCurves
