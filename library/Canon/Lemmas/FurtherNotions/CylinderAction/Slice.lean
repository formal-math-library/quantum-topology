/-
The thickened surface inside the cylinder over a closed surface.
-/
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.Functoriality
import Canon.Skein.Algebra
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The thickened surface inside the cylinder

A smooth increasing function with values strictly between `0` and `1` places the thickened surface
`F × ℝ` inside the cylinder `[0, 1] × F`.  The class in the skein module of the cylinder of a framed
link placed in this way does not depend on the function.

## Main definitions

* `FurtherNotions.CylinderAction.IsHeight h`: the function `h` is such a choice of heights.
* `FurtherNotions.CylinderAction.slice F h`: the map from `F × ℝ` to the cylinder.

## Main results

* `FurtherNotions.CylinderAction.isHeight_sigmoid`: a choice of heights.
* `FurtherNotions.CylinderAction.exists_map_slice_eq`: a link placed at any heights is a link of the
  same class placed at the heights of the sigmoid function.
-/

open scoped Manifold ContDiff
open BordismB Manifold Set

noncomputable section

namespace FurtherNotions.CylinderAction

/-- The function `h` places the line between the heights `0` and `1`, upwards. -/
structure IsHeight (h : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  deriv_pos : ∀ t, 0 < deriv h t
  mem_Ioo : ∀ t, h t ∈ Ioo (0 : ℝ) 1

/-- The sigmoid function is a choice of heights. -/
theorem isHeight_sigmoid : IsHeight Real.sigmoid where
  contDiff := contDiff_sigmoid.of_le le_top
  deriv_pos t := by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  mem_Ioo t := ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

/-- A choice of heights is strictly increasing. -/
theorem IsHeight.strictMono {h : ℝ → ℝ} (hh : IsHeight h) : StrictMono h :=
  strictMono_of_deriv_pos hh.deriv_pos

/-- Changing the parameter of the line gives another choice of heights. -/
theorem IsHeight.comp {h g : ℝ → ℝ} (hh : IsHeight h) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, 0 < deriv g t) : IsHeight (h ∘ g) where
  contDiff := hh.contDiff.comp hg
  deriv_pos t := by
    rw [deriv_comp t (hh.contDiff.differentiable (by simp) _) (hg.differentiable (by simp) _)]
    exact mul_pos (hh.deriv_pos _) (hd t)
  mem_Ioo t := hh.mem_Ioo (g t)

/-- Every choice of heights is the sigmoid function after a change of the parameter of the
line. -/
theorem IsHeight.exists_sigmoid_eq {h : ℝ → ℝ} (hh : IsHeight h) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ ∀ t, Real.sigmoid (g t) = h t := by
  have hne : ∀ t, h t / (1 - h t) ≠ 0 := fun t =>
    (div_pos (hh.mem_Ioo t).1 (sub_pos.2 (hh.mem_Ioo t).2)).ne'
  have hg : ContDiff ℝ ∞ fun t => Real.log (h t / (1 - h t)) :=
    (hh.contDiff.div (contDiff_const.sub hh.contDiff)
      fun t => (sub_pos.2 (hh.mem_Ioo t).2).ne').log hne
  have hσ : ∀ t, Real.sigmoid (Real.log (h t / (1 - h t))) = h t := by
    intro t
    have h0 := (hh.mem_Ioo t).1
    have h1 := sub_pos.2 (hh.mem_Ioo t).2
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos h0 h1)]
    field_simp
    ring
  refine ⟨_, hg, fun t => ?_, hσ⟩
  have hd := deriv_comp t (h₂ := Real.sigmoid)
    (isHeight_sigmoid.contDiff.differentiable (by simp) _) (hg.differentiable (by simp) t)
  rw [show Real.sigmoid ∘ (fun t => Real.log (h t / (1 - h t))) = h from funext hσ] at hd
  exact pos_of_mul_pos_right (hd ▸ hh.deriv_pos t) (isHeight_sigmoid.deriv_pos _).le

variable (F : ClosedOrientedManifold 2) {h k : ℝ → ℝ}

/-- The thickened surface inside the cylinder, the point `(x, t)` at the height `h t`. -/
def slice (h : ℝ → ℝ) (q : F.carrier × ℝ) : (cylinder F).carrier :=
  CGP.cylinderPoint F (h q.2) q.1

/-- The thickened surface lies smoothly in the cylinder. -/
theorem contMDiff_slice (hh : IsHeight h) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (slice F h) := by
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun q : F.carrier × ℝ => (h q.2, q.1) :=
    (hh.contDiff.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst
  exact (CGP.contMDiffOn_cylinderPoint F).comp_contMDiff h1 fun q => ⟨hh.mem_Ioo q.2, mem_univ _⟩

/-- The thickened surface lies injectively in the cylinder. -/
theorem injective_slice (hh : IsHeight h) : Function.Injective (slice F h) := by
  rintro ⟨x, t⟩ ⟨y, s⟩ e
  obtain ⟨e1, e2⟩ := CGP.cylinderPoint_inj F (Ioo_subset_Icc_self (hh.mem_Ioo t))
    (Ioo_subset_Icc_self (hh.mem_Ioo s)) e
  exact Prod.ext e2 (hh.strictMono.injective e1)

/-- The thickened surface keeps its orientation in the cylinder. -/
theorem preserves_slice (hh : IsHeight h) :
    (Skein.thickenedOrientation F.orientation).Preserves (cylinder F).orientation (slice F h) := by
  rintro ⟨x, t⟩
  obtain ⟨h0, h1⟩ := hh.mem_Ioo t
  let f₁ : F.carrier × ℝ → F.carrier × ℝ := Prod.map id h
  let f₂ : F.carrier × ℝ → ℝ × F.carrier := Prod.swap
  let f₃ : ℝ × F.carrier → Icc (0 : ℝ) 1 × F.carrier := Prod.map (projIcc (0 : ℝ) 1 zero_le_one) id
  have d₁ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f₁ (x, t) :=
    mdifferentiableAt_id.prodMap
      (hh.contDiff.differentiable (by simp)).mdifferentiable.mdifferentiableAt
  have d₂ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) f₂ (x, h t) :=
    mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (h t) :=
    ((contMDiffOn_projIcc (h t) ⟨h0.le, h1.le⟩).contMDiffAt
      (Icc_mem_nhds h0 h1)).mdifferentiableAt one_ne_zero
  have d₃ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) f₃ (h t, x) :=
    hproj.prodMap mdifferentiableAt_id
  have o₁ : (Skein.thickenedOrientation F.orientation).PreservesAt
      (Skein.thickenedOrientation F.orientation) f₁ (x, t) :=
    Skein.thickenedOrientation_preserves_prodMap_id F.orientation
      (hh.contDiff.differentiable (by simp)) hh.deriv_pos (x, t)
  have o₂ : (Skein.thickenedOrientation F.orientation).PreservesAt
      (Manifold.lineOrientation.prod F.orientation) f₂ (x, h t) :=
    Manifold.Orientation.preserves_prod_swap_of_even F.orientation Manifold3.realLine
      (by simp) (x, h t)
  have o₃ : (Manifold.lineOrientation.prod F.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod F.orientation) f₃ (h t, x) :=
    (Manifold.Orientation.preservesAt_projIcc h0 h1).prodMap
      (Manifold.Orientation.preservesAt_id F.orientation x) hproj mdifferentiableAt_id
  have o₄ := preserves_cylinderDiffeomorph_symm F (f₃ (f₂ (f₁ (x, t))))
  have d₄ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (cylinderDiffeomorph F).symm
      (f₃ (f₂ (f₁ (x, t)))) := (cylinderDiffeomorph F).symm.contMDiff.mdifferentiableAt (by simp)
  have o₂₁ := Manifold.Orientation.PreservesAt.comp (f := f₁) o₂ o₁ d₂ d₁
  have o₃₁ := Manifold.Orientation.PreservesAt.comp (f := f₂ ∘ f₁) o₃ o₂₁ d₃ (d₂.comp (x, t) d₁)
  exact Manifold.Orientation.PreservesAt.comp (f := f₃ ∘ f₂ ∘ f₁) o₄ o₃₁ d₄
    (d₃.comp (x, t) (d₂.comp (x, t) d₁))

/-- The thickened surface does not meet the ends of the cylinder. -/
theorem isInteriorPoint_slice (hh : IsHeight h) (q : F.carrier × ℝ) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (slice F h q) := by
  have hq := hh.mem_Ioo q.2
  have hz : ∀ p : EuclideanHalfSpace 1 × F.carrier, p.1.1 0 = 0 → p = (halfLineMk 0, p.2) :=
    fun p hp => Prod.ext ((halfLineMk_coord p.1).symm.trans (congrArg halfLineMk hp)) rfl
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
  rcases (cylinder F).boundary_eq.le hb with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
  · rw [hz p hp] at e
    exact hq.1.ne (CGP.cylinderPoint_inj F ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hq)
      ((CGP.cylinder_inEnd_eq F p.2).symm.trans e)).1
  · rw [hz p hp] at e
    exact hq.2.ne' (CGP.cylinderPoint_inj F ⟨zero_le_one, le_rfl⟩ (Ioo_subset_Icc_self hq)
      ((CGP.cylinder_outEnd_eq F p.2).symm.trans e)).1

/-- **The heights do not matter.**  A framed link of the thickened surface, placed in the cylinder
at any heights, is a link of the same class placed at the heights of the sigmoid function. -/
theorem exists_map_slice_eq {R : Type*} [CommRing R] {A : Rˣ} (hh : IsHeight h)
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F.carrier × ℝ)) :
    ∃ L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F.carrier × ℝ),
      Skein.SkeinModule.mk (Skein.thickenedOrientation F.orientation) R A L' =
        Skein.SkeinModule.mk (Skein.thickenedOrientation F.orientation) R A L ∧
      (L'.map (slice F Real.sigmoid) : Skein.FramedLink (𝓡∂ (2 + 1)) (cylinder F).carrier) =
        L.map (slice F h) := by
  obtain ⟨g, hg, hd, hσ⟩ := hh.exists_sigmoid_eq
  have hc : ((L.map (Prod.map id g) : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F.carrier × ℝ)) :
      Set (F.carrier × ℝ)) = Prod.map id g '' (L : Set (F.carrier × ℝ)) :=
    Skein.FramedLink.coe_map (contMDiff_fst.prodMk (hg.contMDiff.comp contMDiff_snd))
      (Function.injective_id.prodMap (strictMono_of_deriv_pos hd).injective)
      (Skein.thickenedOrientation_preserves_prodMap_id F.orientation
        (hg.differentiable (by simp)) hd) L
  refine ⟨L.map (Prod.map id g), Skein.SkeinModule.mk_eq_of_isotopic _ R A
    (Skein.FramedLink.bandIsotopic_heightChange (L := L) hg hd contDiff_id (by simp) hc
      (by simp)).isotopic, ?_⟩
  rw [Skein.FramedLink.map_map hc]
  exact congrArg (fun f => L.map f) (funext fun q => by
    simp only [Function.comp_apply, slice, Prod.map_fst, Prod.map_snd, id_eq, hσ])

end FurtherNotions.CylinderAction
