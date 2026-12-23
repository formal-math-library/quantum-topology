/-
Forms with values in the adjoint bundle of a squaring cover.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.DeRham.PuncturedPlane
import Canon.Lemmas.Gauge.SquaringCover.Bundle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The twisted de Rham complex of a squaring cover

Forms with values in the adjoint bundle of the flat bundle of a squaring cover are the forms on
the cover that the half turn changes into their negative.

* `Gauge.SquaringCover.isAdjointForm_descended`, `Gauge.SquaringCover.descended_pulled`: the
  correspondence, which commutes with the derivatives
  (`Gauge.SquaringCover.isTwistedDeriv_descended`, `Gauge.SquaringCover.extDeriv_pulled`).
* `Gauge.SquaringCover.isAcyclic_punctured`: off one axis the complex is acyclic.
* `Gauge.SquaringCover.exists_closed_not_exact_twicePunctured`: off two lines it has no closed
  section but a closed form of degree one that is not exact.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.SquaringCover

open scoped Manifold
open MulOpposite Goldman.FlipGroup

variable (V : TopologicalSpace.Opens R3)

/-! ### Forms with values in the adjoint bundle -/

/-- The inclusion of the line in the Lie algebra. -/
def inlR : ℝ →L[ℝ] ℝ × E₀ := ContinuousLinearMap.inl ℝ ℝ E₀

/-- The first coordinate of the Lie algebra. -/
def fstR : ℝ × E₀ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E₀

theorem inlR_fstR (a : ℝ × E₀) : inlR (fstR a) = a :=
  Prod.ext rfl (Subsingleton.elim (α := E₀) _ _)

variable (hV : (V : Set R3) ⊆ squareMap '' offAxis)

/-- The form with values in the adjoint bundle that comes from a form on the cover. -/
def descended {k : ℕ} (β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) (p : (bundle V hV).E) :
    R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀) :=
  inlR.compContinuousAlternatingMap ((β (p : Total V).1).compContinuousLinearMap
    ((squareEquiv (p : Total V).1.2.2).symm : R3 →L[ℝ] R3))

/-- A point of the total space. -/
def point (x : cover V) (t : ℝ) : (bundle V hV).E := ((x, t) : cover V × ℝ)

/-- The form on the cover that comes from a form with values in the adjoint bundle. -/
def pulled {k : ℕ} (η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)) (x : R3) :
    R3 [⋀^Fin k]→L[ℝ] ℝ :=
  open scoped Classical in if hx : x ∈ cover V then
    (fstR.compContinuousAlternatingMap
      (η (point V hV ⟨x, hx⟩ 0))).compContinuousLinearMap (squareDeriv x)
  else 0

theorem squareDeriv_halfTurn (x u : R3) :
    squareDeriv (halfTurn x) (halfTurn u) = squareDeriv x u := by
  obtain ⟨a, b, c⟩ := halfTurn_coord x
  obtain ⟨a', b', c'⟩ := halfTurn_coord u
  obtain ⟨p, q, r⟩ := squareDeriv_coord x u
  obtain ⟨p', q', r'⟩ := squareDeriv_coord (halfTurn x) (halfTurn u)
  ext i
  fin_cases i
  · exact (p'.trans (by rw [a, b, a', b']; ring)).trans p.symm
  · exact (q'.trans (by rw [a, b, a', b']; ring)).trans q.symm
  · exact (r'.trans c').trans r.symm

theorem squareEquiv_symm_halfTurn {x : R3} (hx : x ∈ offAxis) (hx' : halfTurn x ∈ offAxis)
    (u : R3) : (squareEquiv hx').symm u = halfTurn ((squareEquiv hx).symm u) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  show u = squareDeriv _ _
  rw [squareDeriv_halfTurn]
  exact ((squareEquiv hx).apply_symm_apply u).symm

theorem squareEquiv_symm_congr {x y : R3} (h : x = y) (hx : x ∈ offAxis) (hy : y ∈ offAxis) :
    (squareEquiv hx).symm = (squareEquiv hy).symm := by
  subst h
  rfl

theorem descended_equivariant {k : ℕ} {β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (hodd : ∀ x ∈ cover V, ∀ v : Fin k → R3, β (halfTurn x) (halfTurn ∘ v) = -β x v) (g : Flip)
    (p : (bundle V hV).E) (v : Fin k → R3) :
    descended V hV β (op g • p) v =
      LieGroup.adjoint flipModel Flip g⁻¹ (descended V hV β p v) := by
  refine Eq.trans ?_ (adjoint_eq g⁻¹ (descended V hV β p v)).symm
  refine Prod.ext ?_ (Subsingleton.elim (α := E₀) _ _)
  show β (deck V (g : ℝ × ℤˣ).2 (p : Total V).1)
      ((squareEquiv (deck V (g : ℝ × ℤˣ).2 (p : Total V).1).2.2).symm ∘ v) =
    signOf (g : ℝ × ℤˣ).2 *
      β (p : Total V).1 ((squareEquiv (p : Total V).1.2.2).symm ∘ v)
  rcases Int.units_eq_one_or (g : ℝ × ℤˣ).2 with h | h <;> rw [h]
  · rw [deck_one]
    simp [signOf]
  · have hx := coe_deck_neg_one V (p : Total V).1
    rw [squareEquiv_symm_congr hx _ (halfTurn_mem_cover V (p : Total V).1.2).2, hx]
    have h2 : ((squareEquiv (halfTurn_mem_cover V (p : Total V).1.2).2).symm ∘ v) =
        halfTurn ∘ ((squareEquiv (p : Total V).1.2.2).symm ∘ v) :=
      funext fun i => squareEquiv_symm_halfTurn (p : Total V).1.2.2 _ (v i)
    rw [h2, hodd _ (p : Total V).1.2]
    simp [signOf]

/-- A parallel section as a map of the model space into the cover. -/
def sectionLift (s : V → (bundle V hV).E) (z : R3) : R3 :=
  open scoped Classical in if hz : z ∈ V then ((s ⟨z, hz⟩ : Total V).1 : R3) else 0

theorem sectionLift_coe (s : V → (bundle V hV).E) (w : V) :
    sectionLift V hV s w = ((s w : Total V).1 : R3) := by
  rw [sectionLift, dif_pos w.2]

theorem contDiffAt_sectionLift {W : Set V} {s : V → (bundle V hV).E}
    (hs : IsParallelSection (connection V hV) W s) {w : V} (hw : w ∈ W) :
    ContDiffAt ℝ ∞ (sectionLift V hV s) w := by
  refine contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (U := V) (x := w)).1 ?_)
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : V => ((s y : Total V).1 : R3)) w :=
    (contMDiff_subtype_val.comp (contMDiff_total_fst V)).contMDiffAt.comp w
      (hs.2.1.contMDiffAt (hs.1.mem_nhds hw))
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sectionLift_coe V hV s y)

theorem hasFDerivAt_sectionLift {W : Set V} {s : V → (bundle V hV).E}
    (hs : IsParallelSection (connection V hV) W s) {w : V} (hw : w ∈ W) :
    HasFDerivAt (sectionLift V hV s)
      ((squareEquiv (s w : Total V).1.2.2).symm : R3 →L[ℝ] R3) w := by
  have hd := ((contDiffAt_sectionLift V hV hs hw).differentiableAt (by simp)).hasFDerivAt
  have hid : (fun z => squareMap (sectionLift V hV s z)) =ᶠ[𝓝 (w : R3)] id := by
    have ho : IsOpen ((Subtype.val : V → R3) '' W) := V.isOpen.isOpenMap_subtype_val _ hs.1
    filter_upwards [ho.mem_nhds ⟨w, hw, rfl⟩] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [sectionLift_coe]
    exact congrArg Subtype.val (hs.2.2 y hy).1
  have h2 := ((hasFDerivAt_squareMap _).comp (w : R3) hd).unique
    ((hasFDerivAt_id (w : R3)).congr_of_eventuallyEq hid)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  refine ((squareEquiv (s w : Total V).1.2.2).symm_apply_eq.2 ?_).symm
  have h3 := congrArg (fun L : R3 →L[ℝ] R3 => L u) h2
  simp only [sectionLift_coe] at h3
  exact h3.symm

theorem formInChartB_opens {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (η : (w : V) → TangentSpace (𝓡 3) w [⋀^Fin k]→L[ℝ] F) (x₀ : V) {z : R3} (hz : z ∈ V) :
    (Manifold.formInChartB (𝓡 3) x₀ η z : R3 [⋀^Fin k]→L[ℝ] F) = η ⟨z, hz⟩ := by
  have h : (extChartAt (𝓡 3) x₀).symm z = ⟨z, hz⟩ :=
    Subtype.ext (DeRham.coe_extChartAt_opens_symm V x₀ hz)
  have hx : z = extChartAt (𝓡 3) x₀ ⟨z, hz⟩ := by rw [DeRham.extChartAt_opens_coe]
  have ht : ∀ y : V, (tangentCoordChange (𝓡 3) x₀ y y : R3 →L[ℝ] R3) =
      ContinuousLinearMap.id ℝ R3 := fun y => by
    rw [tangentCoordChange_def, DeRham.extChartAt_opens_coe, DeRham.extChartAt_opens_coe]
    have hev : (Subtype.val ∘ (extChartAt (𝓡 3) x₀).symm) =ᶠ[𝓝 (y : R3)] id := by
      filter_upwards [V.isOpen.mem_nhds y.2] with u hu
      exact DeRham.coe_extChartAt_opens_symm V x₀ hu
    simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rw [hev.fderiv_eq]
    exact fderiv_id
  show (η ((extChartAt (𝓡 3) x₀).symm z)).compContinuousLinearMap
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      ((extChartAt (𝓡 3) x₀).symm z)) = _
  rw [h, ht]
  rfl

theorem sectionForm_descended {k : ℕ} (β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {W : Set V}
    {s : V → (bundle V hV).E} (hs : IsParallelSection (connection V hV) W s) {w : V} (hw : w ∈ W) :
    descended V hV β (s w) = inlR.compContinuousAlternatingMap
      ((β (sectionLift V hV s w)).compContinuousLinearMap
        (fderiv ℝ (sectionLift V hV s) w)) := by
  rw [(hasFDerivAt_sectionLift V hV hs hw).fderiv, sectionLift_coe]
  rfl

theorem formInChartB_descended_eventuallyEq {k : ℕ} (β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {W : Set V}
    {s : V → (bundle V hV).E} (hs : IsParallelSection (connection V hV) W s) (x₀ : V) {w : V}
    (hw : w ∈ W) :
    Manifold.formInChartB (𝓡 3) x₀ (sectionForm (descended V hV β) s) =ᶠ[𝓝 (w : R3)]
      fun z => inlR.compContinuousAlternatingMap
        ((β (sectionLift V hV s z)).compContinuousLinearMap
          (fderiv ℝ (sectionLift V hV s) z)) := by
  filter_upwards [(V.isOpen.isOpenMap_subtype_val W hs.1).mem_nhds ⟨w, hw, rfl⟩] with z hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [formInChartB_opens V _ x₀ y.2]
  exact sectionForm_descended V hV β hs hy

theorem contDiffAt_pullback {k : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {β : R3 → R3 [⋀^Fin k]→L[ℝ] F} {f : E → R3} {z : E}
    (hβ : ContDiffAt ℝ ∞ β (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun y => (β (f y)).compContinuousLinearMap (fderiv ℝ f y)) z :=
  Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp z
    ((hβ.comp z hf).prodMk (hf.fderiv_right (m := ∞) (by simp)))

theorem isAdjointForm_descended {k : ℕ} {β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β (cover V))
    (hodd : ∀ x ∈ cover V, ∀ v : Fin k → R3, β (halfTurn x) (halfTurn ∘ v) = -β x v) :
    IsAdjointForm (connection V hV) (descended V hV β) := by
  refine ⟨descended_equivariant V hV hodd, fun W s hs x₀ z hz => ?_⟩
  have hzV : z ∈ V := by
    have h := hz.1
    rwa [DeRham.extChartAt_opens_target] at h
  have hW : (⟨z, hzV⟩ : V) ∈ W := by
    have h := hz.2
    rwa [Set.mem_preimage,
      show (extChartAt (𝓡 3) x₀).symm z = ⟨z, hzV⟩ from
        Subtype.ext (DeRham.coe_extChartAt_opens_symm V x₀ hzV)] at h
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_
    (formInChartB_descended_eventuallyEq V hV β hs x₀ hW))
  have hl : sectionLift V hV s z ∈ cover V := by
    rw [show z = ((⟨z, hzV⟩ : V) : R3) from rfl, sectionLift_coe]
    exact Subtype.coe_prop _
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R3 ℝ (ℝ × E₀) (Fin k) inlR
    ).contDiff.contDiffAt.comp z (contDiffAt_pullback
      (hβ.contDiffAt ((cover V).isOpen.mem_nhds hl)) (contDiffAt_sectionLift V hV hs hW))

theorem extDeriv_inlR_comp {k : ℕ} {g : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ} {z : R3}
    (hg : DifferentiableAt ℝ g z) :
    extDeriv (fun y => inlR.compContinuousAlternatingMap (g y)) z =
      inlR.compContinuousAlternatingMap (extDeriv g z) := by
  have h : fderiv ℝ (fun y => inlR.compContinuousAlternatingMap (g y)) z =
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R3 ℝ (ℝ × E₀) (Fin k) inlR).comp
        (fderiv ℝ g z) :=
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R3 ℝ (ℝ × E₀) (Fin k) inlR
      ).hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [extDeriv, h, ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_zsmul, zsmul_eq_mul]
  simp

theorem minSmoothness_two_le : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.2 le_top

theorem isTwistedDeriv_descended {k : ℕ} {β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β (cover V)) :
    IsTwistedDeriv (connection V hV) (descended V hV β) (descended V hV (extDeriv β)) := by
  intro W s hs w hw
  have hl : sectionLift V hV s w ∈ cover V := by
    rw [sectionLift_coe]
    exact Subtype.coe_prop _
  have hd : DifferentiableAt ℝ β (sectionLift V hV s w) :=
    (hβ.differentiableOn (by simp)).differentiableAt ((cover V).isOpen.mem_nhds hl)
  have hf := contDiffAt_sectionLift V hV hs hw
  show _ = extDerivWithin _ (range (𝓡 3)) (extChartAt (𝓡 3) w w)
  rw [sectionForm_descended V hV _ hs hw, DeRham.extChartAt_opens_coe, modelWithCornersSelf_coe,
    Set.range_id, extDerivWithin_univ,
    Filter.EventuallyEq.extDeriv_eq (formInChartB_descended_eventuallyEq V hV β hs w hw)]
  have hg : DifferentiableAt ℝ (fun z => (β (sectionLift V hV s z)).compContinuousLinearMap
      (fderiv ℝ (sectionLift V hV s) z)) w :=
    (contDiffAt_pullback (hβ.contDiffAt ((cover V).isOpen.mem_nhds hl)) hf).differentiableAt
      (by simp)
  rw [extDeriv_inlR_comp hg, extDeriv_pullback hd hf minSmoothness_two_le]

theorem pulled_apply {k : ℕ} (η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)) (x : cover V)
    (v : Fin k → R3) :
    pulled V hV η x v = fstR (η (point V hV x 0) (squareDeriv x ∘ v)) := by
  rw [pulled, dif_pos x.2]
  rfl

theorem adjointForm_const_fibre {k : ℕ} {η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection V hV) η) (x : cover V) (t : ℝ) :
    η (point V hV x t) = η (point V hV x 0) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  set g : Flip := ((t, 1) : ℝ × ℤˣ)
  have hp : (op g • point V hV x 0) = point V hV x t :=
    Prod.ext (deck_one V x) (show signOf 1 * (0 + t) = t by simp [signOf])
  have h := hη.1 g (point V hV x 0) v
  rw [hp] at h
  refine h.trans ((adjoint_eq g⁻¹ (η (point V hV x 0) v)).trans ?_)
  exact Prod.ext (show signOf 1 * _ = _ by simp [signOf]) (Subsingleton.elim (α := E₀) _ _)

theorem descended_pulled {k : ℕ} {η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection V hV) η) : descended V hV (pulled V hV η) = η := by
  funext p
  obtain ⟨x, t⟩ := (p : cover V × ℝ)
  refine ContinuousAlternatingMap.ext fun v => ?_
  show inlR (pulled V hV η x ((squareEquiv x.2.2).symm ∘ v)) = η (point V hV x t) v
  rw [pulled_apply, inlR_fstR, adjointForm_const_fibre V hV hη x t]
  congr 1
  funext i
  exact (squareEquiv x.2.2).apply_symm_apply (v i)

theorem pulled_odd {k : ℕ} {η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection V hV) η) :
    ∀ x ∈ cover V, ∀ v : Fin k → R3,
      pulled V hV η (halfTurn x) (halfTurn ∘ v) = -pulled V hV η x v := by
  intro x hx v
  have hx' := halfTurn_mem_cover V hx
  refine (pulled_apply V hV η ⟨halfTurn x, hx'⟩ _).trans
    (Eq.trans ?_ (congrArg (fun a => -a) (pulled_apply V hV η ⟨x, hx⟩ v).symm))
  have hv : (squareDeriv (halfTurn x) ∘ (halfTurn ∘ v)) = squareDeriv x ∘ v :=
    funext fun i => squareDeriv_halfTurn x (v i)
  have hp : (op reflection • point V hV ⟨x, hx⟩ 0) = point V hV ⟨halfTurn x, hx'⟩ 0 :=
    Prod.ext (Subtype.ext (coe_deck_neg_one V ⟨x, hx⟩))
      (show signOf (-1) * (0 + 0) = 0 by simp)
  have h := hη.1 reflection (point V hV ⟨x, hx⟩ 0) (squareDeriv x ∘ v)
  rw [hp] at h
  rw [hv, h]
  have h2 := congrArg Prod.fst
    (adjoint_eq reflection⁻¹ (η (point V hV ⟨x, hx⟩ 0) (squareDeriv x ∘ v)))
  exact h2.trans (show signOf (-1) * _ = -_ by simp [signOf]; rfl)

/-- Near each point of the cover a form with values in the adjoint bundle is pulled back from its
expression along a parallel section. -/
theorem exists_local_pullback {k : ℕ} (η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀))
    {x : R3} (hx : x ∈ cover V) :
    ∃ (W : Set V) (s : V → (bundle V hV).E), IsParallelSection (connection V hV) W s ∧
      (∃ h : squareMap x ∈ V, (⟨squareMap x, h⟩ : V) ∈ W ∧
        s ⟨squareMap x, h⟩ = point V hV ⟨x, hx⟩ 0) ∧
      pulled V hV η =ᶠ[𝓝 x] fun y => ((fstR.compContinuousAlternatingMap
        (Manifold.formInChartB (𝓡 3) (⟨squareMap x, hx.1⟩ : V) (sectionForm η s)
          (squareMap y) : R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)))).compContinuousLinearMap
            (fderiv ℝ squareMap y) := by
  obtain ⟨e, hxe, hsub, hcov, he, hs⟩ := exists_branch_at V hx
  set p₀ : cover V := ⟨x, hx⟩
  set W : Set V := {w : V | (w : R3) ∈ e.target}
  set s : V → (bundle V hV).E := fun w => ((branchPoint e hcov p₀ w, 0) : cover V × ℝ)
  have hsm : ContMDiffOn (𝓡 3) totalModel ∞ s W :=
    (contMDiffOn_branchPoint e hcov hs p₀).prodMk contMDiffOn_const
  have hW : IsOpen W := e.open_target.preimage continuous_subtype_val
  have hpar : IsParallelSection (connection V hV) W s := by
    refine ⟨hW, hsm, fun w hw => ⟨Subtype.ext (squareMap_branchPoint e hcov he p₀ hw), fun v => ?_⟩⟩
    have h1 := (hasMFDerivAt_total_snd V (s w)).comp w
      ((hsm.contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y : V => (s y : cover V × ℝ).2) w (0 : R3 →L[ℝ] ℝ) :=
      hasMFDerivAt_const (0 : ℝ) w
    have h3 := congrArg (fun L : R3 →L[ℝ] ℝ => inlR (L v)) (h1.mfderiv.symm.trans h2.mfderiv)
    exact h3.trans (map_zero inlR)
  have hmem : squareMap x ∈ e.target := he ▸ e.map_source hxe
  have hbx : branchPoint e hcov p₀ (⟨squareMap x, hx.1⟩ : V) = ⟨x, hx⟩ :=
    Subtype.ext ((coe_branchPoint e hcov p₀ hmem).trans (by
      show e.symm (squareMap x) = x
      rw [← he]
      exact e.left_inv hxe))
  refine ⟨W, s, hpar, ⟨hx.1, hmem, congrArg (fun b => point V hV b 0) hbx⟩, ?_⟩
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  have hy' : y ∈ cover V := hcov hy
  have hyt : squareMap y ∈ e.target := he ▸ e.map_source hy
  rw [formInChartB_opens V _ _ hy'.1, fderiv_squareMap]
  have hb : branchPoint e hcov p₀ (⟨squareMap y, hy'.1⟩ : V) = ⟨y, hy'⟩ :=
    Subtype.ext ((coe_branchPoint e hcov p₀ hyt).trans (by
      show e.symm (squareMap y) = y
      rw [← he]
      exact e.left_inv hy))
  refine ContinuousAlternatingMap.ext fun v => ?_
  show pulled V hV η ((⟨y, hy'⟩ : cover V) : R3) v = fstR (η (s _) (squareDeriv y ∘ v))
  rw [pulled_apply]
  simp only [s, hb]
  rfl

theorem contDiffOn_pulled {k : ℕ} {η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection V hV) η) : ContDiffOn ℝ ∞ (pulled V hV η) (cover V) := by
  intro x hx
  obtain ⟨W, s, hs, ⟨hxV, hmem, -⟩, hev⟩ := exists_local_pullback V hV η hx
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ hev)
  have ho : IsOpen ((extChartAt (𝓡 3) (⟨squareMap x, hxV⟩ : V)).target ∩
      (extChartAt (𝓡 3) (⟨squareMap x, hxV⟩ : V)).symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm _).isOpen_inter_preimage
      (by rw [DeRham.extChartAt_opens_target]; exact V.isOpen) hs.1
  have hin : squareMap x ∈ (extChartAt (𝓡 3) (⟨squareMap x, hxV⟩ : V)).target ∩
      (extChartAt (𝓡 3) (⟨squareMap x, hxV⟩ : V)).symm ⁻¹' W := by
    refine ⟨by rw [DeRham.extChartAt_opens_target]; exact hxV, ?_⟩
    rw [Set.mem_preimage, show (extChartAt (𝓡 3) (⟨squareMap x, hxV⟩ : V)).symm (squareMap x) =
      ⟨squareMap x, hxV⟩ from Subtype.ext (DeRham.coe_extChartAt_opens_symm V _ hxV)]
    exact hmem
  have h := (hη.2 W s hs (⟨squareMap x, hxV⟩ : V)).contDiffAt (ho.mem_nhds hin)
  exact contDiffAt_pullback (β := fun u => fstR.compContinuousAlternatingMap
      (Manifold.formInChartB (𝓡 3) (⟨squareMap x, hxV⟩ : V) (sectionForm η s) u))
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R3 (ℝ × E₀) ℝ (Fin k) fstR
      ).contDiff.contDiffAt.comp _ h) contDiff_squareMap.contDiffAt

/-- The derivative of the form pulled to the cover is the pulled twisted derivative. -/
theorem extDeriv_pulled {k : ℕ} {η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)}
    {ζ : (bundle V hV).E → R3 [⋀^Fin (k + 1)]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection V hV) η) (hc : IsTwistedDeriv (connection V hV) η ζ) {x : R3}
    (hx : x ∈ cover V) : extDeriv (pulled V hV η) x = pulled V hV ζ x := by
  have hd := isTwistedDeriv_descended V hV (contDiffOn_pulled V hV hη)
  rw [descended_pulled V hV hη] at hd
  obtain ⟨W, s, hs, ⟨hxV, hmem, hsx⟩, -⟩ := exists_local_pullback V hV η hx
  -- through every point there is a parallel section, so the derivative is determined
  have h1 := (hd W s hs ⟨squareMap x, hxV⟩ hmem).trans (hc W s hs ⟨squareMap x, hxV⟩ hmem).symm
  rw [hsx] at h1
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h2 := congrArg (fun L : R3 [⋀^Fin (k + 1)]→L[ℝ] (ℝ × E₀) => fstR (L (squareDeriv x ∘ v))) h1
  refine Eq.trans ?_ (h2.trans (pulled_apply V hV ζ ⟨x, hx⟩ v).symm)
  show extDeriv (pulled V hV η) x v =
    extDeriv (pulled V hV η) x ((squareEquiv hx.2).symm ∘ (squareDeriv x ∘ v))
  congr 1
  funext i
  exact ((squareEquiv hx.2).symm_apply_apply (v i)).symm

theorem extDeriv_pulled_eq_zero {k : ℕ} {η : (bundle V hV).E → R3 [⋀^Fin k]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection V hV) η) (hc : IsTwistedDeriv (connection V hV) η 0) :
    ∀ x ∈ cover V, extDeriv (pulled V hV η) x = 0 := fun x hx => by
  refine (extDeriv_pulled V hV hη hc hx).trans (ContinuousAlternatingMap.ext fun v => ?_)
  exact (pulled_apply V hV 0 ⟨x, hx⟩ v).trans (map_zero fstR)

/-- Forms that agree on the cover give the same form with values in the adjoint bundle. -/
theorem descended_congr {k : ℕ} {β β' : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x ∈ cover V, β x = β' x) : descended V hV β = descended V hV β' :=
  funext fun p => by rw [descended, descended, h _ (p : Total V).1.2]

theorem descended_zero {k : ℕ} : descended V hV (0 : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) = 0 :=
  funext fun _ => ContinuousAlternatingMap.ext fun _ => map_zero inlR

/-- A closed form on the cover gives a closed form with values in the adjoint bundle. -/
theorem isTwistedDeriv_descended_zero {k : ℕ} {β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β (cover V)) (hc : ∀ x ∈ cover V, extDeriv β x = 0) :
    IsTwistedDeriv (connection V hV) (descended V hV β) 0 := by
  have h := isTwistedDeriv_descended V hV hβ
  rwa [descended_congr V hV (β' := 0) hc, descended_zero] at h

/-- On a connected open set a closed form of degree zero that the half turn changes into its
negative is zero. -/
theorem eq_zero_of_odd {U : Set R3} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hr : ∀ x ∈ U, halfTurn x ∈ U) {θ : R3 → R3 [⋀^Fin 0]→L[ℝ] ℝ} (hθ : ContDiffOn ℝ ∞ θ U)
    (hc : ∀ x ∈ U, extDeriv θ x = 0)
    (hodd : ∀ x ∈ U, ∀ v : Fin 0 → R3, θ (halfTurn x) (halfTurn ∘ v) = -θ x v) :
    ∀ x ∈ U, θ x = 0 := by
  have hd : ∀ x ∈ U, DifferentiableAt ℝ θ x := fun x hx =>
    (hθ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hf0 : U.EqOn (fderiv ℝ fun x => θ x ![]) 0 := fun x hx => by
    refine ContinuousLinearMap.ext fun u => ?_
    have h := congrArg (fun L : R3 [⋀^Fin 1]→L[ℝ] ℝ => L ![u]) (hc x hx)
    simp only [extDeriv_apply (hd x hx)] at h
    simpa [Subsingleton.elim (Fin.removeNth (0 : Fin 1) ![u]) ![]] using h
  intro x hx
  have h := hU.is_const_of_fderiv_eq_zero hconn (fun y hy =>
    ((ContinuousAlternatingMap.apply ℝ R3 ℝ ![]).differentiableAt.comp y
      (hd y hy)).differentiableWithinAt) hf0 (hr x hx) hx
  have ho := hodd x hx ![]
  rw [Subsingleton.elim (halfTurn ∘ (![] : Fin 0 → R3)) ![]] at ho
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Subsingleton.elim v ![]]
  exact self_eq_neg.1 (h.symm.trans ho)

/-- On a connected double cover a closed form of degree zero is zero. -/
theorem eq_zero_of_closed (hconn : IsPreconnected (cover V : Set R3))
    {η : (bundle V hV).E → R3 [⋀^Fin 0]→L[ℝ] (ℝ × E₀)} (hη : IsAdjointForm (connection V hV) η)
    (hc : IsTwistedDeriv (connection V hV) η 0) : η = 0 := by
  rw [← descended_pulled V hV hη, descended_congr V hV (β' := 0)
    (eq_zero_of_odd (cover V).isOpen hconn (fun x hx => halfTurn_mem_cover V hx)
      (contDiffOn_pulled V hV hη) (extDeriv_pulled_eq_zero V hV hη hc) (pulled_odd V hV hη)),
    descended_zero]

theorem extDeriv_sub {k : ℕ} {α β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ} {x : R3}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y => α y - β y) x = extDeriv α x - extDeriv β x := by
  have h := extDeriv_add hα (hβ.const_smul (-1 : ℝ))
  rw [extDeriv_smul] at h
  simpa [sub_eq_add_neg, Pi.add_def] using h

/-- On an open set preserved by the rotations a closed form of positive degree that the half turn
changes into its negative has a primitive of the same kind. -/
theorem exists_odd_primitive {k : ℕ} {U : Set R3} (hU : IsOpen U)
    (hrot : ∀ x ∈ U, ∀ t, turn t x ∈ U) {β : R3 → R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β U) (hc : ∀ x ∈ U, extDeriv β x = 0)
    (hodd : ∀ x ∈ U, ∀ v : Fin (k + 1) → R3, β (halfTurn x) (halfTurn ∘ v) = -β x v) :
    ∃ θ : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ θ U ∧ (∀ x ∈ U, extDeriv θ x = β x) ∧
      ∀ x, ∀ v : Fin k → R3, θ (halfTurn x) (halfTurn ∘ v) = -θ x v := by
  obtain ⟨θ, hθ, hdθ⟩ := exists_primitive_of_odd hU hrot hβ hc hodd
  have hr : ∀ x ∈ U, halfTurn x ∈ U := fun x hx => hrot x hx 1
  have hθ' : ∀ x ∈ U, ContDiffAt ℝ ∞ θ x := fun x hx => hθ.contDiffAt (hU.mem_nhds hx)
  have hτ : ∀ x ∈ U, ContDiffAt ℝ ∞
      (fun y => (θ (halfTurn y)).compContinuousLinearMap (fderiv ℝ halfTurn y)) x := fun x hx =>
    contDiffAt_pullback (hθ' _ (hr x hx)) halfTurn.contDiff.contDiffAt
  refine ⟨(2 : ℝ)⁻¹ • fun x => θ x - (θ (halfTurn x)).compContinuousLinearMap
    (fderiv ℝ halfTurn x), fun x hx => ?_, fun x hx => ?_, fun x v => ?_⟩
  · exact (((hθ' x hx).sub (hτ x hx)).const_smul (2 : ℝ)⁻¹).contDiffWithinAt
  · rw [extDeriv_smul, extDeriv_sub ((hθ' x hx).differentiableAt (by simp))
      ((hτ x hx).differentiableAt (by simp)), extDeriv_pullback
        ((hθ' _ (hr x hx)).differentiableAt (by simp)) halfTurn.contDiff.contDiffAt
        minSmoothness_two_le, hdθ _ hx, hdθ _ (hr x hx)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousLinearMap.fderiv, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, smul_eq_mul,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hodd _ hx v]
    ring
  · simp only [ContinuousLinearMap.fderiv, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul, halfTurn_halfTurn]
    rw [show halfTurn ∘ halfTurn ∘ v = v from funext fun i => halfTurn_halfTurn (v i)]
    ring

/-- On the cover the form that comes from a form on the cover is this form. -/
theorem pulled_descended {k : ℕ} (β : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ) {x : R3} (hx : x ∈ cover V) :
    pulled V hV (descended V hV β) x = β x := by
  refine ContinuousAlternatingMap.ext fun v => (pulled_apply V hV _ ⟨x, hx⟩ v).trans ?_
  show β x ((squareEquiv hx.2).symm ∘ (squareDeriv x ∘ v)) = β x v
  congr 1
  exact funext fun i => (squareEquiv hx.2).symm_apply_apply (v i)

/-- A primitive on the cover that the half turn changes into its negative gives a primitive. -/
theorem exists_twisted_primitive {k : ℕ}
    {η : (bundle V hV).E → R3 [⋀^Fin (k + 1)]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection V hV) η) {θ : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (cover V)) (hd : ∀ x ∈ cover V, extDeriv θ x = pulled V hV η x)
    (hodd : ∀ x ∈ cover V, ∀ v : Fin k → R3, θ (halfTurn x) (halfTurn ∘ v) = -θ x v) :
    ∃ ζ, IsAdjointForm (connection V hV) ζ ∧ IsTwistedDeriv (connection V hV) ζ η := by
  refine ⟨descended V hV θ, isAdjointForm_descended V hV hθ hodd, ?_⟩
  have h := isTwistedDeriv_descended V hV hθ
  rwa [descended_congr V hV hd, descended_pulled V hV hη] at h

/-- A connected double cover preserved by the rotations has an acyclic connection. -/
theorem isAcyclic_connection (hconn : IsPreconnected (cover V : Set R3))
    (hrot : ∀ x ∈ cover V, ∀ t, turn t x ∈ cover V) : IsAcyclic (connection V hV) := by
  refine ⟨fun η hη hc => eq_zero_of_closed V hV hconn hη hc, fun k η hη hc => ?_⟩
  obtain ⟨θ, hθ, hd, hodd⟩ := exists_odd_primitive (cover V).isOpen hrot
    (contDiffOn_pulled V hV hη) (extDeriv_pulled_eq_zero V hV hη hc) (pulled_odd V hV hη)
  exact exists_twisted_primitive V hV hη hθ hd fun x _ => hodd x

/-! ### The punctured and the twice punctured plane -/

theorem isPreconnected_planeCoord_compl {S : Set ℂ} (hS : S.Countable) :
    IsPreconnected {x : R3 | planeCoord x ∉ S} := by
  have h : IsPreconnected (Sᶜ ×ˢ (univ : Set ℝ)) := (hS.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected.prod
      isPreconnected_univ
  let F : ℂ × ℝ → R3 := fun q => q.1.re • axis 0 + q.1.im • axis 1 + q.2 • axis 2
  have hF : Continuous F := by fun_prop
  have hp : ∀ q, planeCoord (F q) = q.1 := fun q => by
    simp [planeCoord_apply, F, mul_comm Complex.I, Complex.re_add_im]
  convert h.image F hF.continuousOn using 1
  ext x
  refine ⟨fun hx => ⟨(planeCoord x, x 2), ⟨hx, trivial⟩, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [F, planeCoord_apply]
  · rintro ⟨q, hq, rfl⟩
    show planeCoord (F q) ∉ S
    rw [hp]
    exact hq.1

theorem coe_cover_punctured : (cover punctured : Set R3) = {x | planeCoord x ∉ ({0} : Set ℂ)} := by
  ext x
  refine ⟨fun hx => (planeCoord_ne_zero_iff x).2 hx.2, fun hx => ?_⟩
  refine ⟨(planeCoord_ne_zero_iff _).1 ?_, (planeCoord_ne_zero_iff x).1 hx⟩
  rw [← sq_planeCoord]
  exact pow_ne_zero 2 hx

theorem coe_cover_twicePunctured :
    (cover twicePunctured : Set R3) = {x | planeCoord x ∉ ({0, 1, -1} : Set ℂ)} := by
  ext x
  show (planeCoord (squareMap x) ≠ 0 ∧ planeCoord (squareMap x) ≠ 1) ∧ x ∈ offAxis ↔ _
  rw [← sq_planeCoord, ← planeCoord_ne_zero_iff]
  simp only [ne_eq, sq_eq_one_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, h⟩, h0⟩
    tauto
  · intro h
    exact ⟨⟨pow_ne_zero 2 (by tauto), by tauto⟩, by tauto⟩

theorem planeCoord_turn (t : ℝ) (x : R3) :
    planeCoord (turn t x) = Complex.exp ((Real.pi * t : ℝ) * Complex.I) * planeCoord x := by
  obtain ⟨a, b, -⟩ := turn_apply_coord t x
  rw [planeCoord_apply, planeCoord_apply, a, b, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast
  linear_combination -(Complex.sin (Real.pi * t) * x 1) * Complex.I_sq

theorem turn_mem_cover_punctured (x : R3) (hx : x ∈ cover punctured) (t : ℝ) :
    turn t x ∈ cover punctured := by
  rw [← SetLike.mem_coe, coe_cover_punctured] at hx ⊢
  simpa [planeCoord_turn] using hx

/-- The connection of the double cover of the complement of the axis is acyclic. -/
theorem isAcyclic_punctured : IsAcyclic (connection punctured punctured_subset) :=
  isAcyclic_connection punctured punctured_subset
    (coe_cover_punctured ▸ isPreconnected_planeCoord_compl (countable_singleton 0))
    turn_mem_cover_punctured

/-- Over the twice punctured plane a closed form of degree zero is zero. -/
theorem zero_of_closed_twicePunctured
    {η : (bundle twicePunctured twicePunctured_subset).E → R3 [⋀^Fin 0]→L[ℝ] (ℝ × E₀)}
    (hη : IsAdjointForm (connection twicePunctured twicePunctured_subset) η)
    (hc : IsTwistedDeriv (connection twicePunctured twicePunctured_subset) η 0) : η = 0 :=
  eq_zero_of_closed twicePunctured twicePunctured_subset
    (coe_cover_twicePunctured ▸ isPreconnected_planeCoord_compl
      (((countable_singleton (-1 : ℂ)).insert 1).insert 0)) hη hc

/-- `2 / (z² - 1)`. -/
def oddKernel (z : ℂ) : ℂ := 2 / (z ^ 2 - 1)

/-- The form `Im (2 dz / (z² - 1))`. -/
def oddForm (x : R3) : R3 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1)
    (Complex.imCLM.comp (oddKernel (planeCoord x) • planeCoord))

theorem oddForm_apply (x : R3) (v : Fin 1 → R3) :
    oddForm x v = (oddKernel (planeCoord x) * planeCoord (v 0)).im := by
  simp [oddForm]

theorem sq_sub_one_ne {x : R3} (hx : x ∈ cover twicePunctured) : planeCoord x ^ 2 - 1 ≠ 0 := by
  rw [sq_planeCoord]
  exact sub_ne_zero.2 hx.1.2

theorem contDiffOn_oddForm : ContDiffOn ℝ ∞ oddForm (cover twicePunctured) := by
  have hk : ContDiffOn ℝ ∞ (fun x => oddKernel (planeCoord x)) (cover twicePunctured) := by
    refine contDiffOn_const.mul (ContDiffOn.inv ?_ fun x hx => sq_sub_one_ne hx)
    exact ((planeCoord.contDiff.pow 2).sub contDiff_const).contDiffOn
  let L : (R3 →L[ℝ] ℝ) ≃L[ℝ] (R3 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
  exact L.contDiff.comp_contDiffOn
    (contDiffOn_const.clm_comp (hk.smul contDiffOn_const))

theorem extDeriv_oddForm {x : R3} (hx : x ∈ cover twicePunctured) : extDeriv oddForm x = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ, HasDerivAt oddKernel d (planeCoord x) := by
    have hden : DifferentiableAt ℂ (fun z : ℂ => z ^ 2 - 1) (planeCoord x) :=
      (differentiableAt_id.pow 2).sub (differentiableAt_const _)
    have h : DifferentiableAt ℂ oddKernel (planeCoord x) :=
      (differentiableAt_const (2 : ℂ)).div hden (sq_sub_one_ne hx)
    exact ⟨_, h.hasDerivAt⟩
  have hG := (hd.hasFDerivAt.restrictScalars ℝ).comp x planeCoord.hasFDerivAt
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_apply ((contDiffOn_oddForm.differentiableOn (by simp)).differentiableAt
    ((cover twicePunctured).isOpen.mem_nhds hx)), Fin.sum_univ_two]
  have hD : ∀ (w : Fin 1 → R3) (u : R3), fderiv ℝ (fun y => oddForm y w) x u =
      (d * planeCoord u * planeCoord (w 0)).im := fun w u => by
    have h : HasFDerivAt (fun y => oddForm y w) _ x :=
      (Complex.imCLM.hasFDerivAt.comp x (hG.mul_const (planeCoord (w 0)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => oddForm_apply y w)
    rw [h.fderiv]
    simp
    ring
  rw [hD, hD]
  simp [Fin.removeNth]
  ring

theorem oddForm_halfTurn (x : R3) (v : Fin 1 → R3) :
    oddForm (halfTurn x) (halfTurn ∘ v) = -oddForm x v := by
  rw [oddForm_apply, oddForm_apply, planeCoord_halfTurn, Function.comp_apply, planeCoord_halfTurn,
    oddKernel, oddKernel, neg_sq, mul_neg, Complex.neg_im]

/-- The loop of radius one half about the first puncture. -/
def puncturedLoop (t : ℝ) : R3 :=
  (1 + Real.cos t / 2) • axis 0 + (Real.sin t / 2) • axis 1

theorem planeCoord_puncturedLoop (t : ℝ) :
    planeCoord (puncturedLoop t) = 1 + Complex.exp (t * Complex.I) / 2 := by
  rw [planeCoord_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [puncturedLoop]
  ring

theorem puncturedLoop_mem (t : ℝ) : puncturedLoop t ∈ cover twicePunctured := by
  rw [← SetLike.mem_coe, coe_cover_twicePunctured]
  have hz := planeCoord_puncturedLoop t
  have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h | h) <;> rw [hz] at h
  · rw [show Complex.exp (t * Complex.I) = -2 by linear_combination 2 * h] at hn
    norm_num at hn
  · rw [show Complex.exp (t * Complex.I) = 0 by linear_combination 2 * h] at hn
    norm_num at hn
  · rw [show Complex.exp (t * Complex.I) = -4 by linear_combination 2 * h] at hn
    norm_num at hn

theorem hasDerivAt_puncturedLoop (t : ℝ) :
    HasDerivAt puncturedLoop ((-Real.sin t / 2) • axis 0 + (Real.cos t / 2) • axis 1) t :=
  ((((Real.hasDerivAt_cos t).div_const 2).const_add 1).smul_const (axis 0)).add
    (((Real.hasDerivAt_sin t).div_const 2).smul_const (axis 1))

theorem oddForm_puncturedLoop_pos (t : ℝ) :
    0 < oddForm (puncturedLoop t) ![(-Real.sin t / 2) • axis 0 + (Real.cos t / 2) • axis 1] := by
  set w := Complex.exp (t * Complex.I) with hw
  have hn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hv : planeCoord ((-Real.sin t / 2) • axis 0 + (Real.cos t / 2) • axis 1) =
      Complex.I * w / 2 := by
    rw [hw, planeCoord_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination -(Real.sin t : ℂ) / 2 * Complex.I_sq
  rw [oddForm_apply]
  show 0 < (oddKernel (planeCoord (puncturedLoop t)) * planeCoord _).im
  rw [Matrix.cons_val_fin_one, hv, planeCoord_puncturedLoop, ← hw, oddKernel]
  have hsq : ((1 + w / 2) ^ 2 - 1) = w * (2 + w / 2) / 2 := by ring
  have hre : 0 < (2 + w / 2).re := by
    have := Complex.abs_re_le_norm w
    rw [hn] at this
    simp
    linarith [(abs_le.1 this).1]
  have hq : (2 + w / 2) ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [hsq, show 2 / (w * (2 + w / 2) / 2) * (Complex.I * w / 2) =
    Complex.I * (2 / (2 + w / 2)) by field_simp]
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul, Complex.div_re]
  have := Complex.normSq_pos.2 hq
  simp at hre ⊢
  positivity

/-- Over the twice punctured plane the connection has a closed form of degree one that is not a
derivative, although closed forms of degree zero vanish. -/
theorem exists_closed_not_exact_twicePunctured :
    ∃ η : (bundle twicePunctured twicePunctured_subset).E → R3 [⋀^Fin 1]→L[ℝ] (ℝ × E₀),
      IsAdjointForm (connection twicePunctured twicePunctured_subset) η ∧
      IsTwistedDeriv (connection twicePunctured twicePunctured_subset) η 0 ∧
      ∀ ζ, IsAdjointForm (connection twicePunctured twicePunctured_subset) ζ →
        ¬ IsTwistedDeriv (connection twicePunctured twicePunctured_subset) ζ η := by
  refine ⟨descended _ _ oddForm, isAdjointForm_descended _ _ contDiffOn_oddForm
    fun x _ v => oddForm_halfTurn x v, isTwistedDeriv_descended_zero _ _ contDiffOn_oddForm
      fun _ hx => extDeriv_oddForm hx, fun ζ hζ hd => ?_⟩
  set f : R3 → ℝ := fun x => pulled _ _ ζ x ![]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u => f (puncturedLoop u))
      (oddForm (puncturedLoop t) ![(-Real.sin t / 2) • axis 0 + (Real.cos t / 2) • axis 1]) t := by
    intro t
    have hm := puncturedLoop_mem t
    have hdiff := ((contDiffOn_pulled _ _ hζ).differentiableOn (by simp)).differentiableAt
      ((cover twicePunctured).isOpen.mem_nhds hm)
    have hf := (ContinuousAlternatingMap.apply ℝ R3 ℝ (![] : Fin 0 → R3)).hasFDerivAt.comp _
      hdiff.hasFDerivAt
    refine (hf.comp_hasDerivAt t (hasDerivAt_puncturedLoop t)).congr_deriv ?_
    have h := congrArg (fun L : R3 [⋀^Fin 1]→L[ℝ] ℝ =>
        L ![(-Real.sin t / 2) • axis 0 + (Real.cos t / 2) • axis 1])
      ((extDeriv_pulled _ _ hζ hd hm).trans (pulled_descended _ _ oddForm hm))
    simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
    rw [← h]
    simp [Subsingleton.elim (Fin.removeNth (0 : Fin 1)
      ![(-Real.sin t / 2) • axis 0 + (Real.cos t / 2) • axis 1]) ![]]
  have hmono := strictMono_of_hasDerivAt_pos hderiv oddForm_puncturedLoop_pos
  have h := hmono (show (0 : ℝ) < 2 * Real.pi by positivity)
  simp [puncturedLoop] at h

/-- The connection of the double cover of the twice punctured plane, a line bundle with no closed
section, is not acyclic. -/
theorem not_isAcyclic_twicePunctured :
    ¬ IsAcyclic (connection twicePunctured twicePunctured_subset) := fun h => by
  obtain ⟨η, hη, hc, hne⟩ := exists_closed_not_exact_twicePunctured
  obtain ⟨ζ, hζ, hd⟩ := h.2 0 η hη hc
  exact hne ζ hζ hd

end Gauge.SquaringCover
