/-
The levels next to a saddle and the tubes in them.
-/
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.LevelMap
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.SaddleModel
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Steps

/-!
# The levels next to a saddle

A function is raised, or lowered, near a saddle by a bump.  In its zero set there is a tube about a
sphere around the saddle.

## Main definitions

* `FurtherTheorems.StableTheory.IsSaddle`: a function with a saddle in a chart.
* `FurtherTheorems.StableTheory.dent`: the bump.

## Main results

* `FurtherTheorems.StableTheory.IsSaddle.exists_tube`: the tube.
-/

open Set Function Metric Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The profile of the bump: `e` up to `R / 3` and `0` from `2 * R / 3`. -/
def profile (e R s : ℝ) : ℝ := e * Real.smoothTransition (2 - 3 * s / R)

section Profile

variable {e R s : ℝ}

theorem profile_eq (hR : 0 < R) (hs : 3 * s ≤ R) : profile e R s = e := by
  have h1 : 3 * s / R ≤ 1 := (div_le_one hR).2 hs
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem profile_eq_zero (hR : 0 < R) (hs : 2 * R ≤ 3 * s) : profile e R s = 0 := by
  have h1 : 2 ≤ 3 * s / R := (le_div_iff₀ hR).2 hs
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem profile_nonneg (he : 0 ≤ e) : 0 ≤ profile e R s :=
  mul_nonneg he (Real.smoothTransition.nonneg _)

theorem profile_le (he : 0 ≤ e) : profile e R s ≤ e :=
  mul_le_of_le_one_right he (Real.smoothTransition.le_one _)

theorem contDiff_profile (e R : ℝ) : ContDiff ℝ ∞ (profile e R) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const R)))

end Profile

variable {m p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

variable (m) in
/-- The function `f` has the form `‖y‖ ^ 2 - ‖x‖ ^ 2` in the chart `φ`, whose image contains the
ball of square radius `R`. -/
structure IsSaddle (f : X → ℝ) (φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))) (R : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < R
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡∂ (m + 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) ∞ φ φ.source
  /-- The inverse of the chart is smooth. -/
  contMDiffOn_symm : ContMDiffOn
    𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) (𝓡∂ (m + 1)) ∞ φ.symm
      φ.target
  /-- The image contains the ball. -/
  mem_target : ∀ w, sizeSq w < R → w ∈ φ.target
  /-- The function in the chart. -/
  apply_eq : ∀ x ∈ φ.source, f x = ‖(φ x).2‖ ^ 2 - ‖(φ x).1‖ ^ 2

/-- The bump of height `e` in a chart. -/
def dent (φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))) (e R : ℝ) : X → ℝ :=
  φ.source.indicator fun x => profile e R (sizeSq (φ x))

variable {f : X → ℝ} {φ : OpenPartialHomeomorph X
  (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))} {e R r : ℝ}

/-- The chart with the two components exchanged. -/
def flipChart (φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))) : OpenPartialHomeomorph X
      (EuclideanSpace ℝ (Fin (q + 1)) × EuclideanSpace ℝ (Fin (p + 1))) :=
  φ.transHomeomorph (Homeomorph.prodComm _ _)

/-- The bump does not change if the components are exchanged. -/
theorem dent_flipChart (x : X) : dent (flipChart φ) e R x = dent φ e R x :=
  congrArg (fun g => φ.source.indicator g x) (funext fun _ => congrArg (profile e R) (add_comm _ _))

/-- The bump in the chart. -/
theorem dent_symm {w : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))}
    (hw : w ∈ φ.target) : dent φ e R (φ.symm w) = profile e R (sizeSq w) := by
  rw [dent, indicator_of_mem (φ.map_target hw), φ.right_inv hw]

namespace IsSaddle

/-- The function in the chart. -/
theorem apply_symm (h : IsSaddle m f φ R)
    {w : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))} (hw : w ∈ φ.target) :
    f (φ.symm w) = ‖w.2‖ ^ 2 - ‖w.1‖ ^ 2 := by
  rw [h.apply_eq _ (φ.map_target hw), φ.right_inv hw]

theorem isLocalDiffeomorphAt_symm (h : IsSaddle m f φ R)
    {w : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))} (hw : w ∈ φ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))
      (𝓡∂ (m + 1)) ∞ φ.symm w :=
  Manifold.isLocalDiffeomorphAt_of_contMDiffOn (χ := φ.symm) h.contMDiffOn_symm h.contMDiffOn hw

/-- The points of the tube in the chart. -/
theorem tubePoint_mem (h : IsSaddle m f φ R) (he : 0 < e) (hr : 0 < r)
    (hR : 3 * (e + 2 * r ^ 2) ≤ R) (w : TubeModel p q) :
    3 * sizeSq (tubePoint e r (0, w)) ≤ R ∧ tubePoint e r (0, w) ∈ φ.target := by
  have h2 : sizeSq (tubePoint e r (0, w)) < e + 2 * r ^ 2 := by
    have h3 := norm_squeeze_lt hr w.2
    rw [sizeSq, norm_tubePoint_fst_sq (by simpa using he)]
    show e + 0 + ‖squeeze r w.2‖ ^ 2 + ‖squeeze r w.2‖ ^ 2 < _
    nlinarith [norm_nonneg (squeeze r w.2)]
  have h4 : 0 < e + 2 * r ^ 2 := by positivity
  exact ⟨by linarith, h.mem_target _ (by linarith)⟩

/-- **The tube.**  A level which is `-e` near the saddle contains a tube about a sphere. -/
theorem exists_tube [T2Space X] [IsManifold (𝓡∂ (m + 1)) ∞ X] (h : IsSaddle m f φ R)
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {L : ClosedOrientedManifold m}
    {β : ℝ × L.carrier → X} {η : ℝ} (hL : IsLevel o (fun x => f x + dent φ e R x) L β η)
    (he : 0 < e) (hr : 0 < r) (hR : 3 * (e + 2 * r ^ 2) ≤ R) :
    ∃ T : TubeModel p q → L.carrier,
      IsLocalDiffeomorph ((𝓡 p).prod (𝓡 (q + 1))) (𝓡 m) ∞ T ∧ Injective T ∧
        ∀ w, β (0, T w) = φ.symm (tubePoint e r (0, w)) := by
  have h1 := h.tubePoint_mem he hr hR
  have h5 : ∀ w : TubeModel p q, ∃ z, β (0, z) = φ.symm (tubePoint e r (0, w)) := fun w => by
    refine hL.range_incl.superset ?_
    show f (φ.symm (tubePoint e r (0, w))) + dent φ e R (φ.symm (tubePoint e r (0, w))) = 0
    rw [h.apply_symm (h1 w).2, dent_symm (h1 w).2, profile_eq h.pos (h1 w).1,
      norm_tubePoint_fst_sq (by simpa using he)]
    show ‖squeeze r w.2‖ ^ 2 - (e + 0 + ‖squeeze r w.2‖ ^ 2) + e = 0
    ring
  choose T hT using h5
  refine ⟨T, fun w => (hL.isLocalDiffeomorphAt_of_collar (B := fun s => φ.symm (tubePoint e r s))
    ?_ (Eventually.of_forall hT)).1, fun w w' hw => ?_, hT⟩
  · exact (isLocalDiffeomorphAt_tubePoint hr (by simpa using he)).comp _ _
      (h.isLocalDiffeomorphAt_symm (h1 w).2)
  · exact injective_tubePoint he hr (φ.symm.injOn (h1 w).2 (h1 w').2 (by rw [← hT, ← hT, hw]))

/-- The negative function has a saddle in the chart with the components exchanged. -/
theorem flip (h : IsSaddle m f φ R) : IsSaddle m (fun x => -f x) (flipChart φ) R where
  pos := h.pos
  contMDiffOn := (contDiff_snd.prodMk contDiff_fst).contMDiff.comp_contMDiffOn h.contMDiffOn
  contMDiffOn_symm := ContMDiffOn.comp (g := φ.symm) (t := φ.target) h.contMDiffOn_symm
    (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn fun _ hw => hw
  mem_target := fun w hw => h.mem_target (w.2, w.1) (by rwa [sizeSq, add_comm])
  apply_eq := fun x hx => by
    rw [h.apply_eq x hx, neg_sub]
    rfl

end IsSaddle

end FurtherTheorems.StableTheory
