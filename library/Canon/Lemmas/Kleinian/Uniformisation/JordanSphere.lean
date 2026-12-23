/-
Jordan curves of the Riemann sphere.
-/
import Canon.Lemmas.Hyperbolic.SphereAction
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Surface.Curve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Jordan curves of the Riemann sphere

Every Jordan curve of the sphere is the image of the completed real line under a homeomorphism of
the sphere.  So its complement consists of two simply connected open sets, each with the whole
curve as frontier, and these are the only open connected sets avoiding the curve whose frontier
lies in the curve.

## Main definitions

* `Kleinian.Uniformisation.realCircle`, `closedUpper`: the completed real line and closed upper
  half-plane in the sphere.
* `Kleinian.Uniformisation.sphereMoebius`: a Möbius transformation as a homeomorphism.
* `Kleinian.Uniformisation.cayley`, `inversionAt`: the Cayley transformation and the inversions.

## Main statements

* `Kleinian.Uniformisation.exists_homeomorph_realCircle`: the Schoenflies theorem on the sphere.
* `Kleinian.Uniformisation.exists_jordan_pair`: Jordan separation on the sphere.
* `Kleinian.Uniformisation.frontier_eq_of_frontier_subset`: a connected open set bounded by a
  piece of a Jordan curve is bounded by all of it, and leaves some point of the plane outside.
-/

open Set Metric Topology Complex
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Uniformisation

/-- The real line completed by the point at infinity. -/
def realCircle : Set (OnePoint ℂ) :=
  insert ∞ ((↑) '' {z : ℂ | z.im = 0})

/-- The closed upper half-plane completed by the point at infinity. -/
def closedUpper : Set (OnePoint ℂ) :=
  insert ∞ ((↑) '' {z : ℂ | 0 ≤ z.im})

/-- A finite point lies on the completed real line exactly when it is real. -/
@[simp]
theorem coe_mem_realCircle {z : ℂ} : (z : OnePoint ℂ) ∈ realCircle ↔ z.im = 0 := by
  simp [realCircle]

/-- A finite point lies in the completed closed upper half-plane exactly when its imaginary part
is not negative. -/
@[simp]
theorem coe_mem_closedUpper {z : ℂ} : (z : OnePoint ℂ) ∈ closedUpper ↔ 0 ≤ z.im := by
  simp [closedUpper]

/-- The point at infinity lies on the completed real line. -/
theorem infty_mem_realCircle : (∞ : OnePoint ℂ) ∈ realCircle :=
  mem_insert _ _

/-- The point at infinity lies in the completed closed upper half-plane. -/
theorem infty_mem_closedUpper : (∞ : OnePoint ℂ) ∈ closedUpper :=
  mem_insert _ _

/-- The completed closed upper half-plane is compact. -/
theorem isCompact_closedUpper : IsCompact closedUpper := by
  refine IsClosed.isCompact (isOpen_compl_iff.1 ?_)
  have h : closedUpperᶜ = ((↑) '' {z : ℂ | z.im < 0} : Set (OnePoint ℂ)) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [closedUpper]
    | coe z => simp
  rw [h]
  exact OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_im continuous_const)

/-- The closure in the sphere of the upper half-plane is the completed closed half-plane. -/
theorem closure_coe_upper :
    closure ((↑) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ)) = closedUpper := by
  refine Subset.antisymm (closure_minimal ?_ isCompact_closedUpper.isClosed) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact coe_mem_closedUpper.2 (le_of_lt (a := (0 : ℝ)) (b := z.im) hz)
  · intro x hx
    induction x using OnePoint.rec with
    | infty =>
      have hlim : Filter.Tendsto (fun t : ℝ => (t : ℂ) * I) Filter.atTop (Filter.cocompact ℂ) := by
        rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simpa using Filter.tendsto_abs_atTop_atTop
      refine mem_closure_of_tendsto (f := fun t : ℝ => ((t * I : ℂ) : OnePoint ℂ))
        (b := Filter.atTop) ?_ ?_
      · refine (OnePoint.tendsto_coe_infty.comp ?_)
        rwa [Filter.coclosedCompact_eq_cocompact]
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        exact ⟨_, by simpa using ht, rfl⟩
    | coe z =>
      refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
      rw [closure_setOfPred_lt_im]
      exact coe_mem_closedUpper.1 hx

/-- A Möbius transformation as a homeomorphism of the sphere. -/
def sphereMoebius (g : GL (Fin 2) ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x
  continuous_toFun := OnePoint.continuous_gl_smul g
  continuous_invFun := OnePoint.continuous_gl_smul g⁻¹

/-- The homeomorphism of a Möbius transformation is its action. -/
theorem sphereMoebius_apply (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) :
    sphereMoebius g x = g • x :=
  rfl

/-- The Cayley transformation `z ↦ (z - i) / (z + i)`. -/
def cayley : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -I; 1, I]
    (by simp [Matrix.det_fin_two, Complex.ext_iff])

/-- The Cayley transformation at a finite point. -/
theorem cayley_smul_coe (z : ℂ) :
    cayley • (z : OnePoint ℂ) =
      if z + I = 0 then ∞ else (((z - I) / (z + I) : ℂ) : OnePoint ℂ) := by
  simp [OnePoint.smul_some_eq_ite, cayley, Matrix.GeneralLinearGroup.mkOfDetNeZero, sub_eq_add_neg]

/-- The Cayley transformation carries the completed real line onto the unit circle. -/
theorem image_cayley_realCircle :
    sphereMoebius cayley '' realCircle = ((↑) '' sphere (0 : ℂ) 1 : Set (OnePoint ℂ)) := by
  have key : ∀ x, cayley • x ∈ ((↑) '' sphere (0 : ℂ) 1 : Set (OnePoint ℂ)) ↔ x ∈ realCircle := by
    intro x
    induction x using OnePoint.rec with
    | infty =>
      simp [OnePoint.smul_infty_eq_ite, cayley, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        infty_mem_realCircle]
    | coe z =>
      rw [cayley_smul_coe, coe_mem_realCircle]
      split_ifs with h
      · have : z.im = -1 := by
          have := congrArg Complex.im h
          simp at this
          linarith
        simp [this]
      · have hn : ‖z + I‖ ≠ 0 := norm_ne_zero_iff.2 h
        rw [OnePoint.coe_injective.mem_set_image, mem_sphere_zero_iff_norm, norm_div,
          div_eq_one_iff_eq hn, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        constructor <;> intro e <;> nlinarith
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · intro hy
    exact ⟨cayley⁻¹ • y, (key _).1 (by rwa [smul_inv_smul]), smul_inv_smul cayley y⟩

/-- The Cayley transformation carries the upper half-plane onto the unit disc. -/
theorem image_cayley_upper :
    sphereMoebius cayley '' ((↑) '' {z : ℂ | 0 < z.im}) =
      ((↑) '' ball (0 : ℂ) 1 : Set (OnePoint ℂ)) := by
  have key : ∀ x, cayley • x ∈ ((↑) '' ball (0 : ℂ) 1 : Set (OnePoint ℂ)) ↔
      x ∈ ((↑) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ)) := by
    intro x
    induction x using OnePoint.rec with
    | infty =>
      simp [OnePoint.smul_infty_eq_ite, cayley, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    | coe z =>
      rw [cayley_smul_coe]
      split_ifs with h
      · have : z.im = -1 := by
          have := congrArg Complex.im h
          simp at this
          linarith
        simp [this]
      · rw [OnePoint.coe_injective.mem_set_image, OnePoint.coe_injective.mem_set_image,
          mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h),
          ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        constructor <;> intro e <;> nlinarith
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · intro hy
    exact ⟨cayley⁻¹ • y, (key _).1 (by rwa [smul_inv_smul]), smul_inv_smul cayley y⟩

/-- The Cayley transformation carries the completed closed upper half-plane onto the closed
disc. -/
theorem image_cayley_closedUpper :
    sphereMoebius cayley '' closedUpper =
      ((↑) '' closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)) := by
  rw [← closure_coe_upper, Homeomorph.image_closure, image_cayley_upper]
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall 0 1).image OnePoint.continuous_coe).isClosed) ?_
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact image_closure_subset_closure_image OnePoint.continuous_coe

/-- The inversion `z ↦ 1 / (z - e)` of the sphere. -/
def inversionAt (e : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  sphereMoebius (Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -e] (by simp))

/-- The inversion carries its centre to infinity. -/
theorem inversionAt_self (e : ℂ) : inversionAt e e = ∞ := by
  simp [inversionAt, sphereMoebius_apply, OnePoint.smul_some_eq_ite,
    Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- The inversion at a finite point other than its centre. -/
theorem inversionAt_coe {e z : ℂ} (h : z ≠ e) :
    inversionAt e z = (((z - e)⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [inversionAt, sphereMoebius_apply, OnePoint.smul_some_eq_ite, ← sub_eq_add_neg,
    sub_eq_zero, h, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- No continuous real function on the circle is injective. -/
theorem not_injective_circle_real {f : Circle → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro hinj
  set g : ℝ → ℝ := fun t => f (Circle.exp t) - f (Circle.exp (t + Real.pi))
  have hg : Continuous g :=
    (hf.comp Circle.exp.continuous).sub
      (hf.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const)))
  have hπ : g Real.pi = -g 0 := by
    simp only [g, zero_add]
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi, Circle.exp_zero]
    ring
  obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ g '' uIcc 0 Real.pi :=
    intermediate_value_uIcc hg.continuousOn (by
      rcases le_total (g 0) 0 with h | h <;> simp [hπ, h])
  have h := hinj (sub_eq_zero.1 ht)
  rw [Circle.exp_add] at h
  exact Circle.exp_pi_ne_one (mul_eq_left.1 h.symm)

/-- Some point of the plane lies off a Jordan curve of the sphere. -/
theorem exists_coe_notMem_range {γ : Circle → OnePoint ℂ} (hγ : IsEmbedding γ) :
    ∃ e : ℂ, (e : OnePoint ℂ) ∉ range γ := by
  by_contra! hcon
  have hclosed : IsClosed (range γ) := (isCompact_range hγ.continuous).isClosed
  have hsurj : Function.Surjective γ := by
    rw [← range_eq_univ, ← hclosed.closure_eq]
    exact eq_univ_of_univ_subset fun x _ =>
      closure_mono (by rintro _ ⟨z, rfl⟩; exact hcon z) (OnePoint.denseRange_coe x)
  let h : Circle ≃ₜ OnePoint ℂ := hγ.toHomeomorphOfSurjective hsurj
  set a : Circle := h.symm ∞
  set p : Circle → Circle := fun v => Circle.exp Real.pi * a⁻¹ * h.symm ((v : ℂ) : OnePoint ℂ)
  have hp : Continuous p := continuous_const.mul
    (h.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val))
  have hpi : Function.Injective p := fun u v e =>
    Subtype.ext (OnePoint.coe_injective (h.symm.injective (mul_left_cancel e)))
  have hne : ∀ v, p v ≠ Circle.exp Real.pi := fun v e => by
    refine OnePoint.coe_ne_infty (v : ℂ) (h.symm.injective ?_)
    have e' : a⁻¹ * h.symm ((v : ℂ) : OnePoint ℂ) = 1 := by
      simpa [p, mul_assoc] using e
    simpa [a] using (inv_mul_eq_one.1 e').symm
  have hslit : ∀ v, (p v : ℂ) ∈ slitPlane := fun v => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => hne v (Circle.injective_arg ?_), Circle.coe_ne_zero _⟩
    simp [harg]
  exact not_injective_circle_real
    (f := fun v => Complex.arg (p v))
    (continuous_iff_continuousAt.2 fun v =>
      ContinuousAt.comp (f := fun u => (p u : ℂ)) (Complex.continuousAt_arg (hslit v))
        (continuous_subtype_val.comp hp).continuousAt)
    (Circle.injective_arg.comp hpi)

/-- **The Schoenflies theorem on the sphere**: a Jordan curve is the image of the completed real
line under a homeomorphism of the sphere. -/
theorem exists_homeomorph_realCircle {J : Set (OnePoint ℂ)}
    (hJ : Surface.IsSimpleClosedCurve J) :
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ, H '' realCircle = J := by
  obtain ⟨γ, hγ, rfl⟩ := hJ
  obtain ⟨e, he⟩ := exists_coe_notMem_range hγ
  let T := inversionAt e
  have hT : T e = ∞ := inversionAt_self e
  have hfin : ∀ u, ∃ z : ℂ, (z : OnePoint ℂ) = T (γ u) := fun u =>
    OnePoint.ne_infty_iff_exists.1 fun h => he ⟨u, T.injective (h.trans hT.symm)⟩
  choose c hc using hfin
  have hcc : Continuous c := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (T.continuous.comp hγ.continuous).congr fun u => (hc u).symm
  have hci : Function.Injective c := fun u v h =>
    hγ.injective (T.injective (by rw [← hc u, ← hc v, h]))
  obtain ⟨Ψ, hΨ⟩ := Jordan.IsJordanCurve.exists_homeomorph_image_eq_sphere ⟨c, hcc, hci, rfl⟩
  refine ⟨(sphereMoebius cayley).trans (Ψ.onePointCongr.symm.trans T.symm), ?_⟩
  change (T.symm ∘ Ψ.onePointCongr.symm ∘ sphereMoebius cayley) '' realCircle = _
  rw [image_comp, image_comp, image_cayley_realCircle, ← hΨ, Homeomorph.image_symm,
    Homeomorph.image_symm]
  ext x
  simp only [mem_preimage, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, h⟩
    refine ⟨u, T.injective ?_⟩
    rw [← hc u]
    exact Ψ.onePointCongr.injective h
  · rintro ⟨u, rfl⟩
    exact ⟨Ψ (c u), ⟨c u, ⟨u, rfl⟩, rfl⟩, by rw [← hc u]; rfl⟩

/-- The upper half-plane as a subset of the sphere is simply connected. -/
theorem isSimplyConnected_coe_upper :
    IsSimplyConnected ((↑) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ)) := by
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image]
  have := (convex_halfSpace_im_gt 0).contractibleSpace ⟨I, by simp⟩
  exact SimplyConnectedSpace.ofContractible _

/-- The frontier of the upper half-plane in the sphere is the completed real line. -/
theorem frontier_coe_upper :
    frontier ((↑) '' {z : ℂ | 0 < z.im} : Set (OnePoint ℂ)) = realCircle := by
  rw [(OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const continuous_im)).frontier_eq,
    closure_coe_upper]
  ext x
  induction x using OnePoint.rec with
  | infty => simp [infty_mem_realCircle, infty_mem_closedUpper]
  | coe z => simp [le_antisymm_iff, and_comm]

/-- **Jordan separation on the sphere**: the complement of a Jordan curve consists of two disjoint
simply connected open sets, and the curve is the frontier of each. -/
theorem exists_jordan_pair {J : Set (OnePoint ℂ)} (hJ : Surface.IsSimpleClosedCurve J) :
    ∃ U V : Set (OnePoint ℂ), IsOpen U ∧ IsOpen V ∧ IsSimplyConnected U ∧ IsSimplyConnected V ∧
      Disjoint U V ∧ U ∪ V = Jᶜ ∧ frontier U = J ∧ frontier V = J := by
  obtain ⟨H, rfl⟩ := exists_homeomorph_realCircle hJ
  let N : OnePoint ℂ ≃ₜ OnePoint ℂ := (Homeomorph.neg ℂ).onePointCongr
  set P : Set (OnePoint ℂ) := (↑) '' {z : ℂ | 0 < z.im} with hP
  have hPo : IsOpen P := OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const continuous_im)
  have hN : ∀ z : ℂ, N z = ((-z : ℂ) : OnePoint ℂ) := fun z => rfl
  have hNM : N '' P = ((↑) '' {z : ℂ | z.im < 0} : Set (OnePoint ℂ)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨-z, by simpa using hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨-z, by simpa using hz, rfl⟩, by rw [hN, neg_neg]⟩
  have hNrc : N '' realCircle = realCircle := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    induction x using OnePoint.rec with
    | infty => exact iff_of_true infty_mem_realCircle infty_mem_realCircle
    | coe z =>
      show ((-z : ℂ) : OnePoint ℂ) ∈ realCircle ↔ _
      simp
  refine ⟨H '' P, H '' (N '' P), H.isOpenMap _ hPo, H.isOpenMap _ (N.isOpenMap _ hPo), ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa [hP] using isSimplyConnected_coe_upper
  · simpa [hP] using isSimplyConnected_coe_upper
  · refine disjoint_image_of_injective H.injective ?_
    rw [hNM, hP, disjoint_image_iff OnePoint.coe_injective]
    exact disjoint_left.2 fun z hz hz' => lt_asymm (show (0 : ℝ) < z.im from hz) hz'
  · rw [← image_union, ← H.image_compl, hNM, hP, ← image_union]
    congr 1
    ext x
    induction x using OnePoint.rec with
    | infty => simp [infty_mem_realCircle]
    | coe z => simp [lt_or_lt_iff_ne, eq_comm]
  · rw [← H.image_frontier, frontier_coe_upper]
  · rw [← H.image_frontier, ← N.image_frontier, frontier_coe_upper, hNrc]

/-- A preconnected set that meets an open set and avoids its frontier lies in it. -/
theorem subset_of_isPreconnected {X : Type*} [TopologicalSpace X] {W S : Set X} (hW : IsOpen W)
    (hS : IsPreconnected S) (hne : (S ∩ W).Nonempty) (hd : Disjoint S (frontier W)) : S ⊆ W := by
  refine hS.subset_left_of_subset_union hW isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) hne
  by_cases hx' : x ∈ closure W
  · refine Or.inl ?_
    by_contra h
    exact hd.notMem_of_mem_left hx ⟨hx', fun h' => h (interior_subset h')⟩
  · exact Or.inr hx'

/-- An open connected set of the sphere off a Jordan curve, with frontier in the curve, has the
whole curve as frontier and misses a point of the plane off the curve. -/
theorem frontier_eq_of_frontier_subset {J W : Set (OnePoint ℂ)}
    (hJ : Surface.IsSimpleClosedCurve J) (hWo : IsOpen W) (hWc : IsConnected W)
    (hd : Disjoint W J) (hfr : frontier W ⊆ J) :
    frontier W = J ∧ IsSimplyConnected W ∧
      ∃ e : ℂ, (e : OnePoint ℂ) ∉ J ∧ (e : OnePoint ℂ) ∉ closure W := by
  obtain ⟨U, V, hU, hV, hUs, hVs, hUV, hcov, hfU, hfV⟩ := exists_jordan_pair hJ
  have hsub : W ⊆ U ∪ V := by
    rw [hcov]
    exact hd.subset_compl_right
  wlog hWU : W ⊆ U generalizing U V
  · have hWV : W ⊆ V := (isPreconnected_iff_subset_of_disjoint.1 hWc.isPreconnected U V hU hV hsub
      (by rw [hUV.inter_eq, inter_empty])).resolve_left hWU
    exact this V U hV hU hVs hUs hUV.symm (by rw [union_comm, hcov]) hfV hfU
      (by rwa [union_comm]) hWV
  have hUW : U ⊆ W := by
    refine subset_of_isPreconnected hWo hUs.isPathConnected.isConnected.isPreconnected
      (hWc.nonempty.mono fun x hx => ⟨hWU hx, hx⟩) (disjoint_left.2 fun x hx hx' => ?_)
    exact (hcov ▸ subset_union_left : U ⊆ Jᶜ) hx (hfr hx')
  obtain rfl : W = U := hWU.antisymm hUW
  obtain ⟨x, hxV⟩ := hVs.nonempty
  obtain ⟨e, he⟩ := OnePoint.denseRange_coe.exists_mem_open hV ⟨x, hxV⟩
  refine ⟨hfU, hUs, e, (hcov ▸ subset_union_right : V ⊆ Jᶜ) he, fun h => ?_⟩
  exact (hUV.closure_left hV).notMem_of_mem_left h he

end Kleinian.Uniformisation
