/-
The tubes of a lifted exterior: closedness, local inverses and functions glued from them.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Setting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The tubes of a lifted exterior

The tubes are open embeddings, and the closed tubes of a radius below two form a closed set.  So a
function given in the coordinates of every tube and by a formula away from the cores is smooth as
soon as the two agree on the collars.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.tubes`
* `FloerLinks.GrigsbyNi.LiftedExterior.glue`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.isClosed_tubes`
* `FloerLinks.GrigsbyNi.LiftedExterior.contDiff_glue`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {E : Type*}

/-- Whole turns of a tube. -/
theorem tube_add_int (j : ℤ) : ∀ i s w, X.tube i (s + j, w) =
    ((X.tube ((X.next ^ j) i) (s, w)).1, (X.tube ((X.next ^ j) i) (s, w)).2 + j) := by
  induction j with
  | zero => intro i s w; simp
  | succ j ih =>
    intro i s w
    have hσ : (X.next ^ ((j : ℤ) + 1)) i = (X.next ^ (j : ℤ)) (X.next i) := by
      rw [zpow_add_one]; rfl
    rw [show s + (((j : ℤ) + 1 : ℤ) : ℝ) = s + ((j : ℤ) : ℝ) + 1 by push_cast; ring,
      X.tube_add_one, ih, hσ]
    exact Prod.ext rfl (by push_cast; ring)
  | pred j ih =>
    intro i s w
    have hσ : (X.next ^ (-(j : ℤ) - 1)) i = (X.next ^ (-(j : ℤ))) (X.next.symm i) := by
      rw [zpow_sub_one]; rfl
    have h := X.tube_add_one (X.next.symm i) (s + ((-(j : ℤ) - 1 : ℤ) : ℝ)) w
    rw [Equiv.apply_symm_apply, show s + ((-(j : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(j : ℤ) : ℤ) : ℝ)
      by push_cast; ring, ih (X.next.symm i) s] at h
    rw [hσ]
    refine Prod.ext (congrArg Prod.fst h).symm ?_
    have h2 := congrArg Prod.snd h
    simp only at h2 ⊢
    push_cast at h2 ⊢
    linarith

/-- The closed tubes of radius `r`. -/
def tubes (r : ℝ) : Set (ℂ × ℝ) := ⋃ i, X.tube i '' {q | ‖q.2‖ ≤ r}

/-- The closed tubes are closed. -/
theorem isClosed_tubes (r : ℝ) : IsClosed (X.tubes r) := by
  set K : Set (ℂ × ℝ) := ⋃ i, X.tube i '' (Icc (0 : ℝ) 1 ×ˢ closedBall 0 r)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    ((isCompact_Icc.prod (isCompact_closedBall _ _))).image (X.contDiff_tube i).continuous
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  have heq : X.tubes r = ⋃ j : ℤ, (fun p : ℂ × ℝ => (p.1, p.2 + j)) '' K := by
    ext p
    simp only [tubes, K, mem_iUnion, mem_image, mem_ofPred_eq, mem_prod, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨i, ⟨s, w⟩, hw, rfl⟩
      refine ⟨⌊s⌋, _, ⟨(X.next ^ ⌊s⌋) i, (Int.fract s, w),
        ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hw⟩, rfl⟩, ?_⟩
      conv_rhs => rw [← Int.fract_add_floor s, X.tube_add_int]
    · rintro ⟨j, _, ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
      refine ⟨(X.next ^ j).symm i, (s + j, w), hw, ?_⟩
      rw [X.tube_add_int, Equiv.apply_symm_apply]
  rw [heq]
  refine LocallyFinite.isClosed_iUnion (fun p => ?_) fun j =>
    (hK.image (continuous_fst.prodMk (continuous_snd.add continuous_const))).isClosed
  refine ⟨{q | |q.2 - p.2| < 1}, (isOpen_lt ((continuous_snd.sub continuous_const).abs)
    continuous_const).mem_nhds (show |p.2 - p.2| < 1 by norm_num), ?_⟩
  refine (finite_Icc ⌊p.2 - 1 - b⌋ ⌈p.2 + 1 + b⌉).subset ?_
  rintro j ⟨_, ⟨q, hq, rfl⟩, hqp : |q.2 + j - p.2| < 1⟩
  have h1 := abs_lt.1 hqp
  have h2 := abs_le.1 (hb q hq)
  exact ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩

/-- The cores are missed by the closed cylinder's points outside the open tubes. -/
theorem liftedSide_subset_domain : X.liftedSide ⊆ X.domain := fun p hp =>
  ⟨hp.1.trans_lt X.radius_lt_one, fun i s => hp.2 i (s, 0) (by simp)⟩

/-- The domain of the covering map is open. -/
theorem isOpen_domain : IsOpen X.domain := by
  have h : X.domain = {p : ℂ × ℝ | ‖p.1‖ < 1} ∩ (X.tubes 0)ᶜ := by
    ext p
    refine and_congr_right fun _ => ?_
    simp only [tubes, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, norm_le_zero_iff]
    refine ⟨fun h ⟨i, ⟨s, v⟩, hv, he⟩ => h i s ?_, fun h i s he => h ⟨i, (s, 0), rfl, he⟩⟩
    simp only at hv
    rwa [hv] at he
  rw [h]
  exact (isOpen_lt continuous_fst.norm continuous_const).inter (X.isClosed_tubes 0).isOpen_compl

/-- In a tube off the core the covering map is meaningful. -/
theorem tube_mem_domain (i : Fin n) {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) (h0 : q.2 ≠ 0) :
    X.tube i q ∈ X.domain :=
  ⟨(X.norm_tube_lt i q hq).trans X.radius_lt_one, fun j s he =>
    h0 (by rw [← (X.tube_injective j i (s, 0) q (by simp) hq he).2])⟩

/-- A tube is a local diffeomorphism. -/
theorem exists_hasStrictFDerivAt_tube (i : Fin n) {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    ∃ L : (ℝ × ℂ) ≃L[ℝ] ℂ × ℝ, HasStrictFDerivAt (X.tube i) (L : (ℝ × ℂ) →L[ℝ] ℂ × ℝ) q := by
  set P := (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ)
  set D := fderiv ℝ (X.tube i) q
  have hu : IsUnit ((D.comp (P : ℂ × ℝ →L[ℝ] ℝ × ℂ)).det) := (X.det_tube_pos i q hq).ne'.isUnit
  set M := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
    (D.comp (P : ℂ × ℝ →L[ℝ] ℝ × ℂ)) hu.ne_zero
  refine ⟨P.symm.trans M, ?_⟩
  have h := (X.contDiff_tube i).contDiffAt.hasStrictFDerivAt (x := q) (by simp)
  refine h.congr_fderiv ?_
  ext v <;> simp [M, P, D]

open scoped Classical in
/-- The function that is `g i` in the tube `i` and `f` outside the tubes. -/
def glue (g : Fin n → ℝ × ℂ → E) (f : ℂ × ℝ → E) (p : ℂ × ℝ) : E :=
  if h : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ X.tube i q = p then g h.choose h.choose_spec.choose
  else f p

/-- A glued function in a tube. -/
theorem glue_tube (g : Fin n → ℝ × ℂ → E) (f : ℂ × ℝ → E) (i : Fin n) {q : ℝ × ℂ}
    (hq : ‖q.2‖ < 2) : X.glue g f (X.tube i q) = g i q := by
  have h : ∃ j, ∃ q' : ℝ × ℂ, ‖q'.2‖ < 2 ∧ X.tube j q' = X.tube i q := ⟨i, q, hq, rfl⟩
  rw [glue, dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  obtain ⟨h1, h2⟩ := X.tube_injective _ _ _ _ hq' hq he
  exact congr (congrArg g h1) h2

/-- A glued function where the two parts agree. -/
theorem glue_eq (g : Fin n → ℝ × ℂ → E) (f : ℂ × ℝ → E) {p : ℂ × ℝ}
    (h : ∀ i (q : ℝ × ℂ), ‖q.2‖ < 2 → X.tube i q = p → g i q = f p) : X.glue g f p = f p := by
  by_cases he : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ X.tube i q = p
  · obtain ⟨i, q, hq, rfl⟩ := he
    rw [X.glue_tube g f i hq, h i q hq rfl]
  · rw [glue, dif_neg he]

/-- A function glued from smooth parts that agree outside the tubes of radius `r` is smooth. -/
theorem contDiff_glue [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Fin n → ℝ × ℂ → E}
    {f : ℂ × ℝ → E} {r : ℝ} (hr : r < 2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) {q | ‖q.2‖ < 2})
    (hf : ∀ p, p ∉ X.tubes r → ContDiffAt ℝ ∞ f p)
    (hfg : ∀ i (q : ℝ × ℂ), r < ‖q.2‖ → ‖q.2‖ < 2 → g i q = f (X.tube i q)) :
    ContDiff ℝ ∞ (X.glue g f) := contDiff_iff_contDiffAt.2 fun p => by
  by_cases hp : p ∈ X.tubes r
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    have hq2 : ‖q.2‖ < 2 := lt_of_le_of_lt hq hr
    obtain ⟨L, hL⟩ := X.exists_hasStrictFDerivAt_tube i hq2
    have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < 2} :=
      isOpen_lt continuous_snd.norm continuous_const
    set e := (X.contDiff_tube i).contDiffAt (x := q)
    have hinv : ContDiffAt ℝ ∞ (e.localInverse hL.hasFDerivAt (by simp)) (X.tube i q) :=
      e.to_localInverse hL.hasFDerivAt (by simp)
    have hval := e.localInverse_apply_image hL.hasFDerivAt (by simp)
    refine ContDiffAt.congr_of_eventuallyEq
      (f := fun y => g i (e.localInverse hL.hasFDerivAt (by simp) y)) ?_ ?_
    · refine ContDiffAt.comp (X.tube i q) ?_ hinv
      rw [hval]
      exact (hg i).contDiffAt (hopen.mem_nhds hq2)
    · filter_upwards [(e.hasStrictFDerivAt' hL.hasFDerivAt (by simp)).eventually_right_inverse,
        hinv.continuousAt.preimage_mem_nhds (hval.symm ▸ hopen.mem_nhds hq2)] with y hy hy2
      exact (congrArg (X.glue g f) hy).symm.trans (X.glue_tube g f i hy2)
  · refine (hf p hp).congr_of_eventuallyEq ?_
    filter_upwards [(X.isClosed_tubes r).isOpen_compl.mem_nhds hp] with y hy
    exact X.glue_eq g f fun i q hq he => he ▸ hfg i q (lt_of_not_ge fun hle =>
      hy (mem_iUnion.2 ⟨i, q, hle, he⟩)) hq

/-- A glued function follows a raise by one as its parts do. -/
theorem glue_add_one (g : Fin n → ℝ × ℂ → E) (f : ℂ × ℝ → E) (T : E → E)
    (hg : ∀ i s w, ‖w‖ < 2 → g i (s + 1, w) = T (g (X.next i) (s, w)))
    (hf : ∀ p : ℂ × ℝ, f (p.1, p.2 + 1) = T (f p)) (p : ℂ × ℝ) :
    X.glue g f (p.1, p.2 + 1) = T (X.glue g f p) := by
  by_cases h : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ X.tube i q = p
  · obtain ⟨i, ⟨s, w⟩, hq, rfl⟩ := h
    obtain ⟨i, rfl⟩ := X.next.surjective i
    rw [← X.tube_add_one, X.glue_tube g f i (q := (s + 1, w)) hq, X.glue_tube g f _ hq, hg i s w hq]
  · push Not at h
    have hup : ∀ i (q : ℝ × ℂ), ‖q.2‖ < 2 → X.tube i q ≠ (p.1, p.2 + 1) := by
      rintro i ⟨s, w⟩ hq he
      refine h (X.next i) (s - 1, w) hq ?_
      have h1 := X.tube_add_one i (s - 1) w
      rw [sub_add_cancel, he, Prod.mk.injEq] at h1
      exact Prod.ext h1.1.symm (add_right_cancel h1.2).symm
    rw [X.glue_eq g f fun i q hq he => absurd he (hup i q hq), hf,
      X.glue_eq g f fun i q hq he => absurd he (h i q hq)]

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
