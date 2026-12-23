/-
The limit flag of a frame of the plane.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.FlagCone
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Window
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology

/-!
# Limit flags along windows

Let frames of flags be given for the triples of a family of windows.  A flag is in the cone of a
frame of the plane when every window of that frame, read through a homomorphism and the frames,
sees it as non-negative, and it is a limit flag of the frame when it is in the cones of all the
frames stretched along the axis.  If the bounded deep steps are totally positive, the cones are
nested, and so there is exactly one limit flag, which depends only on the axis point.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.StepsPositive`: the bounded deep steps are totally positive.
* `GarsideBaxter.HigherTeichmuller.IsLimitFlag`: limit flags.
* `GarsideBaxter.HigherTeichmuller.existsUnique_isLimitFlag`: existence and uniqueness.
* `GarsideBaxter.HigherTeichmuller.IsLimitFlag.congr_axis`: dependence on the axis point alone.
-/

open Matrix FockGoncharov Projectivization Topology GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}
  {T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ))} {h : (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) → GL (Fin m) ℝ}
  {f : Γ → RealPGL m} {Δ : Finset Γ}

/-- Matrices with one class in `PGL_m(ℝ)` move every flag alike. -/
theorem smul_eq_of_coe_eq {A B : GL (Fin m) ℝ} (hAB : (A : RealPGL m) = B) (F : RealFlag m) :
    A • F = B • F :=
  congrArg (fun P : PGL(m, ℝ) => P • F) hAB

/-- A class of `PGL_m(ℝ)` has a totally positive lift. -/
def HasPositiveLift (P : RealPGL m) : Prop :=
  ∃ A : GL (Fin m) ℝ, (A : RealPGL m) = P ∧ (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive

/-- The step `ε` from the triple `t` to the triple `t'` is strictly nested. -/
def IsNestedStep (ρ₀ : Γ →* PSL(2, ℝ)) (ε : Γ) (t t' : Fin 3 → ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = ρ₀ ε ∧
    IsInPositiveOrder ![t 0, t 1, t 2, M • t' 1, M • t' 2, M • t' 0]

/-- The nested steps in `Δ` between triples of `T` are totally positive from frame to frame. -/
def StepsPositive (ρ₀ : Γ →* PSL(2, ℝ)) (T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ)))
    (h : (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) → GL (Fin m) ℝ) (Δ : Finset Γ) (f : Γ → RealPGL m) : Prop :=
  ∀ ε ∈ Δ, ∀ t ∈ T, ∀ t' ∈ T, IsNestedStep ρ₀ ε t t' →
    HasPositiveLift ((h t : RealPGL m) * f ε * (h t' : RealPGL m)⁻¹)

/-- The flag `F` is in the **cone** of the frame `e`: every window of `e` sees it as
non-negative. -/
def InCone (ρ₀ : Γ →* PSL(2, ℝ)) (C : Set SL(2, ℝ)) (T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ)))
    (h : (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) → GL (Fin m) ℝ) (f : Γ → RealPGL m) (e : SL(2, ℝ))
    (F : RealFlag m) : Prop :=
  ∀ g t, IsWindow ρ₀ C T e g t → ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = f g →
    IsNonnegFlag ((h t * A⁻¹) • F)

/-- The flag `F` is a **limit flag** of the frame `e`: it lies in the cones of all the frames
stretched along the axis. -/
def IsLimitFlag (ρ₀ : Γ →* PSL(2, ℝ)) (C : Set SL(2, ℝ)) (T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ)))
    (h : (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) → GL (Fin m) ℝ) (f : Γ → RealPGL m) (e : SL(2, ℝ))
    (F : RealFlag m) : Prop :=
  ∀ n : ℕ, InCone ρ₀ C T h f (e * stretch ^ n) F

/-- `Δ` contains the steps between windows that differ by a matrix with entries at most `65`. -/
def CoversSteps (ρ₀ : Γ →* PSL(2, ℝ)) (C : Set SL(2, ℝ)) (T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ)))
    (Δ : Finset Γ) : Prop :=
  ∀ e, ∀ P : SL(2, ℝ), (∀ i j, |P.1 i j| ≤ 65) → ∀ g g' t t',
    IsWindow ρ₀ C T e g t → IsWindow ρ₀ C T (e * P) g' t' → g⁻¹ * g' ∈ Δ

section Homomorphism

variable {ρ : Γ →* RealPGL m} (hρ : ⇑ρ = f) (hΔ : CoversSteps ρ₀ C T Δ)
  (hf : StepsPositive ρ₀ T h Δ f)

include hρ hΔ hf in
/-- Between two windows a bounded deep step is totally positive. -/
theorem hasPositiveLift_step {e P : SL(2, ℝ)} (hP : IsDeep P) (hPb : ∀ i j, |P.1 i j| ≤ 65)
    {g g' : Γ} {t t' : Fin 3 → ℙ ℝ (Fin 2 → ℝ)} (hg : IsWindow ρ₀ C T e g t)
    (hg' : IsWindow ρ₀ C T (e * P) g' t') :
    HasPositiveLift ((h t : RealPGL m) * (f g)⁻¹ * f g' * (h t' : RealPGL m)⁻¹) := by
  rw [mul_assoc (h t : RealPGL m), ← hρ, ← map_inv, ← map_mul, hρ]
  exact hf _ (hΔ e P hPb g g' t t' hg hg') t hg.1 t' hg'.1 (hg.step hg' hP)

include hρ hΔ hf in
/-- A flag that one window of a deeper frame sees as non-negative is in the cone of the first
frame. -/
theorem inCone_of_window {e P : SL(2, ℝ)} (hP : IsDeep P) (hPb : ∀ i j, |P.1 i j| ≤ 65)
    {g' : Γ} {t' : Fin 3 → ℙ ℝ (Fin 2 → ℝ)} (hg' : IsWindow ρ₀ C T (e * P) g' t')
    {A' : GL (Fin m) ℝ} (hA' : (A' : RealPGL m) = f g') {F : RealFlag m}
    (hF : IsNonnegFlag ((h t' * A'⁻¹) • F)) : InCone ρ₀ C T h f e F := by
  intro g t hg A hA
  obtain ⟨B, hB, hpos⟩ := hasPositiveLift_step hρ hΔ hf hP hPb hg hg'
  have h1 := hF.smul hpos
  rw [smul_smul] at h1
  rwa [smul_eq_of_coe_eq (B := B * (h t' * A'⁻¹)) ?_]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA, hA', hB]
  group

include hρ hΔ hf in
/-- The cone of a deeper frame is contained in that of the first. -/
theorem InCone.mono {e P : SL(2, ℝ)} (hP : IsDeep P) (hPb : ∀ i j, |P.1 i j| ≤ 65)
    (hwin : ∃ g t, IsWindow ρ₀ C T (e * P) g t) {F : RealFlag m}
    (hF : InCone ρ₀ C T h f (e * P) F) : InCone ρ₀ C T h f e F := by
  obtain ⟨g', t', hg'⟩ := hwin
  obtain ⟨A', hA'⟩ := QuotientGroup.mk_surjective (f g')
  exact inCone_of_window hρ hΔ hf hP hPb hg' hA' (hF g' t' hg' A' hA')

end Homomorphism

/-- The first powers of the stretch have entries at most `16`. -/
theorem abs_stretch_pow_le {n : ℕ} (hn : n ≤ 2) (i j : Fin 2) :
    |(stretch ^ n).1 i j| ≤ 16 := by
  rw [coe_stretch_pow]
  interval_cases n <;> fin_cases i <;> fin_cases j <;> norm_num [abs_of_pos]

/-- The axis point of a frame. -/
noncomputable def axisPoint (e : SL(2, ℝ)) : ℙ ℝ (Fin 2 → ℝ) :=
  e • mk ℝ ![1, 0] fun h => one_ne_zero (congrFun h 0)

/-- The powers of the stretch fix the point at infinity. -/
theorem stretch_pow_smul_axis (n : ℕ) :
    (stretch ^ n) • mk ℝ (![1, 0] : Fin 2 → ℝ) (fun h => one_ne_zero (congrFun h 0)) =
      mk ℝ ![1, 0] fun h => one_ne_zero (congrFun h 0) := by
  rw [smul_mk_eq]
  refine mk_eq_of_eq_smul _ _ (4 ^ n) ?_
  rw [coe_stretch_pow]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Stretching a frame keeps its axis point. -/
theorem axisPoint_mul_stretch_pow (e : SL(2, ℝ)) (n : ℕ) :
    axisPoint (e * stretch ^ n) = axisPoint e := by
  rw [axisPoint, mul_smul, stretch_pow_smul_axis, axisPoint]

/-- Frames with one axis point differ by a triangular matrix. -/
theorem apply_one_zero_of_axisPoint_eq {e e' : SL(2, ℝ)} (he : axisPoint e' = axisPoint e) :
    (e⁻¹ * e').1 1 0 = 0 := by
  have h1 : (e⁻¹ * e') • mk ℝ (![1, 0] : Fin 2 → ℝ) (fun h => one_ne_zero (congrFun h 0)) =
      mk ℝ ![1, 0] fun h => one_ne_zero (congrFun h 0) := by
    rw [axisPoint, axisPoint] at he
    rw [mul_smul, he, inv_smul_smul]
  rw [smul_mk_eq, mk_eq_mk_iff'] at h1
  obtain ⟨c, hc⟩ := h1
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hc 1).symm

section Limit

variable {ρ : Γ →* RealPGL m} (hρ : ⇑ρ = f) (hΔ : CoversSteps ρ₀ C T Δ)
  (hf : StepsPositive ρ₀ T h Δ f) (hwin : ∀ e, ∃ g t, IsWindow ρ₀ C T e g t)

include hρ hΔ hf hwin in
/-- The cones of the stretched frames decrease. -/
theorem inCone_stretch_antitone {e : SL(2, ℝ)} {F : RealFlag m} {n n' : ℕ} (hn : n ≤ n')
    (hF : InCone ρ₀ C T h f (e * stretch ^ n') F) : InCone ρ₀ C T h f (e * stretch ^ n) F := by
  induction n', hn using Nat.le_induction with
  | base => exact hF
  | succ k _ ih =>
    refine ih (InCone.mono hρ hΔ hf (P := stretch ^ 1) (isDeep_stretch_pow le_rfl)
      (fun i j => (abs_stretch_pow_le (by norm_num) i j).trans (by norm_num)) (hwin _) ?_)
    rwa [mul_assoc, ← pow_add]

include hρ hΔ hf hwin in
/-- **A frame has at most one limit flag.** -/
theorem IsLimitFlag.unique {e : SL(2, ℝ)} {F F' : RealFlag m}
    (hF : IsLimitFlag ρ₀ C T h f e F) (hF' : IsLimitFlag ρ₀ C T h f e F') : F = F' := by
  classical
  choose g t hw using fun n => hwin (e * stretch ^ n)
  have hstep : ∀ n, HasPositiveLift
      ((h (t n) : RealPGL m) * (f (g n))⁻¹ * f (g (n + 1)) * (h (t (n + 1)) : RealPGL m)⁻¹) :=
      fun n =>
    hasPositiveLift_step hρ hΔ hf (P := stretch ^ 1) (isDeep_stretch_pow le_rfl)
      (fun i j => (abs_stretch_pow_le (by norm_num) i j).trans (by norm_num)) (hw n)
      (by rw [mul_assoc, ← pow_add]; exact hw (n + 1))
  -- the steps take finitely many values
  let ι := {p : Δ × T × T // HasPositiveLift
    ((h p.2.1 : RealPGL m) * f p.1 * (h p.2.2 : RealPGL m)⁻¹)}
  choose A hA hApos using fun p : ι => p.2
  have hmem : ∀ n, (g n)⁻¹ * g (n + 1) ∈ Δ := fun n =>
    hΔ (e * stretch ^ n) (stretch ^ 1) (fun i j => (abs_stretch_pow_le (by norm_num) i j).trans
      (by norm_num)) _ _ _ _ (hw n) (by rw [mul_assoc, ← pow_add]; exact hw (n + 1))
  have hval : ∀ n, f ((g n)⁻¹ * g (n + 1)) = (f (g n))⁻¹ * f (g (n + 1)) := fun n => by
    rw [← hρ, map_mul, map_inv]
  let l : ℕ → ι := fun n => ⟨(⟨_, hmem n⟩, ⟨t n, (hw n).1⟩, ⟨t (n + 1), (hw (n + 1)).1⟩), by
    show HasPositiveLift ((h (t n) : RealPGL m) * f _ * _)
    rw [hval, ← mul_assoc (h (t n) : RealPGL m)]
    exact hstep n⟩
  have hprod : ∀ n, (((List.range n).map fun i => A (l i)).prod : RealPGL m) =
      (h (t 0) : RealPGL m) * (f (g 0))⁻¹ * (f (g n) * (h (t n) : RealPGL m)⁻¹) := by
    intro n
    induction n with
    | zero =>
      rw [List.range_zero, List.map_nil, List.prod_nil, QuotientGroup.mk_one]
      group
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, QuotientGroup.mk_mul, ih, hA]
      show _ * ((h (t n) : RealPGL m) * f ((g n)⁻¹ * g (n + 1)) *
        (h (t (n + 1)) : RealPGL m)⁻¹) = _
      rw [hval]
      group
  choose L hL using fun n => QuotientGroup.mk_surjective (f (g n))
  have key : ∀ G, IsLimitFlag ρ₀ C T h f e G → ∀ n, ∃ H, IsNonnegFlag H ∧
      (h (t 0) * (L 0)⁻¹) • G = ((List.range n).map fun i => A (l i)).prod • H := fun G hG n => by
    refine ⟨_, hG n (g n) (t n) (hw n) (L n) (hL n), ?_⟩
    rw [smul_smul]
    refine smul_eq_of_coe_eq ?_ G
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hprod, hL]
    group
  exact MulAction.injective _ (eq_of_forall_mem_image hApos l (key F hF) (key F' hF'))

/-- The cone of a frame is closed. -/
theorem isClosed_setOf_inCone (e : SL(2, ℝ)) :
    IsClosed {F : RealFlag m | InCone ρ₀ C T h f e F} := by
  simp only [InCone, Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_setOf_isNonnegFlag.preimage (continuous_const_smul (h t * A⁻¹))

include hρ hΔ hf hwin in
/-- The cone of a frame is not empty. -/
theorem exists_inCone (e : SL(2, ℝ)) : ∃ F : RealFlag m, InCone ρ₀ C T h f e F := by
  obtain ⟨g, t, hg⟩ := hwin (e * stretch ^ 1)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f g)
  refine ⟨(A * (h t)⁻¹) • plusFlag m, inCone_of_window hρ hΔ hf (isDeep_stretch_pow le_rfl)
    (fun i j => (abs_stretch_pow_le (by norm_num) i j).trans (by norm_num)) hg hA ?_⟩
  rw [smul_smul]
  simpa [mul_assoc] using isNonnegFlag_plusFlag

include hρ hΔ hf hwin in
/-- **Every frame has exactly one limit flag.** -/
theorem existsUnique_isLimitFlag (e : SL(2, ℝ)) : ∃! F, IsLimitFlag ρ₀ C T h f e F := by
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => {F : RealFlag m | InCone ρ₀ C T h f (e * stretch ^ n) F})
    (fun n F hF => inCone_stretch_antitone hρ hΔ hf hwin n.le_succ hF)
    (fun n => exists_inCone hρ hΔ hf hwin _) (isClosed_setOf_inCone _).isCompact
    fun n => isClosed_setOf_inCone _
  obtain ⟨F, hF⟩ := hne
  exact ⟨F, Set.mem_iInter.1 hF, fun F' hF' =>
    IsLimitFlag.unique hρ hΔ hf hwin hF' (Set.mem_iInter.1 hF)⟩

include hρ hΔ hf hwin in
/-- **The limit flag depends only on the axis point.** -/
theorem IsLimitFlag.congr_axis {e e' : SL(2, ℝ)} (he : axisPoint e' = axisPoint e)
    {F : RealFlag m} (hF : IsLimitFlag ρ₀ C T h f e' F) : IsLimitFlag ρ₀ C T h f e F := by
  obtain ⟨N, hN⟩ := exists_shift (apply_one_zero_of_axisPoint_eq he)
  intro n
  obtain ⟨n', hdeep, hb⟩ := hN (max n N) (le_max_right _ _)
  refine inCone_stretch_antitone hρ hΔ hf hwin (le_max_left n N) ?_
  refine InCone.mono hρ hΔ hf hdeep hb (hwin _) ?_
  convert hF n' using 1
  group

end Limit

end GarsideBaxter.HigherTeichmuller
