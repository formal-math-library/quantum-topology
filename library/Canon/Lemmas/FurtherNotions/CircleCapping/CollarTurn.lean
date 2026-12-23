/-
The half-turn of the collars of open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.LongCoordinates
import Canon.Lemmas.StatementNotions.OpenModuli.TurnAnnulus

/-!
# The half-turn of a collar

The half-turn `-8 / z` about the centre of a collar exchanges its ends.

## Main definitions

* `FurtherNotions.CircleCapping.turnCollar`: the half-turn of a collar.
-/

open Set Filter Topology Function Manifold TopologicalSpace StatementNotions.OpenModuli
open ChainFactorization
open FurtherNotions.OpenClosedModuli (collarCentre collarRadius_eq)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

variable {c o : ℕ} {k : Fin c ⊕ Fin o}

/-- The half-turn `-8 / z` of the half-plane about the centre of the collar of a boundary. -/
def turnPoint (k : Fin c ⊕ Fin o) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (collarCentre k + toComplex.symm (-8 / toComplex (x.1 - collarCentre k)))

theorem norm_turn (v : Plane) : ‖toComplex.symm (-8 / toComplex v)‖ = 8 / ‖v‖ := by
  rw [← norm_toComplex, ContinuousLinearEquiv.apply_symm_apply, norm_div, norm_toComplex]
  simp

theorem zero_le_turn {x : EuclideanHalfSpace 2} (h : 1 < collarRadius k x) :
    0 ≤ (collarCentre k + toComplex.symm (-8 / toComplex (x.1 - collarCentre k))) 0 := by
  rcases k with k | k
  · have h1 := (abs_le.1 (PiLp.norm_apply_le (toComplex.symm (-8 / toComplex
      (x.1 - collarCentre (.inl k : Fin c ⊕ Fin o)))) 0)).1
    have h2 : 8 / ‖x.1 - collarCentre (.inl k : Fin c ⊕ Fin o)‖ < 8 :=
      div_lt_self (by norm_num) h
    rw [norm_turn] at h1
    change (0 : ℝ) ≤ 9 + (toComplex.symm (-8 / toComplex
      (x.1 - collarCentre (.inl k : Fin c ⊕ Fin o)))).ofLp 0
    linarith
  · have h1 : collarCentre (.inr k : Fin c ⊕ Fin o) = 0 := rfl
    have h2 := (halfTurn x).2
    rwa [← toComplex.symm_apply_apply (halfTurn x).1, toComplex_halfTurn, ← sub_zero x.1,
      ← zero_add (toComplex.symm _), ← h1] at h2

theorem coe_turnPoint {x : EuclideanHalfSpace 2} (h : 1 < collarRadius k x) : (turnPoint k x).1 =
    collarCentre k + toComplex.symm (-8 / toComplex (x.1 - collarCentre k)) :=
  HalfSpace.val_symm (zero_le_turn h)

theorem collarRadius_turnPoint {x : EuclideanHalfSpace 2} (h : 1 < collarRadius k x) :
    collarRadius k (turnPoint k x) = 8 / collarRadius k x := by
  rw [collarRadius_eq, collarRadius_eq, coe_turnPoint h, add_sub_cancel_left, norm_turn]

/-- The half-turn of a collar, which exchanges its ends. -/
def turnCollar (z : collar k) : collar k :=
  ⟨turnPoint k z.1, by
    have h1 : 1 < collarRadius k z.1 := z.2.1
    have h8 : collarRadius k z.1 < 8 := z.2.2
    show 1 < collarRadius k _ ∧ collarRadius k _ < 8
    rw [collarRadius_turnPoint h1, one_lt_div (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩

theorem collarRadius_turnCollar (z : collar k) :
    collarRadius k (turnCollar z).1 = 8 / collarRadius k z.1 := collarRadius_turnPoint z.2.1

theorem turnPoint_turnPoint {x : EuclideanHalfSpace 2} (h : x ∈ collar k) :
    turnPoint k (turnPoint k x) = x := by
  refine Subtype.ext ?_
  have h0 : toComplex (x.1 - collarCentre k) ≠ 0 := by
    have h1 : 1 < collarRadius k x := h.1
    rw [collarRadius_eq, ← norm_toComplex] at h1
    exact norm_pos_iff.1 (one_pos.trans h1)
  have h1 : 1 < collarRadius k (turnPoint k x) := (turnCollar ⟨x, h⟩).2.1
  rw [coe_turnPoint h1, coe_turnPoint h.1, add_sub_cancel_left,
    ContinuousLinearEquiv.apply_symm_apply, div_div_cancel₀ (by norm_num),
    ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

theorem turnCollar_turnCollar (z : collar k) : turnCollar (turnCollar z) = z :=
  Subtype.ext (turnPoint_turnPoint z.2)

/-- On the collars of open boundaries this is the half-turn of the half-plane. -/
theorem coe_turnCollar {k : Fin o} (z : collar (.inr k : Fin c ⊕ Fin o)) :
    (turnCollar z).1 = halfTurn z.1 := by
  show (𝓡∂ 2).symm (0 + toComplex.symm (-8 / toComplex (z.1.1 - 0))) = _
  rw [zero_add, sub_zero, halfTurn]

/-- The half-turn of a collar is holomorphic. -/
theorem isConformalAt_turnPoint {x : EuclideanHalfSpace 2} (h : x ∈ collar k) :
    IsConformalAt (fun _ => planeI) (turnPoint k) x := by
  have h0 : ∀ x ∈ collar k, toComplex (x.1 - collarCentre k) ≠ 0 := fun x h => by
    have h1 : 1 < collarRadius k x := h.1
    rw [collarRadius_eq, ← norm_toComplex] at h1
    exact norm_pos_iff.1 (one_pos.trans h1)
  have hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (turnPoint k) (collar k) := by
    refine HalfSpace.contMDiffOn_symm_comp (p := fun x : EuclideanHalfSpace 2 =>
      collarCentre k + toComplex.symm (-8 / toComplex (x.1 - collarCentre k))) (fun x hx => ?_)
        fun x hx => zero_le_turn hx.1
    have h : ContDiffAt ℝ ∞ (fun v => collarCentre k +
        toComplex.symm (-8 / toComplex (v - collarCentre k))) x.1 := by
      simp_rw [div_eq_mul_inv]
      exact contDiffAt_const.add (toComplex.symm.contDiff.contDiffAt.comp x.1
        (contDiffAt_const.mul ((toComplex.contDiff.contDiffAt.comp x.1
          (contDiffAt_id.sub contDiffAt_const)).inv (h0 x hx))))
    exact (h.contMDiffAt.comp x (𝓡∂ 2).contMDiff.contMDiffAt).contMDiffWithinAt
  have hm : MapsTo (turnPoint k) (collar k) (collar k) := fun x hx => (turnCollar ⟨x, hx⟩).2
  have hl : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (turnPoint k) x := ⟨
    { toFun := turnPoint k
      invFun := turnPoint k
      source := collar k
      target := collar k
      map_source' := hm
      map_target' := hm
      left_inv' := fun _ => turnPoint_turnPoint
      right_inv' := fun _ => turnPoint_turnPoint
      open_source := (collar k).isOpen
      open_target := (collar k).isOpen
      contMDiffOn_toFun := hs
      contMDiffOn_invFun := hs }, h, fun _ _ => rfl⟩
  refine .of_hasDerivAt hl (F := fun z => toComplex (collarCentre k) +
    -8 * (z - toComplex (collarCentre k))⁻¹) ((((hasDerivAt_id _).sub_const _).inv
      (by simpa using h0 x h)).const_mul (-8) |>.const_add _) ?_
  filter_upwards [(collar k).isOpen.mem_nhds h] with y hy
  rw [coe_turnPoint hy.1, map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub, div_eq_mul_inv]

theorem isLocalDiffeomorph_turnCollar :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (turnCollar : collar k → collar k) :=
  isLocalDiffeomorph_codRestrict_opens (f := turnPoint k ∘ Subtype.val) (fun z =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val (collar k) z)
      (isConformalAt_turnPoint z.2).1) (collar k) fun z => (turnCollar z).2

theorem mfderiv_turnCollar (z : collar k) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (turnCollar : collar k → collar k) z (planeI v) =
      planeI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) (turnCollar : collar k → collar k) z v) := by
  have h1 := mfderiv_comp z ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := collar k)
    (n := 1)).mdifferentiable one_ne_zero _)
    (isLocalDiffeomorph_turnCollar.mdifferentiable (by simp) z)
  have h2 := mfderiv_comp z ((isConformalAt_turnPoint z.2).1.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := collar k) (n := 1)).mdifferentiable one_ne_zero _)
  rw [mfderiv_opens_subtype_val] at h1 h2
  have h3 : ∀ v : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (turnCollar : collar k → collar k) z v : Plane) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (turnPoint k) z.1 v := fun v =>
    (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v)
  exact (h3 _).trans (((isConformalAt_turnPoint z.2).2 v).trans (congrArg planeI (h3 v).symm))

/-- The half-turn exchanges the ends of a collar. -/
theorem tendsto_turnCollar : Tendsto (turnCollar : collar k → collar k)
    (comap (fun z => collarRadius k z) (𝓝[<] 8)) (comap (fun z => collarRadius k z) (𝓝[>] 1)) := by
  refine tendsto_comap_iff.2 ?_
  have h : Tendsto (fun r : ℝ => 8 / r) (𝓝[<] 8) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun r : ℝ => 8 / r) 8 := by fun_prop (disch := norm_num)
      have h2 := h1.tendsto
      rw [div_self (by norm_num)] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 8))]
        with r hr hr0
      exact (one_lt_div hr0).2 hr
  exact (h.comp tendsto_comap).congr fun z => (collarRadius_turnCollar z).symm

/-- The half-turn exchanges the ends of a collar. -/
theorem tendsto_turnCollar' : Tendsto (turnCollar : collar k → collar k)
    (comap (fun z => collarRadius k z) (𝓝[>] 1)) (comap (fun z => collarRadius k z) (𝓝[<] 8)) := by
  refine tendsto_comap_iff.2 ?_
  have h : Tendsto (fun r : ℝ => 8 / r) (𝓝[>] 1) (𝓝[<] 8) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun r : ℝ => 8 / r) 1 := by fun_prop (disch := norm_num)
      have h2 := h1.tendsto
      rw [div_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_lt_self (by norm_num : (0 : ℝ) < 8) hr
  exact (h.comp tendsto_comap).congr fun z => (collarRadius_turnCollar z).symm

/-- A collar read from its other end. -/
theorem _root_.StatementNotions.OpenModuli.IsCollar.comp_turnCollar {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {C : ExtendedSimplex n → collar k → M} {E E' : Set (collar k)} (hc : IsCollar J C E)
    (hE : ∀ z ∈ E', turnCollar z ∈ E) : IsCollar J (fun b => C b ∘ turnCollar) E' := by
  have hi : Injective (turnCollar : collar k → collar k) :=
    LeftInverse.injective (g := turnCollar) turnCollar_turnCollar
  have ht : IsEmbeddingFamily fun _ : ExtendedSimplex n => (turnCollar : collar k → collar k) :=
    .const n isLocalDiffeomorph_turnCollar hi
  refine ⟨hc.1.comp ht, fun b z v => ?_, fun b b' z hz => hc.2.2 b b' _ (hE z hz)⟩
  have h := mfderiv_comp z (hc.1.mdifferentiableAt b _)
    (isLocalDiffeomorph_turnCollar.mdifferentiable (by simp) z)
  exact (DFunLike.congr_fun h _).trans (((congrArg _ (mfderiv_turnCollar z v)).trans
    (hc.2.1 b _ _)).trans (congrArg _ (DFunLike.congr_fun h v).symm))

end FurtherNotions.CircleCapping

end
