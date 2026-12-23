/-
Coordinates of long strips and annuli.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Structures
import Canon.Lemmas.FurtherNotions.CircleCapping.Capping

/-!
# Coordinates of long strips and annuli

A long strip or annulus has one holomorphic coordinate, which is that of the outgoing collar and, up
to a contraction, that of the incoming collar.

## Main definitions

* `FurtherNotions.CircleCapping.IsConformalAt`: holomorphic local diffeomorphisms.
* `FurtherNotions.CircleCapping.contract`: the contraction of the half-plane towards the centre of a
  collar.

## Main results

* `FurtherNotions.CircleCapping.IsLong.exists_coordinates`
-/

open Set Filter Topology Function Manifold TopologicalSpace OpenClosedTFT StatementNotions.OpenModuli
open ChainFactorization
open FurtherNotions.OpenClosedModuli (collarCentre collarRadius_eq zero_le_add_smul)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

section Conformal

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  {J' : ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  {f f' : EuclideanHalfSpace 2 → S} {x : EuclideanHalfSpace 2}

/-- The map `f` of the half-plane in a surface is a holomorphic local diffeomorphism at `x`. -/
def IsConformalAt (J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
    (f : EuclideanHalfSpace 2 → S) (x : EuclideanHalfSpace 2) : Prop :=
  IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x ∧ ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (planeI v) =
    J (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v)

namespace IsConformalAt

theorem congr (h : IsConformalAt J f x) (h' : f' =ᶠ[𝓝 x] f) : IsConformalAt J f' x := by
  refine ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq h.1 h'.symm, fun v => ?_⟩
  have h1 : ∀ p q : S, p = q → ∀ v : Plane, J p v = J q v := fun p q e v => by rw [e]
  rw [h'.mfderiv_eq]
  exact (h.2 v).trans (h1 _ _ h'.self_of_nhds.symm _)

theorem comp (h : IsConformalAt J f x) {φ : S → T}
    (hφ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ (f x))
    (hφ' : ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (f x) (J (f x) v) =
      J' (φ (f x)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (f x) v)) : IsConformalAt J' (φ ∘ f) x := by
  refine ⟨IsLocalDiffeomorphAt.comp _ _ h.1 hφ, fun v => ?_⟩
  rw [mfderiv_comp x (hφ.mdifferentiableAt (by simp)) (h.1.mdifferentiableAt (by simp))]
  exact (congrArg _ (h.2 v)).trans (hφ' _)

theorem of_comp {m : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (h : IsConformalAt J (f ∘ m) x) (hm : IsConformalAt (fun _ => planeI) m x) :
    IsConformalAt J f (m x) := by
  have h1 := isLocalDiffeomorphAt_of_comp_right hm.1 h.1
  refine ⟨h1, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := (hm.1.mfderivToContinuousLinearEquiv (by simp)).surjective v
  have h2 := h.2 v
  rw [mfderiv_comp x (h1.mdifferentiableAt (by simp)) (hm.1.mdifferentiableAt (by simp))] at h2
  exact (congrArg _ (hm.2 v)).symm.trans h2

theorem preservesAt [IsManifold (𝓡∂ 2) ∞ S] (h : IsConformalAt J f x)
    {o : Manifold.Orientation (𝓡∂ 2) S} (ho : IsComplexOrientation o J)
    (hJ : ∀ x v, J x (J x v) = -v) : planeOrientation.PreservesAt o f x :=
  (isComplexOrientation_planeOrientation (K := planeI)
    (show 0 < (EuclideanSpace.single 1 1 : Plane) 1 by simp)).preservesAt ho
      (fun _ => planeI_planeI) hJ (h.1.mfderivToContinuousLinearEquiv (by simp)).injective
        fun v => ⟨0, 1, one_pos, by
          rw [zero_smul, one_smul, zero_add]
          exact h.2 v⟩

/-- Holomorphic local diffeomorphisms of an open part of the half-plane. -/
theorem of_opens {U : Opens (EuclideanHalfSpace 2)} {c : U → S}
    (hc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ c)
    (hc' : ∀ z (v : Plane), mfderiv (𝓡∂ 2) (𝓡∂ 2) c z (planeI v) =
      J (c z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) c z v)) (h : ∀ z : U, f z = c z) (z : U) :
    IsConformalAt J f z := by
  obtain rfl : f ∘ Subtype.val = c := funext h
  have h1 := isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val U z) (hc z)
  refine ⟨h1, fun v => ?_⟩
  have h2 := hc' z v
  rw [mfderiv_comp z (h1.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_subtype_val U z).mdifferentiableAt (n := ∞) (by simp)),
    mfderiv_opens_subtype_val] at h2
  exact h2

/-- Local diffeomorphisms of the half-plane that are holomorphic functions. -/
theorem of_hasDerivAt {m : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {F : ℂ → ℂ} {F' : ℂ}
    (hm : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ m x) (hF : HasDerivAt F F' (toComplex x.1))
    (h : ∀ᶠ y in 𝓝 x, toComplex (m y).1 = F (toComplex y.1)) :
    IsConformalAt (fun _ => planeI) m x := by
  refine ⟨hm, fun v => ?_⟩
  rw [(hasMFDerivAt_of_hasDerivAt hF h).mfderiv]
  refine toComplex.injective ?_
  show toComplex (toComplex.symm (F' * toComplex (planeI v))) =
    toComplex (planeI (toComplex.symm (F' * toComplex v)))
  rw [toComplex_planeI, toComplex_planeI, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ring

end IsConformalAt

theorem isConformalAt_dilation {t : ℝ} (ht : 0 < t) (x : EuclideanHalfSpace 2) :
    IsConformalAt (fun _ => planeI) (dilation ht) x :=
  .of_hasDerivAt ((dilation ht).isLocalDiffeomorph x) ((hasDerivAt_id _).const_mul (t : ℂ))
    (.of_forall fun y => by
      rw [coe_dilation, map_smul]
      exact Complex.real_smul)

theorem isConformalAt_halfTurn {x : EuclideanHalfSpace 2} (hx : x.1 ≠ 0) :
    IsConformalAt (fun _ => planeI) halfTurn x :=
  .of_hasDerivAt (isLocalDiffeomorphAt_halfTurn hx)
    ((hasDerivAt_inv ((map_ne_zero_iff _ toComplex.injective).2 hx)).const_mul (-8))
      (.of_forall fun y => by
        rw [toComplex_halfTurn]
        ring)

end Conformal

section Contraction

variable {c o : ℕ}

/-- Contraction of the half-plane by the factor `5` towards the centre of the collar of a
boundary. -/
def contract (k : Fin c ⊕ Fin o) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨collarCentre k + (1 / 5 : ℝ) • (x.1 - collarCentre k), by
    have hx := x.2
    rcases k with k | k
    · show (0 : ℝ) ≤ 9 + 1 / 5 * (x.1 0 - 9)
      linarith
    · show (0 : ℝ) ≤ 0 + 1 / 5 * (x.1 0 - 0)
      linarith⟩

theorem coe_contract (k : Fin c ⊕ Fin o) (x : EuclideanHalfSpace 2) :
    (contract k x).1 = collarCentre k + (1 / 5 : ℝ) • (x.1 - collarCentre k) := rfl

theorem contract_eq_iff {k : Fin c ⊕ Fin o} {x y : EuclideanHalfSpace 2} :
    contract k x = y ↔ x.1 - collarCentre k = (5 : ℝ) • (y.1 - collarCentre k) := by
  rw [Subtype.ext_iff, coe_contract, ← eq_sub_iff_add_eq', one_div, inv_smul_eq_iff₀ (by norm_num)]

theorem collarRadius_contract (k : Fin c ⊕ Fin o) (x : EuclideanHalfSpace 2) :
    collarRadius k (contract k x) = collarRadius k x / 5 := by
  rw [collarRadius_eq, collarRadius_eq, coe_contract, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  ring

/-- The points near the centre come from the contraction. -/
theorem exists_contract_eq {k : Fin c ⊕ Fin o} {y : EuclideanHalfSpace 2}
    (h : collarRadius k y < 8 / 5) :
    ∃ x, contract k x = y ∧ collarRadius k x = 5 * collarRadius k y := by
  have h1 : ‖(5 : ℝ) • (y.1 - collarCentre k)‖ = 5 * collarRadius k y := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), collarRadius_eq]
  have h2 : 0 ≤ (collarCentre k + (5 : ℝ) • (y.1 - collarCentre k)) 0 := by
    refine zero_le_add_smul (r := 1 / 5) (by linarith) (by norm_num) ?_
    rw [smul_smul]
    norm_num
    exact y.2
  refine ⟨⟨_, h2⟩, contract_eq_iff.2 (add_sub_cancel_left _ _), ?_⟩
  rw [← h1, collarRadius_eq, add_sub_cancel_left]

theorem isConformalAt_contract {k : Fin c ⊕ Fin o} {x : EuclideanHalfSpace 2}
    (h : collarRadius k x < 8) : IsConformalAt (fun _ => planeI) (contract k) x := by
  let F : Plane ≃ₜ Plane :=
    { toFun := fun v => collarCentre k + (1 / 5 : ℝ) • (v - collarCentre k)
      invFun := fun v => collarCentre k + (5 : ℝ) • (v - collarCentre k)
      left_inv := fun v => by simp [smul_smul]
      right_inv := fun v => by simp [smul_smul] }
  have h1 : Continuous fun y : EuclideanHalfSpace 2 => collarRadius k y := by
    simp only [collarRadius_eq]
    fun_prop
  have h2 : range (contract k) ∈ 𝓝 (contract k x) := by
    have h3 : collarRadius k (contract k x) < 8 / 5 := by
      rw [collarRadius_contract]
      linarith
    filter_upwards [h1.continuousAt.eventually_lt_const h3] with y hy
    obtain ⟨x, hx, -⟩ := exists_contract_eq hy
    exact ⟨x, hx⟩
  refine .of_hasDerivAt (F := fun z => toComplex (collarCentre k) + (1 / 5 : ℂ) *
    (z - toComplex (collarCentre k))) (F' := 1 / 5 * 1)
    (RelativeHandlebody.isSmoothDomain_halfSpace.isLocalDiffeomorphAt_of_ambient
      RelativeHandlebody.isSmoothDomain_halfSpace (F := F)
        (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _))
        (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)) (fun _ => rfl) h2)
    ((((hasDerivAt_id _).sub_const _).const_mul _).const_add _) (.of_forall fun y => ?_)
  rw [coe_contract, map_add, map_smul, map_sub, Complex.real_smul]
  norm_num

/-- The collars are not empty. -/
theorem nonempty_collar (k : Fin c ⊕ Fin o) : Nonempty (collar k) := by
  have h : 0 ≤ (collarCentre k + !₂[2, 0] : Plane) 0 := by
    rcases k with k | k
    · show (0 : ℝ) ≤ 9 + 2
      norm_num
    · show (0 : ℝ) ≤ 0 + 2
      norm_num
  refine ⟨⟨⟨_, h⟩, ?_⟩⟩
  show 1 < collarRadius k _ ∧ collarRadius k _ < 8
  rw [collarRadius_eq, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num

end Contraction

variable {L : Type u} {α : OpenClosedBoundary L} {n : ℕ}

/-- One coordinate for each long strip or annulus of a family that does not move. -/
structure IsLongCoordinates (S : OpenClosedFamily α α n)
    (t : Fin α.numClosed ⊕ Fin α.numOpen → EuclideanHalfSpace 2 → S.carrier) : Prop where
  outgoing : ∀ k b z, S.outgoing k b z = t k z.1
  incoming : ∀ k b z, S.incoming k b z = t k (contract k z.1)
  isConformalAt : ∀ k b w, 1 / 5 < collarRadius k w → collarRadius k w < 8 →
    IsConformalAt (S.J b) (t k) w
  eq_of_eq : ∀ k k' w w', 1 / 5 < collarRadius k w → collarRadius k w < 8 →
    1 / 5 < collarRadius k' w' → collarRadius k' w' < 8 → t k w = t k' w' → k = k' ∧ w = w'

theorem IsLong.exists_coordinates {S : OpenClosedFamily α α 0} (hS : IsLong S) :
    ∃ t, IsLongCoordinates S t := by
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  have key : ∀ k w, ∃ p, (∀ z, z.1 = w → S.outgoing k b₀ z = p) ∧
      ∀ z : collar k, contract k z = w → S.incoming k b₀ z = p := fun k w => by
    by_cases hw : w ∈ collar k
    · refine ⟨S.outgoing k b₀ ⟨w, hw⟩, fun z hz => by congr 1; exact Subtype.ext hz, fun z hz => ?_⟩
      exact (hS k k b₀ z ⟨w, hw⟩).2 ⟨rfl, contract_eq_iff.1 hz⟩
    obtain ⟨z₀⟩ := nonempty_collar k
    by_cases hw' : ∃ z : collar k, contract k z = w
    · obtain ⟨z, rfl⟩ := hw'
      refine ⟨S.incoming k b₀ z, fun z' hz => (hw (hz ▸ z'.2)).elim, fun z' hz => ?_⟩
      congr 1
      refine Subtype.ext (Subtype.ext (sub_left_injective (b := collarCentre k) ?_))
      exact (contract_eq_iff.1 hz).trans (contract_eq_iff.1 rfl).symm
    · exact ⟨S.incoming k b₀ z₀, fun z hz => (hw (hz ▸ z.2)).elim, fun z hz => (hw' ⟨z, hz⟩).elim⟩
  choose t ht ht' using key
  have hin : ∀ k b z, S.incoming k b z = t k (contract k z.1) := fun k b z =>
    (congrArg (S.incoming k · z) (Subsingleton.elim b b₀)).trans (ht' k _ z rfl)
  have hout : ∀ k b z, S.outgoing k b z = t k z.1 := fun k b z =>
    (congrArg (S.outgoing k · z) (Subsingleton.elim b b₀)).trans (ht k _ z rfl)
  -- the points of a strip or annulus
  have hw : ∀ (k : Fin α.numClosed ⊕ Fin α.numOpen) w, 1 / 5 < collarRadius k w →
      collarRadius k w < 8 → (∃ z : collar k, z.1 = w) ∨ ∃ z : collar k, contract k z.1 = w :=
        fun k w h h' => by
    by_cases h1 : 1 < collarRadius k w
    · exact .inl ⟨⟨w, h1, h'⟩, rfl⟩
    · obtain ⟨x, hx, hr⟩ := exists_contract_eq (k := k) (y := w) (by linarith)
      refine .inr ⟨⟨x, ?_⟩, hx⟩
      show 1 < collarRadius k x ∧ collarRadius k x < 8
      constructor <;> linarith
  refine ⟨t, hout, hin, fun k b w h h' => ?_, fun k k' w w' h1 h2 h1' h2' h => ?_⟩
  · rcases hw k w h h' with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact .of_opens ((S.isCollar_outgoing k).1.isLocalDiffeomorph_apply b)
        ((S.isCollar_outgoing k).2.1 b) (fun z => (hout k b z).symm) z
    · exact .of_comp (.of_opens ((S.isCollar_incoming k).1.isLocalDiffeomorph_apply b)
        ((S.isCollar_incoming k).2.1 b) (fun z => (hin k b z).symm) z)
          (isConformalAt_contract z.2.2)
  · rcases hw k w h1 h2 with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
      rcases hw k' w' h1' h2' with ⟨z', rfl⟩ | ⟨z', rfl⟩
    · rw [← hout k b₀, ← hout k' b₀] at h
      obtain rfl : k = k' := by_contra fun hk => S.outgoing_ne k k' hk b₀ _ _ h
      exact ⟨rfl, congrArg Subtype.val ((S.isCollar_outgoing k).1.injective b₀ h)⟩
    · rw [← hout k b₀, ← hin k' b₀] at h
      obtain ⟨rfl, h⟩ := (hS k' k b₀ z' z).1 h.symm
      exact ⟨rfl, (contract_eq_iff.2 h).symm⟩
    · rw [← hin k b₀, ← hout k' b₀] at h
      obtain ⟨rfl, h⟩ := (hS k k' b₀ z z').1 h
      exact ⟨rfl, contract_eq_iff.2 h⟩
    · rw [← hin k b₀, ← hin k' b₀] at h
      obtain rfl : k = k' := by_contra fun hk => S.incoming_ne k k' hk b₀ _ _ h
      exact ⟨rfl, by rw [(S.isCollar_incoming k).1.injective b₀ h]⟩

end FurtherNotions.CircleCapping
