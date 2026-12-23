/-
New labels of the poles of polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.RootVector

/-!
# New labels of poles

## Main definitions

* `GromovWitten.PolarMap.relabel`: a polar map with new labels of the poles.

## Main results

* `GromovWitten.PolarMap.isStable_relabel_iff`, `GromovWitten.PolarMap.isIso_relabel_iff`
* `GromovWitten.PolarMap.isRootVector_relabel_iff`, `GromovWitten.PolarMap.IsRoots.relabel`
-/

open Function Set OnePoint

noncomputable section

namespace GromovWitten.PolarMap

variable {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {σ : Fin n ≃ Fin n'}

/-- The polar map whose pole `σ i` is the pole `i` of `P`. -/
def relabel (P : PolarMap μ) (hμ : ∀ i, μ' (σ i) = μ i) : PolarMap μ' where
  curve :=
    { carrier := P.curve.carrier
      nodes := P.curve.nodes
      node := P.curve.node
      mark := P.curve.mark ∘ σ.symm
      injective_branch := P.curve.injective_branch
      injective_mark := P.curve.injective_mark.comp σ.symm.injective
      mark_ne_branch := fun i => P.curve.mark_ne_branch _ }
  toFun := P.toFun
  mdifferentiable := P.mdifferentiable
  toFun_node := P.toFun_node
  toFun_eq_infty_iff y := (P.toFun_eq_infty_iff y).trans (by rw [EquivLike.range_comp])
  order_mark i := (P.order_mark (σ.symm i)).trans (by rw [← hμ, σ.apply_symm_apply])

variable {P Q : PolarMap μ} (hμ : ∀ i, μ' (σ i) = μ i)

/-- Stability does not depend on the labels. -/
theorem isStable_relabel_iff {g : ℕ} : (P.relabel hμ).IsStable g ↔ P.IsStable g := by
  have h : (P.relabel hμ).curve.specialSet = P.curve.specialSet :=
    congrArg (P.curve.branchSet ∪ ·) (σ.symm.surjective.range_comp P.curve.mark)
  refine ⟨fun h1 => ⟨h1.connected, h1.genus_eq, fun x hx => ?_⟩,
    fun h1 => ⟨h1.connected, h1.genus_eq, fun x hx => ?_⟩⟩
  · rw [← h]
    exact h1.stable x hx
  · rw [h]
    exact h1.stable x hx

/-- Isomorphisms do not depend on the labels. -/
theorem isIso_relabel_iff {e : RiemannSurface.Biholomorph P.curve.carrier Q.curve.carrier} :
    (P.relabel hμ).IsIso (Q.relabel hμ) e ↔ P.IsIso Q e :=
  and_congr Iff.rfl (and_congr (σ.symm.surjective.forall (p := fun i =>
    e.toEquiv (P.curve.mark i) = Q.curve.mark i)).symm Iff.rfl)

/-- The root vectors do not depend on the labels. -/
theorem isRootVector_relabel_iff {i : Fin n} {t : ℂ} :
    (P.relabel hμ).IsRootVector (σ i) t ↔ P.IsRootVector i t := by
  have h : (P.relabel hμ).curve.mark (σ i) = P.curve.mark i :=
    congrArg P.curve.mark (σ.symm_apply_apply i)
  rw [IsRootVector, IsRootVector, h, hμ]
  rfl

/-- The roots get the new labels. -/
theorem IsRoots.relabel {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} (h : P.IsRoots R D) :
    (P.relabel hμ).IsRoots R fun i => D (σ.symm i) := by
  have h1 (i : Fin n') : μ' i = μ (σ.symm i) := by rw [← hμ, σ.apply_symm_apply]
  refine ⟨fun i => ?_, fun i => ?_, fun i k hik => ?_, fun i => h.apply_zero _, fun i => ?_,
    fun x hx => ?_, h.toFun_branch⟩
  · rw [h1]
    exact h.isLocalDiffeomorphAt _
  · rw [h1]
    exact h.injOn _
  · have := h.disjoint (σ.symm.injective.ne hik)
    simp only [onFun] at this ⊢
    rwa [h1, h1]
  · rw [h1]
    exact h.toFun_apply _
  · obtain ⟨i, hi⟩ := h.exists_apply_eq x hx
    refine ⟨σ i, ?_⟩
    change x ∈ D (σ.symm (σ i)) '' rootDisc (μ' (σ i)) R
    rwa [hμ, σ.symm_apply_apply]

end GromovWitten.PolarMap
