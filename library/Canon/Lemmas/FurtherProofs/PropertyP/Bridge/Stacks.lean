/-
Numbers of twisted spaces which contain cylinders with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Splitting

/-!
# Stacks of holes

Numbers of twisted spaces which contain the cylinder over a three-manifold with the holes of some
list: they are compared for different lists, and as linear forms.

## Main results

* `FurtherProofs.PropertyP.IsStack.IsReplaceable.trans`
* `FurtherProofs.PropertyP.IsStack.insertionForm_eq_mul`
* `FurtherProofs.PropertyP.IsStack.isHomotopic_angle`
* `FurtherProofs.PropertyP.IsStack.disjoint_zeros`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.IsStack

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {a b : N → ℂ}
  {L L' L'' : List (ℝ × (N → ℂ))}

/-- One more hole. -/
theorem cons {A : N → ℂ} {t : ℝ} (H : IsStack a b L) (h0 : 0 ≤ t) (h1 : t < 1)
    (hA : IsCircleMap A) : IsStack a b ((t, A) :: L) :=
  ⟨H.left, H.right, List.forall_mem_cons.2 ⟨⟨⟨h0, h1⟩, hA⟩, H.hole⟩⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : Counting}

/-- Holes are replaced in several steps. -/
theorem IsReplaceable.trans {H : IsStack a b L} {H' : IsStack a b L'} {H'' : IsStack a b L''}
    (h : H.IsReplaceable n H') (h' : H'.IsReplaceable n H'') : H.IsReplaceable n H'' :=
  fun hf v hv hv1 X j hj l hX hl hlj => by
    obtain ⟨X', j', hj', l', c, hX', hl', hlj', hc, h1⟩ := h hf hv hv1 hj hX hl hlj
    obtain ⟨X₂, j₂, hj₂, l₂, d, hX₂, hl₂, hlj₂, hd, h2⟩ := h' hf hv hv1 hj' hX' hl' hlj'
    exact ⟨X₂, j₂, hj₂, l₂, d * c, hX₂, hl₂, hlj₂, mul_ne_zero hd hc, fun w => by
      rw [h2, h1, mul_assoc]⟩

variable {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {v : N → ℍ[ℝ]}
  {X X' : TwistedSpace} {l : List (Place X.toPiece)} {l' : List (Place X'.toPiece)}

/-- If the numbers for two stacks are proportional, so are the linear forms. -/
theorem insertionForm_eq_mul {H : IsStack a b L} {H' : IsStack a b L'}
    {j : (H.cylinder hf).piece → X.toPiece} {hj : (H.cylinder hf).IsIn v X j}
    {j' : (H'.cylinder hf).piece → X'.toPiece} {hj' : (H'.cylinder hf).IsIn v X' j'} {c : ℚ}
    (h : ∀ w, (H'.number hf n hj' l' w : ℚ) = c * H.number hf n hj l w) {κ : Type*}
    (w : κ → {E : N → ℂ // IsCircleMap E}) (p : MvPolynomial κ ℂ) :
    insertionForm n ((H'.slab hf).map hj'.isPart) l' (fun k => H'.angle hf hj' (w k)) p =
      c * insertionForm n ((H.slab hf).map hj.isPart) l (fun k => H.angle hf hj (w k)) p := by
  have h1 : insertionForm n ((H'.slab hf).map hj'.isPart) l' (fun k => H'.angle hf hj' (w k)) =
      (c : ℂ) • insertionForm n ((H.slab hf).map hj.isPart) l (fun k => H.angle hf hj (w k)) := by
    refine (MvPolynomial.basisMonomials κ ℂ).ext fun m => ?_
    have h2 := congrArg (fun q : ℚ => (q : ℂ)) (h ((Finsupp.toMultiset m).toList.map w))
    simp only [number, List.map_map] at h2
    push_cast at h2
    rw [LinearMap.smul_apply, insertionForm, insertionForm, Module.Basis.constr_basis,
      Module.Basis.constr_basis]
    exact h2
  rw [h1]
  rfl

variable (H : IsStack a b L) (hf) {j : (H.cylinder hf).piece → X.toPiece}
  (hj : (H.cylinder hf).IsIn v X j)

/-- A map of the part before the holes which is homotopic to one of the three-manifold. -/
theorem isHomotopic_angle {E : {E : N → ℂ // IsCircleMap E}}
    {F : ((H.slab hf).map hj.isPart).angles} {φ : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    (h : ∀ x, (F : X.toPiece → ℂ) (j x) = E.1 ((H.cylinder hf).base x).2 *
      Complex.exp (φ ((H.cylinder hf).base x).2 * Complex.I)) :
    ((H.slab hf).map hj.isPart).IsHomotopic (H.angle hf hj E) F := by
  let u : (H.cylinder hf).piece → ℝ := fun x => φ ((H.cylinder hf).base x).2
  have hu : ∀ x, Function.extend j u 0 (j x) = u x := hj.isPart.injective.extend_apply u 0
  refine ⟨Function.extend j u 0, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ((hj.isPart.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [show Function.extend j u 0 ∘ j = u from funext hu]
    exact (hφ.comp (contMDiff_snd.comp HoledCylinder.contMDiff_base)) x
  · rintro g _ ⟨x, hx, rfl⟩
    rw [← hj.isPart.map_smul, hu, hu]
    exact congrArg (fun p : ℝ × N => φ p.2) (HoledCylinder.base_smul g x)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hu, h]
    exact congrArg (· * _) (hj.isPart.injective.extend_apply
      (fun x => E.1 ((H.cylinder hf).base x).2) 0 x).symm

/-- The surfaces before the holes do not meet a part after the time zero. -/
theorem disjoint_zeros (hlj : ∀ p ∈ l, Disjoint p.zeros (range j)) {Y : Type*}
    {m : Y → (H.cylinder hf).piece} (hm : ∀ x, 0 ≤ ((H.cylinder hf).base (m x)).1) {k : ℕ}
    {w : List ((H.slab hf).map hj.isPart).angles} :
    ∀ p ∈ ((H.slab hf).map hj.isPart).places k w ++ l, Disjoint p.zeros (range (j ∘ m)) :=
  fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · refine disjoint_left.2 fun y hy ⟨x, hx⟩ => ?_
      obtain ⟨x', hx', h⟩ := (Slab.region_of_mem_places hp).subset hy.1
      rw [← hx] at h
      rw [hj.isPart.injective h] at hx'
      exact (hm x).not_gt hx'.2
    · exact (hlj p hp).mono_right (range_comp_subset_range m j)

end FurtherProofs.PropertyP.IsStack
