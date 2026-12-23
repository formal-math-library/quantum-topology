/-
The Euler number of a pushed surface and the transfer numbers of its edge.
-/
import Canon.Lemmas.Knot.GordonLitherland.BoundaryValues
import Canon.Lemmas.Knot.GordonLitherland.FramingWinding
import Canon.Lemmas.Knot.GordonLitherland.LocalIndex
import Canon.Lemmas.Knot.GordonLitherland.ZeroIndex

/-!
# The Euler number of a pushed surface

The index sum of a normal section is a winding of its boundary values, the boundary values wind
as the Seifert framing does about the inward direction, and that winding is a linking number.
So every Euler number of a pushed surface is minus half the sum of the transfer numbers.

## Main results

* `Knot.IsSphereSeifertMatrix.IsOrientedSurface.unit_normal_link`: the normal along the link.
* `Knot.Link.IsSpanningSurface.two_mul_eulerNumber_eq`: the value of the Euler number.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F S : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Along the link the normal of an oriented surface is a unit vector normal to the link. -/
theorem IsSphereSeifertMatrix.IsOrientedSurface.unit_normal_link
    (h : IsSphereSeifertMatrix.IsOrientedSurface L S ν) (j : Fin n) (t : ℝ) :
    ‖ν (L j t)‖ = 1 ∧ ⟪ν (L j t), deriv (L j) t⟫_ℝ = 0 := by
  obtain ⟨⟨-, -, hedge, -⟩, -, hunit, hor⟩ := h
  have hLS : ∀ u, L j u ∈ S := fun u =>
    (hedge _ (mem_iUnion.2 ⟨j, u, rfl⟩)).mem (mem_iUnion.2 ⟨j, u, rfl⟩)
  have hd : HasDerivWithinAt (fun s => L j (t + s)) (deriv (L j) t) (Ici 0) 0 := by
    have h1 : HasDerivAt (L j) (deriv (L j) t) (t + 0) := by
      rw [add_zero]
      exact ((L.contDiff j).differentiable (by simp) t).hasDerivAt
    exact (h1.comp_const_add t 0).hasDerivWithinAt
  have h2 := (hor _ _ (fun s _ => hLS (t + s)) hd).1
  simp only [add_zero] at h2
  exact ⟨hunit _ (hLS t), h2⟩

/-- **The value of the Euler number.** -/
theorem Link.IsSpanningSurface.two_mul_eulerNumber_eq (hF : L.IsSpanningSurface F)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p ∈ L.carrier, f p = 0)
    (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {m : Fin n → Fin n → ℤ} (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j))
    {e : ℤ} (he : L.IsEulerNumber (pushPoint f '' F) e) : 2 * e = -∑ i, ∑ j, m i j := by
  obtain ⟨-, S, ν, s, hS, hs, hperp, hbd, Z, index, hZ, hidx, rfl⟩ := he
  have hnorm := (forall_inner_image_pushPoint_iff hf hlt).1 hperp
  have hL0 : ∀ j t, pushPoint f (L j t) = (stereoInv (L j t) : EuclideanSpace ℝ (Fin 4)) :=
    fun j t => by rw [pushPoint, hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩), sub_zero, one_smul]
  obtain ⟨v, hv, hin⟩ := hF.exists_inwardField
  choose μ hμn hμp hμ using fun j =>
    hF.exists_periodic_isNormalAlong j (hv j).1 (hv j).2 (hin j)
  have hν := hS.2.1
  have hbv : ∀ j, _ := fun j => integral_angVel_boundary_eq hF hf hf0 hlt hfd hs hnorm hν j
    (fun t => hS.unit_normal_link j t) (fun t => by rw [hL0]; exact hbd j t) (hv j).1 (hv j).2
    (hin j) (hμn j).1 (hμp j) (fun t => ((hμn j).2 t).2) (fun t => (hμ j t).2.2)
  classical
  set Z' := Z.image pullPoint with hZ'
  have hZF : ∀ p ∈ Z, pullPoint p ∈ F ∧ pushPoint f (pullPoint p) = p := fun p hp => by
    obtain ⟨⟨x, hx, rfl⟩, -⟩ : p ∈ {p ∈ pushPoint f '' F | s p = 0} := hZ ▸ Finset.mem_coe.2 hp
    rw [pullPoint_pushPoint (hlt x hx)]
    exact ⟨hx, rfl⟩
  have hmemZ : ∀ x, x ∈ Z' ↔ x ∈ F ∧ pushHeight f s x = 0 ∧ pushField f s x = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      have h0 : p ∈ {p ∈ pushPoint f '' F | s p = 0} := hZ ▸ Finset.mem_coe.2 hp
      refine ⟨(hZF p hp).1, (eq_zero_iff_pushHeight_pushField hf (hlt _ (hZF p hp).1)).1 ?_⟩
      rw [(hZF p hp).2]
      exact h0.2
    · rintro ⟨hxF, hx⟩
      refine Finset.mem_image.2 ⟨pushPoint f x, ?_, pullPoint_pushPoint (hlt x hxF)⟩
      rw [← Finset.mem_coe, hZ]
      exact ⟨mem_image_of_mem _ hxF, (eq_zero_iff_pushHeight_pushField hf (hlt x hxF)).2 hx⟩
  have hoff : ∀ x ∈ Z', x ∉ L.carrier := fun x hx hxL => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxL
    obtain ⟨hxF, h0⟩ := (hmemZ _).1 hx
    exact (hbv j).1 t ((eq_zero_iff_pushHeight_pushField hf (hlt _ hxF)).2 h0)
  have hk : ∀ x ∈ Z', ∃ c : EdgeParam F L.carrier, x ∈ c.chart.source ∧
      ((0 < c.jac (pushField f s) (pushHeight f s) (c.coord x) ∧ -index (pushPoint f x) = 1) ∨
        (c.jac (pushField f s) (pushHeight f s) (c.coord x) < 0 ∧
          -index (pushPoint f x) = -1)) := by
    intro x hx
    obtain ⟨hxF, h0⟩ := (hmemZ x).1 hx
    obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hxF
    have hz := (eq_zero_iff_pushHeight_pushField hf (hlt x hxF)).2 h0
    have hpZ : pushPoint f x ∈ Z := by
      rw [← Finset.mem_coe, hZ]
      exact ⟨mem_image_of_mem _ hxF, hz⟩
    refine ⟨c, hc, ?_⟩
    rcases (isLocalIndex_pushPoint_iff hf hs hlt hnorm c hc hxF (hoff x hx) hz _).1
      (hidx _ hpZ) with ⟨h, hi⟩ | ⟨h, hi⟩
    · exact Or.inr ⟨h, by rw [hi]⟩
    · exact Or.inl ⟨h, by rw [hi, neg_neg]⟩
  have hsum := sum_integral_angVel_eq_two_pi_mul_sum_sign hF isOpen_univ (subset_univ F)
    (contDiff_pushField hf hs).contDiffOn (contDiff_pushHeight hf hs).contDiffOn hnorm
    hmemZ hoff hk (fun j => (hμn j).1) (fun j t => (hμn j).2 t)
    fun j t w hw hwT => Link.inner_normal_cross_pos hf hf0 hfd (hin j t).1 (hin j t).2
      (hμ j t).2.2 ((hμn j).2 t).2 hw hwT
  rw [Finset.sum_congr rfl fun j _ => (hbv j).2, Finset.sum_neg_distrib] at hsum
  have hZsum : ∑ x ∈ Z', ((-index (pushPoint f x) : ℤ) : ℝ) = -((∑ p ∈ Z, index p : ℤ) : ℝ) := by
    rw [hZ', Finset.sum_image fun a ha b hb hab => by
      rw [← (hZF a ha).2, ← (hZF b hb).2, hab]]
    push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp => by rw [(hZF p hp).2]
  rw [hZsum] at hsum
  have hlk := sum_integral_angVel_framing_eq hS hν (fun j t => hS.unit_normal_link j t) hv
    fun j t => (hin j t).2
  have hmeq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      m i j = 2 * curveLinkingNumber (L i) (fun t => L j t + ε • v j t) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      hF.eventually_transferLinkingNumber_eq (hm i j) hv hin
  obtain ⟨ε, h1, h2⟩ := (hlk.and hmeq).exists
  rw [h1] at hsum
  simp only [h2, ← Finset.mul_sum]
  have h3 : ((∑ p ∈ Z, index p : ℤ) : ℝ) =
      ((-∑ i, ∑ j, curveLinkingNumber (L i) (fun t => L j t + ε • v j t) : ℤ) : ℝ) := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    push_cast at hsum ⊢
    linarith
  rw [Int.cast_injective h3]
  ring

end Knot
