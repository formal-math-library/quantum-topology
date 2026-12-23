/-
The Euler characteristic of the flat cores.
-/
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.SingularHomology.EulerCover

/-!
# The cores are discs

The flat cores of a cable are disjoint closed discs, one for each strand.

## Main results

* `Lasagna.HandleChart.eulerCharacteristic_coreCarrier`: the number of strands.
* `Lasagna.Strand.card_eq`: this number.
-/

open scoped Manifold ContDiff
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna

variable {m : ℕ}

/-- The number of strands of a cable. -/
theorem Strand.card_eq (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    (Fintype.card (Strand k) : ℤ) = ∑ i, ((k.1 i : ℤ) + k.2 i) := by
  simp [Strand, Fintype.card_sigma]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} (H : HandleChart o g η T)

/-- **The cores have one unit of Euler characteristic for each strand.** -/
theorem HandleChart.eulerCharacteristic_coreCarrier (k : (Fin m → ℕ) × (Fin m → ℕ)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    eulerCharacteristic (H.coreCarrier k r) = (Fintype.card (Strand k) : ℤ) := by
  set X := H.coreCarrier k r
  let f : Strand k → ℂ → W := fun a w => H a.1 (w, a.point)
  have hdom : ∀ (a : Strand k), ∀ w ∈ closedBall (0 : ℂ) (2 - r), (w, a.point) ∈ handleDomain :=
    fun a w hw => ⟨mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hw, hr.1]),
      mem_ball_zero_iff.2 a.norm_point_lt⟩
  have hinj : ∀ a b, ∀ w ∈ closedBall (0 : ℂ) (2 - r), ∀ w' ∈ closedBall (0 : ℂ) (2 - r),
      f a w = f b w' → a = b ∧ w = w' := fun a b w hw w' hw' e => by
    obtain ⟨e₁, e₂⟩ := H.injective' a.1 b.1 _ (hdom a w hw) _ (hdom b w' hw') e
    exact ⟨Strand.point_injective e₁ (congrArg Prod.snd e₂ :), congrArg Prod.fst e₂⟩
  have hcont : ∀ a, ContinuousOn (f a) (closedBall (0 : ℂ) (2 - r)) := fun a w hw =>
    ((H.isLocalDiffeomorphAt' a.1 _ (hdom a w hw)).contMDiffAt.continuousAt.comp
      (f := fun w : ℂ => (w, a.point))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  set P : Strand k → Set X := fun a => Subtype.val ⁻¹' (f a '' closedBall 0 (2 - r))
  have hd : ∀ a b x, x ∈ P a → x ∈ P b → a = b := fun a b x ⟨w, hw, h1⟩ ⟨w', hw', h2⟩ =>
    (hinj a b w hw w' hw' (h1.trans h2.symm)).1
  have hcov : ⋃ a, P a = univ := eq_univ_of_forall fun x => by
    obtain ⟨a, w, hw, e⟩ := x.2
    exact mem_iUnion.2 ⟨a, w, mem_closedBall_zero_iff.2 hw, e.symm⟩
  have hclosed : ∀ a, IsClosed (P a) := fun a =>
    ((isCompact_closedBall _ _).image_of_continuousOn (hcont a)).isClosed.preimage
      continuous_subtype_val
  have hopen : ∀ a, IsOpen (P a) := fun a => by
    have hc : (P a)ᶜ = ⋃ b : {b // b ≠ a}, P b := by
      ext x
      simp only [mem_compl_iff, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
        exact ⟨⟨b, fun e => hx (e ▸ hb)⟩, hb⟩
      · rintro ⟨⟨b, hba⟩, hb⟩ ha
        exact hba (hd b a x hb ha)
    rw [← isClosed_compl_iff, hc]
    exact isClosed_iUnion_of_finite fun b => hclosed b
  have : ContractibleSpace (closedBall (0 : ℂ) (2 - r)) :=
    (convex_closedBall (0 : ℂ) (2 - r)).contractibleSpace
      ⟨0, mem_closedBall_self (by linarith [hr.2])⟩
  have : ∀ a, ContractibleSpace (P a) := fun a => by
    let g' : closedBall (0 : ℂ) (2 - r) → P a := fun w =>
      ⟨⟨f a w, a, w, mem_closedBall_zero_iff.1 w.2, rfl⟩, w, w.2, rfl⟩
    have hbij : Bijective g' := by
      refine ⟨fun w w' h => Subtype.ext (hinj a a w w.2 w' w'.2
        (congrArg (Subtype.val ∘ Subtype.val) h)).2, ?_⟩
      rintro ⟨x, w, hw, he⟩
      exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext he)⟩
    have hc : Continuous g' := ((hcont a).domRestrict.subtype_mk _).subtype_mk _
    exact (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g' hbij)).symm.contractibleSpace
  rw [eulerCharacteristic_eq_of_contractible_cover P P P hopen hopen hopen hd hd hd
    (by rw [hcov, union_self]) (inter_self _)]
  simp

end Lasagna

end
