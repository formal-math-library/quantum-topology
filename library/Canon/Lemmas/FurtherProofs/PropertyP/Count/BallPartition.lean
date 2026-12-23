/-
Invariant partitions of unity with small supports which do not separate.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InvariantPartition
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TwistedExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BallComplement
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart

/-!
# Partitions by balls

A compact set of a twisted space has a finite invariant partition of unity by functions whose
supports lie in the translates of small balls.  These do not separate the space.

## Main result

* `FurtherProofs.PropertyP.TwistedSpace.IsConnected.exists_partition`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- A small ball around a point, with disjoint translates. -/
private theorem TwistedSpace.exists_ball (X : TwistedSpace) {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ i : EuclideanSpace ℝ (Fin 4) → X, IsOpenEmbedding i ∧ i 0 = x ∧ i '' ball 0 1 ⊆ U ∧
      ∀ g : Fin 2 → ℤˣ, ∀ y ∈ i '' ball 0 1, g • y ∈ i '' ball 0 1 → g = 1 := by
  obtain ⟨V, hVU, hV, hxV, hg⟩ := exists_disjoint_translates X.isTwist hU
  obtain ⟨i, hi, hinj, rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 4)) x
  have hc := hi.contMDiff.continuous
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt (hV.mem_nhds hxV))
  have h1 : (i ∘ fun v => r • v) '' ball 0 1 ⊆ V := by
    rintro _ ⟨v, hv, rfl⟩
    exact hrV (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hv))
  exact ⟨i ∘ fun v => r • v, (IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj
    hi.isOpenMap).comp (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding, congrArg i (smul_zero r),
    h1.trans hVU, fun g y hy hy' => hg g y (h1 hy) (h1 hy')⟩

/-- **A partition of unity by small balls** and their translates, which do not separate. -/
theorem TwistedSpace.IsConnected.exists_partition {X : TwistedSpace} (hX : X.IsConnected)
    {K : Set X} (hK : IsCompact K) {U : X → Set X} (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (n : ℕ) (χ : Fin n → X → ℝ) (L : Fin n → Set X) (p : Fin n → X),
      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (χ j) ∧ (∀ x, 0 ≤ χ j x) ∧
        (∀ (g : Fin 2 → ℤˣ) x, χ j (g • x) = χ j x) ∧ tsupport (χ j) ⊆ interior (L j)) ∧
      (∀ x, ∑ j, χ j x ≤ 1) ∧ (∀ x ∈ K, ∑ j, χ j x = 1) ∧
      ∀ j, IsCompact (L j) ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ L j, g • x ∈ L j) ∧ IsPreconnected (L j)ᶜ ∧
        p j ∈ K ∧ ∀ x ∈ L j, ∃ g : Fin 2 → ℤˣ, g • x ∈ U (p j) := by
  have := hX.preconnectedSpace_carrier
  have : ContinuousConstSMul (Fin 2 → ℤˣ) X :=
    ⟨fun g => (X.isTwist.contMDiff_smul g).continuous⟩
  choose! i hi hi0 hiU hig using fun x (hx : x ∈ K) => X.exists_ball (hU x hx)
  -- the translates of a set
  let T : Set X → Set X := fun S => ⋃ g : Fin 2 → ℤˣ, (g • ·) '' S
  have hT : ∀ S, ∀ g : Fin 2 → ℤˣ, ∀ y ∈ T S, g • y ∈ T S := fun S g y hy => by
    obtain ⟨h, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨g * h, z, hz, mul_smul g h z⟩
  have hTs : ∀ S, S ⊆ T S := fun S y hy => mem_iUnion.2 ⟨1, y, hy, one_smul _ y⟩
  have hTc : ∀ {S}, IsCompact S → IsCompact (T S) := fun hS =>
    isCompact_iUnion fun g => hS.image (continuous_const_smul g)
  let B : X → Set X := fun x => T (i x '' ball 0 (1 / 2))
  let L : X → Set X := fun x => T (i x '' closedBall 0 (1 / 2))
  have hB : ∀ x ∈ K, IsOpen (B x) := fun x hx => isOpen_iUnion fun g =>
    isOpenMap_smul g _ ((hi x hx).isOpenMap _ isOpen_ball)
  have hBL : ∀ x, B x ⊆ L x := fun x =>
    iUnion_mono fun g => image_mono (image_mono ball_subset_closedBall)
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover B fun x hx => (hB x hx).mem_nhds
    (hTs _ ⟨0, by simp, hi0 x hx⟩)
  let p : Fin t.card → X := fun j => t.equivFin.symm j
  have hp : ∀ j, p j ∈ K := fun j => ht _ (t.equivFin.symm j).2
  obtain ⟨w, hw, hw1⟩ := exists_invariant_partition X.isTwist.contMDiff_smul (hTc hK).isClosed
    (hT K) (fun j => hB _ (hp j)) (fun j => hT _) (iUnion_subset fun g => by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htK hx)
      have h1 : p (t.equivFin ⟨y, hy⟩) = y :=
        congrArg Subtype.val (t.equivFin.symm_apply_apply ⟨y, hy⟩)
      exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, hT _ g x (h1.symm ▸ hxy)⟩)
  -- the sum is made at most one
  let s : X → ℝ := fun x => ∑ j, w j x
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => 2 / (1 + s x ^ 2) := by
    have h1 : ContDiff ℝ ∞ fun r : ℝ => 2 / (1 + r ^ 2) :=
      contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun r => by positivity
    exact h1.contMDiff.comp (ContMDiff.sum fun j _ => (hw j).1)
  refine ⟨t.card, fun j x => 2 / (1 + s x ^ 2) * w j x, fun j => L (p j), p,
    fun j => ⟨hs.mul (hw j).1, fun x => mul_nonneg (by positivity) ((hw j).2.1 x), fun g x => ?_,
      ?_⟩, fun x => ?_, fun x hx => ?_, fun j => ⟨hTc ?_, hT _, ?_, hp j, fun x hx => ?_⟩⟩
  · simp only [s, (hw _).2.2.1 g x]
  · exact ((tsupport_mul_subset_right).trans (hw j).2.2.2).trans
      (interior_maximal (hBL _) (hB _ (hp j)))
  · rw [← Finset.mul_sum, div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (s x - 1)])
  · rw [← Finset.mul_sum, show s x = 1 from hw1 x (hTs K hx), hw1 x (hTs K hx)]
    norm_num
  · exact (isCompact_closedBall 0 _).image (hi _ (hp j)).continuous
  · have h1 := isPreconnected_compl_iUnion_image_closedBall (r := 1 / 2)
      (i := fun (g : Fin 2 → ℤˣ) v => g • i (p j) v)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (fun g => (Homeomorph.smul g).isOpenEmbedding.comp (hi _ (hp j)))
      (fun g h hgh => disjoint_left.2 ?_) (by norm_num) (by norm_num)
    · simpa only [L, T, image_image] using h1
    · rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, h1⟩
      refine hgh (inv_mul_eq_one.1 (hig _ (hp j) (h⁻¹ * g) _ ⟨v, hv, rfl⟩ ⟨u, hu, ?_⟩)).symm
      rw [mul_smul, ← show h • i (p j) u = g • i (p j) v from h1, inv_smul_smul]
  · obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact ⟨g⁻¹, (inv_smul_smul g y).symm ▸
      hiU _ (hp j) (image_mono (closedBall_subset_ball (by norm_num)) hy)⟩

end FurtherProofs.PropertyP
