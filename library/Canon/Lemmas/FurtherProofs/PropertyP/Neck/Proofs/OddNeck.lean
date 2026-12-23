/-
Twisted coverings of the product of a circle and a closed surface of genus two.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Critical
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.ProductClass
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.GenusTwo
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.OddPairs

/-!
# The neck of genus two

On the product of a circle and a closed surface of genus two let two functions without zeros be
given, and a closed curve of the surface such that the classes of the functions have an odd product
on the torus of the circle and the curve.  Then the covering on which the functions have square
roots has the two sheets of a neck of genus two, and the quaternions twist it as they should.

## Main definitions

* `FurtherProofs.PropertyP.RootData.direction a i`: the direction of the function `i`.

## Main results

* `FurtherProofs.PropertyP.RootData.exists_isGenusTwoNeck`
* `FurtherProofs.PropertyP.RootData.exists_frame_isGenusTwoNeck`: with a frame which is standard
  on a part of the upper sheet.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Function Bruschlinsky

noncomputable section

namespace FurtherProofs.PropertyP

theorem pairTwist_anticommute {m k : Fin 2 → ℤ} (h : Odd (m 0 * k 1 - m 1 * k 0)) :
    pairTwist (fun i => (-1) ^ m i) * pairTwist (fun i => (-1) ^ k i) =
      -(pairTwist (fun i => (-1) ^ k i) * pairTwist fun i => (-1) ^ m i) := by
  have key : ∀ n : ℤ, Even n ∧ (-1 : ℤˣ) ^ n = 1 ∨ ¬Even n ∧ (-1 : ℤˣ) ^ n = -1 := fun n => by
    rcases Int.even_or_odd n with h | h
    · exact Or.inl ⟨h, h.neg_one_zpow⟩
    · exact Or.inr ⟨Int.not_even_iff_odd.2 h, h.neg_one_zpow⟩
  have h9 : unitJ * (unitI * unitJ) = unitI := by
    rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc, unitJ_mul_self, mul_neg_one, neg_neg]
  rw [← Int.not_even_iff_odd, Int.even_sub, Int.even_mul, Int.even_mul] at h
  rcases key (m 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key (m 1) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases key (k 0) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases key (k 1) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
    simp [h1, h3, h5, h7] at h <;>
    simp [pairTwist, h2, h4, h6, h8, mul_assoc, unitJ_mul_self, unitJ_mul_unitI, h9]

namespace RootData

/-- The directions of the functions. -/
def direction {ι W : Type*} [TopologicalSpace W] (a : RootData ι W) (i : ι) : C(W, Circle) :=
  ⟨fun w => Complex.circleArg (a.toFun i w), continuous_iff_continuousAt.2 fun w =>
    (Complex.continuousAt_circleArg (a.ne_zero i w)).comp (a.continuous_toFun i).continuousAt⟩

/-- A function whose class is the class of `w` modulo two is the product of `w` and a square. -/
theorem exists_eq_mul_sq {ι W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
    (a : RootData ι W) (i : ι) (f : C(X, W)) (w : C(X, Circle)) {β : H1 X}
    (h : pullback f (cls (a.direction i)) = cls w + (2 : ℤ) • β) :
    ∃ S : C(X, ℂ), ∀ x, a.toFun i (f x) = w x * S x ^ 2 := by
  obtain ⟨v, rfl⟩ := cls_surjective β
  rw [pullback_cls, ← cls_zsmul, ← cls_mul, cls_eq_cls_iff] at h
  obtain ⟨F, hF⟩ := h
  have hF' : ∀ x, Complex.circleArg (a.toFun i (f x)) = Circle.exp (F x) * (w x * v x ^ (2 : ℤ)) :=
    fun x => div_eq_iff_eq_mul.1 (hF x)
  have h1 : Continuous fun x => a.toFun i (f x) := (a.continuous_toFun i).comp f.continuous
  refine ⟨⟨fun x => (√‖a.toFun i (f x)‖ : ℝ) * (v x * Circle.exp (F x / 2) : Circle), ?_⟩,
    fun x => ?_⟩
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h1.norm)).mul
      (continuous_subtype_val.comp (v.continuous.mul (Circle.exp.continuous.comp (by fun_prop))))
  · have h2 : Circle.exp (F x / 2) ^ 2 = Circle.exp (F x) := by
      rw [← Circle.exp_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    refine (Complex.norm_mul_circleArg (a.toFun i (f x))).symm.trans ?_
    show _ = (w x : ℂ) * ((√‖a.toFun i (f x)‖ : ℝ) * (v x * Circle.exp (F x / 2) : Circle)) ^ 2
    rw [hF' x, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), ← Circle.coe_pow,
      mul_pow, h2, zpow_ofNat]
    simp only [Circle.coe_mul]
    ring

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]

/-- **The neck of genus two.** -/
theorem exists_isGenusTwoNeck (a : RootData (Fin 2) (Circle × R)) (o : Manifold.Orientation (𝓡 2) R)
    (hR : Surface.IsOfType R 2 0 0) {x : R} {γ : C(Circle, R)}
    (h : Odd (degree ⟨fun z => (z, x), by fun_prop⟩ (cls (a.direction 0)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls (a.direction 1)) -
      degree ⟨fun z => (z, x), by fun_prop⟩ (cls (a.direction 1)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls (a.direction 0)))) :
    ∃ (σ : R → Circle) (up low : ℂ → R) (d d' : Fin 3 → Fin 2 → ℤˣ) (p q : ℝ × ℂ → a.Cover),
      ContMDiff (𝓡 2) (𝓡 1) ∞ σ ∧ IsDoubleTorus (𝓡 2) up low ∧
      IsGenusTwoNeck ((𝓡 1).prod (𝓡 2)) d d' p q ∧ IsNeckTwist pairTwist d d' ∧
      (∀ x ∈ sheet, a.proj (p x) = productSheet σ up x) ∧
      ∀ x ∈ sheet, a.proj (q x) = productSheet σ low x := by
  have := hR.pathConnectedSpace
  have : LocallyPathConnectedSpace R :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) R
  let ι₁ : C(Circle, Circle × R) := ⟨fun z => (z, x), by fun_prop⟩
  let ι₂ : C(R, Circle × R) := ⟨fun y => (1, y), by fun_prop⟩
  let m : Fin 2 → ℤ := fun i => degree ι₁ (cls (a.direction i))
  let s : Fin 2 → H1 R := fun i => pullback ι₂ (cls (a.direction i))
  have hs : ∀ i, cls (a.direction i) = m i • cls ContinuousMap.fst +
      pullback ContinuousMap.snd (s i) := fun i => eq_degree_zsmul_add x _
  have h' : Odd (m 0 * degree γ (s 1) - m 1 * degree γ (s 0)) := h
  clear_value m s
  -- one of the functions winds an odd number of times round the circle
  obtain ⟨j, hj, hodd⟩ : ∃ j : Fin 2, Odd (m j) ∧
      Odd (degree γ (s (j + 1) - m (j + 1) • s j)) := by
    simp only [map_sub, map_zsmul, smul_eq_mul]
    rcases Int.even_or_odd (m 0) with h0 | h0
    · have h1 : Odd (m 1 * degree γ (s 0)) := by
        have := (h0.mul_right (degree γ (s 1))).sub_odd h'
        rwa [sub_sub_cancel] at this
      exact ⟨1, (Int.odd_mul.1 h1).1, (Int.odd_mul.1 h1).2.sub_even (h0.mul_right _)⟩
    · refine ⟨0, h0, ?_⟩
      have h1 : Even ((m 0 - 1) * degree γ (s 1)) := (h0.sub_odd odd_one).mul_right _
      have h2 : degree γ (s 1) - m 1 * degree γ (s 0) =
          m 0 * degree γ (s 1) - m 1 * degree γ (s 0) - (m 0 - 1) * degree γ (s 1) := by ring
      exact h2 ▸ h'.sub_even h1
  obtain ⟨c, k, hc, hk⟩ := exists_cls_eq_zsmul (a := s (j + 1) - m (j + 1) • s j)
    (fun h0 => by simp [h0] at hodd) x
  obtain ⟨σ, hσc, hσs⟩ := exists_contMDiff_cls_eq (-s j)
  have hσ : ContMDiff (𝓡 2) (𝓡 1) ∞ σ := fun y => by
    simpa only [comp_def, Complex.circleArg_coe] using
      (Complex.contMDiffAt_circleArg (σ y).coe_ne_zero).comp y (hσc y)
  have hko : Odd k := by
    rw [hk, map_zsmul, smul_eq_mul] at hodd
    exact (Int.odd_mul.1 hodd).1
  let f : C(Circle × R, Circle × R) := ⟨fun p => (p.1 * σ p.2, p.2), by fun_prop⟩
  let k' : Fin 2 → ℤ := fun i => if i = j then 0 else k
  have hf : ∀ i, pullback f (cls (a.direction i)) =
      m i • cls ContinuousMap.fst + pullback ContinuousMap.snd (s i - m i • s j) := fun i => by
    have h1 : ContinuousMap.fst.comp f = ContinuousMap.fst * σ.comp ContinuousMap.snd := rfl
    have h2 : ContinuousMap.snd.comp f = ContinuousMap.snd := rfl
    rw [hs i, map_add, map_zsmul, pullback_cls, h1, cls_mul, ← pullback_comp, h2, ← pullback_cls,
      hσs, map_neg, map_sub, map_zsmul]
    module
  have hβ : ∀ i, ∃ β, pullback f (cls (a.direction i)) =
      cls (ContinuousMap.fst ^ m i * c.comp ContinuousMap.snd ^ k' i) + (2 : ℤ) • β := fun i => by
    rw [hf i, cls_mul, cls_zsmul, cls_zsmul, ← pullback_cls]
    rcases eq_or_ne i j with rfl | hi
    · obtain ⟨l, hl⟩ := hj
      refine ⟨-l • pullback ContinuousMap.snd (s i), ?_⟩
      rw [show k' i = 0 from if_pos rfl, hl, map_sub, map_zsmul]
      module
    · obtain rfl : i = j + 1 := by omega
      exact ⟨0, by rw [hk, map_zsmul, smul_zero, add_zero, show k' (j + 1) = k from if_neg hi]⟩
  choose β hβ using hβ
  choose S hS using fun i => a.exists_eq_mul_sq i f _ (hβ i)
  obtain ⟨up, low, θ, θ', hul, hθ⟩ := exists_isDoubleTorus o hR hc
  obtain ⟨p, q, hpq, hp, hq⟩ := hul.exists_isGenusTwoNeck hσ (fun i => (S i).continuous)
    (fun i ζ x => hS i (ζ, x)) hθ
  have h1 : pairTwist 1 = 1 := by simp [pairTwist]
  refine ⟨σ, up, low, _, _, p, q, hσ, hul, hpq, ⟨Or.inl h1, Or.inl h1, Or.inl h1,
    pairTwist_anticommute ?_⟩, hp, hq⟩
  fin_cases j
  · simpa [k'] using hj.mul hko
  · simpa [k'] using hj.mul hko

/-- **The framed neck of genus two.** -/
theorem exists_frame_isGenusTwoNeck (a : RootData (Fin 2) (Circle × R))
    (o : Manifold.Orientation (𝓡 2) R) (hR : Surface.IsOfType R 2 0 0) {x : R} {γ : C(Circle, R)}
    (h : Odd (degree ⟨fun z => (z, x), by fun_prop⟩ (cls (a.direction 0)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls (a.direction 1)) -
      degree ⟨fun z => (z, x), by fun_prop⟩ (cls (a.direction 1)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls (a.direction 0)))) :
    ∃ (f : Fin 3 → (w : Circle × R) → TangentSpace ((𝓡 1).prod (𝓡 2)) w)
      (d d' : Fin 3 → Fin 2 → ℤˣ) (p q : ℝ × ℂ → a.Cover),
      IsLocalFrameOn ((𝓡 1).prod (𝓡 2)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ∞
        f univ ∧
      IsGenusTwoNeck ((𝓡 1).prod (𝓡 2)) d d' p q ∧ IsNeckTwist pairTwist d d' ∧
      ∀ i, ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
        a.liftFrame f i (p x) = mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡 2)) p x (sheetBasis i) := by
  obtain ⟨σ, up, low, d, d', p, q, hσ, hul, hpq, hd, hp, -⟩ := a.exists_isGenusTwoNeck o hR h
  obtain ⟨f, hf, hf'⟩ := hul.exists_frame hσ
  exact ⟨f, d, d', p, q, hf, hpq, hd, fun i x hx =>
    liftFrame_eq_mfderiv hpq.isSheet_up hp (widePlane_subset hx) (hf' i x hx)⟩

end RootData

end FurtherProofs.PropertyP
