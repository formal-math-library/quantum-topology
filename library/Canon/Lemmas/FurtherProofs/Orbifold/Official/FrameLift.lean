/-
Lifts of bifold bundles from frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftedFrames

/-!
# Lifts from frames

Frames of a bifold bundle over open sets of regular points and unit quaternions over the changes
between them, with the cocycle law, give a lift of the bundle to determinant one.

## Main result

* `FurtherProofs.Orbifold.Official.exists_spinLift_of_frames`: the lift.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.Marking (exists_continuousOn_lifts)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- **A lift from frames** `G` over the open sets `V` and unit quaternions `q` over the changes
between them.  Its pieces include all on which one of the frames has a continuous lift. -/
theorem exists_spinLift_of_frames {ι : Type*} {V : ι → Set M} (hV : ∀ a, IsOpen (V a))
    (hVS : ∀ a, V a ⊆ Sᶜ) {G : ι → FrameZeroForm A} (hG : ∀ a, IsFrameOver P (V a) (G a))
    {q : ι → ι → M → ℍ[ℝ]} (hq : ∀ a b, ContinuousOn (q a b) (V a ∩ V b))
    (hqG : ∀ a b i x, A.IsRegularPoint i x → A.chart i x ∈ V a ∩ V b →
      LiftsRotation (q a b (A.chart i x)) (star (G a i x) * G b i x))
    (hqq : ∀ a b c, ∀ m ∈ V a ∩ V b ∩ V c, q a b m * q b c m = q a c m) :
    ∃ (L : SpinLift P (⋃ a, V a)) (s : ι → A.Index × Set (Coord n) → Coord n → ℍ[ℝ]),
      (∀ a, IsLiftedFrame L (V a) (G a) (s a)) ∧
      (∀ a b, ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ V a ∩ V b →
        s b p x = s a p x * q a b (A.chart p.1 x)) ∧
      ∀ a i D (κ : Coord n → ℍ[ℝ]), IsOpen D →
        (∀ x ∈ D, A.IsRegularPoint i x ∧ A.chart i x ∈ V a) → ContinuousOn κ D →
          (∀ x ∈ D, LiftsRotation (κ x) (G a i x)) → (i, D) ∈ L.pieces := by
  let Z (p : A.Index × Set (Coord n)) : Prop := IsOpen p.2 ∧ ∃ a,
    (∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ V a) ∧
      ∃ κ : Coord n → ℍ[ℝ], ContinuousOn κ p.2 ∧ ∀ x ∈ p.2, LiftsRotation (κ x) (G a p.1 x)
  cases isEmpty_or_nonempty ι
  · exact ⟨⟨∅, nofun, fun m hm => by simp at hm, fun _ _ _ _ => 1, nofun, nofun, nofun⟩,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  choose! a ha κ hκ hκ' using fun p (hp : Z p) => hp.2
  have hs {p} (hp : Z p) {x} (hx : x ∈ p.2) : star (κ p x) * κ p x = 1 :=
    (unit_mul_star (hκ' p hp x hx).1).2
  -- the changes of frames in a chart
  have hm {p p'} (hp : Z p) (hp' : Z p') {x y} (hx : x ∈ p.2) (hy : y ∈ p'.2)
      (e : A.chart p.1 x = A.chart p'.1 y) : A.chart p.1 x ∈ V (a p') ∩ V (a p) :=
    ⟨e ▸ (ha p' hp' y hy).2, (ha p hp x hx).2⟩
  have hκq {p} (hp : Z p) {x} (hx : x ∈ p.2) {b} (hb : A.chart p.1 x ∈ V b) :
      LiftsRotation (κ p x * q (a p) b (A.chart p.1 x)) (G b p.1 x) := by
    have h1 := hκ' p hp x hx
    have h2 := lifts_mul h1 (hqG (a p) b p.1 x (ha p hp x hx).1 ⟨(ha p hp x hx).2, hb⟩)
    rwa [← mul_assoc, (lifts_star h1).2, one_mul] at h2
  let L : SpinLift P (⋃ a, V a) :=
    { pieces := {p | Z p}
      isOpen_piece := fun p hp => ⟨hp.1, fun x hx =>
        ⟨(ha p hp x hx).1, mem_iUnion.2 ⟨_, (ha p hp x hx).2⟩⟩⟩
      exists_piece := fun m hm => by
        obtain ⟨b, hb⟩ := mem_iUnion.1 hm
        obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A (hVS b hb)
        obtain ⟨N, c, hN, hxN, hNO, hc, hc'⟩ := exists_continuousOn_lifts
          (((A.continuousOn_chart i).mono fun _ h => h.1).isOpen_inter_preimage
            (isOpen_isRegularPoint A i) (hV b)) ((hG b).continuousOn i)
              (fun x hx => (hG b).isRotation hx.1 hx.2) ⟨hx, hb⟩
        exact ⟨(i, N), ⟨hN, b, fun x hx => hNO hx, c, hc, hc'⟩, x, hxN, rfl⟩
      lift := fun p p' x y => κ p' y * q (a p') (a p) (A.chart p.1 x) * star (κ p x)
      liftsRotation := fun p hp p' hp' x hx y hy e => by
        have h1 := lifts_star (hκ' p hp x hx)
        have h2 := (hG (a p)).mul_eq (ha p hp x hx).1 (ha p' hp' y hy).1 e (ha p hp x hx).2
        have h3 := lifts_mul (hκq hp' hy (b := a p) (e ▸ (ha p hp x hx).2)) h1.1
        rwa [← h2, mul_assoc (P.transition _ _ _ _), h1.2, mul_one, ← e] at h3
      lift_comp := fun p hp p' hp' o ho x hx y hy z hz e e' => by
        rw [← hqq (a o) (a p') (a p) _ ⟨⟨(e.trans e') ▸ (ha o ho z hz).2, (hm hp hp' hx hy e).1⟩,
          (ha p hp x hx).2⟩, ← e]
        simp only [mul_assoc]
        rw [← mul_assoc (star (κ p' y)), hs hp' hy, one_mul]
      continuousOn_lift := fun p hp p' hp' U ψ h =>
        (((hκ p' hp').comp (h.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2).mul
          ((hq _ _).comp ((A.continuousOn_chart p.1).mono fun r hr => (ha p hp r hr.1.2).1.1)
            fun r hr => hm hp hp' hr.1.2 hr.2 (h.2.2.2.2 r hr.1.1).symm)).mul
              ((hκ p hp).mono fun r hr => hr.1.2).star }
  refine ⟨L, fun b p x => κ p x * q (a p) b (A.chart p.1 x), fun b => ⟨fun hp hx hb => hκq hp hx hb,
    fun {p p' x y} hp hp' hx hy e hb => ?_, fun {p} hp => ?_⟩, fun b c p hp x hx hbc => ?_,
    fun b i D k hD h hk hk' => ⟨hD, b, h, k, hk, hk'⟩⟩
  · show κ p' y * q (a p') (a p) _ * star (κ p x) * (κ p x * q (a p) b _) = κ p' y * q (a p') b _
    rw [← e, ← hqq (a p') (a p) b _ ⟨hm hp hp' hx hy e, hb⟩]
    simp only [mul_assoc]
    rw [← mul_assoc (star (κ p x)), hs hp hx, one_mul]
  · exact ((hκ p hp).mono fun _ hx => hx.1).mul ((hq _ _).comp ((A.continuousOn_chart p.1).mono
      fun r hr => (ha p hp r hr.1).1.1) fun r hr => ⟨(ha p hp r hr.1).2, hr.2⟩)
  · rw [mul_assoc, hqq (a p) b c _ ⟨⟨(ha p hp x hx).2, hbc.1⟩, hbc.2⟩]

end FurtherProofs.Orbifold.Official
