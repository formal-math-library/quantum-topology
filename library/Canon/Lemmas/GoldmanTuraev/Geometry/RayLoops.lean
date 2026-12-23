/-
Loops in the plane without the feet: pushing them into a surface, and loops with one letter.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.SlitPlane
import Canon.Lemmas.Goldman.Loops.FreeClass
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Loops in the slit plane

A map of the plane without the feet pushes its fundamental group forward, and the free class of
the image of an element is that of the image of any closed curve it comes from.  A fixed broken
line around a foot, and a small clockwise circle about it, are one letter.

## Main results

* `GoldmanTuraev.Rays.push`: the homomorphism.
* `GoldmanTuraev.Rays.freeClassOf_push_holOf`, `GoldmanTuraev.Rays.freeClassOf_push_circle`:
  the free classes of the images.
* `GoldmanTuraev.Rays.holOf_rayLoop`: the broken line is one letter.
* `GoldmanTuraev.Rays.hol_smallCircle`: the small circle is one letter.
-/

open Set Filter Topology
open scoped Real unitInterval

noncomputable section

namespace GoldmanTuraev

namespace Rays

variable {n : ℕ} (R : Rays n) {S : Type*} [TopologicalSpace S] {o b : S}

/-- The homomorphism of fundamental groups of a map, moved along a path to another base point. -/
def push (r : C(R.space, S)) (hb : r R.basePoint = o) (s : Path.Homotopic.Quotient b o) :
    R.Pi →* (FundamentalGroup S b)ᵐᵒᵖ where
  toFun z := .op (FundamentalGroup.fromPath
    ((s.trans (((FundamentalGroup.toPath z.unop).map r).cast hb.symm hb.symm)).trans s.symm))
  map_one' := by
    subst hb
    show MulOpposite.op (FundamentalGroup.fromPath ((s.trans
      ((Path.Homotopic.Quotient.refl R.basePoint).map r |>.cast rfl rfl)).trans s.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
      show (Path.refl R.basePoint).map r.continuous = Path.refl (r R.basePoint) from rfl,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.cast_rfl_rfl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
    rfl
  map_mul' z w := by
    subst hb
    rw [← MulOpposite.op_mul]
    congr 1
    show _ = Path.Homotopic.Quotient.trans _ _
    have h : ∀ γ δ : Path.Homotopic.Quotient R.basePoint R.basePoint,
        (γ.trans δ).map r = (γ.map r).trans (δ.map r) := fun γ δ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
      induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
      rfl
    show (s.trans ((((FundamentalGroup.toPath z.unop).trans
      (FundamentalGroup.toPath w.unop)).map r).cast rfl rfl)).trans s.symm = _
    rw [h, Path.Homotopic.Quotient.cast_rfl_rfl]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [← Path.Homotopic.Quotient.trans_assoc s.symm s, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]

variable {R}

/-- Loops with the same values have the same free class. -/
theorem freeClassOf_mk_congr {p q : S} (c : Path p p) (c' : Path q q) (h : ∀ t, c t = c' t) :
    Goldman.freeClassOf (.mk c) = Goldman.freeClassOf (.mk c') := by
  rw [← Goldman.mk_eq_freeClassOf c' (Goldman.circleMapOfLoop c)
    fun t => (Goldman.circleMapOfLoop_exp c t).trans (h t), ← Goldman.mk_eq_freeClassOf c
    (Goldman.circleMapOfLoop c) (Goldman.circleMapOfLoop_exp c)]

variable (R)

/-- The image of the element of a loop has the free class of the image loop. -/
theorem freeClassOf_push_holOf (r : C(R.space, S)) (hb : r R.basePoint = o)
    (s : Path.Homotopic.Quotient b o) {q : R.space} (c : Path q q) :
    Goldman.freeClassOf (FundamentalGroup.toPath (R.push r hb s (R.holOf (.mk c))).unop) =
      Goldman.freeClassOf (.mk (c.map r.continuous)) := by
  subst hb
  show Goldman.freeClassOf ((s.trans (((((R.tail q).trans (.mk c)).trans
    (R.tail q).symm).map r).cast rfl rfl)).trans s.symm) = _
  rw [Goldman.freeClassOf_conj, Path.Homotopic.Quotient.cast_rfl_rfl]
  induction R.tail q using Path.Homotopic.Quotient.ind with | mk τ =>
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Goldman.freeClassOf_conj]

/-- The image of the element of a loop at the base point. -/
theorem push_holOf_basePoint (r : C(R.space, S)) (hb : r R.basePoint = o)
    (s : Path.Homotopic.Quotient b o) (c : Path R.basePoint R.basePoint) :
    R.push r hb s (R.holOf (.mk c)) = .op (FundamentalGroup.fromPath
      ((s.trans (.mk ((c.map r.continuous).cast hb.symm hb.symm))).trans s.symm)) := by
  subst hb
  rw [holOf, R.tail_basePoint, Path.Homotopic.Quotient.refl_trans,
    show (Path.Homotopic.Quotient.refl R.basePoint).symm = .refl R.basePoint by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm],
    Path.Homotopic.Quotient.trans_refl]
  rfl

/-- A loop of a map of the circle. -/
def circleLoop (g : C(Circle, R.space)) : Path (g 1) (g 1) where
  toFun t := g (Circle.exp (2 * π * t))
  source' := by simp
  target' := by simp

/-- The element of a closed curve, pushed forward, has the free class of the image curve. -/
theorem freeClassOf_push_circle (r : C(R.space, S)) (hb : r R.basePoint = o)
    (s : Path.Homotopic.Quotient b o) (g : C(Circle, R.space)) (f : C(ℝ, R.space))
    (hf : ∀ t, f t = g (Circle.exp t)) :
    Goldman.freeClassOf (FundamentalGroup.toPath (R.push r hb s (R.hol f 0 (2 * π))).unop) =
      Goldman.FreeLoopClass.mk (r.comp g) := by
  have h0 : f 0 = g 1 := by simp [hf]
  have h1 : f (2 * π) = g 1 := by simp [hf]
  have hp : R.piece f 0 (2 * π) = (Path.Homotopic.Quotient.mk (R.circleLoop g)).cast h0 h1 := by
    rw [piece, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    simp [circleLoop, hf, AffineMap.lineMap_apply_module, mul_comm]
  rw [hol, hp, holOf_cast, freeClassOf_push_holOf,
    Goldman.mk_eq_freeClassOf ((R.circleLoop g).map r.continuous) (r.comp g) fun t => rfl]

/-- A path of the plane that avoids the feet, as a path of the plane without the feet. -/
def liftPath {A B : EuclideanSpace ℝ (Fin 2)} (γ : Path A B) (h : ∀ t, γ t ∈ R.space) :
    Path (⟨A, by simpa using h 0⟩ : R.space) ⟨B, by simpa using h 1⟩ where
  toFun t := ⟨γ t, h t⟩
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

theorem holOf_liftPath_trans {A B C : EuclideanSpace ℝ (Fin 2)} (γ : Path A B) (δ : Path B C)
    (h : ∀ t, γ t ∈ R.space) (h' : ∀ t, δ t ∈ R.space) (h'' : ∀ t, γ.trans δ t ∈ R.space) :
    R.holOf (.mk (R.liftPath (γ.trans δ) h'')) =
      R.holOf (.mk (R.liftPath γ h)) * R.holOf (.mk (R.liftPath δ h')) := by
  rw [← holOf_trans, ← Path.Homotopic.Quotient.mk_trans]
  congr 2
  ext1
  funext t
  refine Subtype.ext ?_
  show γ.trans δ t = ((R.liftPath γ h).trans (R.liftPath δ h') t).1
  simp only [Path.trans_apply]
  split_ifs <;> rfl

theorem holOf_liftPath_segment {A B : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ t, Path.segment A B t ∈ R.space) :
    R.holOf (.mk (R.liftPath (Path.segment A B) h)) = R.segHol A B := by
  have hs : segment ℝ A B ⊆ R.space := by
    rw [← Path.range_segment]
    rintro _ ⟨t, rfl⟩
    exact h t
  rw [segHol, dif_pos hs]
  rfl

end Rays

/-- The broken line from `o` at the level of `o` to the abscissa `a`, up to the height `H`, over
to the abscissa `b`, down to the level of `o` and back. -/
def rayLoop (o : EuclideanSpace ℝ (Fin 2)) (a b H : ℝ) : Path o o :=
  ((((Path.segment o !₂[a, o 1]).trans (Path.segment !₂[a, o 1] !₂[a, H])).trans
    (Path.segment !₂[a, H] !₂[b, H])).trans (Path.segment !₂[b, H] !₂[b, o 1])).trans
    (Path.segment !₂[b, o 1] o)

/-- Where the broken line runs. -/
theorem rayLoop_cases (o : EuclideanSpace ℝ (Fin 2)) (a b H : ℝ) (t : I) :
    rayLoop o a b H t 1 = o 1 ∨ rayLoop o a b H t 0 = a ∨ rayLoop o a b H t 0 = b ∨
      rayLoop o a b H t 1 = H := by
  simp only [rayLoop, Path.trans_apply]
  split_ifs <;> simp [AffineMap.lineMap_apply_module] <;> ring_nf <;> simp

namespace Rays

variable {n : ℕ} (R : Rays n) (k : Fin n) {a b H : ℝ} (ha : a < R.foot k 0) (hb : R.foot k 0 < b)
  (hH : ∀ i, R.foot i 1 < H) (hother : ∀ i, i ≠ k → R.foot i 0 ∉ Icc a b)

include ha hb hH hother in
theorem rayLoop_mem_space (t : I) : rayLoop R.base a b H t ∈ R.space := by
  rintro ⟨i, hi⟩
  rcases rayLoop_cases R.base a b H t with h | h | h | h <;> rw [← hi] at h
  · exact (R.below i).ne' h
  · rcases eq_or_ne i k with rfl | hik
    · exact ha.ne' h
    · exact hother i hik ⟨h.ge, h.le.trans (ha.trans hb).le⟩
  · rcases eq_or_ne i k with rfl | hik
    · exact hb.ne h
    · exact hother i hik ⟨(ha.trans hb).le.trans h.ge, h.le⟩
  · exact (hH i).ne h

include ha hb hH hother in
/-- **The broken line around one foot is one letter.** -/
theorem holOf_rayLoop (ht : ∀ t, rayLoop R.base a b H t ∈ R.space) :
    R.holOf (.mk (R.liftPath (rayLoop R.base a b H) ht)) = R.gen k := by
  have hne : ∀ i, R.foot i 0 ≠ a ∧ R.foot i 0 ≠ b := fun i => by
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨ha.ne', hb.ne⟩
    · exact ⟨fun h => hother i hik ⟨h.ge, h.le.trans (ha.trans hb).le⟩,
        fun h => hother i hik ⟨(ha.trans hb).le.trans h.ge, h.le⟩⟩
  have hlow : ∀ x y : EuclideanSpace ℝ (Fin 2), x 1 = R.base 1 → y 1 = R.base 1 →
      segment ℝ x y ⊆ R.slit := by
    rintro x y hx hy _ ⟨u, v, -, -, huv, rfl⟩ i -
    obtain rfl : v = 1 - u := by linarith
    have := R.below i
    simp [hx, hy]
    linarith
  have hvert : ∀ (c : ℝ), (∀ i, R.foot i 0 ≠ c) → ∀ y z : ℝ,
      segment ℝ (!₂[c, y] : EuclideanSpace ℝ (Fin 2)) !₂[c, z] ⊆ R.slit := by
    rintro c hc y z _ ⟨u, v, -, -, huv, rfl⟩ i hi
    obtain rfl : v = 1 - u := by linarith
    refine absurd ?_ (hc i)
    simp at hi
    linarith
  have hW : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | ∀ i, R.foot i 1 < p 1} := by
    simp only [ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_gt (EuclideanSpace.projₗ 1).isLinear _
  have hWs : {p : EuclideanSpace ℝ (Fin 2) | ∀ i, R.foot i 1 < p 1} ⊆ R.space := by
    rintro p hp ⟨i, rfl⟩
    exact lt_irrefl _ (hp i)
  set η := min (R.gap / 2) (min (R.foot k 0 - a) (b - R.foot k 0))
  have hη : 0 < η := lt_min (half_pos R.gap_pos) (lt_min (sub_pos.2 ha) (sub_pos.2 hb))
  have hηg : η < R.gap := (min_le_left _ _).trans_lt (by linarith [R.gap_pos])
  have hηa : η ≤ R.foot k 0 - a := (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ b - R.foot k 0 := (min_le_right _ _).trans (min_le_right _ _)
  have hside : ∀ x y : ℝ, (∀ z ∈ uIcc x y, ∀ i, R.foot i 0 ≠ z) →
      segment ℝ (!₂[x, H] : EuclideanSpace ℝ (Fin 2)) !₂[y, H] ⊆ R.slit := by
    rintro x y hxy _ ⟨u, v, hu, hv, huv, rfl⟩ i hi
    obtain rfl : v = 1 - u := by linarith
    refine absurd ?_ (hxy (u * x + (1 - u) * y)
      (segment_eq_uIcc x y ▸ ⟨u, 1 - u, hu, hv, by ring, rfl⟩) i)
    simpa using hi.symm
  have htop : R.segHol !₂[a, H] !₂[b, H] = R.gen k := by
    have hmem : ∀ x : ℝ, (!₂[x, H] : EuclideanSpace ℝ (Fin 2)) ∈
        {p : EuclideanSpace ℝ (Fin 2) | ∀ i, R.foot i 1 < p 1} := fun x i => by simpa using hH i
    have hstrip : ∀ x : ℝ, |x - R.foot k 0| < R.gap →
        (!₂[x, H] : EuclideanSpace ℝ (Fin 2)) ∈ R.strip k := fun x hx => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      refine ⟨by simpa using hH k, ?_⟩
      simp
      constructor <;> linarith
    rw [← R.segHol_trans hW hWs (hmem a) (hmem (R.foot k 0 - η)) (hmem b),
      ← R.segHol_trans hW hWs (hmem (R.foot k 0 - η)) (hmem (R.foot k 0 + η)) (hmem b),
      R.segHol_strip (hstrip (R.foot k 0 - η) (by simpa [abs_of_pos hη] using hηg))
        (hstrip (R.foot k 0 + η) (by simpa [abs_of_pos hη] using hηg)) (by simp [hη])
        (by simp [hη]),
      R.segHol_eq_one (hside _ _ fun z hz i => ?_), R.segHol_eq_one (hside _ _ fun z hz i => ?_),
      one_mul, mul_one]
    · rw [uIcc_of_le (by linarith)] at hz
      rcases eq_or_ne i k with rfl | hik
      · exact ne_of_lt (lt_of_lt_of_le (by linarith) hz.1)
      · exact fun h => hother i hik ⟨h ▸ le_trans (by linarith) hz.1, h ▸ hz.2⟩
    · rw [uIcc_of_le (by linarith)] at hz
      rcases eq_or_ne i k with rfl | hik
      · exact (hz.2.trans_lt (by linarith)).ne'
      · exact fun h => hother i hik ⟨h ▸ hz.1, h ▸ hz.2.trans (by linarith)⟩
  have hseg : ∀ {A B : EuclideanSpace ℝ (Fin 2)}, segment ℝ A B ⊆ R.space →
      ∀ t, Path.segment A B t ∈ R.space := fun h t =>
    h ((Path.range_segment _ _).subset ⟨t, rfl⟩)
  have h1 := hseg ((hlow R.base !₂[a, R.base 1] rfl (by simp)).trans R.slit_subset_space)
  have h2 := hseg ((hvert a (fun i => (hne i).1) (R.base 1) H).trans R.slit_subset_space)
  have h3 := hseg ((hW.segment_subset (x := !₂[a, H]) (y := !₂[b, H])
    (fun i => by simpa using hH i) fun i => by simpa using hH i).trans hWs)
  have h4 := hseg ((hvert b (fun i => (hne i).2) H (R.base 1)).trans R.slit_subset_space)
  have h5 := hseg ((hlow !₂[b, R.base 1] R.base (by simp) rfl).trans R.slit_subset_space)
  have hsplit : ∀ {A B C : EuclideanSpace ℝ (Fin 2)} (γ : Path A B) (δ : Path B C),
      (∀ t, γ t ∈ R.space) → (∀ t, δ t ∈ R.space) → ∀ t, γ.trans δ t ∈ R.space :=
    fun γ δ hγ hδ t => by
      simp only [Path.trans_apply]
      split_ifs
      exacts [hγ _, hδ _]
  have h12 := hsplit _ _ h1 h2
  have h123 := hsplit _ _ h12 h3
  have h1234 := hsplit _ _ h123 h4
  unfold rayLoop at ht ⊢
  rw [R.holOf_liftPath_trans _ _ h1234 h5 ht, R.holOf_liftPath_trans _ _ h123 h4,
    R.holOf_liftPath_trans _ _ h12 h3, R.holOf_liftPath_trans _ _ h1 h2,
    R.holOf_liftPath_segment, R.holOf_liftPath_segment, R.holOf_liftPath_segment,
    R.holOf_liftPath_segment, R.holOf_liftPath_segment, htop,
    R.segHol_eq_one (hlow _ _ rfl (by simp)), R.segHol_eq_one (hvert a (fun i => (hne i).1) _ _),
    R.segHol_eq_one (hvert b (fun i => (hne i).2) _ _),
    R.segHol_eq_one (hlow _ _ (by simp) rfl), one_mul, one_mul, mul_one, mul_one]

/-- **A small clockwise circle about a foot is one letter.** -/
theorem hol_smallCircle {η : ℝ} (hη : 0 < η) (hηg : η < R.gap) (f : C(ℝ, R.space))
    (hf : ∀ t, (f t).1 = R.foot k + η • !₂[Real.cos t, -Real.sin t]) :
    R.hol f 0 (2 * π) = R.gen k := by
  have hpi := Real.pi_pos
  have hx : ∀ τ, (f τ).1 0 = R.foot k 0 + η * Real.cos τ := fun τ => by simp [hf]
  have hy : ∀ τ, (f τ).1 1 = R.foot k 1 - η * Real.sin τ := fun τ => by simp [hf, sub_eq_add_neg]
  have hsin : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  rw [R.hol_eq_of_crossesAt f (l := (k, true)) (show 0 < 3 * π / 2 by positivity)
    (show 3 * π / 2 < 2 * π by linarith) ⟨?_, ?_, ?_⟩ fun τ hτ hne i hi => ?_]
  · simp [toPi, FreeGroup.lift_mk]
  · simp [hx, hcos]
  · simp only [hy, hsin]
    linarith
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds (show 3 * π / 2 < 3 * π / 2 + π by linarith)).and
        (eventually_gt_nhds (show 3 * π / 2 - π < 3 * π / 2 by linarith))),
      self_mem_nhdsWithin] with τ hτ hne
    simp only [if_true, hx]
    rw [show Real.cos τ = Real.sin (τ - 3 * π / 2) by
      rw [Real.sin_sub, hsin, hcos]; ring]
    rcases lt_or_gt_of_ne (sub_ne_zero.2 (show τ ≠ 3 * π / 2 from hne)) with h | h
    · have := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)
      nlinarith [mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hη this) h]
    · have := Real.sin_pos_of_pos_of_lt_pi h (by linarith)
      nlinarith [mul_pos (mul_pos hη this) h]
  · have hik : i = k := R.eq_of_abs_sub_lt_gap (by
      rw [← hi, hx, add_sub_cancel_left, abs_mul, abs_of_pos hη]
      exact (mul_le_of_le_one_right hη.le (Real.abs_cos_le_one τ)).trans_lt hηg)
    subst hik
    rw [hx, add_eq_left, mul_eq_zero, or_iff_right hη.ne', Real.cos_eq_zero_iff] at hi
    obtain ⟨j, rfl⟩ := hi
    have hj0 : (-1 : ℝ) < j := by nlinarith [hτ.1]
    have hj1 : (j : ℝ) < 2 := by nlinarith [hτ.2]
    have : j = 0 ∨ j = 1 := by
      have : (-1 : ℤ) < j := by exact_mod_cast hj0
      have : j < (2 : ℤ) := by exact_mod_cast hj1
      omega
    rcases this with rfl | rfl
    · rw [hy]
      simp only [Int.cast_zero, mul_zero, zero_add, one_mul, Real.sin_pi_div_two]
      linarith
    · exact absurd (by push_cast; ring) hne

end Rays

end GoldmanTuraev

end
