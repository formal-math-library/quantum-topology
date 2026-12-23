/-
The diagrams of loops and parallel lines in the punctured torus, and the links labelled by pairs
of integers.
-/
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedDiagrams
import Canon.Lemmas.Torus.Puncture
import Canon.Skein.TorusMulticurve
import Canon.Surface.Multicurve
import Canon.Surface.Peripheral

/-!
# Loops and parallel lines in the punctured torus

`Canon.Skein.Torus.latticeDiagram` draws `k` concentric loops round the puncture `(-1, -1)` of the
torus and `n` lines of one primitive slope `(p, q)`.  The official link with the label `(n p, n q)`
is `Skein.puncturedTorusMulticurve`, in the torus without `(1, 1)`.  Multiplication by `(-1, -1)`
carries the one punctured torus to the other.  It is shown here that it carries the diagram to a
set which is isotopic to the labelled link together with `k` disjoint peripheral loops.
-/

open Canon.Skein.Torus Set Function Real

noncomputable section

namespace Published2.Links.LatticeDiagram

/-! ### Isotopies of compact systems -/

/-- A continuous family of injective maps of a compact space moves the first image onto the
last one. -/
theorem isotopicB_range {K X : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X]
    [T2Space X] {f : unitInterval → K → X} (hf : Continuous (uncurry f))
    (hi : ∀ t, Injective (f t)) : Surface.IsotopicB (range (f 0)) (range (f 1)) := by
  have hc (t : unitInterval) : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  have he (t : unitInterval) : Topology.IsEmbedding (f t) :=
    ((hc t).isClosedEmbedding (hi t)).isEmbedding
  let e : K ≃ₜ range (f 0) := (he 0).toHomeomorph
  have hx (x : range (f 0)) : f 0 (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨fun y => f y.1 (e.symm y.2), ?_, fun t => (he t).comp e.symm.isEmbedding, hx, ?_⟩
  · exact hf.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  · exact e.symm.surjective.range_comp (f 1)

variable {p q : ℤ}

/-! ### Systems of loops and lines round the point `(1, 1)` -/

/-- Concentric loops of the radii `ρ` round the point `(1, 1)` of the torus and lines of the slope
`(p, q)` with the offsets `d`. -/
def system (p q : ℤ) {k n : ℕ} (ρ : Fin k → ℝ) (d : Fin n → ℝ) :
    (Fin k ⊕ Fin n) × Circle → Circle × Circle
  | (.inl i, z) => Torus.discMap (ρ i * z)
  | (.inr j, z) => slopePoint p q (d j) * (z ^ p, z ^ q)

/-- The slope map on a line of the system. -/
theorem slopeMap_line_eq (h : IsCoprime p q) (c : ℝ) (z : Circle) :
    slopeMap p q (slopePoint p q c * (z ^ p, z ^ q)) = Circle.exp c := by
  rw [slopeMap_mul, slopeMap_slopePoint h, slopeMap, ← zpow_mul, ← zpow_mul, mul_comm q p,
    mul_inv_cancel, mul_one]

/-- The points of a line of the system. -/
theorem range_line_eq (h : IsCoprime p q) (c : ℝ) :
    (range fun z : Circle => slopePoint p q c * (z ^ p, z ^ q)) =
      {x | slopeMap p q x = Circle.exp c} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, rfl⟩
    exact slopeMap_line_eq h c z
  · rw [← slopeMap_slopePoint h c] at hx
    obtain ⟨t, ht⟩ := (Set.ext_iff.1 (range_curve_eq (slopePoint p q c) h) x).2 hx
    refine ⟨Circle.exp (2 * π * t), ?_⟩
    rw [← ht]
    show _ = line _ p q t
    rw [line]
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_mul, Prod.snd_mul, ← Circle.exp_intCast_mul]
      congr 2
      ring

/-- The slope map on a loop of the system. -/
theorem slopeMap_discMap (w : ℂ) :
    slopeMap p q (Torus.discMap w) = Circle.exp (q * w.re - p * w.im) :=
  slopeMap_exp p q _ _

/-- Two numbers between `0` and `2 π` with the same point of the circle are equal. -/
theorem eq_of_exp_eq {a b : ℝ} (ha : a ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π))
    (h : Circle.exp a = Circle.exp b) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : (-1 : ℝ) < m := by nlinarith [pi_pos, ha.1, hb.2]
  have h2 : (m : ℝ) < 1 := by nlinarith [pi_pos, ha.2, hb.1]
  have h1' : -1 < m := mod_cast h1
  have h2' : m < 1 := mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- Loops of different radii at most one and lines of different offsets are disjoint simple closed
curves if the lines stay away from the loops. -/
theorem injective_system (h : IsCoprime p q) {k n : ℕ} {ρ : Fin k → ℝ} {d : Fin n → ℝ}
    (hρ : ∀ i, ρ i ∈ Ioc (0 : ℝ) 1) (hρi : Injective ρ) (hd : ∀ j, d j ∈ Ioo 0 (2 * π))
    (hdi : Injective d) (hρd : ∀ i j, ρ i * (|(p : ℝ)| + |(q : ℝ)|) < d j ∧
      d j < 2 * π - ρ i * (|(p : ℝ)| + |(q : ℝ)|)) : Injective (system p q ρ d) := by
  have hn (i : Fin k) (z : Circle) : ‖(ρ i : ℂ) * z‖ = ρ i := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (hρ i).1.le]
  have hb (i : Fin k) (z : Circle) : (ρ i : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hn]
    exact (hρ i).2
  -- a loop and a line
  have hne (i : Fin k) (j : Fin n) (z w : Circle) :
      Torus.discMap (ρ i * z) ≠ slopePoint p q (d j) * (w ^ p, w ^ q) := fun e => by
    have e' := congrArg (slopeMap p q) e
    rw [slopeMap_line_eq h, slopeMap_discMap] at e'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e'
    have hre := (Complex.abs_re_le_norm ((ρ i : ℂ) * z)).trans_eq (hn i z)
    have him := (Complex.abs_im_le_norm ((ρ i : ℂ) * z)).trans_eq (hn i z)
    have habs : |(q : ℝ) * ((ρ i : ℂ) * z).re - p * ((ρ i : ℂ) * z).im| ≤
        ρ i * (|(p : ℝ)| + |(q : ℝ)|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
    rw [hm] at habs
    obtain ⟨h1, h2⟩ := abs_le.1 habs
    obtain ⟨h3, h4⟩ := hρd i j
    have h5 : (m : ℝ) < 0 := by nlinarith [pi_pos]
    have h6 : (-1 : ℝ) < m := by nlinarith [pi_pos]
    have h5' : m < 0 := mod_cast h5
    have h6' : -1 < m := mod_cast h6
    omega
  rintro ⟨i | i, z⟩ ⟨j | j, w⟩ e
  · have e' := Torus.injOn_discMap (hb i z) (hb j w) e
    obtain rfl : i = j := hρi (by rw [← hn i z, e', hn])
    rw [Circle.coe_inj.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hρ i).1.ne') e')]
  · exact (hne i j z w e).elim
  · exact (hne j i w z e.symm).elim
  · have e' := congrArg (slopeMap p q) e
    simp only [system, slopeMap_line_eq h] at e'
    obtain rfl : i = j := hdi (eq_of_exp_eq (hd i) (hd j) e')
    obtain ⟨e1, e2⟩ := Prod.mk.inj (mul_left_cancel e)
    obtain ⟨u, v, huv⟩ := h
    have hz (z : Circle) : (z ^ p) ^ u * (z ^ q) ^ v = z := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p, mul_comm q, huv, zpow_one]
    rw [← hz z, e1, e2, hz]

/-- The loops and lines avoid the point `(1, 1)`. -/
theorem system_ne_one (h : IsCoprime p q) {k n : ℕ} {ρ : Fin k → ℝ} {d : Fin n → ℝ}
    (hρ : ∀ i, ρ i ∈ Ioc (0 : ℝ) 1) (hd : ∀ j, d j ∈ Ioo 0 (2 * π))
    (x : (Fin k ⊕ Fin n) × Circle) : system p q ρ d x ≠ 1 := by
  obtain ⟨i | j, z⟩ := x
  · refine fun e => ?_
    have hb : (ρ i : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        norm_of_nonneg (hρ i).1.le]
      exact (hρ i).2
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ i).1.ne') (Circle.coe_ne_zero z)
      ((Torus.discMap_eq_one_iff hb).1 e)
  · intro e
    have e' := congrArg (slopeMap p q) e
    simp only [system, slopeMap_line_eq h] at e'
    have h1 : slopeMap p q 1 = 1 := by simp [slopeMap]
    rw [h1] at e'
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 e'
    have h2 := hd j
    rw [hm] at h2
    have h3 : (0 : ℝ) < m := by nlinarith [pi_pos, h2.1]
    have h4 : (m : ℝ) < 1 := by nlinarith [pi_pos, h2.2]
    have h3' : 0 < m := mod_cast h3
    have h4' : m < 1 := mod_cast h4
    omega

/-- The system depends continuously on the radii and the offsets. -/
theorem continuous_system {k n : ℕ} {T : Type*} [TopologicalSpace T] {ρ : T → Fin k → ℝ}
    {d : T → Fin n → ℝ} (hρ : Continuous ρ) (hd : Continuous d) :
    Continuous fun y : T × ((Fin k ⊕ Fin n) × Circle) => system p q (ρ y.1) (d y.1) y.2 := by
  have key : Continuous fun y : (Fin k ⊕ Fin n) × (T × Circle) =>
      system p q (ρ y.2.1) (d y.2.1) (y.1, y.2.2) := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    obtain i | j := i
    · exact Torus.continuous_discMap.comp ((Complex.continuous_ofReal.comp
        ((continuous_apply i).comp (hρ.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd))
    · refine ((contMDiff_slopePoint p q).continuous.comp
        ((continuous_apply j).comp (hd.comp continuous_fst))).mul ?_
      exact (continuous_snd.zpow p).prodMk (continuous_snd.zpow q)
  exact key.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- The points of the system. -/
theorem range_system (h : IsCoprime p q) {k n : ℕ} (ρ : Fin k → ℝ) (d : Fin n → ℝ) :
    range (system p q ρ d) = (⋃ i, range fun z : Circle => Torus.discMap (ρ i * z)) ∪
      ⋃ j, {x | slopeMap p q x = Circle.exp (d j)} := by
  simp only [← range_line_eq h]
  ext x
  simp only [mem_range, mem_union, mem_iUnion, Prod.exists, Sum.exists]
  rfl

/-- A loop of the system is a peripheral loop of the punctured torus. -/
theorem isPeripheralLoop_loop {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Surface.IsPeripheralLoop {x : Surface.puncturedTorus |
      (x : Circle × Circle) ∈ range fun z : Circle => Torus.discMap (r * z)} := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  have hn (z : ℂ) : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, norm_of_nonneg hr.1.le]
  let f (z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0})) : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) :=
    ⟨r * z, by
      have hz := mem_closedBall_zero_iff.1 z.2.1
      refine ⟨mem_closedBall_zero_iff.2 ?_, mul_ne_zero hr0 z.2.2⟩
      rw [hn]
      exact mul_le_one₀ hr.2 (norm_nonneg _) hz⟩
  have hf : Topology.IsClosedEmbedding f := by
    have hm : Topology.IsEmbedding fun z : ℂ => (r : ℂ) * z :=
      (Homeomorph.mulLeft₀ (r : ℂ) hr0).isEmbedding
    refine ⟨(Topology.IsEmbedding.subtypeVal.of_comp_iff (f := f)).1
      (hm.comp Topology.IsEmbedding.subtypeVal), ?_⟩
    have hrange : range f = {z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ ≤ r} := by
      ext z
      refine ⟨?_, fun hz => ⟨⟨(r : ℂ)⁻¹ * z, ?_, mul_ne_zero (inv_ne_zero hr0) z.2.2⟩,
        Subtype.ext (mul_inv_cancel_left₀ hr0 _)⟩⟩
      · rintro ⟨w, rfl⟩
        show ‖(r : ℂ) * w‖ ≤ r
        rw [hn]
        exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 w.2.1)
      · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real,
          norm_of_nonneg hr.1.le, inv_mul_le_one₀ hr.1]
        exact hz
    rw [hrange]
    exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  refine ⟨Torus.puncturedDiscMap ∘ f, Torus.isClosedEmbedding_puncturedDiscMap.comp hf, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le, Circle.coe_ne_zero z⟩,
      Circle.norm_coe z, Subtype.ext hz⟩

/-- The equally spaced lines of the slope `(p, q)` are the link with the label `(n p, n q)`. -/
theorem iUnion_eq_torusMulticurve (n : ℕ) :
    ⋃ j : Fin n, {x | slopeMap p q x = Circle.exp ((2 * (j : ℕ) + 1) * π / n)} =
      Skein.torusMulticurve ((n : ℤ) * p, (n : ℤ) * q) := by
  ext x
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (slopeMap p q x)
  have hpow : x ∈ Skein.torusMulticurve ((n : ℤ) * p, (n : ℤ) * q) ↔
      Circle.exp (n * θ) = Circle.exp π := by
    have h1 : Circle.exp (n * θ) = slopeMap p q x ^ n := by
      rw [← hθ, Circle.exp_natCast_mul]
    have h2 : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
    show x.1 ^ ((n : ℤ) * q) = -x.2 ^ ((n : ℤ) * p) ↔ _
    rw [h1, slopeMap, mul_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      mul_comm q, mul_comm p, mul_inv_eq_iff_eq_mul, h2, neg_one_mul]
  rw [hpow, Circle.exp_eq_exp]
  simp only [mem_iUnion, mem_ofPred_eq, ← hθ, Circle.exp_eq_exp]
  constructor
  · rintro ⟨j, m, hm⟩
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos j).ne'
    refine ⟨j + n * m, ?_⟩
    rw [hm]
    push_cast
    field_simp
    ring
  · rintro ⟨m, hm⟩
    have hn : n ≠ 0 := by
      rintro rfl
      have : (0 : ℝ) = (2 * m + 1) * π := by
        push_cast at hm
        linear_combination hm
      have h2 : (2 * (m : ℝ) + 1) = 0 := by
        rcases mul_eq_zero.1 this.symm with h | h
        · exact h
        · exact (pi_ne_zero h).elim
      have h3 : 2 * m + 1 = 0 := mod_cast h2
      omega
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h0 : 0 ≤ m % n := Int.emod_nonneg _ (by exact_mod_cast hn)
    have h1 : m % n < n := Int.emod_lt_of_pos _ (by positivity)
    refine ⟨⟨(m % n).toNat, by omega⟩, m / n, ?_⟩
    have h2 : (((m % n).toNat : ℕ) : ℝ) = (m : ℝ) - n * ((m / n : ℤ) : ℝ) := by
      have h3 : (((m % n).toNat : ℕ) : ℤ) = m - n * (m / n) := by
        rw [Int.toNat_of_nonneg h0]
        linarith [Int.emod_add_mul_ediv m n]
      exact_mod_cast h3
    simp only [h2]
    field_simp
    linear_combination hm

/-! ### The two punctured tori -/

/-- The square of the point `(-1, -1)` is `(1, 1)`. -/
theorem puncture_mul_puncture : puncture * puncture = 1 := by
  have h : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  exact Prod.ext h h

/-- **Multiplication by `(-1, -1)`** carries the torus without `(-1, -1)` to the torus without
`(1, 1)`. -/
def recentre : punctured ≃ₜ Surface.puncturedTorus :=
  (Homeomorph.mulRight puncture).subtype fun x => not_congr <| by
    rw [Homeomorph.coe_mulRight, ← puncture_mul_puncture, mul_left_inj]
    rfl

/-- The value of the homeomorphism. -/
theorem coe_recentre (x : punctured) :
    (recentre x : Circle × Circle) = (x : Circle × Circle) * puncture := rfl

/-- The loops round the puncture, recentred. -/
theorem recentre_loop {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Subtype.val '' (recentre '' (puncturedLoop r hr).range) =
      range fun z : Circle => Torus.discMap (r * z) := by
  have key (t : ℝ) : (recentre (puncturedLoop r hr t) : Circle × Circle) =
      Torus.discMap (r * Circle.exp (2 * π * t)) := by
    have h (a : ℝ) : Circle.exp (π + a) * Circle.exp π = Circle.exp a := by
      rw [← Circle.exp_add, show π + a + π = a + 2 * π by ring, Circle.exp_add_two_pi]
    rw [Torus.discMap, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact Prod.ext (h _) (h _)
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, (key t).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨_, ⟨_, ⟨θ / (2 * π), rfl⟩, rfl⟩, (key _).trans ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]

/-- The lines, recentred. -/
theorem recentre_line (h : IsCoprime p q) {c : ℝ}
    (hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π)) :
    Subtype.val '' (recentre '' (offsetLine h c hc).range) =
      {x | slopeMap p q x = Circle.exp (c - punctureValue p q)} := by
  have h1 : slopeMap p q puncture * slopeMap p q puncture = 1 := by
    rw [← slopeMap_mul, puncture_mul_puncture]
    simp [slopeMap]
  have h2 : Circle.exp (c - punctureValue p q) = Circle.exp c * slopeMap p q puncture := by
    rw [Circle.exp_sub, ← slopeMap_puncture, div_eq_mul_inv, inv_eq_of_mul_eq_one_left h1]
  have h3 : Subtype.val '' (recentre '' (offsetLine h c hc).range) =
      (fun x => x * puncture) '' (Subtype.val '' (offsetLine h c hc).range) := by
    rw [image_image, image_image]
    rfl
  rw [h3, range_offsetLine, h2]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show slopeMap p q (y * puncture) = _
    rw [slopeMap_mul, show slopeMap p q y = _ from hy]
  · intro hx
    refine ⟨x * puncture, ?_, ?_⟩
    · show slopeMap p q (x * puncture) = _
      rw [slopeMap_mul, show slopeMap p q x = _ from hx, mul_assoc, h1, mul_one]
    · show x * puncture * puncture = x
      rw [mul_assoc, puncture_mul_puncture, mul_one]

/-- **The diagram, recentred**: its points are those of a system of loops and lines. -/
theorem recentre_support (h : IsCoprime p q) (k n : ℕ) :
    Subtype.val '' (recentre '' (latticeDiagram h k n).support) =
      range (system p q (loopRadius p q k) fun j : Fin n =>
        lineOffset p q n j - punctureValue p q) := by
  rw [range_system h, Canon.SimpleDiagram.support, image_iUnion, image_iUnion]
  refine Subset.antisymm (iUnion_subset fun i => ?_)
    (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_))
  · induction i using Fin.addCases with
    | left i =>
      refine subset_union_of_subset_left (subset_iUnion_of_subset i ?_) _
      rw [← recentre_loop (loopRadius_mem p q k i), ← latticeComponent_castAdd h k n i]
      exact Subset.rfl
    | right j =>
      refine subset_union_of_subset_right (subset_iUnion_of_subset j ?_) _
      rw [← recentre_line h (lineOffset_mem p q n j), ← latticeComponent_natAdd h k n j]
      exact Subset.rfl
  · refine subset_iUnion_of_subset (Fin.castAdd n i) ?_
    rw [← recentre_loop (loopRadius_mem p q k i), ← latticeComponent_castAdd h k n i]
    exact Subset.rfl
  · refine subset_iUnion_of_subset (Fin.natAdd k j) ?_
    rw [← recentre_line h (lineOffset_mem p q n j), ← latticeComponent_natAdd h k n j]
    exact Subset.rfl

/-! ### The link -/

/-- The factor by which the loops have shrunk at the time `t`. -/
def factor (n : ℕ) (t : unitInterval) : ℝ := 1 - t + t / (n + 1)

/-- The factor is positive and at most one. -/
theorem factor_mem (n : ℕ) (t : unitInterval) : factor n t ∈ Ioc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have hn : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : (t : ℝ) / (n + 1) ≤ t := div_le_self h0 hn
  refine ⟨?_, by rw [factor]; linarith⟩
  rcases h0.eq_or_lt with h0 | h0
  · rw [factor, ← h0]
    norm_num
  · have : (0 : ℝ) < t / (n + 1) := by positivity
    rw [factor]
    linarith

/-- The radii while the loops shrink. -/
def radius (p q : ℤ) (k n : ℕ) (t : unitInterval) (i : Fin k) : ℝ :=
  factor n t * loopRadius p q k i

/-- The offsets while the lines spread out. -/
def offset (p q : ℤ) (n : ℕ) (t : unitInterval) (j : Fin n) : ℝ :=
  (1 - t) * (lineOffset p q n j - punctureValue p q) + t * ((2 * (j : ℕ) + 1) * π / n)

/-- The radii are positive and at most one. -/
theorem radius_mem (p q : ℤ) (k n : ℕ) (t : unitInterval) (i : Fin k) :
    radius p q k n t i ∈ Ioc (0 : ℝ) 1 :=
  have h1 := factor_mem n t
  have h2 := loopRadius_mem p q k i
  ⟨mul_pos h1.1 h2.1, mul_le_one₀ h1.2 h2.1.le h2.2⟩

/-- The loops stay near the puncture. -/
theorem radius_mul_lt (p q : ℤ) (k n : ℕ) (t : unitInterval) (i : Fin k) :
    radius p q k n t i * (|(p : ℝ)| + |(q : ℝ)|) < factor n t * (π / 4) := by
  rw [radius, mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith [loopRadius_mul_le p q k i, (loopRadius_mem p q k i).1])
    (factor_mem n t).1

/-- Different loops have different radii. -/
theorem injective_radius (p q : ℤ) (k n : ℕ) (t : unitInterval) :
    Injective (radius p q k n t) := fun i j e => by
  have e' := mul_left_cancel₀ (factor_mem n t).1.ne' e
  simp only [loopRadius] at e'
  have h2 := mul_left_cancel₀ (by positivity) e'
  rw [div_left_inj' (by positivity), add_left_inj] at h2
  exact Fin.ext (by exact_mod_cast h2)

/-- The lines stay away from the loops. -/
theorem offset_mem (p q : ℤ) (n : ℕ) (t : unitInterval) (j : Fin n) :
    offset p q n t j ∈ Icc (factor n t * (π / 4)) (2 * π - factor n t * (π / 4)) := by
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith [t.2.2]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j)
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  obtain ⟨h2, h3⟩ := lineOffset_sub_mem p q n j
  have h4 : π / 4 / (n + 1) ≤ π / n := by
    rw [div_div, div_le_div_iff_of_pos_left pi_pos (by positivity) hn]
    linarith
  have h5 : π / n ≤ (2 * (j : ℕ) + 1) * π / n := by
    gcongr
    nlinarith [pi_pos, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
  have h6 : (2 * (j : ℕ) + 1) * π / n ≤ 2 * π - π / n := by
    rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    nlinarith [pi_pos]
  have h7 : factor n t * (π / 4) = (1 - t) * (π / 4) + t * (π / 4 / (n + 1)) := by
    rw [factor]
    ring
  rw [offset, h7]
  constructor <;> nlinarith [pi_pos]

/-- Different lines have different offsets. -/
theorem injective_offset (p q : ℤ) (n : ℕ) (t : unitInterval) : Injective (offset p q n t) :=
    fun i j e => by
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j)
  have hc : 0 < (1 - t) * (π / 4 / (n + 1)) + t * (2 * π / n) := by
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      have : 0 < π / 4 / (n + 1) := by positivity
      linarith
    · have : 0 < t * (2 * π / n) := by positivity
      have : 0 ≤ (1 - t) * (π / 4 / (n + 1)) := mul_nonneg (by linarith) (by positivity)
      linarith
  have h2 : (((i : ℕ) : ℝ) - (j : ℕ)) *
      ((1 - t) * (π / 4 / (n + 1)) + t * (2 * π / n)) = 0 := by
    simp only [offset, lineOffset] at e
    linear_combination e
  have h3 := (mul_eq_zero.1 h2).resolve_right hc.ne'
  exact Fin.ext (by exact_mod_cast sub_eq_zero.1 h3)

/-- **The diagram of loops and lines and the labelled link.**  Let `p`, `q` be coprime.  The
diagram of `k` loops round the puncture and `n` lines of slope `(p, q)`, carried by
multiplication by `(-1, -1)` to the torus without `(1, 1)`, is isotopic to the official link with
the label `(n p, n q)` together with `k` peripheral loops, which are disjoint from one another and
from that link. -/
theorem exists_isotopicB_latticeDiagram (h : IsCoprime p q) (k n : ℕ) :
    ∃ C : Fin k → Set Surface.puncturedTorus, (∀ i, Surface.IsPeripheralLoop (C i)) ∧
      Pairwise (Disjoint on C) ∧
      (∀ i, Disjoint (C i) (Skein.puncturedTorusMulticurve ((n : ℤ) * p, (n : ℤ) * q))) ∧
      Surface.IsotopicB (recentre '' (latticeDiagram h k n).support)
        ((⋃ i, C i) ∪ Skein.puncturedTorusMulticurve ((n : ℤ) * p, (n : ℤ) * q)) := by
  have hd (t : unitInterval) (j : Fin n) : offset p q n t j ∈ Ioo 0 (2 * π) := by
    have h1 := offset_mem p q n t j
    have h2 := mul_pos (factor_mem n t).1 (by positivity : 0 < π / 4)
    exact ⟨h2.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
  have hi (t : unitInterval) : Injective (system p q (radius p q k n t) (offset p q n t)) :=
    injective_system h (radius_mem p q k n t) (injective_radius p q k n t) (hd t)
      (injective_offset p q n t) fun i j => ⟨(radius_mul_lt p q k n t i).trans_le
        (offset_mem p q n t j).1, (offset_mem p q n t j).2.trans_lt (by
          linarith [radius_mul_lt p q k n t i])⟩
  let f (t : unitInterval) (x : (Fin k ⊕ Fin n) × Circle) : Surface.puncturedTorus :=
    ⟨system p q (radius p q k n t) (offset p q n t) x,
      system_ne_one h (radius_mem p q k n t) (hd t) x⟩
  have hf : Continuous (uncurry f) := by
    refine Continuous.subtype_mk (continuous_system (T := unitInterval) ?_ ?_) _
    · unfold radius factor
      fun_prop
    · unfold offset
      fun_prop
  have hval (t : unitInterval) : Subtype.val '' range (f t) =
      range (system p q (radius p q k n t) (offset p q n t)) := (range_comp _ _).symm
  have h0 : range (f 0) = recentre '' (latticeDiagram h k n).support := by
    refine Subtype.val_injective.image_injective ?_
    rw [hval, recentre_support]
    congr 2 <;> funext i <;> simp [radius, factor, offset]
  have hline : ⋃ j : Fin n, {x | slopeMap p q x = Circle.exp (offset p q n 1 j)} =
      Skein.torusMulticurve ((n : ℤ) * p, (n : ℤ) * q) := by
    rw [← iUnion_eq_torusMulticurve]
    simp [offset]
  have h1 : range (f 1) = (⋃ i, {x : Surface.puncturedTorus |
      (x : Circle × Circle) ∈ range fun z : Circle => Torus.discMap (radius p q k n 1 i * z)}) ∪
        Skein.puncturedTorusMulticurve ((n : ℤ) * p, (n : ℤ) * q) := by
    ext x
    have h2 : x ∈ range (f 1) ↔ (x : Circle × Circle) ∈
        range (system p q (radius p q k n 1) (offset p q n 1)) :=
      exists_congr fun y => Subtype.ext_iff
    rw [h2, range_system h, hline, mem_union, mem_union, mem_iUnion, mem_iUnion]
    rfl
  have h2 := isotopicB_range hf fun t x y e => hi t (congrArg Subtype.val e)
  rw [h0, h1] at h2
  refine ⟨_, fun i => isPeripheralLoop_loop (radius_mem p q k n 1 i), fun i i' hne => ?_,
    fun i => ?_, h2⟩
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨z, hz⟩ ⟨w, hw⟩
    have e := hi 1 (a₁ := (.inl i, z)) (a₂ := (.inl i', w)) (hz.trans hw.symm)
    exact hne (Sum.inl_injective (congrArg Prod.fst e))
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨z, hz⟩ hx
    change (x : Circle × Circle) ∈ Skein.torusMulticurve _ at hx
    rw [← hline, mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    rw [← range_line_eq h] at hj
    obtain ⟨w, hw⟩ := hj
    have e := hi 1 (a₁ := (.inl i, z)) (a₂ := (.inr j, w)) (hz.trans hw.symm)
    exact Sum.inl_ne_inr (congrArg Prod.fst e)

/-- **Parallel lines and the labelled link.**  Without loops, the diagram of `n` lines of slope
`(p, q)` is isotopic to the official link with the label `(n p, n q)`.  Every label has this
form. -/
theorem isotopicB_latticeDiagram_zero (h : IsCoprime p q) (n : ℕ) :
    Surface.IsotopicB (recentre '' (latticeDiagram h 0 n).support)
      (Skein.puncturedTorusMulticurve ((n : ℤ) * p, (n : ℤ) * q)) := by
  obtain ⟨C, -, -, -, hC⟩ := exists_isotopicB_latticeDiagram h 0 n
  rwa [iUnion_of_empty, empty_union] at hC

end Published2.Links.LatticeDiagram
