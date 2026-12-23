/-
Chains of plumbed bands on a surface: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Surface.GenusTwo.PlumbedBands
import Canon.Lemmas.Links2.Proofs.DehnTwist.AnnularBand
import Canon.Published2.DehnTwist.PlumbedChain

/-!
# Chains of plumbed bands

The proofs on the surface of genus two use bands `b 0, …, b n`, parametrised by an open strip of
half width `ε`, each of which is the previous one turned by a quarter in the square where they meet.
Their closed parts are official annular bands, and the conditions of the proofs say that these are
plumbed in the official sense.  The first and the last band are not compared by the proofs, so that
the bands without one of them form an official chain.

## Main definitions

* `Published2.Links.DehnTwist.closedPart`: the closed parts of a band on a strip.

## Main results

* `Published2.Links.DehnTwist.isPlumbed_iff`: the comparison of the two notions.
* `Published2.Links.DehnTwist.isPlumbedChain_init`, `isPlumbedChain_tail`: the official chains
  without the last or the first band.
* `Published2.Links.DehnTwist.isPlumbedChain_iff`: when all bands are an official chain.
-/

open Set Function
open scoped Manifold ContDiff
open Canon (IsBandOn squeezeLine strip)

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {e : ℝ × ℝ → F} {ε R : ℝ}

/-- The heights in the strip of half width `ε` of the points of a closed band, for `R > 0`. -/
def height (ε R : ℝ) (t : Icc (0 : ℝ) 1) : ℝ :=
  squeezeLine ε (-R + t * (R - -R))

/-- The closed part of a band on a strip of half width `ε` up to the height `squeezeLine ε R`, as an
official annular band. -/
def closedPart (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e ε) (hR : 0 < R) : AnnularBand (𝓡 2) F :=
  closedBand he.isBand_squeezeLine.1 (neg_lt_self hR)

/-- The closed part of a band in the coordinates of the band. -/
theorem closedPart_apply (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e ε) (hR : 0 < R) (x : ℝ)
    (t : Icc (0 : ℝ) 1) :
    closedPart he hR (Circle.exp (2 * Real.pi * x), t) = e (x, height ε R t) :=
  closedBand_apply he.isBand_squeezeLine.1 (neg_lt_self hR) x t

theorem height_symm (t : Icc (0 : ℝ) 1) : height ε R (unitInterval.symm t) = -height ε R t := by
  rw [height, height, ← Canon.squeezeLine_neg, unitInterval.coe_symm_eq]
  congr 1
  ring

theorem abs_height_lt (hε : 0 < ε) (t : Icc (0 : ℝ) 1) : |height ε R t| < ε :=
  Canon.abs_squeezeLine_lt hε _

theorem height_injective (hε : 0 < ε) (hR : 0 < R) : Injective (height ε R) := fun s t h => by
  have := (Canon.strictMono_squeezeLine hε).injective h
  exact Subtype.ext (mul_right_cancel₀ (by linarith) (add_left_cancel this))

theorem continuous_height : Continuous (height ε R) :=
  (Canon.contDiff_squeezeLine ε).continuous.comp (by fun_prop)

/-- Every height in the strip occurs in the closed bands that are wide enough. -/
theorem exists_height_eq (hε : 0 < ε) {r : ℝ} (hr : |r| < ε) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∃ t, height ε R t = r := by
  obtain ⟨c, rfl⟩ : ∃ c, squeezeLine ε c = r := ⟨_, Canon.squeezeLine_tan hε hr⟩
  refine ⟨|c| + 1, by positivity, fun R hR => ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 (show |c| ≤ R by linarith)
  have hR0 : 0 < 2 * R := by linarith [abs_nonneg c]
  have hR1 : R ≠ 0 := (pos_of_mul_pos_right hR0 zero_le_two).ne'
  refine ⟨⟨(c + R) / (2 * R), div_nonneg (by linarith) hR0.le,
    (div_le_one hR0).2 (by linarith)⟩, congrArg (squeezeLine ε) ?_⟩
  change -R + (c + R) / (2 * R) * (R - -R) = c
  field_simp
  ring

/-- The points of the circle in the coordinate of the bands. -/
theorem exists_exp_eq (z : Circle) : ∃ x : ℝ, Circle.exp (2 * Real.pi * x) = z :=
  ⟨Complex.arg z / (2 * Real.pi), by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩

/-- The coordinate of the bands is determined up to integers. -/
theorem exp_eq_iff {x y : ℝ} :
    Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔ ∃ m : ℤ, x = y + m := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => mul_left_cancel₀ Real.two_pi_pos.ne' ?_, fun h => ?_⟩
  · linarith
  · rw [h]
    ring

/-- A short arc of the circle is embedded. -/
theorem isEmbedding_exp {f : Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) (hinj : Injective f)
    (h : ∀ s u, |f s - f u| < 1) :
    Topology.IsEmbedding fun s => Circle.exp (2 * Real.pi * f s) := by
  refine ((Circle.exp.continuous.comp (continuous_const.mul hf)).isClosedEmbedding
    fun s u hsu => hinj ?_).isEmbedding
  obtain ⟨m, hm⟩ := exp_eq_iff.1 hsu
  have h1 := h s u
  rw [hm, add_sub_cancel_left] at h1
  have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hm, h2, Int.cast_zero, add_zero]

/-- The points of a closed part are in the band. -/
theorem range_closedPart_subset (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e ε) (hR : 0 < R) :
    range (closedPart he hR) ⊆ e '' strip ε := by
  rintro _ ⟨⟨z, u⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_exp_eq z
  exact ⟨_, abs_height_lt he.pos u, (closedPart_apply he hR x u).symm⟩

variable {b : ℕ → ℝ × ℝ → F} {t : ℕ → ℝ} {n : ℕ}

/-- **Plumbed bands of the proofs and official plumbing.**  For bands on a strip, each the previous
one turned by a quarter along a square, the remaining conditions of the proofs say that all closed
parts of neighbours are plumbed officially and that those of other bands are disjoint, up to the
first and the last band, which the proofs do not compare. -/
theorem isPlumbed_iff (hb : ∀ i ≤ n, IsBandOn (EuclideanSpace ℝ (Fin 2)) (b i) ε)
    (ht : ∀ i < n, 4 * ε < t i ∧ t i < 1 - 4 * ε)
    (hturn : ∀ i < n, ∀ h s, |h| < ε → |s| < ε → b (i + 1) (h, s) = b i (t i - s, h)) :
    Surface.GenusTwo.IsPlumbed b t ε n ↔
      ∀ (R : ℝ) (hR : 0 < R) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n),
        (i + 1 = j → (closedPart (hb i hi) hR).IsPlumbed (closedPart (hb j hj) hR)) ∧
        (i + 1 < j → ¬(i = 0 ∧ j = n) →
          Disjoint (range (closedPart (hb i hi) hR)) (range (closedPart (hb j hj) hR))) := by
  have hε : 0 < ε := (hb 0 n.zero_le).pos
  have hsq : ∀ (R : ℝ) (hR : 0 < R) (i : ℕ) (hi : i < n) (s u : Icc (0 : ℝ) 1),
      closedPart (hb i hi.le) hR
        (Circle.exp (2 * Real.pi * (t i - height ε R (unitInterval.symm s))), u) =
      closedPart (hb (i + 1) hi) hR
        (Circle.exp (2 * Real.pi * height ε R u), unitInterval.symm s) := fun R hR i hi s u => by
    rw [closedPart_apply, closedPart_apply,
      hturn i hi _ _ (abs_height_lt hε u) (abs_height_lt hε _)]
  constructor
  · intro H R hR i j hi hj
    refine ⟨?_, fun hij h0 => (H.disjoint i hi j hj hij h0).mono (range_closedPart_subset _ _)
      (range_closedPart_subset _ _)⟩
    rintro rfl
    have hε8 : 8 * ε < 1 := by linarith [(ht i hj).1, (ht i hj).2]
    have hd : ∀ s u, |height ε R s - height ε R u| < 1 := fun s u => by
      have h1 := abs_lt.1 (abs_height_lt (R := R) hε s)
      have h2 := abs_lt.1 (abs_height_lt (R := R) hε u)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨_, _, isEmbedding_exp (f := fun s => t i - height ε R (unitInterval.symm s))
      (continuous_const.sub (continuous_height.comp unitInterval.continuous_symm))
      (fun s u h => unitInterval.symm_bijective.1 (height_injective hε hR (sub_right_injective h)))
      (fun s u => by simpa using hd (unitInterval.symm u) (unitInterval.symm s)),
      isEmbedding_exp continuous_height (height_injective hε hR) hd, hsq R hR i hj, ?_⟩
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨⟨z, u⟩, rfl⟩, ⟨⟨z', v⟩, h⟩⟩
      obtain ⟨x, rfl⟩ := exists_exp_eq z
      obtain ⟨x', rfl⟩ := exists_exp_eq z'
      rw [closedPart_apply, closedPart_apply] at h
      obtain ⟨m, m', -, hm⟩ := H.crossing i hj _ (abs_height_lt hε u) _ (abs_height_lt hε v) h.symm
      refine ⟨(unitInterval.symm v, u), congrArg _ (Prod.ext (exp_eq_iff.2 ⟨-m, ?_⟩) rfl)⟩
      have h1 : x = t i - height ε R v + m := congrArg Prod.fst hm
      rw [unitInterval.symm_symm, h1]
      push_cast
      ring
    · rintro _ ⟨⟨s, u⟩, rfl⟩
      exact ⟨mem_range_self _, _, (hsq R hR i hj s u).symm⟩
  · intro H
    refine ⟨hb, ht, hturn, fun i hi p hp q hq hpq => ?_, fun i hi j hj hij h0 => ?_⟩
    · obtain ⟨R₁, h1, hR₁⟩ := exists_height_eq hε hp
      obtain ⟨R₂, -, hR₂⟩ := exists_height_eq hε hq
      have hR : 0 < max R₁ R₂ := lt_max_of_lt_left h1
      obtain ⟨u, hu⟩ := hR₁ _ (le_max_left R₁ R₂)
      obtain ⟨v, hv⟩ := hR₂ _ (le_max_right R₁ R₂)
      obtain ⟨α, α', -, -, h, hr⟩ := (H _ hR i _ hi.le hi).1 rfl
      have key : ∀ z u z' v,
          closedPart (hb i hi.le) hR (z, u) = closedPart (hb (i + 1) hi) hR (z', v) →
          z = α (unitInterval.symm v) ∧ z' = α' u := fun z u z' v hzz => by
        obtain ⟨⟨s, w⟩, hsw⟩ := hr.subset ⟨mem_range_self (z, u), _, hzz.symm⟩
        have h1 := (closedPart (hb i hi.le) hR).isEmbedding.injective hsw
        have h2 := (closedPart (hb (i + 1) hi) hR).isEmbedding.injective
          ((h s w).symm.trans (hsw.trans hzz))
        simp only [Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨by rw [unitInterval.symm_symm], rfl⟩
      obtain ⟨h1, h2⟩ := key (Circle.exp (2 * Real.pi * p.1)) u (Circle.exp (2 * Real.pi * q.1)) v
        (by rw [closedPart_apply, closedPart_apply, hu, hv]; exact hpq)
      obtain ⟨h3, h4⟩ := key _ _ _ _ (hsq _ hR i hi (unitInterval.symm v) u)
      rw [unitInterval.symm_symm] at h3
      obtain ⟨m, hm⟩ := exp_eq_iff.1 (h1.trans h3.symm)
      obtain ⟨m', hm'⟩ := exp_eq_iff.1 (h2.trans h4.symm)
      rw [hv] at hm
      rw [hu] at hm'
      have : p.2 = q.1 - m' := by rw [hm']; ring
      exact ⟨m, m', this ▸ hp, Prod.ext hm this⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
      obtain ⟨R₁, h1, hR₁⟩ := exists_height_eq hε hp
      obtain ⟨R₂, -, hR₂⟩ := exists_height_eq hε hq
      have hR : 0 < max R₁ R₂ := lt_max_of_lt_left h1
      obtain ⟨u, hu⟩ := hR₁ _ (le_max_left R₁ R₂)
      obtain ⟨v, hv⟩ := hR₂ _ (le_max_right R₁ R₂)
      have hip : b i p ∈ range (closedPart (hb i hi) hR) :=
        ⟨(Circle.exp (2 * Real.pi * p.1), u), by rw [closedPart_apply, hu]⟩
      have hjq : b j q ∈ range (closedPart (hb j hj) hR) :=
        ⟨(Circle.exp (2 * Real.pi * q.1), v), by rw [closedPart_apply, hv]⟩
      exact Set.disjoint_left.1 ((H _ hR i j hi hj).2 hij h0) hip (hpq ▸ hjq)

/-- The closed parts of plumbed bands without the last one are an official chain. -/
theorem isPlumbedChain_init (H : Surface.GenusTwo.IsPlumbed b t ε n) (hR : 0 < R) :
    AnnularBand.IsPlumbedChain fun i : Fin n => closedPart (H.isBandOn i i.2.le) hR := fun i j =>
  let h := (isPlumbed_iff H.isBandOn H.t_mem H.turn).1 H R hR i j i.2.le j.2.le
  ⟨h.1, fun hij => h.2 hij fun h0 => j.2.ne h0.2⟩

/-- The closed parts of plumbed bands without the first one are an official chain. -/
theorem isPlumbedChain_tail (H : Surface.GenusTwo.IsPlumbed b t ε n) (hR : 0 < R) :
    AnnularBand.IsPlumbedChain fun i : Fin n => closedPart (H.isBandOn (i + 1) i.2) hR := fun i j =>
  let h := (isPlumbed_iff H.isBandOn H.t_mem H.turn).1 H R hR (i + 1) (j + 1) i.2 j.2
  ⟨fun hij => h.1 (congrArg (· + 1) hij),
    fun hij => h.2 (Nat.add_lt_add_right hij 1) fun h0 => Nat.succ_ne_zero _ h0.1⟩

/-- The closed parts of all the plumbed bands, at least three, are an official chain exactly when
the first and the last are disjoint. -/
theorem isPlumbedChain_iff (H : Surface.GenusTwo.IsPlumbed b t ε n) (hn : 2 ≤ n) (hR : 0 < R) :
    (AnnularBand.IsPlumbedChain fun i : Fin (n + 1) =>
      closedPart (H.isBandOn i (Nat.lt_succ_iff.1 i.2)) hR) ↔
      Disjoint (range (closedPart (H.isBandOn 0 n.zero_le) hR))
        (range (closedPart (H.isBandOn n le_rfl) hR)) := by
  refine ⟨fun h => (h 0 (Fin.last n)).2 (by simpa using Nat.lt_of_succ_le hn), fun h0 i j => ?_⟩
  have h := (isPlumbed_iff H.isBandOn H.t_mem H.turn).1 H R hR i j (Nat.lt_succ_iff.1 i.2)
    (Nat.lt_succ_iff.1 j.2)
  refine ⟨h.1, fun hij => ?_⟩
  by_cases hc : (i : ℕ) = 0 ∧ (j : ℕ) = n
  · obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = n := hc
    exact h0
  · exact h.2 hij hc

end Published2.Links.DehnTwist
