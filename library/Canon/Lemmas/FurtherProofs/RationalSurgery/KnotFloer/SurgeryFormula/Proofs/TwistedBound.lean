/-
Only two classes of the second map of the twisted surgery triangle lie below a level.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FarBound
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCrossings
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedPassages

/-!
# The two classes of the second map below a level

A triangle of the second map starts on the second curve in the middle of a window and passes
`W` or `W + 1` windows; on one block of `q` consecutive strands it makes so many passages in sum.
On the radius of the longitude the descent crosses `a + 1` blocks before `w` and `m - a - 1` after
`z`, all in one direction, and the turns at most `|n|` single strands.  The multiplicities outside
are bounded by the one at the far basepoint alone.  So a non-negative class with a bounded
multiplicity there has `-B - 1 ≤ W ≤ 0` once `m - a - 1` is large, and `W = 0` or `W = -1`, the
parts `v` and `h`, once also `a + 1` is.  Their differences `n_z - n_w` then lie within the blocks
of their side, up to a bound that depends neither on `m` nor on the class.

## Main results

* `KnotFloer.SurgeryFormula.crossCount_mem_Icc`: the two values of the passages.
* `KnotFloer.SurgeryFormula.sum_crossCount_block_mem`: the passages of a block of strands.
* `KnotFloer.SurgeryFormula.IsFarPicture.exists_radius_bound`: the bound outside the band.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.descent_sub_mem`, `turn_sub_mem`: across the band.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.window_mem`, `jump_cases`: the windows passed and the
  differences at the two basepoints.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The passages between two angles take two values next to each other. -/
theorem crossCount_mem_Icc (x s s' : ℝ) :
    crossCount x s s' ∈ Icc ⌊(s' - s) / (2 * π)⌋ (⌊(s' - s) / (2 * π)⌋ + 1) := by
  have h1 := Int.le_floor_add ((s - x) / (2 * π)) ((s' - s) / (2 * π))
  have h2 := Int.le_floor_add_floor ((s - x) / (2 * π)) ((s' - s) / (2 * π))
  rw [show (s - x) / (2 * π) + (s' - s) / (2 * π) = (s' - x) / (2 * π) by ring] at h1 h2
  simp only [crossCount, mem_Icc]
  omega

/-- **The passages of a block of strands**: the strands of one residue each at heights on one side
of a window are passed, from the middle of a window, in sum as often as the windows passed or
once more. -/
theorem sum_crossCount_block_mem {q : ℕ} (hq : 0 < q) {N : ℤ} (hN : IsCoprime (q : ℤ) N)
    {a₀ y₁ y₂ u v : ℝ} {W : ℤ} (hy : (q : ℝ) * y₁ = a₀ + W * (2 * π))
    (hside : 0 < u ∧ v < 2 * π ∨ -(2 * π) < u ∧ v < 0) (k : ℤ) (τ : ℤ → ℝ)
    (hτ : ∀ r : Fin q, τ ((r : ℕ) + k * q) ∈ Set.Icc u v) :
    ∑ r : Fin q, crossCount ((a₀ + strandWindow q N ((r : ℕ) + k * q) * (2 * π) +
        τ ((r : ℕ) + k * q)) / q) y₁ y₂ ∈
      Set.Icc (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W)
        (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W + 1) := by
  have hπ := Real.two_pi_pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hu : u ≤ v := (hτ ⟨0, hq⟩).1.trans (hτ ⟨0, hq⟩).2
  -- a window further on by whole turns is passed as often
  have hper : ∀ (r : Fin q) (x : ℝ), crossCount ((a₀ + strandWindow q N ((r : ℕ) + k * q) *
      (2 * π) + x) / q) y₁ y₂ =
      crossCount ((a₀ + x + strandWindow q N (r : ℕ) * (2 * π)) / q) y₁ y₂ := fun r x => by
    have e : ∀ y : ℝ, (y - (a₀ + strandWindow q N ((r : ℕ) + k * q) * (2 * π) + x) / q) / (2 * π)
        = (y - (a₀ + x + strandWindow q N (r : ℕ) * (2 * π)) / q) / (2 * π) -
          ((k * Int.gcdB q N : ℤ) : ℝ) := fun y => by
      simp only [strandWindow]
      push_cast
      field_simp
      ring
    simp only [crossCount, e, Int.floor_sub_intCast]
    ring
  -- later in one window is passed no more often
  have hanti : ∀ (r : Fin q) {x x' : ℝ}, u ≤ x → x ≤ x' → x' ≤ v →
      crossCount ((a₀ + x' + strandWindow q N (r : ℕ) * (2 * π)) / q) y₁ y₂ ≤
        crossCount ((a₀ + x + strandWindow q N (r : ℕ) * (2 * π)) / q) y₁ y₂ := by
    intro r x x' hx hxx hx'
    set w := strandWindow q N (r : ℕ)
    have e : ∀ z : ℝ, (y₁ - (a₀ + z + w * (2 * π)) / q) / (2 * π) =
        (((W - w : ℤ) : ℝ) + -z / (2 * π)) / q := fun z => by
      push_cast
      field_simp
      linarith
    have hfix : ⌊(y₁ - (a₀ + x + w * (2 * π)) / q) / (2 * π)⌋ =
        ⌊(y₁ - (a₀ + x' + w * (2 * π)) / q) / (2 * π)⌋ := by
      rw [e, e, Int.floor_div_natCast, Int.floor_div_natCast]
      congr 1
      rcases hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [show ⌊((W - w : ℤ) : ℝ) + -x / (2 * π)⌋ = W - w - 1 from Int.floor_eq_iff.2 ?_,
          show ⌊((W - w : ℤ) : ℝ) + -x' / (2 * π)⌋ = W - w - 1 from Int.floor_eq_iff.2 ?_] <;>
        · push_cast
          constructor <;> [rw [← sub_nonneg]; rw [← sub_pos]] <;> field_simp <;> linarith
      · rw [show ⌊((W - w : ℤ) : ℝ) + -x / (2 * π)⌋ = W - w from Int.floor_eq_iff.2 ?_,
          show ⌊((W - w : ℤ) : ℝ) + -x' / (2 * π)⌋ = W - w from Int.floor_eq_iff.2 ?_] <;>
        · push_cast
          constructor <;> [rw [← sub_nonneg]; rw [← sub_pos]] <;> field_simp <;> linarith
    simp only [crossCount, hfix]
    gcongr
  -- at one height
  have hone : ∀ x ∈ Set.Icc u v, crossCount (a₀ + x) ((q : ℝ) * y₁) ((q : ℝ) * y₂) ∈
      Set.Icc (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W)
        (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W + 1) := by
    intro x hx
    set V := ((q : ℝ) * y₂ - a₀) / (2 * π)
    have e₁ : ((q : ℝ) * y₁ - (a₀ + x)) / (2 * π) = (W : ℝ) - x / (2 * π) := by
      rw [hy]; field_simp; ring
    have e₂ : ((q : ℝ) * y₂ - (a₀ + x)) / (2 * π) = V - x / (2 * π) := by
      simp only [V]; field_simp; ring
    have hV1 := Int.floor_le V
    have hV2 := Int.lt_floor_add_one V
    simp only [crossCount, e₁, e₂]
    rcases hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have p0 : 0 < x / (2 * π) := div_pos (h0.trans_le hx.1) hπ
      have p1 : x / (2 * π) < 1 := (div_lt_one hπ).2 (hx.2.trans_lt h1)
      rw [show ⌊(W : ℝ) - x / (2 * π)⌋ = W - 1 from
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
      have h3 : ⌊V⌋ - 1 ≤ ⌊V - x / (2 * π)⌋ := Int.le_floor.2 (by push_cast; linarith)
      have h4 : ⌊V - x / (2 * π)⌋ ≤ ⌊V⌋ := Int.floor_le_floor (by linarith)
      exact ⟨by linarith, by linarith⟩
    · have p0 : x / (2 * π) < 0 := div_neg_of_neg_of_pos (hx.2.trans_lt h1) hπ
      have p1 : -1 < x / (2 * π) := (lt_div_iff₀ hπ).2 (by linarith [hx.1])
      rw [show ⌊(W : ℝ) - x / (2 * π)⌋ = W from
        Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
      have h3 : ⌊V⌋ ≤ ⌊V - x / (2 * π)⌋ := Int.floor_le_floor (by linarith)
      have h4 : ⌊V - x / (2 * π)⌋ ≤ ⌊V⌋ + 1 :=
        Int.floor_le_iff.2 (by push_cast; linarith)
      exact ⟨by linarith, by linarith⟩
  simp only [hper]
  constructor
  · refine (hone v ⟨hu, le_rfl⟩).1.trans ?_
    rw [← sum_crossCount_windows hq hN]
    exact Finset.sum_le_sum fun r _ => hanti r (hτ r).1 (hτ r).2 le_rfl
  · refine le_trans ?_ (hone u ⟨le_rfl, hu⟩).2
    rw [← sum_crossCount_windows hq hN]
    exact Finset.sum_le_sum fun r _ => hanti r le_rfl (hτ r).1 (hτ r).2

/-- The sum over consecutive blocks of `q`. -/
theorem sum_Ico_blocks (q c : ℕ) (lo : ℤ) (g : ℤ → ℤ) :
    ∑ j ∈ Finset.Ico (lo * q) ((lo + c) * q), g j =
      ∑ k ∈ Finset.Ico lo (lo + c), ∑ r : Fin q, g ((r : ℕ) + k * q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun j _ => (j / (q : ℤ), ⟨(j % (q : ℤ)).toNat, by
      have := Int.emod_nonneg j hqz.ne'
      have := Int.emod_lt_of_pos j hqz
      omega⟩)) (fun p _ => ((p.2 : ℕ) : ℤ) + p.1 * q) (fun j hj => ?_) (fun p hp => ?_)
    (fun j _ => ?_) (fun p _ => ?_) fun j _ => ?_
  · simp only [Finset.mem_Ico, Finset.mem_product, Finset.mem_univ, and_true] at hj ⊢
    exact ⟨(Int.le_ediv_iff_mul_le hqz).2 hj.1, (Int.ediv_lt_iff_lt_mul hqz).2 hj.2⟩
  · simp only [Finset.mem_Ico, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    have : ((p.2 : ℕ) : ℤ) < q := by exact_mod_cast p.2.2
    constructor <;> nlinarith
  · simp only [Int.toNat_of_nonneg (Int.emod_nonneg j hqz.ne')]
    linarith [Int.mul_ediv_add_emod j q]
  · obtain ⟨k, r⟩ := p
    have h0 : (0 : ℤ) ≤ ((r : ℕ) : ℤ) := Int.natCast_nonneg _
    have h1 : ((r : ℕ) : ℤ) < q := by exact_mod_cast r.2
    refine Prod.ext ?_ (Fin.ext ?_)
    · show (((r : ℕ) : ℤ) + k * q) / q = k
      rw [Int.add_mul_ediv_right _ _ hqz.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
    · show ((((r : ℕ) : ℤ) + k * q) % q).toNat = r
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1, Int.toNat_natCast]
  · simp only [Int.toNat_of_nonneg (Int.emod_nonneg j hqz.ne')]
    congr 1
    linarith [Int.mul_ediv_add_emod j q]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

omit [RiemannSurface S] in
/-- A function on the regions of a triangle of the second map is one on those of the four
families. -/
theorem const_families {f : S → ℤ}
    (hconst : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \
        circleSet F.core,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet F.lower ∪
        circleSet (fractionalFamily F δ))) \ circleSet F.core) u, f v = f u) :
    ∀ u ∈ (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ u,
        f v = f u := by
  intro u hu v hv
  have hsub : (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ ⊆
      (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core :=
    fun x hx => ⟨⟨trivial, fun h => hx (h.elim (fun h => mem_iUnion.2 ⟨0, h⟩)
      fun h => mem_iUnion.2 ⟨2, h⟩)⟩, fun h => hx (mem_iUnion.2 ⟨3, h⟩)⟩
  exact hconst u (hsub hu) v (connectedComponentIn_mono u hsub hv)

section Bound

variable {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {qf : S → ZMod 4 → S} {z : Finset S} {p : S} {R : Set ℝ}

omit [RiemannSurface S] in
/-- Outside the band, a function takes on the radius of the longitude a value at a far point. -/
theorem IsTwistedSystem.band_radius_mem_image
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
    {f : S → ℤ}
    (hconst : ∀ u ∈ (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (IsTwistedSystem.families F φ γ δ i))ᶜ u,
        f v = f u)
    {θ : ℝ} (hθ : θ ∈ Icc (-(3 / 4)) (-(1 / 2)) ∨ θ = 3 / 4) :
    f (F.band F.μ (F.s₀, θ)) ∈ f '' Q := by
  classical
  -- the indicator of the other values vanishes at the far points
  by_contra h
  have h0 := D.band_radius_eq_zero P G (f := fun y => if f y ∈ f '' Q then 0 else 1)
    (fun u hu v hv => by simp only [hconst u hu v hv])
    (fun u hu => if_pos (mem_image_of_mem f hu)) hθ
  simp only [if_neg h] at h0
  exact one_ne_zero h0

/-- **The bound outside the band**: below `N` at the basepoint, a non-negative triangle of the
second map is bounded on the radius of the longitude on both sides of the band, by a number of
the far picture and `N` alone. -/
theorem IsFarPicture.exists_radius_bound (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
    (N : ℤ) :
    ∃ B : ℤ, ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
      {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
      {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S},
      IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ →
      IsFarGap T φT ι F σ (K ∪ C) R η → ∀ {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ},
      HS.IsTriangleDomain F.lower (fractionalFamily F δ) F.core x y v f →
      (∀ u ∈ z, 0 ≤ f u) → f p ≤ N →
        f (F.band F.μ (F.s₀, -(1 / 2))) ∈ Icc 0 B ∧ f (F.band F.μ (F.s₀, 3 / 4)) ∈ Icc 0 B := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hclosed : ∀ {d : ℕ} {g : Fin d → Circle → S}, (∀ k, Continuous (g k)) →
      IsCompact (circleSet g) := fun hg => isCompact_iUnion fun k => isCompact_range (hg k)
  have hlow := hclosed fun k => F.isCurveFamily_lower.continuous k
  have hpic : IsClosed (circleSet cs) := by
    rw [P.picture]
    exact (hclosed fun k => F.isCurveFamily_core.continuous k).isClosed.union
      (isCompact_range F.isRadius.isSmoothEmbedding.isEmbedding.continuous).isClosed
  obtain ⟨B, hB⟩ := exists_far_bound P.far hlow hlow.isClosed hpic P.subset P.meets P.base_mem
    P.sum_eq_zero N
  refine ⟨B, ?_⟩
  intro Y _ _ L T φT ι a₀ δ₀ σ q n m a ε b c η φ γ δ D G x y v f h hnn hN
  have hc4 := const_families (φ := φ) (γ := γ) h.const
  obtain ⟨s, s', -, -, hjump⟩ := h.lower
  have hfar := hB (⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (IsTwistedSystem.families F φ γ δ i))
    ((Set.toFinite _).isClosed_biUnion fun i _ =>
      (hclosed fun k => (D.isCurveFamily i).continuous k).isClosed)
    (disjoint_iUnion₂_left.2 fun i hi => (D.disjoint_compact P G hi).mono_right subset_union_left)
    f (apply_eq_of_mem_picture hc4) s s'
    (fun k θ h1 _ => hjump k θ fun hm => h1 (hm.elim
      (fun hm => mem_biUnion (show (2 : Fin 4) ≠ 0 by decide) hm)
      fun hm => mem_biUnion (show (3 : Fin 4) ≠ 0 by decide) hm)) hnn hN
  constructor
  · obtain ⟨u, hu, he⟩ := D.band_radius_mem_image P G hc4 (θ := -(1 / 2))
      (Or.inl ⟨by norm_num, le_rfl⟩)
    exact he ▸ hfar u hu
  · obtain ⟨u, hu, he⟩ := D.band_radius_mem_image P G hc4 (θ := 3 / 4) (Or.inr rfl)
    exact he ▸ hfar u hu

end Bound

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The value of the descent on the strand `j` over the radius of the longitude lies in the first
half of the turn of the strand. -/
theorem radius_value_mem (j : ℤ) :
    b + c + slotLevel q ε j - F.s₀ ∈
      Ioo (2 * π * (j / q : ℤ)) (2 * π * (j / q : ℤ) + π) := by
  obtain ⟨h1, h2⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  constructor <;> linarith [D.radius_lt, D.lt_half, D.neg]

omit [RiemannSurface S] in
/-- The strands that cross the radius left of the middle. -/
theorem value_lt_middle_iff (j : ℤ) :
    (b + c + slotLevel q ε j - F.s₀ ∈ Ioo 0 (π * (2 * a + 1))) ↔
      0 ≤ j ∧ j < (a + 1) * q := by
  obtain ⟨h1, h2⟩ := D.radius_value_mem j
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  rw [← Int.ediv_lt_iff_lt_mul hq, ← Int.ediv_nonneg_iff_of_pos hq]
  constructor
  · intro h
    have e1 : ((-1 : ℤ) : ℝ) < (j / q : ℤ) := by push_cast; nlinarith [h.1, Real.pi_pos]
    have e2 : ((j / q : ℤ) : ℝ) < ((a + 1 : ℤ) : ℝ) := by push_cast; nlinarith [h.2, Real.pi_pos]
    have e1' : -1 < j / (q : ℤ) := by exact_mod_cast e1
    exact ⟨by omega, by exact_mod_cast e2⟩
  · rintro ⟨h0, h3⟩
    have e1 : (0 : ℝ) ≤ (j / q : ℤ) := by exact_mod_cast h0
    have e2 : ((j / q : ℤ) : ℝ) ≤ a := by
      have : j / (q : ℤ) ≤ a := by omega
      exact_mod_cast this
    constructor <;> nlinarith [Real.pi_pos]

omit [RiemannSurface S] in
/-- The strands that cross it right of the middle. -/
theorem middle_lt_value_iff (j : ℤ) :
    (b + c + slotLevel q ε j - F.s₀ ∈ Ioo (π * (2 * a + 1)) (m * (2 * π))) ↔
      (a + 1) * q ≤ j ∧ j < m * q := by
  obtain ⟨h1, h2⟩ := D.radius_value_mem j
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  rw [← Int.le_ediv_iff_mul_le hq, ← Int.ediv_lt_iff_lt_mul hq]
  constructor
  · intro h
    have e1 : ((a : ℤ) : ℝ) < (j / q : ℤ) := by push_cast; nlinarith [h.1, Real.pi_pos]
    have e2 : ((j / q : ℤ) : ℝ) < ((m : ℤ) : ℝ) := by push_cast; nlinarith [h.2, Real.pi_pos]
    have e1' : (a : ℤ) < j / (q : ℤ) := by exact_mod_cast e1
    exact ⟨by omega, by exact_mod_cast e2⟩
  · rintro ⟨h0, h3⟩
    have e1 : (a : ℝ) + 1 ≤ (j / q : ℤ) := by exact_mod_cast h0
    have e2 : ((j / q : ℤ) : ℝ) + 1 ≤ m := by
      have : j / (q : ℤ) + 1 ≤ m := by omega
      exact_mod_cast this
    constructor <;> nlinarith [Real.pi_pos]

omit [RiemannSurface S] in
/-- **The crossings with the radius of the longitude**: in the descent or among the turns. -/
theorem radius_cases {l : ℤ} {x : ℝ} (h : twistLevel q n m a ε (b + c) l x = F.s₀) :
    (x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      twistDescent m a x = b + c + slotLevel q ε l - F.s₀) ∨
    (x ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧ b + c + turnLevel q n ε (l - m * q) x = F.s₀) :=
  (twistLevel_eq_iff (fun i k e => D.slot_ne_radius (Or.inr rfl) i (-k)
    (by push_cast; linarith)) D.first.strands.pos).1 h

omit [RiemannSurface S] in
/-- The slots below the radius of the longitude are those before the first. -/
theorem slotLevel_lt_radius_iff (i : ℤ) : slotLevel q ε i < F.s₀ - (b + c) ↔ i < 0 := by
  obtain ⟨h1, h2⟩ := D.radius_value_mem i
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  constructor
  · intro h
    by_contra hi
    have : (0 : ℝ) ≤ (i / q : ℤ) := by
      exact_mod_cast Int.ediv_nonneg (not_lt.1 hi) hq.le
    nlinarith [Real.pi_pos]
  · intro h
    have := Int.ediv_neg_of_neg_of_pos h hq
    have : ((i / q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show i / (q : ℤ) ≤ -1 by omega)
    nlinarith [Real.pi_pos]

omit [RiemannSurface S] in
/-- The radius of the longitude off the crossings, off the middle, misses the three families. -/
theorem radius_notMem {x : ℝ} (hx : |x| ≤ 3 / 4) (h0 : x ≠ 0)
    (hcr : ∀ l, twistLevel q n m a ε (b + c) l x ≠ F.s₀) :
    F.band F.μ (F.s₀, x) ∈
      (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core := by
  have hx1 : |x| < 1 := hx.trans_lt (by norm_num)
  refine ⟨⟨trivial, ?_⟩, F.band_notMem_core hx1 h0⟩
  rintro (h | h)
  · exact F.notMem_lower hx1 h
  · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (s := F.s₀) hx).1 ⟨u, hu⟩
      exact hcr l hl.symm
    · obtain ⟨r, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp δ hj] at hu
      exact hj (F.band_disjoint j F.μ _ _ ((translateHeight_spec.2.2 r).trans_lt (by norm_num))
        hx1 hu)

variable {f : S → ℤ}
  (hconst : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \
      circleSet F.core,
    ∀ v ∈ connectedComponentIn ((univ \ (circleSet F.lower ∪
      circleSet (fractionalFamily F δ))) \ circleSet F.core) u, f v = f u)
  {y₁ y₂ : ℝ}
  (hjump : ∀ r, δ (Circle.exp r) ∉ circleSet F.lower ∪ circleSet F.core →
    HasJump f δ r (crossCount r y₁ y₂))

include hconst hjump

/-- At a crossing with the radius a function changes by the passages there, up in the height where
the strand descends. -/
theorem radius_jump {l : ℤ} {x : ℝ} (hx : |x| < 3 / 4) (h0 : x ≠ 0)
    (hl : twistLevel q n m a ε (b + c) l x = F.s₀) :
    (deriv (twistLevel q n m a ε (b + c) l) x < 0 →
      ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (F.s₀, x + τ)) - f (F.band F.μ (F.s₀, x - τ)) =
        crossCount ((a₀ + strandWindow q (n + q * m) l * (2 * π) - δ₀ * x) / q) y₁ y₂) ∧
    (0 < deriv (twistLevel q n m a ε (b + c) l) x →
      ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (F.s₀, x + τ)) - f (F.band F.μ (F.s₀, x - τ)) =
        -crossCount ((a₀ + strandWindow q (n + q * m) l * (2 * π) - δ₀ * x) / q) y₁ y₂) := by
  have hx1 : |x| < 1 := hx.trans (by norm_num)
  set r := (a₀ + strandWindow q (n + q * m) l * (2 * π) - δ₀ * x) / q with hr
  have hpt : δ (Circle.exp r) = F.band F.μ (F.s₀, x) := by
    rw [← hl]
    exact D.second.apply_strandParam l hx.le
  have hlow : F.band F.μ (F.s₀, x) ∉ circleSet F.lower := F.notMem_lower hx1
  have hcore : F.band F.μ (F.s₀, x) ∉ circleSet F.core := F.band_notMem_core hx1 h0
  have hn := hjump r (by rw [hpt]; exact fun h => h.elim hlow hcore)
  have hfam : CurveFamily.IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  have hclosed : ∀ {g : Fin (t + 1) → Circle → S}, CurveFamily.IsCurveFamily g →
      IsClosed (circleSet g) := fun hg =>
    isClosed_iUnion_of_finite fun k => (isCompact_range (hg.continuous k)).isClosed
  have hA := hclosed F.isCurveFamily_lower
  have hC := hclosed F.isCurveFamily_core
  set C := (circleSet F.lower ∪ circleSet (fractionalFamily F δ)) ∪ circleSet F.core with hCdef
  have hset : Cᶜ =
      (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core := by
    ext u
    simp [hCdef, and_assoc]
  have hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u := by
    rw [hset]
    exact hconst
  have hloc : ∀ᶠ y in 𝓝 (F.band F.μ (twistLevel q n m a ε (b + c) l x, x)),
      y ∈ C → y ∈ range δ := by
    rw [hl]
    set C' := circleSet F.lower ∪ circleSet F.core ∪
      ⋃ j ∈ {j | j ≠ F.μ}, range (fractionalFamily F δ j) with hC'
    have hC'c : IsClosed C' := (hA.union hC).union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (hfam.continuous j)).isClosed)
    have hnot : F.band F.μ (F.s₀, x) ∉ C' := by
      rintro ((h | h) | h)
      exacts [hlow h, hcore h, by
        obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
        obtain ⟨r', rfl⟩ := Circle.exp_surjective u
        rw [fractionalFamily_exp δ hj] at hu
        exact hj (F.band_disjoint j F.μ _ _
          ((translateHeight_spec.2.2 r').trans_lt (by norm_num)) hx1 hu)]
    filter_upwards [hC'c.isOpen_compl.mem_nhds hnot] with y hy hyC
    rcases hyC with (h | h) | h
    · exact absurd (Or.inl (Or.inl h)) hy
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hne
      · rwa [fractionalFamily_self] at hj
      · exact absurd (Or.inr (mem_biUnion (show j ∈ {j | j ≠ F.μ} from hne) hj)) hy
    · exact absurd (Or.inl (Or.inr h)) hy
  have key : ∀ e : ℝ, deriv (twistLevel q n m a ε (b + c) l) x * e < 0 →
      ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (F.s₀, x + τ * e)) - f (F.band F.μ (F.s₀, x - τ * e)) =
        crossCount r y₁ y₂ := fun e he => by
    have := D.second.eventually_sub_eq_dir hfam (fractionalFamily_self δ)
      ((hA.union (hclosed hfam)).union hC) hf hx hn hloc (e := ((0 : ℝ), e))
      (sub_pos.2 he)
    simpa [hl] using this
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using key 1 (by simpa using h)
  · filter_upwards [key (-1) (by simpa using h)] with τ hτ
    simp only [mul_neg, mul_one, sub_neg_eq_add, ← sub_eq_add_neg] at hτ
    linarith

omit [RiemannSurface S] hjump in
/-- **Passages along a piece of the radius**: with finitely many crossings each changing the
function by a number, the ends differ by their sum. -/
theorem radius_sub_eq_sum {A B : ℝ} (hA : -(3 / 4) ≤ A) (hAB : A ≤ B) (hB : B ≤ 3 / 4)
    (h0 : (0 : ℝ) ∉ Icc A B) (E : Finset ℝ) (hE : ∀ x ∈ E, x ∈ Ioo A B)
    (hoff : ∀ x ∈ Icc A B, x ∉ E → ∀ l, twistLevel q n m a ε (b + c) l x ≠ F.s₀) {J : ℝ → ℤ}
    (hstep : ∀ x ∈ E,
      ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (F.s₀, x + τ)) - f (F.band F.μ (F.s₀, x - τ)) = J x) :
    f (F.band F.μ (F.s₀, B)) - f (F.band F.μ (F.s₀, A)) = ∑ x ∈ E, J x :=
  sub_eq_sum_jumps (f := fun x => f (F.band F.μ (F.s₀, x))) (J := J) E hAB hE
    (fun x x' hx hxx' hx' hno => by
      have hsub : (fun y => F.band F.μ (F.s₀, y)) '' Icc x x' ⊆
          (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core := by
        rintro _ ⟨y, hy, rfl⟩
        exact D.radius_notMem (abs_le.2 ⟨hA.trans (hx.trans hy.1), (hy.2.trans hx').trans hB⟩)
          (fun e => h0 (e ▸ ⟨hx.trans hy.1, hy.2.trans hx'⟩))
          (hoff y ⟨hx.trans hy.1, hy.2.trans hx'⟩ fun h => hno y h hy)
      exact hconst _ (hsub ⟨x, left_mem_Icc.2 hxx', rfl⟩) _
        ((isPreconnected_Icc.image _ ((F.isBand F.μ).contMDiff.continuous.comp
          (by fun_prop)).continuousOn).subset_connectedComponentIn
          ⟨x, left_mem_Icc.2 hxx', rfl⟩ hsub ⟨x', right_mem_Icc.2 hxx', rfl⟩))
    hstep

/-- **Across the descent**: from the middle of the window `W` the `a + 1` blocks below `w` and
the `m - a - 1` above `z` are each passed as often as the windows or once more. -/
theorem descent_sub_mem {W : ℤ} (hy : (q : ℝ) * y₁ = a₀ + W * (2 * π)) :
    f (F.band F.μ (F.s₀, -(1 / 4))) - f (F.band F.μ (F.s₀, -(1 / 2))) ∈
        Icc ((a + 1) * (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W))
          ((a + 1) * (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W + 1)) ∧
      f (F.band F.μ (F.s₀, 5 / 8)) - f (F.band F.μ (F.s₀, 1 / 4)) ∈
        Icc ((m - a - 1) * (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W))
          ((m - a - 1) * (⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W + 1)) := by
  classical
  set J := ⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W
  set w : ℤ → ℝ := fun j => b + c + slotLevel q ε j - F.s₀ with hw
  set θ : ℤ → ℝ := fun j => descentHeight m a (w j) with hθ
  have hspec : ∀ j, w j ∈ Ioo 0 ((m : ℝ) * (2 * π)) → w j ≠ π * (2 * a + 1) →
      θ j ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ twistDescent m a (θ j) = w j ∧
        ∀ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), twistDescent m a x = w j → x = θ j := by
    intro j h1 h2
    have he := existsUnique_twistDescent D.turns_lt h1 h2
    simp only [hθ, descentHeight, dif_pos he.exists]
    obtain ⟨g1, g2⟩ := he.exists.choose_spec
    exact ⟨g1, g2, fun x hx hx' => he.unique ⟨hx, hx'⟩ ⟨g1, g2⟩⟩
  have hmid : π * (2 * a + 1) < (m : ℝ) * (2 * π) := by linarith [two_mul_sub_pos D.turns_lt]
  have hmpos : 0 < π * (2 * (a : ℝ) + 1) := mul_pos Real.pi_pos (by positivity)
  have hstrict := strictMono_slotLevel D.first.strands.pos D.width_pos D.width_le
  -- blocks of strands whose crossings lie in one zone
  have main : ∀ (lo : ℤ) (c' : ℕ) (A B u v : ℝ), -(3 / 4) ≤ A → A ≤ B → B ≤ 5 / 8 →
      (0 : ℝ) ∉ Icc A B → (0 < u ∧ v < 2 * π ∨ -(2 * π) < u ∧ v < 0) →
      (∀ j, lo * q ≤ j ∧ j < (lo + c') * q → w j ∈ Ioo 0 ((m : ℝ) * (2 * π)) ∧
        w j ≠ π * (2 * a + 1) ∧
        ∀ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), twistDescent m a x = w j → x ∈ Ioo A B ∧
          -(δ₀ * x) ∈ Icc u v ∧
          x ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2)) →
      (∀ j x, x ∈ Icc A B → x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → twistDescent m a x = w j →
        lo * q ≤ j ∧ j < (lo + c') * q) →
      f (F.band F.μ (F.s₀, B)) - f (F.band F.μ (F.s₀, A)) ∈
        Icc ((c' : ℤ) * J) (c' * (J + 1)) := by
    intro lo c' A B u v hA hAB hB h0 hside hin hex
    set I := Finset.Ico (lo * q) ((lo + (c' : ℤ)) * q)
    have hinj : InjOn θ I := fun i hi' j hj e => by
      obtain ⟨h1, h2, -⟩ := hin i (Finset.mem_Ico.1 hi')
      obtain ⟨h1', h2', -⟩ := hin j (Finset.mem_Ico.1 hj)
      have := (hspec i h1 h2).2.1.symm.trans (e ▸ (hspec j h1' h2').2.1)
      exact hstrict.injective (by simp only [hw] at this; linarith)
    set g : ℤ → ℤ := fun j =>
      crossCount ((a₀ + strandWindow q (n + q * m) j * (2 * π) + -(δ₀ * θ j)) / q) y₁ y₂
    rw [D.radius_sub_eq_sum hconst hA hAB (hB.trans (by norm_num)) h0 (I.image θ)
      (fun x hx => ?_) (fun x hx hxE l hl => ?_)
      (J := fun x => ∑ j ∈ I with θ j = x, g j) fun x hx => ?_,
      Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem θ hj),
      sum_Ico_blocks q c' lo g]
    · have hblock : ∀ k ∈ Finset.Ico lo (lo + (c' : ℤ)),
          ∑ r : Fin q, g ((r : ℕ) + k * q) ∈ Icc J (J + 1) := fun k hk => by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
        refine sum_crossCount_block_mem D.second.strands.pos D.second.strands.coprime hy hside k
          (fun j => -(δ₀ * θ j)) fun r => ?_
        have hr : ((r : ℕ) : ℤ) < q := by exact_mod_cast r.2
        obtain ⟨h1, h2, h3⟩ := hin ((r : ℕ) + k * q)
          ⟨by nlinarith [Int.natCast_nonneg (r : ℕ)], by nlinarith⟩
        exact (h3 _ (hspec _ h1 h2).1 (hspec _ h1 h2).2.1).2.1
      have hcard : ((Finset.Ico lo (lo + (c' : ℤ))).card : ℤ) = c' := by
        rw [Int.card_Ico]; omega
      have l₁ := Finset.card_nsmul_le_sum _ _ _ fun k hk => (hblock k hk).1
      have l₂ := Finset.sum_le_card_nsmul _ _ _ fun k hk => (hblock k hk).2
      rw [nsmul_eq_mul, hcard] at l₁ l₂
      exact ⟨l₁, l₂⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2, h3⟩ := hin j (Finset.mem_Ico.1 hj)
      exact (h3 _ (hspec j h1 h2).1 (hspec j h1 h2).2.1).1
    · rcases D.radius_cases hl with ⟨hx', he⟩ | ⟨hx', -⟩
      · have hj := hex l x hx hx' he
        obtain ⟨h1, h2, -⟩ := hin l hj
        exact hxE (Finset.mem_image.2
          ⟨l, Finset.mem_Ico.2 hj, ((hspec l h1 h2).2.2 x hx' he).symm⟩)
      · linarith [hx.2, hx'.1]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2, h3⟩ := hin j (Finset.mem_Ico.1 hj)
      obtain ⟨g1, g2, -⟩ := hspec j h1 h2
      obtain ⟨-, -, hz⟩ := h3 _ g1 g2
      have hev : twistLevel q n m a ε (b + c) j =ᶠ[𝓝 (θ j)]
          fun u => b + c + slotLevel q ε j - twistDescent m a u := by
        filter_upwards [Iio_mem_nhds g1.2] with u hu
        rw [twistLevel, turnLevel_of_le (by linarith [mem_Iio.1 hu])]
      have hneg : deriv (twistLevel q n m a ε (b + c) j) (θ j) < 0 := by
        rw [hev.deriv_eq, deriv_const_sub]
        exact neg_neg_of_pos (deriv_twistDescent_pos D.turns_lt hz)
      have hl : twistLevel q n m a ε (b + c) j (θ j) = F.s₀ := by
        rw [hev.self_of_nhds]
        simp only [g2, hw]
        ring
      have hfib : ∑ i ∈ I with θ i = θ j, g i = g j := by
        refine Finset.sum_eq_single_of_mem j (Finset.mem_filter.2 ⟨hj, rfl⟩) fun i hi hne => ?_
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_filter.1 hi
        exact absurd (hinj hi₁ hj hi₂) hne
      rw [hfib]
      simp only [g, ← sub_eq_add_neg]
      exact (D.radius_jump hconst hjump (abs_lt.2 ⟨by linarith [g1.1], by linarith [g1.2]⟩)
        (fun e => by rcases hz with h | h <;> linarith [h.1, h.2, e]) hl).1 hneg
  have hmono := monotone_twistDescent D.turns_lt
  have hδ := D.second.frame.pos
  have hδ1 := D.second.frame.le_one
  have hπ := Real.pi_gt_three
  constructor
  · have h := main 0 (a + 1) (-(1 / 2)) (-(1 / 4)) (δ₀ / 4) (δ₀ / 2) (by norm_num) (by norm_num)
      (by norm_num) (fun h => by linarith [h.2]) (Or.inl ⟨by linarith, by linarith⟩) ?_ ?_
    · simpa using h
    · intro j hj
      have hv := (D.value_lt_middle_iff j).2 (by simpa using hj)
      refine ⟨⟨hv.1, hv.2.trans hmid⟩, hv.2.ne, fun x _ hx' => ?_⟩
      have := (twistDescent_side D.turns_lt ⟨hv.1, hv.2.trans hmid⟩ hx').1 hv.2
      exact ⟨this, ⟨by nlinarith [this.2], by nlinarith [this.1]⟩, Or.inl this⟩
    · intro j x hx hx' he
      have e1 : w j ≤ π * (2 * a + 1) := by
        rw [← he, ← twistDescent_middle (m := m) (a := a) (θ := -(1 / 4)) ⟨le_rfl, by norm_num⟩]
        exact hmono hx.2
      have e0 : 0 ≤ w j := by
        rw [← he, ← twistDescent_of_le (m := m) (a := a) le_rfl]
        exact hmono hx'.1.le
      have hne : ∀ k : ℤ, w j ≠ k * π := fun k e => D.slot_ne_radius (Or.inr rfl) j k
        (by simp only [hw] at e; linarith)
      simp only [zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
      refine (D.value_lt_middle_iff j).1 ⟨lt_of_le_of_ne e0 fun e => hne 0 ?_,
        lt_of_le_of_ne e1 fun e => hne (2 * a + 1) ?_⟩
      · simpa using (show (0 : ℝ) = w j from e).symm
      · simp only [hw] at e ⊢
        push_cast
        linarith
  · have e : ((m - a - 1 : ℕ) : ℤ) = m - a - 1 := by
      have := D.turns_lt
      omega
    have e' : (a : ℤ) + 1 + ((m : ℤ) - a - 1) = m := by ring
    have h := main (a + 1) (m - a - 1) (1 / 4) (5 / 8) (-(δ₀ / 2)) (-(δ₀ / 4)) (by norm_num)
      (by norm_num) le_rfl (fun h => by linarith [h.1]) (Or.inr ⟨by linarith, by linarith⟩) ?_ ?_
    · simpa only [e] using h
    · intro j hj
      rw [e, e'] at hj
      have hv := (D.middle_lt_value_iff j).2 hj
      have hp : 0 < w j := hmpos.trans hv.1
      refine ⟨⟨hp, hv.2⟩, hv.1.ne', fun x _ hx' => ?_⟩
      have := (twistDescent_side D.turns_lt ⟨hp, hv.2⟩ hx').2 hv.1
      exact ⟨⟨this.1, this.2.trans (by norm_num)⟩, ⟨by nlinarith [this.2], by nlinarith [this.1]⟩,
        Or.inr this⟩
    · intro j x hx hx' he
      have e1 : π * (2 * a + 1) ≤ w j := by
        rw [← he, ← twistDescent_middle (m := m) (a := a) (θ := 1 / 4) ⟨by norm_num, le_rfl⟩]
        exact hmono hx.1
      have e0 : w j ≤ (m : ℝ) * (2 * π) := by
        rw [← he, ← twistDescent_of_ge (m := m) (a := a) le_rfl]
        exact hmono hx'.2.le
      have hne : ∀ k : ℤ, w j ≠ k * π := fun k e => D.slot_ne_radius (Or.inr rfl) j k
        (by simp only [hw] at e; linarith)
      rw [e, e']
      refine (D.middle_lt_value_iff j).1 ⟨lt_of_le_of_ne e1 fun e => hne (2 * a + 1) ?_,
        lt_of_le_of_ne e0 fun e => hne (2 * m) ?_⟩
      · simp only [hw] at e ⊢
        push_cast
        linarith
      · simp only [hw] at e ⊢
        push_cast
        linarith

/-- **Across the turns** there are at most `|n|` crossings. -/
theorem turn_sub_mem :
    |f (F.band F.μ (F.s₀, 3 / 4)) - f (F.band F.μ (F.s₀, 5 / 8))| ≤
      |n| * (|⌊(y₂ - y₁) / (2 * π)⌋| + 1) := by
  classical
  set J := ⌊(y₂ - y₁) / (2 * π)⌋
  set I : Finset ℤ := Finset.Ico (min 0 n) (max 0 n) with hI
  have hmem : ∀ {j x}, x ∈ Ioo (5 / 8 : ℝ) (3 / 4) → b + c + turnLevel q n ε j x = F.s₀ →
      j ∈ I ∧ x = turnHeight q n ε (b + c) F.s₀ j := by
    intro j x hx he
    have h0 : ∀ i, F.s₀ ≠ b + c + slotLevel q ε i := fun i e =>
      D.slot_ne_radius (Or.inr rfl) i 0 (by simp [e])
    have hu := mem_uIoo_of_turnLevel_eq he (h0 j) (h0 (j - n))
    have hex : ∃ u ∈ Ioo (5 / 8 : ℝ) (3 / 4), b + c + turnLevel q n ε j u = F.s₀ := ⟨x, hx, he⟩
    refine ⟨?_, ?_⟩
    · have h1 := D.slotLevel_lt_radius_iff j
      have h2 := D.slotLevel_lt_radius_iff (j - n)
      rw [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff] at hu
      simp only [hI, Finset.mem_Ico, min_le_iff, lt_max_iff]
      have hor : (j < 0 ∨ j - n < 0) ∧ (0 ≤ j ∨ 0 ≤ j - n) :=
        ⟨hu.1.imp h1.1 h2.1, hu.2.imp (fun h => not_lt.1 fun h' => (h1.2 h').not_gt h)
          fun h => not_lt.1 fun h' => (h2.2 h').not_gt h⟩
      omega
    · rw [turnHeight, dif_pos hex]
      exact (existsUnique_turnLevel hu).unique ⟨hx, he⟩ hex.choose_spec
  set E : Finset ℝ := (I.image (turnHeight q n ε (b + c) F.s₀)).filter fun x =>
    x ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧ ∃ j, twistLevel q n m a ε (b + c) j x = F.s₀ with hE
  have hcard : (E.card : ℤ) ≤ |n| := by
    have h1 : E.card ≤ I.card := (Finset.card_filter_le _ _).trans Finset.card_image_le
    rw [hI, Int.card_Ico] at h1
    rw [Int.abs_eq_natAbs]
    omega
  have hstep : ∀ x ∈ E, ∃ k ∈ Icc (-(|J| + 1)) (|J| + 1),
      ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (F.s₀, x + τ)) - f (F.band F.μ (F.s₀, x - τ)) = k := by
    intro x hx
    obtain ⟨-, hx', l, hl⟩ := Finset.mem_filter.1 hx
    have hd := deriv_twistLevel_ne_zero (fun i k e => D.slot_ne_radius (Or.inr rfl) i (-k)
      (by push_cast; linarith)) D.first.strands.pos D.turns_lt hl
    obtain ⟨h1, h2⟩ := D.radius_jump hconst hjump
      (abs_lt.2 ⟨by linarith [hx'.1], hx'.2⟩) (by linarith [hx'.1] : x ≠ 0) hl
    obtain ⟨k1, k2⟩ := crossCount_mem_Icc
      ((a₀ + strandWindow q (n + q * m) l * (2 * π) - δ₀ * x) / q) y₁ y₂
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact ⟨_, ⟨by linarith [neg_abs_le J], by linarith [le_abs_self J]⟩, h1 hlt⟩
    · exact ⟨_, ⟨by linarith [le_abs_self J], by linarith [neg_abs_le J]⟩, h2 hgt⟩
  choose! k hk hev using hstep
  have h := D.radius_sub_eq_sum hconst (A := 5 / 8) (B := 3 / 4) (by norm_num) (by norm_num)
    le_rfl (fun h => by linarith [h.1]) E (fun x hx => (Finset.mem_filter.1 hx).2.1)
    (fun x hx hxE l hl => by
      rcases D.radius_cases hl with ⟨hx', -⟩ | ⟨hx', he⟩
      · linarith [hx.1, hx'.2]
      · obtain ⟨hj, rfl⟩ := hmem hx' he
        exact hxE (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hj, hx', l, hl⟩))
    hev
  have h1 := Finset.card_nsmul_le_sum E k _ fun x hx => (hk x hx).1
  have h2 := Finset.sum_le_card_nsmul E k _ fun x hx => (hk x hx).2
  rw [nsmul_eq_mul] at h1 h2
  have hJ : (0 : ℤ) ≤ |J| + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcard hJ
  rw [h]
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [RiemannSurface S] hconst hjump in
/-- The turns passed are no more than the windows passed. -/
theorem abs_turns_le {W : ℤ} (hy : (q : ℝ) * y₁ = a₀ + W * (2 * π)) :
    |⌊(y₂ - y₁) / (2 * π)⌋| ≤ |⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W| := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
  have e : (y₂ - y₁) / (2 * π) = (((q : ℝ) * y₂ - a₀) / (2 * π) - W) / q := by
    rw [eq_div_iff hq]
    field_simp
    linarith
  rw [e, Int.floor_div_natCast, Int.floor_sub_intCast]
  exact Int.abs_ediv_le_abs _ _

/-- **The windows passed**: a class that is bounded by `B` outside the band and non-negative at
`w` and `z` passes no window forward and at most `B + 1` backward when `m - a - 1` exceeds
`B + 2 |n|`; this bounds its difference at the two basepoints. -/
theorem window_mem {B W : ℤ} (hy : (q : ℝ) * y₁ = a₀ + W * (2 * π))
    (hlo : f (F.band F.μ (F.s₀, -(1 / 2))) ∈ Icc 0 B)
    (hhi : f (F.band F.μ (F.s₀, 3 / 4)) ∈ Icc 0 B) (hw : 0 ≤ f F.wPoint) (hz : 0 ≤ f F.zPoint)
    (hright : B + 2 * |n| < m - a - 1) :
    ⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W ∈ Icc (-B - 1) 0 ∧
      f F.zPoint - f F.wPoint ∈
        Icc (-(a + 1) - B) (B + |n| * (B + 2) + (m - a - 1) * (B + 1)) := by
  obtain ⟨⟨hL1, hL2⟩, hR1, hR2⟩ := D.descent_sub_mem hconst hjump hy
  have hT := abs_le.1 (D.turn_sub_mem hconst hjump)
  have hJW := D.abs_turns_le (y₂ := y₂) hy
  set J := ⌊(y₂ - y₁) / (2 * π)⌋
  set V := ⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W
  simp only [WindingFrame.wPoint, WindingFrame.zPoint] at hw hz ⊢
  have hn := abs_nonneg n
  have hB : (0 : ℤ) ≤ B := hlo.1.trans hlo.2
  have hVhi : V ≤ 0 := by
    by_contra h
    have h1 : 1 ≤ V := by omega
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ V)] at hJW
    have h2 := mul_le_mul_of_nonneg_left (show |J| + 1 ≤ 2 * V by omega) hn
    have h3 := mul_le_mul_of_nonneg_right (show B + 2 * |n| + 1 ≤ (m : ℤ) - a - 1 by omega)
      (show (0 : ℤ) ≤ V by omega)
    have h4 := mul_nonneg hB (sub_nonneg.2 h1)
    linarith [hhi.2, hT.1]
  have hVlo : -B - 1 ≤ V := by
    by_contra h
    have h1 : ((a : ℤ) + 1) * (V + 1) ≤ 1 * (V + 1) :=
      mul_le_mul_of_nonpos_right (by omega) (by omega)
    linarith [hlo.2]
  rw [abs_of_nonpos hVhi] at hJW
  have h1 := mul_le_mul_of_nonneg_left (show |J| + 1 ≤ B + 2 by omega) hn
  have h2 : ((a : ℤ) + 1) * (V + 1) ≤ (a + 1) * 1 :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h3 : ((m : ℤ) - a - 1) * (-B - 1) ≤ (m - a - 1) * V :=
    mul_le_mul_of_nonneg_left hVlo (by omega)
  exact ⟨⟨hVlo, hVhi⟩, by linarith [hlo.2], by linarith [hlo.1, hhi.2]⟩

/-- **Only `v` and `h` below a level.**  When also `a + 1` exceeds `B` the class passes no window
or one backward, and its difference lies within the blocks of the two sides. -/
theorem jump_cases {B W : ℤ} (hy : (q : ℝ) * y₁ = a₀ + W * (2 * π))
    (hlo : f (F.band F.μ (F.s₀, -(1 / 2))) ∈ Icc 0 B)
    (hhi : f (F.band F.μ (F.s₀, 3 / 4)) ∈ Icc 0 B) (hw : 0 ≤ f F.wPoint) (hz : 0 ≤ f F.zPoint)
    (hleft : B < a + 1) (hright : B + 2 * |n| < m - a - 1) :
    ⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W ∈ Icc (-1) 0 ∧
      f F.zPoint - f F.wPoint ∈ Icc (-(a + 1) - B) (m - a - 1 + B + 2 * |n|) := by
  obtain ⟨⟨-, hVhi⟩, hdiff, -⟩ := D.window_mem hconst hjump hy hlo hhi hw hz hright
  obtain ⟨⟨hL1, hL2⟩, hR1, -⟩ := D.descent_sub_mem hconst hjump hy
  have hT := abs_le.1 (D.turn_sub_mem hconst hjump)
  have hJW := D.abs_turns_le (y₂ := y₂) hy
  set J := ⌊(y₂ - y₁) / (2 * π)⌋
  set V := ⌊((q : ℝ) * y₂ - a₀) / (2 * π)⌋ - W
  simp only [WindingFrame.wPoint, WindingFrame.zPoint] at hw hz hdiff ⊢
  have hn := abs_nonneg n
  have hB : (0 : ℤ) ≤ B := hlo.1.trans hlo.2
  have hVlo : -1 ≤ V := by
    by_contra h
    have h1 : ((a : ℤ) + 1) * (V + 1) ≤ (a + 1) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith [hlo.2]
  rw [abs_of_nonpos hVhi] at hJW
  have h1 := mul_le_mul_of_nonneg_left (show |J| + 1 ≤ 2 by omega) hn
  have h3 : ((m : ℤ) - a - 1) * (-1) ≤ (m - a - 1) * V :=
    mul_le_mul_of_nonneg_left hVlo (by omega)
  exact ⟨⟨hVlo, hVhi⟩, hdiff, by linarith [hhi.2, hlo.1]⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
