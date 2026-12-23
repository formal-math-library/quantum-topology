/-
The part of a framed link on one side of a seam.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Skein.Cut.Segments
import Canon.Lemmas.Skein.FramedLinkOpens
import Canon.Lemmas.Skein.Relative.CollaredGluing
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs

/-!
# The part of a framed link on one side of a seam

Let closed bands of a manifold `X` cross a closed hypersurface, the seam, in straight strips.  The
crossings of a band follow one another on its circle, and they cut it into rectangles, which lie on
the two sides of the seam in turn.  When all the strips cross with the same face up, the part of the
bands on one side is a relative framed link whose framed points are the strips.

## Main definitions

* `FurtherNotions.PointAction.IsNext i τ σ z`: the crossing that follows on the circle.
* `FurtherNotions.PointAction.CrossesSeam`: bands that cross a seam, seen from one side.

## Main results

* `FurtherNotions.PointAction.exists_isNext`: the next crossing.
* `FurtherNotions.PointAction.exists_lift_rect`: rectangles on one side lift.
* `FurtherNotions.PointAction.CrossesSeam.isRelLink_preimage`: the part on one side.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Manifold

noncomputable section

namespace FurtherNotions.PointAction

section Next

variable {K F : Type*} {i : K → F} {τ : K → ℝ} {σ : Equiv.Perm K} {z : K → ℤ}

/-- Let the points `τ k` lie on circles `ℝ / ℤ`, the circle of `k` being the number `i k`.  The
point `σ k` is the *next* one after `k`, at the place `τ (σ k) + z k`. -/
structure IsNext (i : K → F) (τ : K → ℝ) (σ : Equiv.Perm K) (z : K → ℤ) : Prop where
  /-- It lies on the same circle. -/
  eq : ∀ k, i (σ k) = i k
  /-- It comes later. -/
  lt : ∀ k, τ k < τ (σ k) + z k
  /-- It is the next. -/
  le : ∀ k k' (n : ℤ), i k' = i k → τ k < τ k' + n → τ (σ k) + z k ≤ τ k' + n

/-- **The next crossing.**  Each of finitely many different points of circles has a next one, and
this permutes them. -/
theorem exists_isNext [Finite K]
    (h : ∀ k k' (n : ℤ), i k = i k' → τ k = τ k' + n → k = k') : ∃ σ z, IsNext i τ σ z := by
  have key : ∀ k, ∃ (k' : K) (z : ℤ), i k' = i k ∧ τ k < τ k' + z ∧
      ∀ k'' (n : ℤ), i k'' = i k → τ k < τ k'' + n → τ k' + z ≤ τ k'' + n := by
    intro k
    obtain ⟨k', hk', hmin⟩ := exists_min_image {k' | i k' = i k}
      (fun k' => toIocMod (one_pos (α := ℝ)) (τ k) (τ k')) (toFinite _) ⟨k, rfl⟩
    have hm : ∀ k', τ k' + (-toIocDiv (one_pos (α := ℝ)) (τ k) (τ k') : ℤ) =
        toIocMod (one_pos (α := ℝ)) (τ k) (τ k') := fun k' => by
      rw [toIocMod, zsmul_one, Int.cast_neg, ← sub_eq_add_neg]
    refine ⟨k', -toIocDiv one_pos (τ k) (τ k'), hk', ?_, fun k'' n hk'' hn => ?_⟩
    · exact (hm k').symm ▸ (toIocMod_mem_Ioc one_pos (τ k) (τ k')).1
    · refine (hm k').le.trans ((hmin k'' hk'').trans ?_)
      by_contra hlt
      rw [not_le, ← hm k'', add_lt_add_iff_left, Int.cast_lt] at hlt
      have h1 : ((n + 1 : ℤ) : ℝ) ≤ (-toIocDiv (one_pos (α := ℝ)) (τ k) (τ k'') : ℤ) :=
        Int.cast_le.2 hlt
      have h2 := (toIocMod_mem_Ioc (one_pos (α := ℝ)) (τ k) (τ k'')).2
      rw [← hm k''] at h2
      push_cast at h1 h2
      linarith
  choose σ z hσ using key
  have hinj : Injective σ := by
    intro k₁ k₂ he
    obtain ⟨a1, a2, a4⟩ := hσ k₁
    obtain ⟨b1, b2, b4⟩ := hσ k₂
    rw [he] at a1 a2 a4
    have hi : i k₁ = i k₂ := a1.symm.trans b1
    have h1 : ¬ τ k₁ < τ k₂ + (z k₁ - z k₂ : ℤ) := fun hlt => by
      have := a4 k₂ _ hi.symm hlt
      push_cast at this
      linarith
    have h2 : ¬ τ k₂ < τ k₁ + (z k₂ - z k₁ : ℤ) := fun hlt => by
      have := b4 k₁ _ hi hlt
      push_cast at this
      linarith
    push_cast at h1 h2
    exact h k₁ k₂ (z k₁ - z k₂) hi (by push_cast; linarith)
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), z, fun k => (hσ k).1,
    fun k => (hσ k).2.1, fun k => (hσ k).2.2⟩

/-- Every point of a circle with crossings lies between a crossing and the next. -/
theorem IsNext.exists_le_lt [Finite K] (hσ : IsNext i τ σ z) (k₀ : K) (x : ℝ) :
    ∃ (k : K) (n : ℤ), i k = i k₀ ∧ τ k + n ≤ x ∧ x < τ (σ k) + z k + n := by
  obtain ⟨k, hk, hmax⟩ := exists_max_image {k | i k = i k₀}
    (fun k => toIocMod (one_pos (α := ℝ)) (x - 1) (τ k)) (toFinite _) ⟨k₀, rfl⟩
  have hm : ∀ k, τ k + (-toIocDiv (one_pos (α := ℝ)) (x - 1) (τ k) : ℤ) =
      toIocMod (one_pos (α := ℝ)) (x - 1) (τ k) := fun k' => by
    rw [toIocMod, zsmul_one, Int.cast_neg, ← sub_eq_add_neg]
  have hk1 := toIocMod_mem_Ioc (one_pos (α := ℝ)) (x - 1) (τ k)
  rw [← hm, sub_add_cancel] at hk1
  refine ⟨k, _, hk, hk1.2, ?_⟩
  by_contra hle
  have h1 := hmax (σ k) ((hσ.eq k).trans hk)
  have h2 : toIocMod (one_pos (α := ℝ)) (x - 1) (τ (σ k)) =
      τ (σ k) + z k + (-toIocDiv (one_pos (α := ℝ)) (x - 1) (τ k) : ℤ) := by
    refine (toIocMod_eq_iff one_pos).2 ⟨⟨?_, by linarith⟩,
      -(z k + -toIocDiv (one_pos (α := ℝ)) (x - 1) (τ k)), ?_⟩
    · linarith [hσ.lt k, hk1.1]
    · rw [zsmul_one]
      push_cast
      ring
  rw [h2, ← hm] at h1
  linarith [hσ.lt k]

end Next

section Crossings

variable {W X N : Type*} {j : W → X} {c : EuclideanHalfSpace 1 × N → W} {l n : ℕ}
  {η : Fin l → ℝ → N} {b : Fin n → ℝ × ℝ → X} {i : Fin l → Fin n} {τ v g : Fin l → ℝ} {ε : ℝ}

/-- The bands `b` *cross the seam* at the height zero of the collar `c` in the intervals `η k`, seen
from the side `j`: near the time `τ k` the band `i k` is the product of `η k` with the height, at
the speed `v k`, positive when it runs into this side, and its transversals have the direction
`g k`. -/
structure CrossesSeam (j : W → X) (c : EuclideanHalfSpace 1 × N → W) (η : Fin l → ℝ → N)
    (b : Fin n → ℝ × ℝ → X) (i : Fin l → Fin n) (τ v g : Fin l → ℝ) (ε : ℝ) : Prop where
  /-- The product has a positive height. -/
  pos : 0 < ε
  /-- All bands cross with the same face up. -/
  speed_mul_sign : ∀ k, v k * g k < 0
  /-- The direction is a sign. -/
  abs_eq_one : ∀ k, |g k| = 1
  /-- On this side a band is the product. -/
  apply_add : ∀ k, ∀ x ∈ Icc 0 ε, ∀ s ∈ Icc (-1 : ℝ) 1,
    b (i k) (τ k + v k * x, g k * s) = j (c (halfLineMk x, η k s))
  /-- It comes from the other side. -/
  notMem : ∀ k, ∀ x ∈ Ioc 0 ε, b (i k) (τ k - v k * x, 0) ∉ range j
  /-- There are no other points on the seam. -/
  exists_eq : ∀ i' x t, |t| ≤ 1 → ∀ y, b i' (x, t) = j (c (halfLineMk 0, y)) →
    ∃ k, ∃ s ∈ Icc (-1 : ℝ) 1, η k s = y

/-- The speed and the direction of a crossing have opposite signs. -/
theorem CrossesSeam.speed_sign (h : CrossesSeam j c η b i τ v g ε) (k : Fin l) :
    (0 < v k ∧ g k = -1) ∨ (v k < 0 ∧ g k = 1) := by
  have h1 := h.speed_mul_sign k
  rcases (abs_eq one_pos.le).1 (h.abs_eq_one k) with h2 | h2 <;> rw [h2] at h1 ⊢
  · exact Or.inr ⟨by linarith, rfl⟩
  · exact Or.inl ⟨by linarith, rfl⟩

/-- A sign multiplied twice. -/
theorem CrossesSeam.sign_mul_sign_mul (h : CrossesSeam j c η b i τ v g ε) (k : Fin l) (t : ℝ) :
    g k * (g k * t) = t := by
  rcases h.speed_sign k with h1 | h1 <;> rw [h1.2] <;> ring

/-- A sign keeps the absolute value. -/
theorem CrossesSeam.abs_sign_mul (h : CrossesSeam j c η b i τ v g ε) (k : Fin l) (t : ℝ) :
    |g k * t| = |t| := by
  rw [abs_mul, h.abs_eq_one, one_mul]

end Crossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {I' : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X] [ChartedSpace G X]
  {j : W → X} {c : EuclideanHalfSpace 1 × N → W}

/-- **Rectangles on one side of a seam lift.**  Let the manifold `W` with the collar `c` be mapped
to `X` by the injective map `j`, which is a local diffeomorphism off the height zero of the collar.
An immersed rectangle of `X`, whose inside lies in the image of the points off this height and which
is a product in the collar near its two ends, comes from an immersed rectangle of `W`. -/
theorem exists_lift_rect (hj : Injective j) (hjs : ContMDiff I I' ∞ j) (hc : IsCollarMap I J c)
    (hloc : ∀ w, w ∉ c '' {q | halfLineCoord q.1 = 0} → IsLocalDiffeomorphAt I I' ∞ j w)
    {a : ℝ × ℝ → X} (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I' ∞ a bandRect)
    (had : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' a bandRect p))
    (hmem : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
      ∃ w, w ∉ c '' {q | halfLineCoord q.1 = 0} ∧ j w = a p)
    {γ : Bool → ℝ → N} (hγ : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (γ e) (Icc (-1) 1))
    {κ : Bool → ℝ} (hκ : ∀ e, 0 ≤ κ e) {δ : ℝ} (hδ : 0 < δ)
    (hend : ∀ e, ∀ p ∈ bandRect, p.1 < δ → endGerm a e p = j (productEnd c (γ e) (κ e) p)) :
    ∃ a' : ℝ × ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a' bandRect ∧
      (∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a' bandRect p)) ∧
      ∀ p ∈ bandRect, j (a' p) = a p := by
  have hend' : ∀ e, ∀ p ∈ bandRect, (endFlip e p).1 < δ →
      a p = j (productEnd c (γ e) (κ e) (endFlip e p)) := fun e p hp h => by
    rw [← hend e _ (endFlip_mem hp) h, endGerm_apply, endFlip_endFlip]
  have hcase : ∀ p ∈ bandRect, (0 < p.1 ∧ p.1 < 1) ∨ ∃ e, (endFlip e p).1 = 0 := by
    rintro p ⟨⟨h0, h1⟩, -⟩
    rcases h0.eq_or_lt with h | h
    · exact Or.inr ⟨false, h.symm⟩
    · exact h1.eq_or_lt.elim (fun h' => Or.inr ⟨true, sub_eq_zero.2 h'.symm⟩) fun h' =>
        Or.inl ⟨h, h'⟩
  have hex : ∀ p, ∃ w, p ∈ bandRect → j w = a p := by
    intro p
    by_cases hp : p ∈ bandRect
    · obtain h | ⟨e, h⟩ := hcase p hp
      · exact (hmem p hp h.1 h.2).imp fun w hw _ => hw.2
      · exact ⟨_, fun _ => (hend' e p hp (h ▸ hδ)).symm⟩
    · exact ⟨c (halfLineMk 0, γ true 0), fun h => absurd h hp⟩
  choose a' ha' using hex
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a' bandRect := by
    intro p hp
    obtain h | ⟨e, h⟩ := hcase p hp
    · obtain ⟨w, hw, hwp⟩ := hmem p hp h.1 h.2
      obtain ⟨Ψ, hwΨ, hΨ⟩ := hloc w hw
      have hT : a p ∈ Ψ.target := by
        rw [← hwp, hΨ hwΨ]
        exact Ψ.map_source hwΨ
      have hev : ∀ᶠ q in 𝓝[bandRect] p, a' q = Ψ.symm (a q) := by
        filter_upwards [(ha p hp).continuousWithinAt.preimage_mem_nhdsWithin
          (Ψ.open_target.mem_nhds hT), self_mem_nhdsWithin] with q hq hqr
        refine hj ((ha' q hqr).trans ?_)
        exact ((hΨ (Ψ.map_target hq)).trans (Ψ.right_inv hq)).symm
      exact ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hT)).comp_contMDiffWithinAt p
        (ha p hp)).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp)
    · have hev : ∀ᶠ q in 𝓝[bandRect] p,
          a' q = (productEnd c (γ e) (κ e) ∘ endFlip e) q := by
        have hcont : Continuous fun q : ℝ × ℝ => (endFlip e q).1 :=
          continuous_fst.comp (contDiff_endFlip e).continuous
        filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (h ▸ hδ))), self_mem_nhdsWithin] with q hq hqr
        exact hj ((ha' q hqr).trans (hend' e q hqr hq))
      exact (((hc.contMDiffOn_productEnd (hγ e) (hκ e)).comp
        (contDiff_endFlip e).contMDiff.contMDiffOn fun q hq => endFlip_mem hq)
          p hp).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp)
  refine ⟨a', hsm, fun p hp => ?_, ha'⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
    (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
  have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' a bandRect p =
      (mfderiv I I' j (a' p)).comp (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a' bandRect p) := by
    rw [← mfderiv_comp_mfderivWithin (s := bandRect) p (hjs.mdifferentiableAt (by simp))
      ((hsm p hp).mdifferentiableWithinAt (by simp)) hu]
    exact mfderivWithin_congr (fun q hq => (ha' q hq).symm) (ha' p hp).symm
  have h2 := had p hp
  rw [h1] at h2
  exact fun v w hvw => h2 (congrArg (mfderiv I I' j (a' p)) hvw)

/-- A piece of a closed band is an immersed rectangle. -/
theorem contMDiffOn_bandPiece {n : ℕ} {b : Fin n → ℝ × ℝ → X} (hb : IsBandFamily I' b) (i : Fin n)
    {u v : ℝ} (huv : u < v) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I' ∞ (bandPiece (b i) u v) bandRect ∧
      ∀ p ∈ bandRect,
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (bandPiece (b i) u v) bandRect p) := by
  refine ⟨((hb.1 i).comp (contDiff_pieceMap u v).contMDiff).contMDiffOn, fun p hp => ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
    (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
  have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (b i ∘ pieceMap u v) bandRect p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I' (b i) (pieceMap u v p)).comp (signMap (v - u)) := by
    have := (((hb.1 i).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasFDerivAt_pieceMap u v p).hasMFDerivAt).hasMFDerivWithinAt (s := bandRect)
    exact this.mfderivWithin hu
  change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (b i ∘ pieceMap u v) bandRect p)
  rw [h1]
  exact (hb.2.2.1 i _ _ (abs_le.2 hp.2)).comp (signMap_injective (sub_ne_zero.2 huv.ne'))

/-- A closed band is periodic. -/
theorem bandFamily_add_intCast {n : ℕ} {b : Fin n → ℝ × ℝ → X} (hb : IsBandFamily I' b)
    (i : Fin n) (x t : ℝ) (m : ℤ) : b i (x + m, t) = b i (x, t) := by
  simpa using (show Periodic (fun x => b i (x, t)) 1 from fun x => hb.2.1 i x t).int_mul m x

namespace CrossesSeam

variable {l n : ℕ} {η : Fin l → ℝ → N} {b : Fin n → ℝ × ℝ → X} {i : Fin l → Fin n}
  {τ v g : Fin l → ℝ} {ε : ℝ} {σ : Equiv.Perm (Fin l)} {z : Fin l → ℤ}

section Bands

variable (h : CrossesSeam j c η b i τ v g ε) (hb : IsBandFamily I' b)
include h hb

omit [TopologicalSpace W] [TopologicalSpace N] in
/-- The points of the bands at the times of the crossings. -/
theorem apply_time (k : Fin l) (m : ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    b (i k) (τ k + m, t) = j (c (halfLineMk 0, η k (g k * t))) := by
  rw [bandFamily_add_intCast hb, ← h.apply_add k 0 ⟨le_rfl, h.pos.le⟩ _
    (abs_le.1 ((h.abs_sign_mul k t).trans_le ht)), mul_zero, add_zero, h.sign_mul_sign_mul]

omit [TopologicalSpace W] [TopologicalSpace N] in
/-- A band is on the seam only at the times of its crossings. -/
theorem exists_time {i' : Fin n} {x t : ℝ} (ht : |t| ≤ 1)
    (hx : b i' (x, t) ∈ j '' (c '' {q | halfLineCoord q.1 = 0})) :
    ∃ k, ∃ m : ℤ, i k = i' ∧ x = τ k + m := by
  obtain ⟨_, ⟨⟨a, y⟩, ha, rfl⟩, hy⟩ := hx
  rw [show a = halfLineMk 0 from (halfLineMk_coord a).symm.trans (congrArg halfLineMk ha)] at hy
  obtain ⟨k, s, hs, rfl⟩ := h.exists_eq i' x t ht y hy.symm
  have hs' : |g k * s| ≤ 1 := (h.abs_sign_mul k s).trans_le (abs_le.2 hs)
  have h1 := h.apply_time hb k 0 hs'
  rw [h.sign_mul_sign_mul, hy] at h1
  obtain ⟨h2, -, m, h3⟩ := hb.2.2.2.1 _ _ _ _ _ _ ht hs' h1.symm
  exact ⟨k, -m, h2.symm, by push_cast at h3 ⊢; linarith⟩

end Bands

section Sides

variable (h : CrossesSeam j c η b i τ v g ε) (hb : IsBandFamily I' b) (hcl : IsClosed (range j))
  (hU : IsOpen (j '' (c '' {q | halfLineCoord q.1 = 0})ᶜ))
include h hb hcl hU

omit [TopologicalSpace W] [TopologicalSpace N] in
/-- During an interval without crossings a band stays on one side. -/
theorem mem_or_notMem {i' : Fin n} {s : Set ℝ} (hs : IsPreconnected s)
    (hs' : ∀ x ∈ s, ∀ k (m : ℤ), i k = i' → x ≠ τ k + m) :
    (∀ x ∈ s, ∀ t, |t| ≤ 1 → b i' (x, t) ∈ j '' (c '' {q | halfLineCoord q.1 = 0})ᶜ) ∨
      ∀ x ∈ s, ∀ t, |t| ≤ 1 → b i' (x, t) ∉ range j := by
  have hcov : b i' '' (s ×ˢ Icc (-1) 1) ⊆
      j '' (c '' {q | halfLineCoord q.1 = 0})ᶜ ∪ (range j)ᶜ := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    by_cases hr : b i' (x, t) ∈ range j
    · obtain ⟨w, hw⟩ := hr
      refine Or.inl ⟨w, fun hwT => ?_, hw⟩
      obtain ⟨k, m, h1, h2⟩ := h.exists_time hb (abs_le.2 ht) ⟨w, hwT, hw⟩
      exact hs' x hx k m h1 h2
    · exact Or.inr hr
  rcases ((hs.prod isPreconnected_Icc).image _
    (hb.1 i').continuous.continuousOn).subset_or_subset hU hcl.isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) hcov with h1 | h1
  · exact Or.inl fun x hx t ht => h1 ⟨(x, t), ⟨hx, abs_le.1 ht⟩, rfl⟩
  · exact Or.inr fun x hx t ht => h1 ⟨(x, t), ⟨hx, abs_le.1 ht⟩, rfl⟩

omit [TopologicalSpace W] [TopologicalSpace N] in
/-- **The sides of a band.**  Between a crossing and the next a band lies on the side which it
enters at the first, and which it leaves at the second. -/
theorem side (hσ : IsNext i τ σ z) (k : Fin l) :
    (0 < v k ∧ v (σ k) < 0 ∧ ∀ x ∈ Ioo (τ k) (τ (σ k) + z k), ∀ t, |t| ≤ 1 →
      b (i k) (x, t) ∈ j '' (c '' {q | halfLineCoord q.1 = 0})ᶜ) ∨
    (v k < 0 ∧ 0 < v (σ k) ∧ ∀ x ∈ Ioo (τ k) (τ (σ k) + z k), ∀ t, |t| ≤ 1 →
      b (i k) (x, t) ∉ range j) := by
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsmall : ∀ w : ℝ, ∃ x ∈ Ioc 0 ε, |w| * x < τ (σ k) + z k - τ k := fun w => by
    have hd := sub_pos.2 (hσ.lt k)
    have hw : 0 < |w| + 1 := by positivity
    refine ⟨min ε ((τ (σ k) + z k - τ k) / (|w| + 1)), ⟨lt_min h.pos (by positivity),
      min_le_left _ _⟩, ?_⟩
    calc |w| * min ε ((τ (σ k) + z k - τ k) / (|w| + 1))
        ≤ |w| * ((τ (σ k) + z k - τ k) / (|w| + 1)) := by gcongr; exact min_le_right _ _
      _ < (|w| + 1) * ((τ (σ k) + z k - τ k) / (|w| + 1)) := by gcongr; linarith
      _ = τ (σ k) + z k - τ k := mul_div_cancel₀ _ hw.ne'
  obtain ⟨x, hx, hxd⟩ := hsmall (v k)
  obtain ⟨y, hy, hyd⟩ := hsmall (v (σ k))
  have hend : ∀ y, b (i k) (τ (σ k) + z k + y, 0) = b (i (σ k)) (τ (σ k) + y, 0) := fun y => by
    rw [hσ.eq, add_right_comm, bandFamily_add_intCast hb]
  rcases h.mem_or_notMem hb hcl hU (i' := i k) isPreconnected_Ioo (fun x hx k' m h1 h2 =>
    absurd (hσ.le k k' m h1 (h2 ▸ hx.1)) (not_le.2 (h2 ▸ hx.2))) with hin | hout
  · refine Or.inl ⟨(h.speed_sign k).elim And.left fun hv => ?_,
      (h.speed_sign (σ k)).elim (fun hv => ?_) And.left, hin⟩
    · rw [abs_of_neg hv.1] at hxd
      have hpos := mul_pos (neg_pos.2 hv.1) hx.1
      exact absurd (image_subset_range _ _ (hin (τ k - v k * x) ⟨by linarith, by linarith⟩ 0
        (by simp))) (h.notMem k x hx)
    · rw [abs_of_pos hv.1] at hyd
      have hpos := mul_pos hv.1 hy.1
      have h1 := h.notMem (σ k) y hy
      rw [sub_eq_add_neg, ← hend] at h1
      exact absurd (image_subset_range _ _ (hin _ ⟨by linarith, by linarith⟩ 0 (by simp))) h1
  · refine Or.inr ⟨(h.speed_sign k).elim (fun hv => ?_) And.left,
      (h.speed_sign (σ k)).elim And.left fun hv => ?_, hout⟩
    · rw [abs_of_pos hv.1] at hxd
      have hpos := mul_pos hv.1 hx.1
      have h1 := h.apply_add k x ⟨hx.1.le, hx.2⟩ 0 h0I
      rw [mul_zero] at h1
      exact absurd (h1 ▸ mem_range_self _) (hout (τ k + v k * x) ⟨by linarith, by linarith⟩ 0
        (by simp))
    · rw [abs_of_neg hv.1] at hyd
      have hpos := mul_pos (neg_pos.2 hv.1) hy.1
      have h1 := h.apply_add (σ k) y ⟨hy.1.le, hy.2⟩ 0 h0I
      rw [mul_zero, ← hend] at h1
      exact absurd (h1 ▸ mem_range_self _) (hout (τ (σ k) + z k + v (σ k) * y)
        ⟨by linarith, by linarith⟩ 0 (by simp))

omit [TopologicalSpace W] [TopologicalSpace N] in
/-- A band which does not cross the seam and has a point on this side lies on this side. -/
theorem mem_of_notMem_range {i' : Fin n} (hi' : i' ∉ range i) {x t : ℝ} (ht : |t| ≤ 1)
    (hx : b i' (x, t) ∈ range j) (x' : ℝ) {t' : ℝ} (ht' : |t'| ≤ 1) :
    b i' (x', t') ∈ j '' (c '' {q | halfLineCoord q.1 = 0})ᶜ := by
  rcases h.mem_or_notMem hb hcl hU (i' := i') isPreconnected_univ
    (fun x _ k m h1 _ => hi' ⟨k, h1⟩) with hin | hout
  · exact hin x' (mem_univ _) t' ht'
  · exact absurd hx (hout x (mem_univ _) t ht)

omit [TopologicalSpace W] [TopologicalSpace N] in
/-- Two pieces of bands on this side are disjoint. -/
theorem eq_of_apply_eq (hσ : IsNext i τ σ z)
    (hτ : ∀ k k' (m : ℤ), i k = i k' → τ k = τ k' + m → k = k') {k k' : Fin l} (hk : 0 < v k)
    (hk' : 0 < v k') {x x' t t' : ℝ} (hx : x ∈ Icc (τ k) (τ (σ k) + z k))
    (hx' : x' ∈ Icc (τ k') (τ (σ k') + z k')) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (he : b (i k) (x, t) = b (i k') (x', t')) : k = k' ∧ x = x' ∧ t = t' := by
  obtain ⟨h1, h2, m, h3⟩ := hb.2.2.2.1 _ _ _ _ _ _ ht ht' he
  have hsgn : ∀ k, 0 < v k → v (σ k) < 0 := fun k hk =>
    (h.side hb hcl hU hσ k).elim (fun h => h.2.1) fun h => absurd hk h.1.not_gt
  have hle : ¬ τ k' < τ k + m := fun hlt => by
    have h4 := hσ.le k' k m h1 hlt
    have h5 := hτ (σ k') k (m - z k') ((hσ.eq k').trans h1.symm)
      (by push_cast; linarith [hx.1, hx'.2])
    exact (hsgn k' hk').not_gt (h5 ▸ hk)
  have hge : ¬ τ k < τ k' + (-m : ℤ) := fun hlt => by
    have h4 := hσ.le k k' (-m) h1.symm hlt
    push_cast at h4
    have h5 := hτ (σ k) k' (-m - z k) ((hσ.eq k).trans h1)
      (by push_cast; linarith [hx'.1, hx.2])
    exact (hsgn k hk).not_gt (h5 ▸ hk')
  push_cast at hge
  obtain rfl := hτ k' k m h1.symm (by linarith)
  exact ⟨rfl, by linarith, h2⟩

/-- The piece of a band on this side which begins at a crossing comes from a rectangle. -/
theorem exists_rect (hσ : IsNext i τ σ z) (hj : Injective j) (hjs : ContMDiff I I' ∞ j)
    (hc : IsCollarMap I J c)
    (hloc : ∀ w, w ∉ c '' {q | halfLineCoord q.1 = 0} → IsLocalDiffeomorphAt I I' ∞ j w)
    (hη : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η k) (Icc (-1) 1)) (k : Fin l) (hv : 0 < v k) :
    ∃ a : ℝ × ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a bandRect ∧
      (∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a bandRect p)) ∧
      ∀ p ∈ bandRect, j (a p) = bandPiece (b (i k)) (τ k) (τ (σ k) + z k) p := by
  obtain ⟨-, hv', hin⟩ | ⟨hv', -⟩ := h.side hb hcl hU hσ k
  swap
  · exact absurd hv hv'.not_gt
  have hD := sub_pos.2 (hσ.lt k)
  obtain ⟨hsm, himm⟩ := contMDiffOn_bandPiece hb (i k) (hσ.lt k)
  have hκ : 0 < (τ (σ k) + z k - τ k) / v k := div_pos hD hv
  have hκ' : 0 < (τ (σ k) + z k - τ k) / -v (σ k) := div_pos hD (neg_pos.2 hv')
  refine exists_lift_rect hj hjs hc hloc hsm himm (fun p hp h0 h1 => ?_)
    (γ := fun e => cond e (η (σ k)) (η k)) (fun e => by cases e; exacts [hη _, hη _])
    (κ := fun e => cond e ((τ (σ k) + z k - τ k) / -v (σ k)) ((τ (σ k) + z k - τ k) / v k))
    (fun e => by cases e; exacts [hκ.le, hκ'.le])
    (δ := min (ε / ((τ (σ k) + z k - τ k) / v k)) (ε / ((τ (σ k) + z k - τ k) / -v (σ k))))
    (lt_min (div_pos h.pos hκ) (div_pos h.pos hκ')) fun e p hp hpδ => ?_
  · have h2 := mul_pos h0 hD
    have h3 := mul_pos (sub_pos.2 h1) hD
    exact hin (τ k + p.1 * (τ (σ k) + z k - τ k)) ⟨by linarith, by linarith⟩ p.2 (abs_le.2 hp.2)
  · have hp0 : 0 ≤ p.1 := hp.1.1
    cases e
    · have h1 := (lt_div_iff₀ hκ).1 (hpδ.trans_le (min_le_left _ _))
      refine Eq.trans ?_ (h.apply_add k _ ⟨mul_nonneg hκ.le hp0, by linarith⟩ p.2 hp.2)
      rw [((h.speed_sign k).resolve_right fun h2 => h2.1.not_gt hv).2, ← mul_assoc,
        mul_div_cancel₀ _ hv.ne', neg_one_mul, mul_comm _ p.1]
      rfl
    · have h1 := (lt_div_iff₀ hκ').1 (hpδ.trans_le (min_le_right _ _))
      refine Eq.trans ?_ (h.apply_add (σ k) _ ⟨mul_nonneg hκ'.le hp0, by linarith⟩ p.2 hp.2)
      rw [((h.speed_sign (σ k)).resolve_left fun h2 => h2.1.not_gt hv').2, ← mul_assoc, one_mul,
        div_neg, mul_neg, mul_div_cancel₀ _ hv'.ne, ← bandFamily_add_intCast hb _ _ _ (z k), hσ.eq]
      refine congrArg (b (i k)) (Prod.ext ?_ rfl)
      change τ k + (1 - p.1) * (τ (σ k) + z k - τ k) = _
      ring

/-- The bands on this side which do not cross the seam come from a framed link. -/
theorem exists_closed [T2Space W] [IsManifold I ∞ W] [T2Space X] [IsManifold I' ∞ X]
    (hj : Injective j) (hc : IsCollarMap I J c)
    (hloc : ∀ w, w ∉ c '' {q | halfLineCoord q.1 = 0} → IsLocalDiffeomorphAt I I' ∞ j w)
    (hbd : ∀ w, j w ∈ I'.boundary X ↔ w ∈ I.boundary W ∧ w ∉ c '' {q | halfLineCoord q.1 = 0}) :
    ∃ L : FramedLink I W, j '' (L : Set W) =
      {x | ∃ i' ∉ range i, ∃ s t, |t| ≤ 1 ∧ b i' (s, t) = x} ∩ range j := by
  have hTb : ∀ w, w ∉ I.boundary W → w ∉ c '' {q | halfLineCoord q.1 = 0} := by
    rintro _ hw ⟨q, hq, rfl⟩
    exact hw ((hc.mem_boundary_iff q).2 hq)
  have h00 : |(0 : ℝ)| ≤ 1 := by simp
  let e : Fin (Nat.card {i' // i' ∉ range i ∧ b i' (0, 0) ∈ range j}) → Fin n := fun r =>
    ((Finite.equivFin _).symm r).1
  have hr : ∀ r, e r ∉ range i ∧ b (e r) (0, 0) ∈ range j := fun r =>
    ((Finite.equivFin _).symm r).2
  have hset : bandSet (fun r => b (e r)) =
      {x | ∃ i' ∉ range i, ∃ s t, |t| ≤ 1 ∧ b i' (s, t) = x} ∩ range j := by
    ext x
    constructor
    · rintro ⟨r, s, t, ht, rfl⟩
      exact ⟨⟨_, (hr r).1, s, t, ht, rfl⟩, image_subset_range _ _
        (h.mem_of_notMem_range hb hcl hU (hr r).1 h00 (hr r).2 s ht)⟩
    · rintro ⟨⟨i', hi', s, t, ht, rfl⟩, hx⟩
      refine ⟨Finite.equivFin _ ⟨i', hi', image_subset_range _ _
        (h.mem_of_notMem_range hb hcl hU hi' ht hx 0 h00)⟩, s, t, ht, ?_⟩
      simp [e]
  have hUo : IsOpen (j '' (I.boundary W)ᶜ) := isOpen_image_of_forall_isLocalDiffeomorphAt
    (I.isClosed_boundary (n := ∞) (by simp)).isOpen_compl fun w hw => hloc w (hTb w hw)
  obtain ⟨K, hK⟩ := FramedLink.exists_opens (U := ⟨_, hUo⟩) (⟨_, _, _, hb.reindex (σ := e)
    (Subtype.val_injective.comp (Equiv.injective _)), rfl⟩ : FramedLink I' X) (by
      rintro x ⟨r, s, t, ht, rfl⟩
      obtain ⟨w, hw, hwx⟩ := h.mem_of_notMem_range hb hcl hU (hr r).1 h00 (hr r).2 s ht
      refine ⟨w, fun hwb => ?_, hwx⟩
      have h1 := (hbd w).2 ⟨hwb, hw⟩
      rw [hwx] at h1
      exact (I'.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hb.2.2.2.2 _ s t ht) h1)
  obtain ⟨m, b', hb', hKb⟩ := K.exists_bands
  replace hKb : (K : Set _) = bandSet b' := hKb
  obtain ⟨L, hL⟩ := WRT.exists_framedLink_preimage (I := I) hj (fun w hw => hloc w (hTb w hw))
    hb'.subtype_val fun r q => (b' r q).2
  exact ⟨L, hL.trans (((image_val_bandSet (b' := b') fun _ _ _ _ => rfl).symm.trans
    ((congrArg (Subtype.val '' ·) hKb.symm).trans hK)).trans hset)⟩

end Sides

/-- **One side of a seam.**  The part on one side of bands which cross a seam in straight strips,
with the same face up, is a relative framed link whose framed points are these strips. -/
theorem isRelLink_preimage [CompactSpace N] [T2Space W] [IsManifold I ∞ W] [T2Space X]
    [IsManifold I' ∞ X] (h : CrossesSeam j c η b i τ v g ε) (hb : IsBandFamily I' b)
    (hη : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η k) (Icc (-1) 1))
    (hηi : ∀ k k', ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, η k s = η k' s' → k = k' ∧ s = s')
    (hj : Injective j) (hjs : ContMDiff I I' ∞ j) (hcl : IsClosed (range j))
    (hc : IsCollarMap I J c)
    (hloc : ∀ w, w ∉ c '' {q | halfLineCoord q.1 = 0} → IsLocalDiffeomorphAt I I' ∞ j w)
    (hbd : ∀ w, j w ∈ I'.boundary X ↔ w ∈ I.boundary W ∧ w ∉ c '' {q | halfLineCoord q.1 = 0}) :
    Directed.IsRelLink I univ (fun k s => c (halfLineMk 0, η k s)) (j ⁻¹' bandSet b) := by
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hτ : ∀ k k' (m : ℤ), i k = i k' → τ k = τ k' + m → k = k' := by
    intro k k' m h1 h2
    have h3 := h.apply_time hb k 0 (t := 0) (by simp)
    have h4 := h.apply_time hb k' m (t := 0) (by simp)
    rw [← h2, ← h1] at h4
    rw [Int.cast_zero, add_zero, h4, mul_zero, mul_zero] at h3
    exact (hηi _ _ _ h0I _ h0I (Prod.ext_iff.1 (hc.injective (hj h3.symm))).2).1
  obtain ⟨σ, z, hσ⟩ := exists_isNext hτ
  have hU : IsOpen (j '' (c '' {q | halfLineCoord q.1 = 0})ᶜ) := by
    have h1 : {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 = 0} =
        ({halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ univ := by
      ext ⟨a, y⟩
      simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
      exact ⟨fun ha => by rw [← halfLineMk_coord a, ha], fun ha => by
        rw [ha, halfLineCoord_mk_of_nonneg le_rfl]⟩
    refine isOpen_image_of_forall_isLocalDiffeomorphAt ?_ hloc
    rw [h1]
    exact ((isCompact_singleton.prod isCompact_univ).image
      hc.contMDiff.continuous).isClosed.isOpen_compl
  have hsgn : ∀ k, (0 < v k ∧ v (σ k) < 0) ∨ (v k < 0 ∧ 0 < v (σ k)) := fun k =>
    (h.side hb hcl hU hσ k).imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
  choose a ha using h.exists_rect hb hcl hU hσ hj hjs hc hloc hη
  obtain ⟨L₀, hL₀⟩ := h.exists_closed hb hcl hU hj hc hloc hbd
  obtain ⟨n₀, b₀, hb₀, hLb₀⟩ := L₀.exists_bands
  replace hLb₀ : (L₀ : Set W) = bandSet b₀ := hLb₀
  let e : Fin (Nat.card {k : Fin l // 0 < v k}) ≃ {k : Fin l // 0 < v k} := (Finite.equivFin _).symm
  -- the ends of the rectangles
  have hzero : ∀ k (hk : 0 < v k) t, |t| ≤ 1 → a k hk (0, t) = c (halfLineMk 0, η k (-t)) :=
    fun k hk t ht => hj <| by
      rw [(ha k hk).2.2 (0, t) ⟨⟨le_rfl, zero_le_one⟩, abs_le.1 ht⟩, bandPiece_zero]
      have h1 := h.apply_time hb k 0 ht
      rwa [((h.speed_sign k).resolve_right fun h2 => h2.1.not_gt hk).2, Int.cast_zero, add_zero,
        neg_one_mul] at h1
  have hone : ∀ k (hk : 0 < v k) t, |t| ≤ 1 → a k hk (1, t) = c (halfLineMk 0, η (σ k) t) :=
    fun k hk t ht => hj <| by
      rw [(ha k hk).2.2 (1, t) ⟨⟨zero_le_one, le_rfl⟩, abs_le.1 ht⟩, bandPiece_one, ← hσ.eq k]
      have h1 := h.apply_time hb (σ k) (z k) ht
      rwa [((h.speed_sign (σ k)).resolve_left fun h2 => h2.1.not_gt ?_).2, one_mul] at h1
      exact (hsgn k).elim And.right fun h => absurd hk h.1.not_gt
  have hL : Directed.IsRelLink I univ (fun k s => c (halfLineMk 0, η k s))
      (bandSet b₀ ∪ arcSet fun r => a (e r).1 (e r).2) := by
    refine ⟨n₀, _, b₀, fun r => a (e r).1 (e r).2, IsBandSystem.isRelLinkParam_univ ⟨hb₀,
      fun r => (ha _ _).1, fun r => (ha _ _).2.1, fun r r' p hp p' hp' hpp => ?_,
      fun r p hp => ?_, disjoint_left.2 fun x hx hx' => ?_⟩ (fun r => ⟨(e r).1, σ (e r).1,
      fun t ht => ⟨hzero _ _ t (abs_le.2 ht), hone _ _ t (abs_le.2 ht)⟩⟩) fun k => ?_, rfl⟩
    · have h1 := congrArg j hpp
      rw [(ha _ _).2.2 p hp, (ha _ _).2.2 p' hp'] at h1
      obtain ⟨h2, h3, h4⟩ := h.eq_of_apply_eq hb hcl hU hσ hτ (e r).2 (e r').2
        (pieceMap_fst_mem_Icc (hσ.lt _).le hp) (pieceMap_fst_mem_Icc (hσ.lt _).le hp')
        (abs_le.2 hp.2) (abs_le.2 hp'.2) h1
      obtain rfl := e.injective (Subtype.ext h2)
      exact ⟨rfl, Prod.ext (mul_right_cancel₀ (sub_ne_zero.2 (hσ.lt _).ne')
        (add_left_cancel h3)) h4⟩
    · have hpt := abs_le.2 hp.2
      constructor
      · intro hb'
        by_contra hne
        rw [not_or] at hne
        have hD := sub_pos.2 (hσ.lt (e r).1)
        have h2 := mul_pos (lt_of_le_of_ne hp.1.1 (Ne.symm hne.1)) hD
        have h3 := mul_pos (sub_pos.2 (lt_of_le_of_ne hp.1.2 hne.2)) hD
        obtain ⟨-, -, hin⟩ | ⟨hv, -⟩ := h.side hb hcl hU hσ (e r).1
        · obtain ⟨w, hw, hwp⟩ := hin (τ (e r).1 + p.1 * (τ (σ (e r).1) + z (e r).1 - τ (e r).1))
            ⟨by linarith, by linarith⟩ p.2 hpt
          obtain rfl := hj (hwp.trans ((ha _ (e r).2).2.2 p hp).symm)
          exact (I'.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hb.2.2.2.2 _ _ _ hpt)
            (hwp ▸ (hbd _).2 ⟨hb', hw⟩)
        · exact absurd (e r).2 hv.not_gt
      · rintro (h0 | h1)
        · rw [show p = (0, p.2) from Prod.ext h0 rfl]
          change a _ (e r).2 (0, p.2) ∈ _
          rw [hzero _ _ _ hpt]
          exact (hc.mem_boundary_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl)
        · rw [show p = (1, p.2) from Prod.ext h1 rfl]
          change a _ (e r).2 (1, p.2) ∈ _
          rw [hone _ _ _ hpt]
          exact (hc.mem_boundary_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl)
    · obtain ⟨r, p, hp, rfl⟩ := mem_iUnion.1 hx'
      obtain ⟨⟨i', hi', s, t, ht, he⟩, -⟩ := hL₀.subset ⟨_, hLb₀ ▸ hx, rfl⟩
      rw [(ha _ _).2.2 p hp] at he
      exact hi' ⟨_, (hb.2.2.2.1 _ _ _ _ _ _ ht (abs_le.2 hp.2) he).1.symm⟩
    · rcases h.speed_sign k with hk | hk
      · refine ⟨e.symm ⟨k, hk.1⟩, Or.inl ?_⟩
        rw [hzero _ _ 0 (by simp), e.apply_symm_apply, neg_zero]
      · obtain ⟨k', rfl⟩ := σ.surjective k
        have hk' : 0 < v k' := (hsgn k').elim And.left fun h => absurd hk.1 h.2.not_gt
        refine ⟨e.symm ⟨k', hk'⟩, Or.inr ?_⟩
        rw [hone _ _ 0 (by simp), e.apply_symm_apply]
  -- the rectangles and the closed bands are everything on this side
  have hmem : ∀ k, 0 < v k → ∀ s ∈ Icc (τ k) (τ (σ k) + z k), ∀ t, |t| ≤ 1 →
      b (i k) (s, t) ∈ j '' arcSet fun r => a (e r).1 (e r).2 := fun k hk s hs t ht => by
    have hD := sub_pos.2 (hσ.lt k)
    have h0 : 0 ≤ (s - τ k) / (τ (σ k) + z k - τ k) := div_nonneg (sub_nonneg.2 hs.1) hD.le
    have h1 : (s - τ k) / (τ (σ k) + z k - τ k) ≤ 1 := (div_le_one hD).2 (by linarith [hs.2])
    refine ⟨_, ⟨e.symm ⟨k, hk⟩, _, t, h0, h1, ht, rfl⟩, ?_⟩
    beta_reduce
    rw [e.apply_symm_apply, (ha k hk).2.2 _ ⟨⟨h0, h1⟩, abs_le.1 ht⟩]
    refine congrArg (b (i k)) (Prod.ext ?_ rfl)
    change τ k + (s - τ k) / (τ (σ k) + z k - τ k) * (τ (σ k) + z k - τ k) = s
    rw [div_mul_cancel₀ _ hD.ne']
    ring
  have hset : j '' (bandSet b₀ ∪ arcSet fun r => a (e r).1 (e r).2) = bandSet b ∩ range j := by
    rw [image_union, ← hLb₀, hL₀]
    ext x
    constructor
    · rintro (⟨⟨i', -, s, t, ht, rfl⟩, hx⟩ | ⟨_, ⟨r, s, t, hs0, hs1, ht, rfl⟩, rfl⟩)
      · exact ⟨⟨i', s, t, ht, rfl⟩, hx⟩
      · exact ⟨⟨_, _, t, ht, ((ha _ (e r).2).2.2 (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).symm⟩,
          mem_range_self _⟩
    · rintro ⟨⟨i', s, t, ht, rfl⟩, hx⟩
      by_cases hi' : i' ∈ range i
      · obtain ⟨k₀, rfl⟩ := hi'
        obtain ⟨k, m, h1, h2, h3⟩ := hσ.exists_le_lt k₀ s
        have h4 : b (i k₀) (s, t) = b (i k) (s - m, t) := by
          rw [← bandFamily_add_intCast hb _ (s - m) _ m, sub_add_cancel, h1]
        rw [h4] at hx ⊢
        refine Or.inr ?_
        obtain ⟨hv, -⟩ | ⟨hv, -, hout⟩ := h.side hb hcl hU hσ k
        · exact hmem k hv _ ⟨by linarith, by linarith⟩ t ht
        · obtain h5 | h5 := h2.lt_or_eq
          · exact absurd hx (hout _ ⟨by linarith, by linarith⟩ t ht)
          · obtain ⟨k', rfl⟩ := σ.surjective k
            have hk' : 0 < v k' := (hsgn k').elim And.left fun h => absurd hv h.2.not_gt
            have h6 := hmem k' hk' _ ⟨(hσ.lt k').le, le_rfl⟩ t ht
            rwa [bandFamily_add_intCast hb, ← hσ.eq k', show τ (σ k') = s - m by linarith] at h6
      · exact Or.inl ⟨⟨i', hi', s, t, ht, rfl⟩, hx⟩
  rwa [← preimage_inter_range, ← hset, preimage_image_eq _ hj]

end CrossesSeam

end FurtherNotions.PointAction
