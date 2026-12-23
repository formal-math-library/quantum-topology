/-
A neck in the cylinder over a slice, and the outside of the neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExactPart
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NeckPush
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckTimes

/-!
# Necks inside cylinders

A slice `J` is the boundary of a region in the cylinder over a slice `N`.  The outside of this
region is a bordism from `N` and `J` to `N`.  It is the same for a smaller or a larger region, and
after a change of the time.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.IsOutside R U i o e n`: a part of a cylinder with one more end.
* `FurtherProofs.SkeinTriangle.IsInnerNeck N J c n f β δ`: necks in cylinders.
* `FurtherProofs.Orbifold.Bordism.IsOuter R c n f β`: the outside of a neck.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerNeck.isOutside`: **the outside** of smaller and larger
  regions.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.isOuter_of_le`: the ends of the cylinder.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_neck`: the necks of smaller and larger regions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs

open InstantonKnot.Join (earlyEnd lateEnd)
open Orbifold OrbifoldSpace SliceType

/-- The bordism `R` is the part `U` of the cylinder over the slice `N`, with the ends `i` and `o`,
where the fibres are the same, and one more end `e` with the marks `n`. -/
def Orbifold.Bordism.IsOutside {N J : FloerSlice}
    (R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)) (U : Set (ℝ × N.Space))
    (i o : ℝ × N.Space → ℝ × N.Space) (e : ℝ × J.Space → ℝ × N.Space)
    (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ a S, R.IsPart N.bundle.cylinder U (Sum.rec (fun _ => i) fun _ => e)
    (Sum.rec (fun _ => o) fun k => k.elim) (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ => n)
    (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a S

namespace SkeinTriangle

/-- The slice `J` lies in the cylinder over the slice `N`, by the neck `c` with the marks `n`.  The
function `f` is the time on the neck, at most zero inside and at least one outside.  The inside lies
between the times `-β` and `β`, and at the times between `-δ` and `δ` it is as large as at all other
times. -/
structure IsInnerNeck (N J : FloerSlice) (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space))
    (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (f : ℝ × N.Space → ℝ) (β δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ β
  isMark : IsMark N.bundle.cylinder J c n
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  continuous : Continuous f
  apply_neck (t : ℝ) (y : J.Space) : t ∈ Ioo (-1) 1 → f (c (t, y)) = t
  mem_target (x : ℝ × N.Space) : f x ∈ Ioo (-1) 1 → x ∈ c.target
  abs_fst_lt (x : ℝ × N.Space) : f x < 1 → |x.1| < β
  lt_of_abs_le (s t : ℝ) (z : N.Space) : f (t, z) ≤ 0 → |s| ≤ δ → f (s, z) < 1 / 4

variable {N J : FloerSlice} {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)}

/-- Only the ends far out matter. -/
theorem _root_.FurtherProofs.Orbifold.Bordism.IsOutside.congr {U i o e n}
    (h : R.IsOutside U i o e n) {U' i' o' e' n'} (hU : U = U') (hi : ∀ p, p.1 < -1 → i p = i' p)
    (ho : ∀ p, 1 < p.1 → o p = o' p) (he : ∀ p, p.1 < -1 → e p = e' p)
    (hn : ∀ p, p.1 < -1 → n p = n' p) : R.IsOutside U' i' o' e' n' := by
  obtain ⟨a, S, h⟩ := h
  exact ⟨a, S, hU ▸ h.of_eqOn (Sum.rec (fun _ => hi) fun _ => he)
    (Sum.rec (fun _ => ho) fun k => k.elim)
    (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ hp => hn _ hp)
    (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)⟩

/-- The bordism `R` is the outside of the neck `c`. -/
def _root_.FurtherProofs.Orbifold.Bordism.IsOuter
    (R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice))
    (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)) (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (f : ℝ × N.Space → ℝ) (β : ℝ) : Prop :=
  R.IsOutside {x | 0 < f x} (fun p => (p.1 - β, p.2)) (fun p => (p.1 + β, p.2)) (earlyEnd c)
    fun p => n ((1 - p.1)⁻¹, p.2)

namespace IsInnerNeck

variable {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N.Space → ℝ} {β δ : ℝ}

theorem pos_left (h : IsInnerNeck N J c n f β δ) : 0 < β := h.pos.trans_le h.le

theorem one_le (h : IsInnerNeck N J c n f β δ) {t : ℝ} (ht : β ≤ |t|) (z : N.Space) :
    1 ≤ f (t, z) :=
  not_lt.1 fun h1 => (h.abs_fst_lt _ h1).not_ge ht

theorem abs_fst_neck (h : IsInnerNeck N J c n f β δ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : J.Space) :
    |(c (t, y)).1| < β :=
  h.abs_fst_lt _ (by rw [h.apply_neck t y ht]; exact ht.2)

theorem notMem_target (h : IsInnerNeck N J c n f β δ) {x : ℝ × N.Space} (hx : β ≤ |x.1|) :
    x ∉ c.target := fun h1 => by
  have h2 := h.abs_fst_neck (h.source_eq.le (c.map_target h1)).1 (c.symm x).2
  rw [Prod.mk.eta, c.right_inv h1] at h2
  exact hx.not_gt h2

/-- A change of the time which moves the times near the neck by `τ` does not change the outside. -/
theorem lt_apply_iff (h : IsInnerNeck N J c n f β δ) {g : ℝ → ℝ} (hg : StrictMono g) {τ : ℝ}
    (hτ : ∀ t, |t| ≤ β → g t = t + τ) {r : ℝ} (hr : r < 1) (t : ℝ) (z : N.Space) :
    r < f (g t - τ, z) ↔ r < f (t, z) := by
  have hβ := h.pos_left
  rcases le_or_gt |t| β with h1 | h1
  · rw [hτ t h1, add_sub_cancel_right]
  refine iff_of_true (hr.trans_le (h.one_le (le_abs'.2 ?_) z)) (hr.trans_le (h.one_le h1.le z))
  rcases lt_abs.1 h1 with h2 | h2
  · have h3 := hg h2
    rw [hτ β (abs_of_pos hβ).le] at h3
    exact .inr (by linarith)
  · have h3 := hg (lt_neg.1 h2)
    rw [hτ (-β) (by rw [abs_neg, abs_of_pos hβ])] at h3
    exact .inl (by linarith)

/-- **The outside of a neck** may be carried to the outside of a smaller or larger one, and the time
may be changed. -/
theorem isOutside (h : IsInnerNeck N J c n f β δ) (hR : R.IsOuter c n f β) {x₀ : ℝ}
    (hx₀ : |x₀| ≤ 1 / 2) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) :
    R.IsOutside ((fun x => (g x.1, x.2)) '' {x | x₀ < f x}) (fun p => (g (p.1 - β), p.2))
      (fun p => (g (p.1 + β), p.2)) (fun p => (g (c (x₀ + (1 - p.1)⁻¹ / 8, p.2)).1,
        (c (x₀ + (1 - p.1)⁻¹ / 8, p.2)).2)) fun p => n (x₀ + (1 - p.1)⁻¹ / 8, p.2) := by
  obtain ⟨a, S, hR⟩ := hR
  obtain ⟨ψ, hψ, hψ', hψ₁, hψ₂⟩ := exists_neckTime hx₀
  obtain ⟨φ, W, hφs, hφt, hφ, hW, hφW, h1, h2⟩ := h.isMark.exists_push h.source_eq hψ hψ'
    (show (9 / 10 : ℝ) < 1 by norm_num) hψ₂
  obtain ⟨τ, hτs, -, hτ, hτ'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    hg.contDiffOn fun t _ => hg' t
  have h3 := (MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle).prod (τ := τ)
    (by rw [hτ]; exact hg.contDiffOn) hτ' fun t _ => by rw [hτ]; exact hg' t
  have h4 := (hR.trans hφ hW hφW (hφs ▸ subset_univ _)).trans (F' := N.bundle.cylinder)
    (S := fun _ => .refl ℝ ℍ[ℝ]) h3.isPositive (fun _ _ _ => rfl) h3.isCovered
    fun x _ => ⟨hτs.ge trivial, trivial⟩
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hψ0 : ψ 0 = x₀ := by simpa using hψ₁ 0 (by simp)
  have hψ3 {t : ℝ} (ht : t ∈ Ioo (-1) 1) : ψ t ∈ Ioo (-1) 1 :=
    ⟨hψ₂ (-1) (by norm_num) ▸ hψm ht.1, hψ₂ 1 (by norm_num) ▸ hψm ht.2⟩
  have hx := abs_le.1 hx₀
  have h5 (x : ℝ × N.Space) : x₀ < f (φ x) ↔ 0 < f x := by
    by_cases hx : x ∈ c.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.source, c p = x := ⟨_, c.map_target hx, c.right_inv hx⟩
      have hp' := (h.source_eq.le hp).1
      rw [show p = (p.1, p.2) from rfl, (h1 p.1 hp' p.2).1, h.apply_neck _ _ hp',
        h.apply_neck _ _ (hψ3 hp'), ← hψ0, hψm.lt_iff_lt]
    · rw [(h2 x hx).1]
      constructor <;> intro h3 <;> by_contra h4 <;> refine hx (h.mem_target x ⟨?_, ?_⟩) <;> linarith
  have h6 : τ.prod (.refl N.Space) '' (φ '' {x | 0 < f x}) =
      (fun x => (g x.1, x.2)) '' {x | x₀ < f x} := by
    have h7 : φ '' {x | 0 < f x} = {x | x₀ < f x} := by
      refine subset_antisymm (image_subset_iff.2 fun x hx => (h5 x).2 hx) fun x hx => ?_
      have h8 := φ.right_inv (hφt.ge (mem_univ x))
      exact ⟨_, (h5 _).1 (h8.symm ▸ hx), h8⟩
    rw [h7, ← hτ]
    rfl
  have h0 {t : ℝ} (ht : t < -1) : (1 - t)⁻¹ ∈ Ioo (-1 : ℝ) 1 ∧ |(1 - t)⁻¹| ≤ 1 / 2 := by
    have h7 : 0 < (1 - t)⁻¹ := inv_pos.2 (by linarith)
    have h8 : (1 - t)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
    rw [abs_of_pos h7]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have hout {s : ℝ} (hs : β ≤ |s|) (y : N.Space) := h2 (s, y) (h.notMem_target hs)
  have hin {t : ℝ} (ht : t < -1) : β ≤ |t - β| := by
    linarith [neg_le_abs (t - β)]
  have hin' {t : ℝ} (ht : 1 < t) : β ≤ |t + β| := by
    linarith [le_abs_self (t + β)]
  have hτ1 (p : ℝ × N.Space) : τ.prod (.refl N.Space) p = (g p.1, p.2) := by rw [← hτ]; rfl
  refine ⟨_, _, (h6 ▸ h4).of_eqOn (Sum.rec (fun _ p hp => ?_) fun _ p hp => ?_)
    (Sum.rec (fun _ p hp => ?_) fun k => k.elim) (Sum.rec (fun _ z _ hp => ?_) fun _ z _ hp => ?_)
    (Sum.rec (fun _ z _ hp => ?_) fun k => k.elim)⟩
  · exact (congrArg _ (hout (hin hp) p.2).1).trans (hτ1 _)
  · refine (congrArg _ (h1 _ (h0 hp).1 p.2).1).trans ((hτ1 _).trans ?_)
    rw [hψ₁ _ (h0 hp).2]
  · exact (congrArg _ (hout (hin' hp) p.2).1).trans (hτ1 _)
  · exact congrArg (fun g => ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans g).trans (.refl ℝ ℍ[ℝ]))
      (hout (hin hp) _).2
  · refine (LinearIsometryEquiv.trans_refl _).trans ((h1 _ (h0 hp).1 _).2.trans ?_)
    rw [hψ₁ _ (h0 hp).2]
  · exact congrArg (fun g => ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans g).trans (.refl ℝ ℍ[ℝ]))
      (hout (hin' hp) _).2

/-- The outside of a neck does not depend on the times from which on the ends of the cylinder are
given. -/
theorem isOuter_of_le (h : IsInnerNeck N J c n f β δ) {b b' : ℝ} (hb : β ≤ b) (hb' : β ≤ b')
    (hR : R.IsOutside {x | 0 < f x} (fun p => (p.1 - b, p.2)) (fun p => (p.1 + b', p.2))
      (earlyEnd c) fun p => n ((1 - p.1)⁻¹, p.2)) : R.IsOuter c n f β := by
  have hβ := h.pos_left
  obtain ⟨a, S, hR⟩ := hR
  obtain ⟨g, hg, hg', hg₁, hg₂, hg₃⟩ := exists_laterEnds hβ.le hb hb'
  obtain ⟨τ, hτs, hτt, hτ, hτ'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    hg.contDiffOn fun t _ => hg' t
  have hτt : τ.target = univ := by
    rw [hτt, image_univ]
    refine eq_univ_of_forall fun u => mem_range_of_exists_le_of_exists_ge hg.continuous
      ⟨-|u| - β - 1, ?_⟩ ⟨|u| + (β + 1), ?_⟩
    · rw [hg₁ _ (by linarith [abs_nonneg u])]
      linarith [neg_abs_le u]
    · rw [hg₃ _ (by linarith [abs_nonneg u])]
      linarith [le_abs_self u]
  have h3 := ((MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle).prod (τ := τ)
    (by rw [hτ]; exact hg.contDiffOn) hτ' fun t _ => by rw [hτ]; exact hg' t).symm
  have hsymm {s t : ℝ} (h : g s = t) : τ.symm t = s := h ▸ hτ ▸ τ.left_inv (hτs.ge trivial)
  have h4 := hR.trans (F' := N.bundle.cylinder) (S := fun _ => .refl ℝ ℍ[ℝ]) h3.isPositive
    (fun _ _ _ => rfl) h3.isCovered fun x _ => ⟨hτt.ge trivial, trivial⟩
  have h5 (t : ℝ) (z : N.Space) : 0 < f (g t, z) ↔ 0 < f (t, z) := by
    have h6 := h.lt_apply_iff (strictMono_of_deriv_pos hg') (τ := 0)
      (fun t ht => (hg₂ t ht).trans (add_zero t).symm) one_pos t z
    rwa [sub_zero] at h6
  have h6 : (τ.prod (.refl N.Space)).symm '' {x | 0 < f x} = {x | 0 < f x} := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
      ⟨(g x.1, x.2), (h5 _ _).2 hx, Prod.ext (hsymm rfl) rfl⟩
    have h7 := h5 (τ.symm x.1) x.2
    rw [show g (τ.symm x.1) = x.1 from hτ ▸ τ.right_inv (hτt.ge trivial)] at h7
    exact h7.1 hx
  have hearly {t : ℝ} (ht : t < -1) : (1 - t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 - t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 - t by linarith)
    constructor <;> linarith
  refine ⟨_, _, (h6 ▸ h4).of_eqOn (Sum.rec (fun _ p hp => Prod.ext (hsymm ?_) rfl)
    fun _ p hp => Prod.ext (hsymm (hg₂ _ (h.abs_fst_neck (hearly hp) _).le)) rfl)
    (Sum.rec (fun _ p hp => Prod.ext (hsymm ?_) rfl) fun k => k.elim)
    (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
    (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)⟩
  · exact (hg₁ _ (by linarith)).trans (by ring)
  · exact (hg₃ _ (by linarith)).trans (by ring)

/-- The function may be cut off outside of the neck. -/
theorem min_one (h : IsInnerNeck N J c n f β δ) :
    IsInnerNeck N J c n (fun x => min (f x) 1) β δ where
  pos := h.pos
  le := h.le
  isMark := h.isMark
  source_eq := h.source_eq
  continuous := h.continuous.min continuous_const
  apply_neck t y ht := by rw [h.apply_neck t y ht, min_eq_left ht.2.le]
  mem_target x hx := h.mem_target x ((min_eq_left_iff.2
    ((min_lt_iff.1 hx.2).resolve_right (lt_irrefl 1)).le) ▸ hx)
  abs_fst_lt x hx := h.abs_fst_lt x ((min_lt_iff.1 hx).resolve_right (lt_irrefl 1))
  lt_of_abs_le s t z hx hs := min_lt_of_left_lt
    (h.lt_of_abs_le s t z ((min_le_iff.1 hx).resolve_right (by norm_num)) hs)

/-- **The necks inside and around a neck**, after a change of the time. -/
theorem exists_neck (h : IsInnerNeck N J c n f β δ) {x₀ : ℝ} (hx₀ : |x₀| ≤ 1 / 2) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) :
    ∃ d : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space), d.source = Ioo (-1) 1 ×ˢ univ ∧
      (∀ p, d p = (g (c (x₀ + p.1 / 8, p.2)).1, (c (x₀ + p.1 / 8, p.2)).2)) ∧
        IsMark N.bundle.cylinder J d fun p => n (x₀ + p.1 / 8, p.2) := by
  have hx := abs_le.1 hx₀
  obtain ⟨σ, hσs, -, hσ, hσ'⟩ := PropertyP.exists_smooth_inverse (f := fun t => x₀ + t / 8)
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) (convex_Ioo _ _) (by fun_prop) fun t _ => by simp
  obtain ⟨τ, hτs, -, hτ, hτ'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    hg.contDiffOn fun t _ => hg' t
  have h1 := (MetricBundle.AgreesAlong.refl J.bundle.toMetricBundle).prod (τ := σ)
    (by rw [hσ]; fun_prop) hσ' fun t _ => by rw [hσ]; simp
  have h2 := (MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle).prod (τ := τ)
    (by rw [hτ]; exact hg.contDiffOn) hτ' fun t _ => by rw [hτ]; exact hg' t
  refine ⟨(σ.prod (.refl J.Space)).trans (c.trans (τ.prod (.refl N.Space))), ?_, fun p => ?_,
    h1.isPositive.trans (h.isMark.isPositive.trans h2.isPositive), fun p => h.isMark.map_mul _, ?_⟩
  · ext p
    refine ⟨fun hp => hσs ▸ hp.1, fun hp => ⟨⟨hσs.ge hp.1, trivial⟩, h.source_eq.ge ⟨?_, trivial⟩,
      hτs.ge trivial, trivial⟩⟩
    show σ p.1 ∈ Ioo (-1 : ℝ) 1
    rw [hσ]
    constructor <;> linarith [hp.1.1, hp.1.2]
  · show (τ (c (σ p.1, p.2)).1, (c (σ p.1, p.2)).2) = _
    rw [hσ, hτ]
  · have h3 := h1.isCovered.trans (h.isMark.isCovered.trans h2.isCovered)
    have h4 : (fun p : ℝ × J.Space => n (x₀ + p.1 / 8, p.2)) = fun p : ℝ × J.Space =>
        (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans ((n (σ p.1, p.2)).trans (.refl ℝ ℍ[ℝ])) := by
      rw [hσ]
      rfl
    exact h4 ▸ h3

end IsInnerNeck

end SkeinTriangle

end FurtherProofs
