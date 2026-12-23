/-
The outside of two copies of a neck in a cylinder, cut in two ways.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.SkeinTriangle.InnerNeck

/-!
# Two copies of a neck

A neck in the cylinder over a slice `N` is copied: one copy is earlier and one later.  The outside
of both copies is cut in two ways.  At the time between them it falls into the outsides of the
copies.  A longer neck around both has the same outside as one neck, and the part between the three
necks does not depend on the rest of `N`.

## Main definitions

* `FurtherProofs.SkeinTriangle.twoNecks f β`: the time on the two copies.
* `FurtherProofs.Orbifold.Bordism.IsInside L c n f`: the inside of a neck.
* `FurtherProofs.Orbifold.Bordism.IsPants P c n f β g`: the part between the three necks.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_isComposite`: the cylinder is cut along a neck.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_isComposite_between`: two copies are cut at the
  time between them.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_isComposite_around`: two copies are cut along a
  longer neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs

open InstantonKnot.Join (earlyEnd isCut_of_level lateEnd)
open Orbifold OrbifoldSpace SliceType

namespace SkeinTriangle

variable {N J : FloerSlice}

/-- The distance in time of the two copies from the neck. -/
def shift (β : ℝ) : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => -(β + 2)) fun _ => β + 2

/-- The time on the two copies of a neck. -/
def twoNecks (f : ℝ × N.Space → ℝ) (β : ℝ) (x : ℝ × N.Space) : ℝ :=
  min (f (x.1 + (β + 2), x.2)) (f (x.1 - (β + 2), x.2))

/-- The end of the outside at a copy of a neck. -/
def copyEnd (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)) (τ : ℝ) (p : ℝ × J.Space) :
    ℝ × N.Space :=
  ((c (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2)).1 + τ, (c (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2)).2)

/-- The cylinder over a slice is cut along necks, at a level of a function. -/
private theorem exists_isMarkedCut {η : Type} [Nonempty η]
    {c : η → OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)}
    {n : η → ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hc : ∀ k, IsMark N.bundle.cylinder J (c k) (n k))
    (hcs : ∀ k, (c k).source = Ioo (-1) 1 ×ˢ univ)
    (hd : Pairwise (onFun Disjoint fun k => (c k).target)) {φ : ℝ × N.Space → ℝ}
    (hφ : Continuous φ) {r ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b)
    (hφc : ∀ k, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, φ (c k (t, y)) = r + ε * t)
    (hr : ∀ x, φ x = r → ∃ k, x ∈ (c k).target) (hφb : ∀ t z, b < |t| → r + ε ≤ φ (t, z)) :
    ∃ e e', (∀ p, e (.inr ()) p = (p.1 - b, p.2)) ∧ (∀ p, e' (.inr ()) p = (p.1 + b, p.2)) ∧
      IsMarkedCut (N₁ := noSlice) (N₁' := noSlice) (N₂ := fun _ : Unit => N)
        (N₂' := fun _ : Unit => N) (K := fun _ : η => J) N.bundle.cylinder e e'
        (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) c n {x | φ x < r} {x | r < φ x} := by
  have hrefl := MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle
  have hy : IsDivision (fun _ : Unit => N) N.bundle (fun _ => id) fun _ _ => .refl ℝ ℍ[ℝ] :=
    ⟨fun _ x => ⟨.refl _, trivial, .rfl, hrefl.isPositive, hrefl.isCovered⟩, fun _ _ _ _ => rfl,
      fun p q hpq => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq hpq), fun x => ⟨⟨(), x⟩, rfl⟩⟩
  have hm : (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ] :
      ∀ i, (datum (Sum.elim noSlice (fun _ : Unit => N) i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) =
        fun _ _ => .refl ℝ ℍ[ℝ] := funext (Sum.rec (fun k => k.elim) fun _ => rfl)
  have hy := hm ▸ hy.noSlice_elim
  have hcut := isCut_of_level
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : FloerSlice)).Slice) _)
    hcs hφ hε hφc hr
  have hne : ∀ i, Nonempty (datum (Sum.elim noSlice (fun _ : Unit => N) i)).Slice :=
    Sum.rec (fun i => i.elim) fun _ => (inferInstance : Nonempty N.Space)
  have hout {t : ℝ} (ht : b < |t|) (z : N.Space) : r < φ (t, z) :=
    (lt_add_of_pos_right r hε).trans_le (hφb t z ht)
  obtain ⟨k⟩ := ‹Nonempty η›
  obtain ⟨e, e', he, he', h1⟩ := (isTimed_refl N.bundle b).exists_isMarkedCut hb
    N.isLocallyDouble.hasIndexStep.prod hy hy hc hd
    (fun k x hx => not_lt.1 fun h1 => (hφb x.1 x.2 h1).not_gt (by
      have h2 := (hcs k).le ((c k).map_target hx)
      have h3 := hφc k _ h2.1 ((c k).symm x).2
      rw [Prod.mk.eta, (c k).right_inv hx] at h3
      rw [Prod.mk.eta, h3]
      nlinarith [h2.1.2])) hcut
    ⟨c k (-1 / 2, Classical.arbitrary _), hcut.mem_left _ _ _ (by norm_num) (by norm_num)⟩
    ⟨(b + 1, Classical.arbitrary _), hout (lt_abs.2 (.inl (by linarith))) _⟩ (fun i => i.elim)
    (fun _ z s hs => hout (lt_abs.2 (.inr (lt_neg.1 hs))) z) (fun i => i.elim)
    fun _ z s hs => hout (lt_abs.2 (.inl hs)) z
  exact ⟨e, e', he (.inr ()), he' (.inr ()), h1⟩

end SkeinTriangle

open SkeinTriangle

variable {N J : FloerSlice}

/-- The bordism `L` is the inside of the neck `c` on which the function `f` is the time. -/
def Orbifold.Bordism.IsInside
    (L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J))
    (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)) (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (f : ℝ × N.Space → ℝ) : Prop :=
  ∃ a S, L.IsPart N.bundle.cylinder {x | f x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ => lateEnd c) (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S

/-- The bordism `P` is the inside of a longer neck without two copies of the neck `c`. -/
def Orbifold.Bordism.IsPants
    (P : Bordism (Sum.elim (fun _ : Unit ⊕ Unit => J) noSlice) (Sum.elim noSlice fun _ : Unit => J))
    (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)) (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (f : ℝ × N.Space → ℝ) (β : ℝ) (g : ℝ ≃ₜ ℝ) : Prop :=
  ∃ a S, P.IsPart N.bundle.cylinder
    ({x | -1 / 2 < twoNecks f β x} ∩ {x | f (g.symm x.1, x.2) < 1 / 2})
    (Sum.rec (fun k => copyEnd c (shift β k)) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ p => (g (c (1 / 2 + -(1 + p.1)⁻¹ / 8, p.2)).1,
      (c (1 / 2 + -(1 + p.1)⁻¹ / 8, p.2)).2))
    (Sum.rec (fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2)) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ p => n (1 / 2 + -(1 + p.1)⁻¹ / 8, p.2)) a S

namespace SkeinTriangle.IsInnerNeck

variable {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N.Space → ℝ} {β δ : ℝ} {g : ℝ ≃ₜ ℝ}
  {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)}

/-- **The cylinder is cut along a neck.** -/
theorem exists_isComposite (h : IsInnerNeck N J c n f β δ) :
    ∃ (X : Bordism (Sum.elim noSlice fun _ : Unit => N) (Sum.elim noSlice fun _ : Unit => N))
      (L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J))
      (R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
        (Sum.elim (fun _ : Unit => N) noSlice)) (left : _) (right : _) (b : _) (b' : _) (a : _)
      (S : _), X.IsComposite L R left right b b' ∧
      X.IsPart N.bundle.cylinder univ (Sum.rec (fun k => k.elim) fun _ p => (p.1 - β, p.2))
        (Sum.rec (fun k => k.elim) fun _ p => (p.1 + β, p.2)) (fun _ _ => .refl ℝ ℍ[ℝ])
        (fun _ _ => .refl ℝ ℍ[ℝ]) a S ∧ L.IsInside c n f ∧ R.IsOuter c n f β := by
  obtain ⟨e, e', he, he', h1⟩ := exists_isMarkedCut (c := fun _ : Unit => c) (fun _ => h.isMark)
    (fun _ => h.source_eq) Subsingleton.pairwise h.continuous (r := 0) (ε := 1) one_pos
    h.pos_left.le (fun _ t ht y => (h.apply_neck t y ht).trans (by ring))
    (fun x hx => ⟨(), h.mem_target x (by rw [hx]; norm_num)⟩)
    fun t z ht => (zero_add _).trans_le (h.one_le ht.le z)
  obtain ⟨X, L, R, left, right, b, b', a, a₁, a₂, S, S₁, S₂, hX, h2, h3, h4⟩ :=
    h1.exists_isComposite
  exact ⟨X, L, R, left, right, b, b', a, S, hX,
    h2.of_eqOn (Sum.rec (fun k => k.elim) fun _ p _ => he p)
      (Sum.rec (fun k => k.elim) fun _ p _ => he' p) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl,
    ⟨a₁, S₁, h3.of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl)⟩,
    ⟨a₂, S₂, h4.of_eqOn (Sum.rec (fun _ p _ => he p) fun _ _ _ => rfl)
      (Sum.rec (fun _ p _ => he' p) fun k => k.elim)
      (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)⟩⟩

private theorem twoNecks_neck (h : IsInnerNeck N J c n f β δ) {s : ℝ} (hs : s ∈ Ioo (-1) 1)
    (y : J.Space) (k : Unit ⊕ Unit) :
    twoNecks f β ((c (s, y)).1 + shift β k, (c (s, y)).2) = s := by
  have h1 := abs_lt.1 (h.abs_fst_neck hs y)
  have h2 := h.apply_neck s y hs
  have hβ := h.pos_left
  rcases k with k | k
  · have h3 := h.one_le (t := (c (s, y)).1 + -(β + 2) - (β + 2)) (le_abs'.2 (.inl (by linarith)))
      (c (s, y)).2
    refine Eq.trans ?_ (min_eq_left (hs.2.le.trans h3))
    simp only [twoNecks, shift, Sum.elim_inl, neg_add_cancel_right]
    rw [Prod.mk.eta, h2]
  · have h3 := h.one_le (t := (c (s, y)).1 + (β + 2) + (β + 2)) (le_abs'.2 (.inr (by linarith)))
      (c (s, y)).2
    refine Eq.trans ?_ (min_eq_right (hs.2.le.trans h3))
    simp only [twoNecks, shift, Sum.elim_inr, add_sub_cancel_right]
    rw [Prod.mk.eta, h2]

/-- **The outside of two copies of a neck.** -/
private theorem exists_isExactPart (h : IsInnerNeck N J c n f β δ) :
    ∃ (Q : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit ⊕ Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)) (a : _) (S : _),
      Q.IsExactPart N.bundle.cylinder {x | -1 / 2 < twoNecks f β x}
        (Sum.rec (fun _ p => (p.1 - (3 * β + 3), p.2)) fun k => copyEnd c (shift β k))
        (Sum.rec (fun _ p => (p.1 + (3 * β + 3), p.2)) fun k => k.elim)
        (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2))
        (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a S := by
  have hβ := h.pos_left
  choose d hds hd hdm using fun k => h.exists_neck (x₀ := -1 / 2) (by norm_num [abs_div])
    (g := fun t => t + shift β k) (by fun_prop) fun t => by simp
  have hhalf {t : ℝ} (ht : t ∈ Ioo (-1) 1) : -1 / 2 + t / 8 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hf : Continuous (twoNecks f β) :=
    (h.continuous.comp (by fun_prop)).min (h.continuous.comp (by fun_prop))
  obtain ⟨e, e', he, he', h1⟩ := exists_isMarkedCut (b := 3 * β + 3) hdm hds
    (fun k l hkl => disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (d k).source, d k p = x := ⟨_, (d k).map_target hx,
        (d k).right_inv hx⟩
      obtain ⟨q, hq, h1⟩ : ∃ q ∈ (d l).source, d l q = d k p := ⟨_, (d l).map_target hx',
        (d l).right_inv hx'⟩
      have h2 := congrArg Prod.fst h1
      simp only [hd] at h2
      have h3 := abs_lt.1 (h.abs_fst_neck (hhalf ((hds k).le hp).1) p.2)
      have h4 := abs_lt.1 (h.abs_fst_neck (hhalf ((hds l).le hq).1) q.2)
      rcases k with k | k <;> rcases l with l | l <;>
        first
          | exact hkl rfl
          | simp only [shift, Sum.elim_inl, Sum.elim_inr] at h2
            linarith)
    hf (r := -1 / 2) (ε := 1 / 8) (by norm_num) (by linarith) (fun k t ht y => by
      rw [hd]
      exact (h.twoNecks_neck (hhalf ht) y k).trans (by ring))
    (fun x hx => by
      obtain ⟨k, hk⟩ : ∃ k, f (x.1 - shift β k, x.2) = -1 / 2 := by
        rcases min_choice (f (x.1 + (β + 2), x.2)) (f (x.1 - (β + 2), x.2)) with h1 | h1
        · exact ⟨.inl (), (congrArg (fun t => f (t, x.2)) (sub_neg_eq_add _ _)).trans
            (h1.symm.trans hx)⟩
        · exact ⟨.inr (), h1.symm.trans hx⟩
      have h1 := h.mem_target (x.1 - shift β k, x.2) (by rw [hk]; norm_num)
      have h2 := h.apply_neck _ (c.symm (x.1 - shift β k, x.2)).2
        (h.source_eq.le (c.map_target h1)).1
      rw [Prod.mk.eta, c.right_inv h1, hk] at h2
      have h4 : d k (0, (c.symm (x.1 - shift β k, x.2)).2) = x := by
        rw [hd, zero_div, add_zero, h2, Prod.mk.eta, c.right_inv h1]
        exact Prod.ext (sub_add_cancel _ _) rfl
      exact ⟨k, h4 ▸ (d k).map_source ((hds k).ge ⟨by norm_num, trivial⟩)⟩)
    fun t z ht => le_trans (by norm_num) (le_min
      (h.one_le (le_abs'.2 ((lt_abs.1 ht).symm.imp (fun _ => by linarith) fun _ => by linarith)) z)
      (h.one_le (le_abs'.2 ((lt_abs.1 ht).symm.imp (fun _ => by linarith) fun _ => by linarith)) z))
  obtain ⟨R, a, S, hR⟩ := h1.exists_isExactPart
  exact hR.exists_reindex (.refl _) (.refl _) (fun _ => rfl) (fun _ => rfl)
    (Sum.rec (fun _ => heq_of_eq (funext fun p => (he p).symm))
      fun k => heq_of_eq (funext fun p => (hd k ((1 - p.1)⁻¹, p.2)).symm))
    (Sum.rec (fun _ => heq_of_eq (funext fun p => (he' p).symm)) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim)

/-- The outside of a neck which is moved to one of the copies. -/
private theorem image_eq (h : IsInnerNeck N J c n f β δ) {g : ℝ → ℝ} (hg : StrictMono g)
    {k : Unit ⊕ Unit} (hk : ∀ t, |t| ≤ β → g t = t + shift β k) {S : Set ℝ} (hS : range g = S)
    (hr : ∀ s ∈ S, β ≤ |s + shift β k|) :
    (fun x => (g x.1, x.2)) '' {x : ℝ × N.Space | -1 / 2 < f x} =
      {x | -1 / 2 < twoNecks f β x} ∩ {x | x.1 ∈ S} := by
  subst hS
  have h0 : (-1 / 2 : ℝ) < 1 := by norm_num
  have h1 (t : ℝ) (z : N.Space) : -1 / 2 < twoNecks f β (g t, z) ↔ -1 / 2 < f (t, z) := by
    have h2 := h0.trans_le (h.one_le (hr (g t) ⟨t, rfl⟩) z)
    rw [← h.lt_apply_iff hg hk h0]
    rcases k with k | k
    · refine lt_min_iff.trans ((and_iff_left h2).trans ?_)
      rw [shift, Sum.elim_inl, sub_neg_eq_add]
    · exact lt_min_iff.trans (and_iff_right h2)
  refine subset_antisymm (image_subset_iff.2 fun x hx => ⟨(h1 x.1 x.2).2 hx, x.1, rfl⟩) ?_
  rintro ⟨_, z⟩ ⟨hx, t, rfl⟩
  exact ⟨(t, z), (h1 t z).1 hx, rfl⟩

private theorem mem_earlyHalf {t : ℝ} (ht : t < 0) : -1 / 2 + (1 - t)⁻¹ / 8 ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := inv_pos.2 (show 0 < 1 - t by linarith)
  have h2 := inv_lt_one_of_one_lt₀ (show 1 < 1 - t by linarith)
  constructor <;> linarith

/-- **The outside of the earlier copy**, at the times before zero. -/
theorem isOutside_early (h : IsInnerNeck N J c n f β δ) (hR : R.IsOuter c n f β) :
    R.IsOutside ({x | -1 / 2 < twoNecks f β x} ∩ {x | x.1 < 0}) (fun p => (p.1 - (3 * β + 3), p.2))
      (fun p => (-(1 + p.1)⁻¹, p.2)) (copyEnd c (shift β (.inl ())))
      fun p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2) := by
  have hβ := h.pos_left
  obtain ⟨g, hg, hg', hgr, hg₁, hg₂, hg₃⟩ := exists_earlierTime hβ.le
    (show β + 2 ≤ 2 * β + 3 by linarith)
  exact (h.isOutside hR (x₀ := -1 / 2) (by norm_num [abs_div]) hg hg').congr
    (h.image_eq (strictMono_of_deriv_pos hg') (k := .inl ()) hg₂ hgr fun s (hs : s < 0) =>
      le_abs'.2 (.inl (show s + -(β + 2) ≤ -β by linarith)))
    (fun p hp => Prod.ext ((hg₁ _ (by linarith)).trans (by ring)) rfl)
    (fun p hp => Prod.ext ((hg₃ _ (by linarith)).trans (by rw [add_sub_cancel_right])) rfl)
    (fun p hp => Prod.ext (hg₂ _ (h.abs_fst_neck (mem_earlyHalf (by linarith)) _).le) rfl)
    fun _ _ => rfl

/-- **The outside of the later copy**, at the times after zero. -/
theorem isOutside_late (h : IsInnerNeck N J c n f β δ) (hR : R.IsOuter c n f β) :
    R.IsOutside ({x | -1 / 2 < twoNecks f β x} ∩ {x | 0 < x.1}) (fun p => ((1 - p.1)⁻¹, p.2))
      (fun p => (p.1 + (3 * β + 3), p.2)) (copyEnd c (shift β (.inr ())))
      fun p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2) := by
  have hβ := h.pos_left
  obtain ⟨g, hg, hg', hgr, hg₁, hg₂, hg₃⟩ := exists_laterTime hβ.le
    (show β + 2 ≤ 2 * β + 3 by linarith)
  exact (h.isOutside hR (x₀ := -1 / 2) (by norm_num [abs_div]) hg hg').congr
    (h.image_eq (strictMono_of_deriv_pos hg') (k := .inr ()) hg₂ hgr fun s (hs : 0 < s) =>
      le_abs'.2 (.inr (show β ≤ s + (β + 2) by linarith)))
    (fun p hp => Prod.ext ((hg₁ _ (by linarith)).trans (by rw [sub_add_cancel])) rfl)
    (fun p hp => Prod.ext ((hg₃ _ (by linarith)).trans (by ring)) rfl)
    (fun p hp => Prod.ext (hg₂ _ (h.abs_fst_neck (mem_earlyHalf (by linarith)) _).le) rfl)
    fun _ _ => rfl

/-- **The outside of two copies is cut at the time zero.** -/
theorem exists_isComposite_between (h : IsInnerNeck N J c n f β δ) :
    ∃ (X : Bordism (Sum.elim (Sum.elim (fun _ : Unit => N) fun _ : Unit => J) fun _ : Unit => J)
        (Sum.elim noSlice fun _ : Unit => N))
      (L : Bordism (Sum.elim (Sum.elim (fun _ : Unit => N) fun _ : Unit => J) noSlice)
        (Sum.elim noSlice fun _ : Unit => N))
      (R : Bordism (Sum.elim (fun _ : Unit => J) fun _ : Unit => N)
        (Sum.elim (fun _ : Unit => N) noSlice)) (left : _) (right : _) (b : _) (b' : _) (a : _)
      (S : _) (a₁ : _) (S₁ : _) (a₂ : _) (S₂ : _), X.IsComposite L R left right b b' ∧
      X.IsPart N.bundle.cylinder {x | -1 / 2 < twoNecks f β x}
        (Sum.rec (Sum.rec (fun _ p => (p.1 - (3 * β + 3), p.2))
          fun _ => copyEnd c (shift β (.inl ()))) fun _ => copyEnd c (shift β (.inr ())))
        (Sum.rec (fun k => k.elim) fun _ p => (p.1 + (3 * β + 3), p.2))
        (Sum.rec (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2))
          fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2))
        (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ]) a S ∧
      L.IsPart N.bundle.cylinder ({x | -1 / 2 < twoNecks f β x} ∩ {x | x.1 < 0})
        (Sum.rec (Sum.rec (fun _ p => (p.1 - (3 * β + 3), p.2))
          fun _ => copyEnd c (shift β (.inl ()))) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ p => (-(1 + p.1)⁻¹, p.2))
        (Sum.rec (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2))
          fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ]) a₁ S₁ ∧
      R.IsPart N.bundle.cylinder ({x | -1 / 2 < twoNecks f β x} ∩ {x | 0 < x.1})
        (Sum.rec (fun _ => copyEnd c (shift β (.inr ()))) fun _ p => ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun _ p => (p.1 + (3 * β + 3), p.2)) fun k => k.elim)
        (Sum.rec (fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2)) fun _ _ => .refl ℝ ℍ[ℝ])
        (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a₂ S₂ := by
  have hβ := h.pos_left
  obtain ⟨Q, a, S, hQ⟩ := h.exists_isExactPart
  obtain ⟨Q, a, S, hQ⟩ := hQ.exists_reindex
    (P := Sum.elim (Sum.elim (fun _ : Unit => N) fun _ : Unit => J) fun _ : Unit => J)
    (P' := Sum.elim noSlice fun _ : Unit => N)
    (g := Sum.rec (Sum.rec (fun _ p => (p.1 - (3 * β + 3), p.2))
      fun _ => copyEnd c (shift β (.inl ()))) fun _ => copyEnd c (shift β (.inr ())))
    (g' := Sum.rec (fun k => k.elim) fun _ p => (p.1 + (3 * β + 3), p.2))
    (l := Sum.rec (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2))
      fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2))
    (l' := Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ]) (Equiv.sumAssoc _ _ _)
    (Equiv.sumComm _ _) (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (Sum.rec (fun _ => .rfl) fun _ => .rfl) fun _ => .rfl)
    (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (Sum.rec (fun _ => .rfl) fun _ => .rfl) fun _ => .rfl)
    (Sum.rec (fun k => k.elim) fun _ => .rfl)
  have : Nonempty (datum N).Slice := inferInstanceAs (Nonempty N.Space)
  have hrefl := MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle
  obtain ⟨d, hd, hds, hdm⟩ := exists_piece (.refl N.bundle.cylinder.toMetricBundle) (N := N)
    (y := id) (m := fun _ => .refl ℝ ℍ[ℝ])
    (fun x => ⟨.refl _, trivial, .rfl, hrefl.isPositive, hrefl.isCovered⟩) (fun _ _ _ => rfl)
    injective_id (s := 0) (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) fun _ _ _ => mem_univ _
  have hd (p) : d p = p := (hd p).trans (Prod.ext (add_zero _) rfl)
  have hds : d.source = Ioo (-1) 1 ×ˢ univ := hds.trans (by ext; simp)
  have hdt : d.target = Ioo (-1) 1 ×ˢ univ := by
    rw [← d.image_source_eq_target, hds, image_congr fun p _ => hd p, image_id']
  have hnear (p : ℝ × J.Space) (hp : p.1 < 0) :
      (copyEnd c (-(β + 2)) p).1 ≤ 0 - 1 ∧ 0 + 1 ≤ (copyEnd c (β + 2) p).1 := by
    have h1 := abs_lt.1 (h.abs_fst_neck (mem_earlyHalf hp) p.2)
    constructor <;> simp only [copyEnd] <;> linarith
  obtain ⟨X, L, R, left, right, b, b', a, a₁, a₂, S, S₁, S₂, hX, h2, h3, h4⟩ :=
    hQ.exists_isComposite_of_level (K := N) (φ := Prod.fst) hdm hds
      (fun x hx => by
        have h1 := (hdt.le hx).1
        exact (show (-1 / 2 : ℝ) < 1 by norm_num).trans_le (le_min
          (h.one_le (le_abs'.2 (.inr (by linarith [h1.1]))) _)
          (h.one_le (le_abs'.2 (.inl (by linarith [h1.2]))) _)))
      continuous_fst (r := 0) (ε := 1) one_pos (fun t _ y => by rw [hd, zero_add, one_mul])
      (fun x hx => hdt.ge ⟨by rw [hx]; norm_num, trivial⟩)
      (Sum.rec (fun _ p hp => by show p.1 - (3 * β + 3) ≤ _; linarith)
        fun _ p hp => (hnear p hp).1) (fun _ p hp => (hnear p hp).2) (fun k => k.elim)
      fun _ p hp => by show _ ≤ p.1 + (3 * β + 3); linarith
  exact ⟨X, L, R, left, right, b, b', a, S, a₁, S₁, a₂, S₂, hX, h2,
    h3.of_eqOn (Sum.rec (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ p _ => hd _)
      (Sum.rec (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl),
    h4.of_eqOn (Sum.rec (fun _ _ _ => rfl) fun _ p _ => hd _)
      (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)⟩

/-- The longer neck contains the two copies. -/
private theorem twoNecks_pos (h : IsInnerNeck N J c n f β δ) (hg : IsLonger g β δ) {t : ℝ}
    {z : N.Space} (ht : 1 / 4 ≤ f (t, z)) : 0 < twoNecks f β (g t, z) := by
  have hgm : StrictMono g := strictMono_of_deriv_pos hg.deriv_pos
  have h0 := h.pos
  have h1 {τ : ℝ} (hτ : |τ| ≤ β + 2) : 0 < f (g t + τ, z) := by
    by_contra h2
    replace h2 := not_lt.1 h2
    have h3 : -β < g t + τ ∧ g t + τ < β := abs_lt.1 (h.abs_fst_lt _ (h2.trans_lt one_pos))
    have h4 := abs_le.1 hτ
    refine ht.not_gt (h.lt_of_abs_le t _ z h2 (abs_le.2 ⟨?_, ?_⟩)) <;> by_contra h5 <;>
      replace h5 := hgm (not_le.1 h5)
    · rw [hg.apply_early _ le_rfl] at h5
      linarith
    · rw [hg.apply_late _ le_rfl] at h5
      linarith
  have h2 : |β + 2| = β + 2 := abs_of_pos (by linarith [h.pos_left])
  exact lt_min (h1 h2.le) (h1 (τ := -(β + 2)) ((abs_neg _).trans h2).le)

/-- **The outside of the longer neck.** -/
theorem isOutside_around (h : IsInnerNeck N J c n f β δ) (hg : IsLonger g β δ)
    (hR : R.IsOuter c n f β) :
    R.IsOutside ({x | -1 / 2 < twoNecks f β x} ∩ {x | 1 / 2 < f (g.symm x.1, x.2)})
      (fun p => (p.1 - (3 * β + 3), p.2)) (fun p => (p.1 + (3 * β + 3), p.2))
      (fun p => (g (c (1 / 2 + (1 - p.1)⁻¹ / 8, p.2)).1, (c (1 / 2 + (1 - p.1)⁻¹ / 8, p.2)).2))
      fun p => n (1 / 2 + (1 - p.1)⁻¹ / 8, p.2) := by
  have hle := h.le
  refine (h.isOutside hR (x₀ := 1 / 2) (by norm_num [abs_div]) hg.contDiff hg.deriv_pos).congr
    (subset_antisymm (image_subset_iff.2 fun x hx => ⟨?_, ?_⟩) fun x hx =>
      ⟨(g.symm x.1, x.2), hx.2, Prod.ext (g.apply_symm_apply _) rfl⟩)
    (fun p hp => Prod.ext ((hg.apply_early _ (by linarith)).trans (by ring)) rfl)
    (fun p hp => Prod.ext ((hg.apply_late _ (by linarith)).trans (by ring)) rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  · exact (show (-1 / 2 : ℝ) < 0 by norm_num).trans
      (h.twoNecks_pos hg ((show (1 / 4 : ℝ) < 1 / 2 by norm_num).trans hx).le)
  · show 1 / 2 < f (g.symm (g x.1), x.2)
    rwa [g.symm_apply_apply]

/-- **The outside of two copies is cut along the longer neck.** -/
theorem exists_isComposite_around (h : IsInnerNeck N J c n f β δ) (hg : IsLonger g β δ) :
    ∃ (X : Bordism (Sum.elim (fun _ : Unit ⊕ Unit => J) fun _ : Unit => N)
        (Sum.elim noSlice fun _ : Unit => N))
      (P : Bordism (Sum.elim (fun _ : Unit ⊕ Unit => J) noSlice)
        (Sum.elim noSlice fun _ : Unit => J))
      (R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
        (Sum.elim (fun _ : Unit => N) noSlice)) (left : _) (right : _) (b : _) (b' : _) (a : _)
      (S : _), X.IsComposite P R left right b b' ∧
      X.IsPart N.bundle.cylinder {x | -1 / 2 < twoNecks f β x}
        (Sum.rec (fun k => copyEnd c (shift β k)) fun _ p => (p.1 - (3 * β + 3), p.2))
        (Sum.rec (fun k => k.elim) fun _ p => (p.1 + (3 * β + 3), p.2))
        (Sum.rec (fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2)) fun _ _ => .refl ℝ ℍ[ℝ])
        (Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ]) a S ∧ P.IsPants c n f β g ∧
      R.IsOutside ({x | -1 / 2 < twoNecks f β x} ∩ {x | 1 / 2 < f (g.symm x.1, x.2)})
        (fun p => (p.1 - (3 * β + 3), p.2)) (fun p => (p.1 + (3 * β + 3), p.2))
        (fun p => (g (c (1 / 2 + (1 - p.1)⁻¹ / 8, p.2)).1, (c (1 / 2 + (1 - p.1)⁻¹ / 8, p.2)).2))
        fun p => n (1 / 2 + (1 - p.1)⁻¹ / 8, p.2) := by
  have hβ := h.pos_left
  have hle := h.le
  have hgm : StrictMono g := strictMono_of_deriv_pos hg.deriv_pos
  obtain ⟨Q, a, S, hQ⟩ := h.exists_isExactPart
  obtain ⟨Q, a, S, hQ⟩ := hQ.exists_reindex (P := Sum.elim (fun _ : Unit ⊕ Unit => J) fun _ => N)
    (P' := Sum.elim noSlice fun _ : Unit => N)
    (g := Sum.rec (fun k => copyEnd c (shift β k)) fun _ p => (p.1 - (3 * β + 3), p.2))
    (g' := Sum.rec (fun k => k.elim) fun _ p => (p.1 + (3 * β + 3), p.2))
    (l := Sum.rec (fun _ p => n (-1 / 2 + (1 - p.1)⁻¹ / 8, p.2)) fun _ _ => .refl ℝ ℍ[ℝ])
    (l' := Sum.rec (fun k => k.elim) fun _ _ => .refl ℝ ℍ[ℝ]) (Equiv.sumComm _ _)
    (Equiv.sumComm _ _) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl)
  obtain ⟨d, hds, hd, hdm⟩ := h.exists_neck (x₀ := 1 / 2) (by norm_num [abs_div]) hg.contDiff
    hg.deriv_pos
  have hhalf {t : ℝ} (ht : t ∈ Ioo (-1) 1) : 1 / 2 + t / 8 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hfar {s : ℝ} (hs : 3 * β + 3 ≤ |s|) (z : N.Space) : 1 / 2 + 1 / 8 ≤ f (g.symm s, z) := by
    refine le_trans (by norm_num) (h.one_le (le_abs'.2 ((le_abs'.1 hs).imp (fun h2 => ?_)
      fun h2 => ?_)) z) <;> by_contra h3 <;> replace h3 := hgm (not_le.1 h3) <;>
        rw [g.apply_symm_apply] at h3
    · rw [hg.apply_early _ (by linarith)] at h3
      linarith
    · rw [hg.apply_late _ (by linarith)] at h3
      linarith
  have hnear (k : Unit ⊕ Unit) (p : ℝ × J.Space) (hp : p.1 < 0) :
      f (g.symm (copyEnd c (shift β k) p).1, (copyEnd c (shift β k) p).2) ≤ 1 / 2 - 1 / 8 := by
    by_contra h2
    have h3 := h.twoNecks_pos hg
      ((show (1 / 4 : ℝ) < 1 / 2 - 1 / 8 by norm_num).trans (not_le.1 h2)).le
    rw [g.apply_symm_apply] at h3
    have h6 := h3.trans_eq (h.twoNecks_neck (mem_earlyHalf hp) p.2 k)
    linarith [inv_lt_one_of_one_lt₀ (show 1 < 1 - p.1 by linarith)]
  have : Nonempty (datum J).Slice := inferInstanceAs (Nonempty J.Space)
  obtain ⟨X, P, R, left, right, b, b', a, a₁, a₂, S, S₁, S₂, hX, h2, h3, h4⟩ :=
    hQ.exists_isComposite_of_level (K := J) (φ := fun x => f (g.symm x.1, x.2)) hdm hds
      (fun x hx => by
        obtain ⟨p, hp, rfl⟩ : ∃ p ∈ d.source, d p = x := ⟨_, d.map_target hx, d.right_inv hx⟩
        have h2 := (hds.le hp).1
        rw [hd]
        refine (show (-1 / 2 : ℝ) < 0 by norm_num).trans (h.twoNecks_pos hg ?_)
        rw [Prod.mk.eta, h.apply_neck _ _ (hhalf h2)]
        linarith [h2.1])
      (h.continuous.comp (by fun_prop)) (r := 1 / 2) (ε := 1 / 8) (by norm_num)
      (fun t ht y => by
        rw [hd]
        simp only [g.symm_apply_apply]
        exact (h.apply_neck _ _ (hhalf ht)).trans (by ring))
      (fun x hx => by
        have h2 := h.mem_target (g.symm x.1, x.2) (by rw [hx]; norm_num)
        have h3 := h.apply_neck _ (c.symm (g.symm x.1, x.2)).2 (h.source_eq.le (c.map_target h2)).1
        rw [Prod.mk.eta, c.right_inv h2, hx] at h3
        have h4 : d (0, (c.symm (g.symm x.1, x.2)).2) = x := by
          rw [hd, zero_div, add_zero, h3, Prod.mk.eta, c.right_inv h2]
          exact Prod.ext (g.apply_symm_apply _) rfl
        exact h4 ▸ d.map_source (hds.ge ⟨by norm_num, trivial⟩))
      hnear (fun _ p hp => hfar (s := p.1 - (3 * β + 3)) (le_abs'.2 (.inl (by linarith))) p.2)
      (fun k => k.elim)
      fun _ p hp => hfar (s := p.1 + (3 * β + 3)) (le_abs'.2 (.inr (by linarith))) p.2
  exact ⟨X, P, R, left, right, b, b', a, S, hX, h2,
    ⟨a₁, S₁, h3.of_eqOn (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ p _ => hd _) (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl)⟩,
    ⟨a₂, S₂, h4.of_eqOn (Sum.rec (fun _ _ _ => rfl) fun _ p _ => hd _)
      (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)⟩⟩

end SkeinTriangle.IsInnerNeck

end FurtherProofs
