/-
The join over orbifolds is cut along two circles of the ring.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.HalfNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimedCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Unfold
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Time

/-!
# The join cut along two circles of the ring

The join of the cylinder over `Y` is cut along the products of `S` and two circles about the origin.
The part between them is a product.  The rest is the cylinder without two round tubes.

## Main results

* `FurtherProofs.Orbifold.Join.IsJoin.exists_annulusCut`: the parts of the join.
* `FurtherProofs.Orbifold.Join.IsUnfolding.isPart_annulusCut`: the rest.
-/

open scoped Manifold Quaternion
open Set Function Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far fold)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y Z : Type} [TopologicalSpace S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z]
  {TS : MetricFrame J S 2} {T : MetricFrame (𝓡 3) Y 3}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F₀ : QuaternionBundle T₀} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}
  {η : Type} {K : η → 𝒮} {k : ∀ j, (datum (K j)).Slice → S × Circle}
  {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ι : Type} {N : ι → 𝒮}
  {y : ∀ j, (datum (N j)).Slice → Y} {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ℝ}

/-- Between circles about the origin the time of the join is bounded. -/
private theorem norm_fold_le {w : ℂ} {R : ℝ} (h : ‖w‖ ≤ R) (h' : ‖w⁻¹‖ ≤ R) : ‖fold w‖ ≤ R := by
  rw [fold, norm_div, Complex.norm_two]
  linarith [norm_sub_le w w⁻¹]

/-- **The join is cut along two circles of the ring.** -/
theorem IsJoin.exists_annulusCut [CompactSpace S] [Nonempty S] [T2Space Z] [Finite η] [Finite ι]
    [Nonempty ι] [∀ j, Nonempty (datum (K j)).Slice] [∀ j, Nonempty (datum (N j)).Slice]
    (h : IsJoin u i r t) (hu : IsPair u) (huF : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b))
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r)
    (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m) (hk : IsRing K G k n)
    (hb : far ≤ b) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim N noSlice))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim N (Sum.elim K K)))
      (A : Bordism (Sum.elim noSlice (Sum.elim K K)) (Sum.elim noSlice noSlice))
      (left : _) (right : _) (c : _) (c' : _) (a : _) (a₁ : _) (a₂ : _) (V : _) (V₁ : _) (V₂ : _),
      X.IsComposite L A left right c c' ∧ (∀ x, a (left x) = a₁ x) ∧ (∀ x, a (right x) = r (a₂ x)) ∧
        X.IsPart F₀ univ (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => i (p.1 + b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) fun i => i.elim) a V ∧
        L.IsPart F₀ (r '' {p | exp (-π) ≤ ‖toPlane p‖ ∧ ‖toPlane p‖ ≤ exp π})ᶜ
          (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun i => i.elim)
          (Sum.rec (fun j p => i (p.1 + b, y j p.2))
            (Sum.rec (fun j p => r (halfPolar true (k j) (-(1 + p.1)⁻¹, p.2)))
              fun j p => r (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
          (Sum.rec (fun j p => m j p.2) fun i => i.elim)
          (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)) a₁ V₁ ∧
        A.IsPart G.cylinder.cylinder {p | exp (-π) < ‖toPlane p‖ ∧ ‖toPlane p‖ < exp π}
          (Sum.rec (fun i => i.elim)
            (Sum.rec (fun j p => halfPolar true (k j) ((1 - p.1)⁻¹, p.2))
              fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2))
          (Sum.rec (fun i => i.elim) fun i => i.elim) a₂ V₂ := by
  have hfar : 1 < far := one_lt_exp_iff.2 (by positivity)
  have ht := h.isTimed hu hi hr (hfar.le.trans hb)
  -- the necks
  choose c hc hcs hcm using fun o => hk.exists_halfNeck (F₀ := F₀) o hr h.source_right.ge
  let f : ∀ j, ℝ × (datum (Sum.elim K K j)).Slice → ℝ × ℝ × S :=
    Sum.rec (fun j p => halfPolar true (k j) p) fun j p => halfPolar false (k j) p
  let d : ∀ j, OpenPartialHomeomorph (ℝ × (datum (Sum.elim K K j)).Slice) Z :=
    Sum.rec (c true) (c false)
  have hd : ∀ j p, d j p = r (f j p) := Sum.rec (hc true) (hc false)
  have hds : ∀ j, (d j).source = Ioo (-1) 1 ×ˢ univ := Sum.rec (hcs true) (hcs false)
  have hfn : ∀ j p, ‖toPlane (f j p)‖ = exp (π * (1 - p.1)) ∨
      ‖toPlane (f j p)‖ = (exp (π * (1 - p.1)))⁻¹ := Sum.rec (fun _ _ => .inr <| by
    rw [← exp_neg, ← mul_neg, neg_sub]
    exact norm_toPlane_halfPolar) fun _ _ => .inl norm_toPlane_halfPolar
  have hset : {p : ℝ × ℝ × S | max (‖toPlane p‖ - exp π) (exp (-π) - ‖toPlane p‖) ≤ 0} =
      {p | exp (-π) ≤ ‖toPlane p‖ ∧ ‖toPlane p‖ ≤ exp π} := by
    ext p
    simp [and_comm]
  have hset' : {p : ℝ × ℝ × S | max (‖toPlane p‖ - exp π) (exp (-π) - ‖toPlane p‖) < 0} =
      {p | exp (-π) < ‖toPlane p‖ ∧ ‖toPlane p‖ < exp π} := by
    ext p
    simp [and_comm]
  have hne {j p} : toPlane (f j p) ≠ 0 := norm_pos_iff.1 <| by
    rcases hfn j p with h1 | h1 <;> exact h1 ▸ by positivity
  have hcut := isCut_of_level (Φ := r)
    (g := fun p => max (‖toPlane p‖ - exp π) (exp (-π) - ‖toPlane p‖))
    ((continuous_toPlane.norm.sub continuous_const).max
      (continuous_const.sub continuous_toPlane.norm)) ?_ ?_ hds hd
    (fun _ _ => h.source_right.ge hne) (fun j s x hs => ?_) (fun j s x hs hs' => ?_) ?_
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) Z)
  · have hne' {j j'} {p : ℝ × (datum (K j)).Slice} {p' : ℝ × (datum (K j')).Slice} (hp : p.1 < 1)
        (hp' : p'.1 < 1) : halfPolar true (k j) p ≠ halfPolar false (k j') p' := fun h1 => by
      have h2 : exp (π * (p.1 - 1)) = exp (π * (1 - p'.1)) :=
        norm_toPlane_halfPolar.symm.trans ((congrArg (‖toPlane ·‖) h1).trans norm_toPlane_halfPolar)
      linarith [mul_left_cancel₀ pi_ne_zero (exp_injective h2)]
    have hinj (o) {j j'} {p : ℝ × (datum (K j)).Slice} {p' : ℝ × (datum (K j')).Slice}
        (h : halfPolar o (k j) p = halfPolar o (k j') p') : j = j' := congrArg Sigma.fst
      (hk.halfPolar_injective o h : (⟨j, p⟩ : Σ j, ℝ × (datum (K j)).Slice) = ⟨j', p'⟩)
    have hdd : Pairwise (onFun Disjoint fun j => (d j).target) := fun j j' hj =>
      disjoint_left.2 fun z hz hz' => hj <| by
        obtain ⟨p, hp, rfl⟩ := (d j).image_source_eq_target.ge hz
        obtain ⟨p', hp', h1⟩ := (d j').image_source_eq_target.ge hz'
        have hp : p.1 < 1 := ((hds j).le hp).1.2
        have hp' : p'.1 < 1 := ((hds j').le hp').1.2
        rw [hd, hd] at h1
        have h2 := r.injOn (h.source_right.ge hne) (h.source_right.ge hne) h1
        rcases j with j | j <;> rcases j' with j' | j'
        exacts [congrArg Sum.inl (hinj true h2).symm, absurd h2.symm (hne' hp hp'),
          absurd h2 (hne' hp' hp), congrArg Sum.inr (hinj false h2).symm]
    have htime {p : ℝ × ℝ × S} (h0 : toPlane p ≠ 0) (h1 : ‖toPlane p‖ ≤ far)
        (h2 : ‖(toPlane p)⁻¹‖ ≤ far) : |t (r p)| ≤ b := by
      rw [h.time_right _ h0]
      exact (Complex.abs_im_le_norm _).trans ((norm_fold_le h1 h2).trans hb)
    have hdt (j) (z) (hz : z ∈ (d j).target) : |t z| ≤ b := by
      obtain ⟨⟨s, x⟩, hp, rfl⟩ := (d j).image_source_eq_target.ge hz
      have hs : s ∈ Ioo (-1 : ℝ) 1 := ((hds j).le hp).1
      have h1 : exp (π * (1 - s)) ≤ far := exp_le_exp.2 (by nlinarith [pi_pos, hs.1])
      have h2 : (exp (π * (1 - s)))⁻¹ ≤ far :=
        (inv_le_one_of_one_le₀ (one_le_exp (mul_nonneg pi_pos.le (by linarith [hs.2])))).trans
          hfar.le
      rw [hd]
      refine htime hne ?_ ?_ <;> rcases hfn j (s, x) with h3 | h3
      · exact h3.trans_le h1
      · exact h3.trans_le h2
      · exact (norm_inv _).trans_le ((congrArg _ h3).trans_le h2)
      · exact (norm_inv _).trans_le ((congrArg _ h3).trans_le ((inv_inv _).trans_le h1))
    have hout (z : Z) (hz : b < |t z|) :
        z ∈ (r '' {p | max (‖toPlane p‖ - exp π) (exp (-π) - ‖toPlane p‖) ≤ 0})ᶜ := by
      rintro ⟨p, hp, rfl⟩
      have hp := hset.le hp
      have h1 : exp π ≤ far := exp_le_exp.2 (by linarith [pi_pos])
      refine (htime (norm_pos_iff.1 ((exp_pos _).trans_le hp.1)) (hp.2.trans h1) ?_).not_gt hz
      rw [norm_inv]
      exact (inv_le_of_inv_le₀ (exp_pos π) ((exp_neg π).symm.trans_le hp.1)).trans h1
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hone : ((0, 1, s₀) : ℝ × ℝ × S) ∈ {p | exp (-π) < ‖toPlane p‖ ∧ ‖toPlane p‖ < exp π} := by
      have h1 : ‖toPlane ((0, 1, s₀) : ℝ × ℝ × S)‖ = 1 := (congrArg norm
        (Complex.ext rfl rfl : toPlane ((0, 1, s₀) : ℝ × ℝ × S) = 1)).trans norm_one
      exact ⟨(exp_lt_one_iff.2 (neg_lt_zero.2 pi_pos)).trans_eq h1.symm,
        h1.trans_lt (one_lt_exp_iff.2 pi_pos)⟩
    obtain ⟨X, L, A, e, e', a, a₁, a₂, V, V₁, V₂, h4, h5, h6, h7⟩ :=
      ht.exists_isComposite (K := Sum.elim K K) (n := Sum.rec n n)
        ((zero_le_one.trans hfar.le).trans hb) (h.hasIndexStep hu huF hi hr hY) hy
        (Sum.rec (hcm true) (hcm false)) hdd hdt hcut hout ⟨_, _, hset'.ge hone, rfl⟩
    rw [hset] at h6
    rw [hset'] at h7
    have hl {p : ℝ × ℝ × S} (hp : toPlane p ≠ 0) : r.symm (r p) = p :=
      r.left_inv (h.source_right.ge hp)
    have hl' {p : ℝ × ℝ × S} (hp : exp (-π) < ‖toPlane p‖ ∧ ‖toPlane p‖ < exp π) : toPlane p ≠ 0 :=
      norm_pos_iff.1 ((exp_pos _).trans hp.1)
    have hr' := hr.symm
    have h8 := h7.trans (F' := G.cylinder.cylinder) hr'.isPositive (S := fun _ => .refl ℝ ℍ[ℝ])
      (fun _ _ _ => rfl) hr'.isCovered
      (image_subset_iff.2 fun p hp => r.map_source (h.source_right.ge (hl' hp)))
    have hat (z) : z ∈ a.target := h5.target_eq.ge (mem_univ z)
    refine ⟨X, L, A, _, _, e, e', a, a₁, _, V, V₁, _, h4, fun x => a.right_inv (hat _), fun x => ?_,
      h5,
      h6.congr rfl (Sum.rec (fun _ _ _ => rfl) fun i => i.elim)
        (Sum.rec (fun _ _ _ => rfl) (Sum.rec (fun j p _ => hc true j _) fun j p _ => hc false j _))
        (fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)),
      h8.congr ?_ (Sum.rec (fun i => i.elim)
        (Sum.rec (fun j p _ => (congrArg r.symm (hc true j _)).trans (hl (hne (j := .inl j))))
          fun j p _ => (congrArg r.symm (hc false j _)).trans (hl (hne (j := .inr j)))))
        (Sum.rec (fun i => i.elim) fun i => i.elim)
        (Sum.rec (fun i => i.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl))
        isEmptyElim⟩
    · obtain ⟨p, hp, h9⟩ := h7.target_eq.le (a₂.map_source (h7.source_eq.ge (mem_univ x)))
      have h10 : a₂ x ∈ r.target := h9 ▸ r.map_source (h.source_right.ge (hl' hp))
      exact (a.right_inv (hat _)).trans (r.right_inv h10).symm
    · exact (image_image _ _ _).trans ((image_congr fun p hp => hl (hl' hp)).trans (image_id' _))
  · rw [hset]
    refine (congrArg IsCompact (Set.ext fun p => ?_)).mp (isCompact_preimage_toPlane (X := S)
      ((isCompact_closedBall 0 (exp π)).diff (Metric.isOpen_ball (x := 0) (ε := exp (-π)))))
    simp [and_comm]
  · rw [hset]
    exact fun p hp => h.source_right.ge (norm_pos_iff.1 ((exp_pos _).trans_le hp.1))
  · have h1 : exp π < exp (π * (1 - s)) := exp_lt_exp.2 (by nlinarith [pi_pos])
    rcases hfn j (s, x) with h2 | h2
    · exact lt_max_of_lt_left (sub_pos.2 (h1.trans_eq h2.symm))
    · refine lt_max_of_lt_right (sub_pos.2 (h2.trans_lt ?_))
      rw [exp_neg]
      exact inv_strictAnti₀ (exp_pos π) h1
  · have h1 : exp (π * (1 - s)) < exp π := exp_lt_exp.2 (by nlinarith [pi_pos])
    have h3 : 1 < exp (π * (1 - s)) := one_lt_exp_iff.2 (mul_pos pi_pos (by linarith))
    have h4 : exp (-π) < (exp (π * (1 - s)))⁻¹ := by
      rw [exp_neg]
      exact inv_strictAnti₀ (exp_pos _) h1
    have h5 := inv_lt_one_of_one_lt₀ h3
    rcases hfn j (s, x) with h2 | h2
    · exact max_lt (sub_neg.2 (h2.trans_lt h1))
        (sub_neg.2 ((h4.trans (h5.trans h3)).trans_eq h2.symm))
    · exact max_lt (sub_neg.2 (h2.trans_lt (h5.trans (h3.trans h1))))
        (sub_neg.2 (h4.trans_eq h2.symm))
  · intro p
    have h1 : exp (-π) ≤ exp π := exp_le_exp.2 (by linarith [pi_pos])
    constructor
    · intro h2
      have h3 (s : ℝ) (h3 : exp (π * s) = exp π) : s = 1 :=
        mul_left_cancel₀ pi_ne_zero ((exp_injective h3).trans (mul_one π).symm)
      rcases max_eq_iff.1 h2 with ⟨h2, -⟩ | ⟨h2, -⟩
      · have h2 := sub_eq_zero.1 h2
        obtain ⟨j, ⟨s, x⟩, rfl⟩ := hk.exists_halfPolar_eq false (norm_pos_iff.1 (h2 ▸ exp_pos _))
        obtain rfl : s = 0 := by
          linarith [h3 (1 - s) (norm_toPlane_halfPolar.symm.trans h2)]
        exact ⟨.inr j, x, rfl⟩
      · have h2 := (sub_eq_zero.1 h2).symm
        obtain ⟨j, ⟨s, x⟩, rfl⟩ := hk.exists_halfPolar_eq true (norm_pos_iff.1 (h2 ▸ exp_pos _))
        obtain rfl : s = 0 := by
          have h4 : exp (π * (s - 1)) = exp (-π) := norm_toPlane_halfPolar.symm.trans h2
          linarith [h3 (1 - s) (by rw [← neg_sub, mul_neg, exp_neg, h4, exp_neg, inv_inv])]
        exact ⟨.inl j, x, rfl⟩
    · rintro ⟨j, x, rfl⟩
      rcases hfn j (0, x) with h2 | h2
      · have h2 : ‖toPlane (f j (0, x))‖ = exp π := by rw [h2, sub_zero, mul_one]
        rw [h2, sub_self]
        exact max_eq_left (sub_nonpos.2 h1)
      · have h2 : ‖toPlane (f j (0, x))‖ = exp (-π) := by rw [h2, sub_zero, mul_one, exp_neg]
        rw [h2, sub_self]
        exact max_eq_right (sub_nonpos.2 h1)

/-- **The rest of the join** is the cylinder without two round tubes. -/
theorem IsUnfolding.isPart_annulusCut {e : OpenPartialHomeomorph Z (ℝ × Y)}
    (he : IsUnfolding u i r e) (heF : F₀.AgreesAlong F.cylinder.toMetricBundle e)
    (h : IsJoin u i r t) (hb : far ≤ b)
    {L : Bordism (Sum.elim N noSlice) (Sum.elim N (Sum.elim K K))} {a V}
    (hL : L.IsPart F₀ (r '' {p | exp (-π) ≤ ‖toPlane p‖ ∧ ‖toPlane p‖ ≤ exp π})ᶜ
      (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun i => i.elim)
      (Sum.rec (fun j p => i (p.1 + b, y j p.2))
        (Sum.rec (fun j p => r (halfPolar true (k j) (-(1 + p.1)⁻¹, p.2)))
          fun j p => r (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
      (Sum.rec (fun j p => m j p.2) fun i => i.elim)
      (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)) a V) :
    L.IsPart F.cylinder {x | ∀ q p, tube (u q) p = x → exp π < ‖toPlane p‖}
      (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
      (Sum.rec (fun j p => (p.1 + b, y j p.2))
        (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))
          fun j p => tube (u true) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
      (Sum.rec (fun j p => m j p.2) fun i => i.elim)
      (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2))
      (a.trans e) V := by
  have hsub : (r '' {p | exp (-π) ≤ ‖toPlane p‖ ∧ ‖toPlane p‖ ≤ exp π})ᶜ ⊆ e.source := by
    rw [he.source_eq, compl_subset_comm, h.compl_target]
    exact image_mono fun p (hp : ‖toPlane p‖ = 1) =>
      ⟨(exp_lt_one_iff.2 (neg_lt_zero.2 pi_pos)).le.trans_eq hp.symm,
        hp.trans_le (one_lt_exp_iff.2 pi_pos).le⟩
  have hring (q) {j} {p : ℝ × (datum (K j)).Slice} (hp : 1 < p.1) :
      e (r (planeMap (fun w => bif q then w else -w⁻¹)
        (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))) =
          tube (u q) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)) := by
    have h0 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
    have h1 : (1 + p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine he.apply_tube q _ ((one_lt_exp_iff.2 ?_).trans_eq norm_toPlane_halfPolar.symm)
      (norm_toPlane_halfPolar.trans_lt (exp_lt_exp.2 ?_))
    · exact mul_pos pi_pos (by simp only [cond_false]; linarith)
    · show π * (1 - -(1 + p.1)⁻¹) < 2 * π
      nlinarith [pi_pos]
  refine (hL.trans heF.isPositive (S := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) heF.isCovered
    hsub).congr ?_ (Sum.rec (fun j p hp => he.apply_far h ?_ _) fun j => j.elim)
      (Sum.rec (fun j p hp => he.apply_far h ?_ _)
        (Sum.rec (fun j p hp => ?_) fun j p hp => hring true hp))
      (Sum.rec (fun _ _ => rfl) fun j => j.elim)
      (Sum.rec (fun _ _ => rfl) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl))
  · have hlt {p : ℝ × ℝ × S} (hp : ‖toPlane p‖ ≤ exp π) : ‖toPlane p‖ < exp (2 * π) :=
      hp.trans_lt (exp_lt_exp.2 (by linarith [pi_pos]))
    -- the two sheets of the ring
    have hA (q : Bool) {p : ℝ × ℝ × S} (h1 : 1 < ‖toPlane p‖) (h2 : ‖toPlane p‖ ≤ exp π) :
        planeMap (fun w => bif q then w else -w⁻¹) p ∈
          {p | exp (-π) ≤ ‖toPlane p‖ ∧ ‖toPlane p‖ ≤ exp π} ∧
            ‖toPlane (planeMap (fun w => bif q then w else -w⁻¹) p)‖ ≠ 1 := by
      cases q
      · have h3 : ‖toPlane (planeMap (fun w => -w⁻¹) p)‖ = ‖toPlane p‖⁻¹ :=
          (norm_neg _).trans (norm_inv _)
        have h4 := inv_lt_one_of_one_lt₀ h1
        exact ⟨⟨(exp_neg π).trans_le ((inv_anti₀ (one_pos.trans h1) h2).trans_eq h3.symm),
          h3.trans_le (h4.le.trans (h1.le.trans h2))⟩, (h3.trans_lt h4).ne⟩
      · exact ⟨⟨(exp_lt_one_iff.2 (neg_lt_zero.2 pi_pos)).le.trans h1.le, h2⟩, h1.ne'⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩ q p hp
      by_contra! hp'
      have h1 : 1 < ‖toPlane p‖ := he.target_eq.le (e.map_source (hsub hz)) q p hp
      obtain ⟨h2, h3⟩ := hA q h1 hp'
      refine hz ⟨_, h2, e.injOn ?_ (hsub hz) ((he.apply_tube q p h1 (hlt hp')).trans hp)⟩
      rw [he.source_eq]
      by_contra h4
      obtain ⟨p', h5, h6⟩ := h.compl_target.le h4
      have h5 : ‖toPlane p'‖ = 1 := h5
      refine h3 ?_
      rwa [← r.injOn (h.source_right.ge (norm_pos_iff.1 (one_pos.trans_eq h5.symm)))
        (h.source_right.ge (norm_pos_iff.1 ((exp_pos _).trans_le h2.1))) h6]
    · intro hx
      have hxt : x ∈ e.target := he.target_eq.ge fun q p hp =>
        (one_lt_exp_iff.2 pi_pos).trans (hx q p hp)
      refine ⟨e.symm x, ?_, e.right_inv hxt⟩
      rintro ⟨p, hp, h1⟩
      have h0 : 0 < ‖toPlane p‖ := (exp_pos _).trans_le hp.1
      have h2 : ‖toPlane p‖ ≠ 1 := fun h2 => h.compl_target.ge ⟨p, h2, h1⟩
        (he.source_eq.le (e.map_target hxt))
      have h3 : e (r p) = x := (congrArg e h1).trans (e.right_inv hxt)
      rcases h2.lt_or_gt with h2 | h2
      · have h4 : ‖toPlane (planeMap (fun w => -w⁻¹) p)‖ = ‖toPlane p‖⁻¹ :=
          (norm_neg _).trans (norm_inv _)
        have h5 : ‖toPlane (planeMap (fun w => -w⁻¹) p)‖ ≤ exp π :=
          h4.trans_le (inv_le_of_inv_le₀ (exp_pos π) ((exp_neg π).symm.trans_le hp.1))
        have h6 := he.apply_tube false (planeMap (fun w => -w⁻¹) p)
          (((one_lt_inv₀ h0).2 h2).trans_eq h4.symm) (hlt h5)
        have h7 : planeMap (fun w => bif false then w else -w⁻¹) (planeMap (fun w => -w⁻¹) p) = p :=
          planeMap_planeMap false p
        rw [h7] at h6
        exact (hx false _ (h6.symm.trans h3)).not_ge h5
      · exact (hx true p ((he.apply_tube true p h2 (hlt hp.2)).symm.trans h3)).not_ge hp.2
  · exact hb.trans (le_abs.2 (.inr (by linarith)))
  · exact hb.trans (le_abs.2 (.inl (by linarith)))
  · have h1 := hring false (j := j) (p := p) hp
    rwa [halfPolar, polar, planeMap_planeMap false] at h1

end FurtherProofs.Orbifold.Join
