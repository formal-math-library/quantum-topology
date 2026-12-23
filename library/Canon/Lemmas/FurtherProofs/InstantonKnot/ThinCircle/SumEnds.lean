/-
The ends of a sum of a cylinder and a closed four-manifold along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeOnEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Shrink

/-!
# The ends of a sum along a circle

The cylinder over a closed three-manifold is joined to a closed four-manifold along a thin tube
about a circle.  The sum has the ends of the cylinder, if its metric and its bundle are those of the
cylinder on this side.

## Main definition

* `FurtherProofs.InstantonKnot.CircleSum.endAt`: the ends.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.exists_cobordism`: the sum as a cobordism.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot.CircleSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {L : Type*} [TopologicalSpace L] {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}
  (S : CircleSum N.Slice L M u ℓ)

/-- Late times lie on the side of the cylinder. -/
theorem mem_source_outer_of_lt {q : ℝ × N.Slice} (hq : S.size 2 < |q.1|) : q ∈ S.outer.source := by
  rw [S.source_outer]
  exact fun h => (h.1.trans (S.strictMono_size.monotone (Fin.zero_le 2))).not_gt hq

/-- The beginnings of the ends lie on the side of the cylinder. -/
private theorem size_lt_abs {ε c t : ℝ} (hε : ε * ε = 1) (h : c - 1 < ε * t) : c < |t + ε| := by
  have h1 : |ε| = 1 := (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 hε)
  have h2 : ε * (t + ε) ≤ |t + ε| := by
    simpa only [abs_mul, h1, one_mul] using le_abs_self (ε * (t + ε))
  rw [mul_add, hε] at h2
  linarith

variable (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer)
  (h2 : S.size 2 < 1)

/-- The ends of a sum are those of the cylinder. -/
@[simps map]
def endAt {ε : ℝ} (hε : ε * ε = 1) : F.EndAt N ε where
  map := (N.cylinderEnd ε hε).map.trans S.outer
  mem_source_map p := by
    have h := (N.cylinderEnd ε hε).mem_source_map p
    refine ⟨fun hp => h.1 hp.1, fun hp => ⟨h.2 hp, S.mem_source_outer_of_lt ?_⟩⟩
    exact size_lt_abs hε ((sub_neg.2 h2).trans hp)
  isIdentification := (N.cylinderEnd ε hε).isIdentification.trans hS

/-- **The ends of a sum** with a time. -/
theorem exists_cobordism [T2Space M]
    (hK : ∀ r, ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K) :
    ∃ W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N,
      (∀ k, W.endAt (.inl k) = S.endAt hS h2 (by norm_num)) ∧
        ∀ k, W.endAt (.inr k) = S.endAt hS h2 (by norm_num) := by
  let ε : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => -1) fun _ => 1
  have hε (k) : ε k * ε k = 1 := by rcases k with k | k <;> norm_num [ε]
  have hε' {k l} (h : k ≠ l) : ε k = -ε l := by
    rcases k with k | k <;> rcases l with l | l <;> simp_all [Subsingleton.elim k l, ε]
  let U (k) : Set (ℝ × N.Slice) := {p | S.size 2 - 1 < ε k * p.1}
  have hU (k) : IsOpen (U k) := isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  let j (k) := ((translate N.Slice (ε k)).restrOpen (U k) (hU k)).trans S.outer
  have hj (k) : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle (j k) :=
    ((N.bundle.toMetricBundle.isIdentification_translate (ε k)).restrOpen (hU k)).trans hS
  have hjs (k) (p : ℝ × N.Slice) : p ∈ (j k).source ↔ S.size 2 - 1 < ε k * p.1 :=
    ⟨fun hp => hp.1.2, fun hp => ⟨⟨mem_univ _, hp⟩,
      S.mem_source_outer_of_lt (size_lt_abs (hε k) hp)⟩⟩
  have hεa {k} {t c : ℝ} (h : c < ε k * t) : c < |t| :=
    h.trans_le ((le_abs_self _).trans_eq (by
      rw [abs_mul, (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 (hε k)), one_mul]))
  have hd : Pairwise (onFun Disjoint fun k => (j k).target) := by
    refine fun k l hkl => disjoint_left.2 fun x (hx : x ∈ (j k).target) (hx' : x ∈ (j l).target) =>
      ?_
    obtain ⟨p, hp, rfl⟩ := (j k).image_source_eq_target.symm ▸ hx
    obtain ⟨q, hq, hqp⟩ := (j l).image_source_eq_target.symm ▸ hx'
    have h3 : q.1 + ε l = p.1 + ε k := congrArg Prod.fst (S.outer.injOn hq.2 hp.2 hqp)
    have h4 := (hjs k p).1 hp
    have h5 := (hjs l q).1 hq
    have h6 := congrArg (ε l * ·) h3
    simp only [mul_add, hε, hε' hkl, mul_neg, neg_mul] at h4 h6
    linarith [S.size_pos.trans_le (S.strictMono_size.monotone (Fin.zero_le 2))]
  have hC (k) : IsClosed (j k '' {p | -((1 - S.size 2) / 2) ≤ ε k * p.1}) := by
    have h3 : IsClosed {q : ℝ × N.Slice | (1 + S.size 2) / 2 ≤ ε k * q.1} :=
      isClosed_le continuous_const (continuous_const.mul continuous_fst)
    convert S.isClosed_image_outer h3 fun q hq => S.mem_source_outer_of_lt (hεa (k := k)
      (lt_of_lt_of_le (by linarith) hq)) using 1
    refine (image_comp S.outer (translate N.Slice (ε k)) _).trans (congrArg _ ?_)
    refine (((Homeomorph.addRight (ε k)).prodCongr (.refl _)).toEquiv.image_eq_preimage_symm
      _).trans (Set.ext fun q => ?_)
    show _ ≤ ε k * (q.1 + -ε k) ↔ _ ≤ ε k * q.1
    rw [mul_add, mul_neg, hε]
    constructor <;> intro <;> linarith
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds (half_pos (sub_pos.2 h2)) (ε := ε)
    (fun k => (hj k).contMDiffOn_symm) hd (fun k p hp => (hjs k p).2 (by linarith)) hC
  let m (k) := S.endAt hS h2 (hε k)
  let e : ∀ k, F.EndAt (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k) (ε k)
    | .inl k => m (.inl k)
    | .inr k => m (.inr k)
  have he (k) {x} : x ∈ (e k).map.target ↔ ∃ p, 0 < ε k * p.1 ∧ j k p = x := by
    have h3 : x ∈ (e k).map.target ↔ x ∈ (m k).map '' (m k).map.source := by
      rw [OpenPartialHomeomorph.image_source_eq_target]
      rcases k with k | k <;> rfl
    exact h3.trans (exists_congr fun p => and_congr_left fun _ => (m k).mem_source_map p)
  have he' (k) : (e k).map.target ⊆ (j k).target := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := (he k).1 hx
    exact (j k).map_source ((hjs k p).2 ((sub_neg.2 h2).trans hp))
  refine ⟨⟨e, hε, τ, hτ, fun R => ?_, ?_, Set.ext fun x => ?_,
    fun k l hkl => (hd hkl).mono (he' k) (he' l)⟩, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨K, hK, hKS⟩ := hK (|R| + 1)
    refine hK.of_isClosed_subset (isClosed_le hτ.continuous continuous_const) fun x hx => hKS ?_
    rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, |q.1| = ε k * q.1 := by
      rcases abs_choice q.1 with h3 | h3
      exacts [⟨.inr 0, h3.trans (one_mul _).symm⟩, ⟨.inl 0, h3.trans (neg_one_mul _).symm⟩]
    have h3 : ε k * (q.1 + -ε k) = |q.1| - 1 := by rw [mul_add, mul_neg, hε, hk]; rfl
    have hq : |R| + 1 < |q.1| := hq
    have h4 := hτ1 k (q.1 + -ε k, q.2) (by linarith [abs_nonneg R])
    have h5 : j k (q.1 + -ε k, q.2) = S.outer q :=
      congrArg (fun t => S.outer (t, q.2)) (neg_add_cancel_right _ _)
    have hx : τ (S.outer q) ≤ R := hx
    linarith [h5 ▸ h4, le_abs_self R]
  · rintro (k | k) p hp
    exacts [hτ1 (.inl k) p hp.1.2.le, hτ1 (.inr k) p hp.1.2.le]
  · refine mem_iUnion.trans ((exists_congr fun k => he k).trans ⟨?_, fun hx => ?_⟩)
    · rintro ⟨k, p, hp, rfl⟩
      exact hp.trans_eq (hτ1 k p hp.le).symm
    · obtain ⟨k, p, hp, rfl⟩ := hτ2 x hx.le
      exact ⟨k, p, hx.trans_eq (hτ1 k p hp), rfl⟩

end FurtherProofs.InstantonKnot.CircleSum
