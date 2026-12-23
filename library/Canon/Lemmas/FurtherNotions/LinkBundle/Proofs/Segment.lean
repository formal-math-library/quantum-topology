import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Glue

/-!
# Segments between embeddings in disjoint coordinates

Two embeddings of a bundle that use disjoint body coordinates near a label are joined by embeddings:
the points of the segment between them.

## Main results

* `FurtherNotions.LinkBundle.BundleAtlas.isEmbeddingAt_segment`: the segment.
-/

open CobordismSingularities CobordismSingularities.StrataSmoothing Filter HigherBord Set

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

open FibreFamily

variable {n k : ℕ} {X : StructuredShape n (k + 1)} {E : FibreFamily X} {P : Type}
  [TopologicalSpace P] {π : P → (topBundle X).Base}

/-- The map of vectors of a combination of two maps. -/
theorem vectorMap_combination {R R' : ℕ} {ψ φ : (Fin R → ℝ) → Fin R' → ℝ} (hψ : Differentiable ℝ ψ)
    (hφ : Differentiable ℝ φ) (a b : ℝ) (y : PointVector) :
    vectorMap (fun e => a • ψ e + b • φ e) y = a • vectorMap ψ y + b • vectorMap φ y := by
  have hext : ∀ u v : Fin R' → ℝ, extendZero R' (a • u + b • v) =
      a • extendZero R' u + b • extendZero R' v := fun u v => funext fun c => by
    simp only [extendZero, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hd : fderiv ℝ (fun e => a • ψ e + b • φ e) (fun c : Fin R => y.1 c) = _ :=
    (((hψ _).hasFDerivAt.const_smul a).add ((hφ _).hasFDerivAt.const_smul b)).fderiv
  refine Prod.ext (hext _ _) ?_
  show extendZero R' (fderiv ℝ (fun e => a • ψ e + b • φ e) _ _) = _
  rw [hd]
  exact hext _ _

/-- The points of the segment between two placements. -/
def segment (t : P → ℝ) (e e' : E.Placement P) : E.Placement P :=
  fun j p v => (1 - t p) • e j p v + t p • e' j p v

/-- The points of the segment between two placements smooth along a third are smooth along it. -/
theorem FibreFamily.IsSmoothAlong.segment {a e e' : E.Placement P} {p : P}
    (h : IsSmoothAlong π a e p) (h' : IsSmoothAlong π a e' p) {t : P → ℝ} (ht : Continuous t) :
    IsSmoothAlong π a (segment t e e') p := by
  obtain ⟨U, R, ε, ψ, φ, hU, hp, hR, hε, h, h'⟩ := exists_isMove_isMove h h'
  refine ⟨U, R, ε, fun j q y => (1 - t q) • ψ j q y + t q • φ j q y, hU, hp, hR, hε,
    fun j => ((h.smooth j).smul (continuous_const.sub ht).continuousOn).add
      ((h'.smooth j).smul ht.continuousOn),
    fun j q hq => ⟨fun y c hc => ?_, fun y y' hy c hc => ?_⟩, fun j q hq v hv => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (h.collar j q hq).keep y c hc,
      (h'.collar j q hq).keep y c hc]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, (h.collar j q hq).const y y' hy c hc,
      (h'.collar j q hq).const y y' hy c hc]
  · rw [vectorMap_combination (((h.smooth j).1 q hq).differentiable (by simp))
      (((h'.smooth j).1 q hq).differentiable (by simp)), h.map j q hq v hv, h'.map j q hq v hv]
    rfl

open scoped Classical in
/-- Which coordinate in `S`, if it is one, a body coordinate is. -/
def setPick (k : ℕ) (S : Set ℕ) (c : ℕ) : Option ℕ := if k ≤ c ∧ c ∈ S then some c else none

/-- The sequence `z` of length `R` has the radial coordinates of `y`, and `y` is `t` times `z` in
the coordinates in `S`, to which the body of `z` belongs. -/
structure IsPart (k R : ℕ) (S : Set ℕ) (t : ℝ) (y z : ℕ → ℝ) : Prop where
  /-- The radial coordinates. -/
  radial : ∀ c < k, z c = y c
  /-- The body coordinates in the set. -/
  mem : ∀ c, k ≤ c → c ∈ S → y c = t * z c
  /-- The other body coordinates. -/
  notMem : ∀ c, k ≤ c → c ∉ S → z c = 0
  /-- The length. -/
  length : ∀ c, R ≤ c → z c = 0

/-- A part is found back by a linear map. -/
theorem IsPart.extendZero_eq {R : ℕ} {S : Set ℕ} {t : ℝ} {y z : ℕ → ℝ} (h : IsPart k R S t y z)
    (ht : t ≠ 0) : extendZero R ((pick R R (radialPick k) + t⁻¹ • pick R R (setPick k S))
      fun c => y c) = z := by
  funext c
  by_cases hc : c < R
  · simp only [extendZero, dif_pos hc, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply,
      pick_apply, radialPick, setPick]
    by_cases hck : c < k
    · simp [hck, hck.not_ge, extendZero, hc, h.radial c hck]
    · by_cases hS : c ∈ S
      · simp [hck, not_lt.1 hck, hS, extendZero, hc, h.mem c (not_lt.1 hck) hS, ht]
      · simp [hck, hS, h.notMem c (not_lt.1 hck) hS]
  · simp only [extendZero, dif_neg hc]
    exact (h.length c (not_lt.1 hc)).symm

/-- A placement is smooth along one of which it is a part. -/
theorem FibreFamily.isSmoothAlong_of_isPart {e e' : E.Placement P} {p : P} {S : Set ℕ} {t : P → ℝ}
    (ht : Continuous t) (hp : t p ≠ 0) {R : ℕ} (hR : k ≤ R)
    (h : ∀ᶠ q in 𝓝 p, ∀ j, ∀ v ∈ E.vectors j (π q), IsPart k R S (t q) (e j q v).1 (e' j q v).1 ∧
      IsPart k R S (t q) (e j q v).2 (e' j q v).2) : IsSmoothAlong π e e' p := by
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 h
  refine ⟨V ∩ {q | t q ≠ 0}, R, 1, fun _ q => pick R R (radialPick k) +
    (t q)⁻¹ • pick R R (setPick k S), hVo.inter (ht.isOpen_preimage _ isOpen_ne), ⟨hpV, hp⟩, hR,
    one_pos, fun j => ?_, fun j q hq => ⟨fun y c hc => ?_, fun y y' hy c hc => ?_⟩,
    fun j q hq v hv => ?_⟩
  · exact (IsSmoothFamily.of_contDiff (pick R R (radialPick k)).contDiff).add
      ((IsSmoothFamily.of_contDiff (pick R R (setPick k S)).contDiff).smul
        (ht.continuousOn.inv₀ fun q hq => hq.2))
  · simp [pick_apply, radialPick, setPick, hc, hc.not_ge, extendZero]
  · have hyc : y c = y' c := by
      by_contra hne
      exact (hy c hne).1.not_ge hc
    simp only [Pi.add_apply, Pi.smul_apply, pick_apply, radialPick, setPick, if_neg hc.not_gt]
    split_ifs <;> simp [extendZero, hyc]
  · obtain ⟨h1, h2⟩ := hV q hq.1 j v hv
    exact (vectorMap_linear (pick R R (radialPick k) + (t q)⁻¹ • pick R R (setPick k S)) _).trans
      (Prod.ext (h1.extendZero_eq hq.2) (h2.extendZero_eq hq.2))

/-- **The segment between two embeddings** that use disjoint body coordinates near a parameter
consists of embeddings there. -/
theorem BundleAtlas.isEmbeddingAt_segment {A : BundleAtlas E} {e e' : E.Placement P} {p : P}
    (he : A.IsEmbeddingAt π e p) (he' : A.IsEmbeddingAt π e' p) {M : ℕ}
    (hM : ∀ᶠ q in 𝓝 p, ∀ j, ∀ v ∈ E.vectors j (π q),
      (∀ c, k + M ≤ c → (e j q v).1 c = 0 ∧ (e j q v).2 c = 0) ∧
        ∀ c, k ≤ c → c < k + M → (e' j q v).1 c = 0 ∧ (e' j q v).2 c = 0)
    {t : P → ℝ} (ht : Continuous t) : A.IsEmbeddingAt π (segment t e e') p := by
  refine ⟨⟨fun j v hv c hc => ?_, fun i j w hw hx => ?_⟩, he.of_chart.segment he'.of_chart ht, ?_⟩
  · have h := he.fitsAt.coord j v hv c hc
    have h' := he'.fitsAt.coord j v hv c hc
    simp [segment, h.1, h.2, h'.1, h'.2]
  · have hind : ∀ (S : Set ℕ) (a b : ℝ) (y z : ℕ → ℝ), S.indicator (a • y + b • z) =
        a • S.indicator y + b • S.indicator z := fun S a b y z => funext fun c => by
      by_cases hc : c ∈ S <;> simp [hc]
    have h := he.fitsAt.wall i j w hw hx
    have h' := he'.fitsAt.wall i j w hw hx
    simp only [segment, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hind, h.1, h.2,
      h'.1, h'.2, and_self]
  · obtain ⟨U, R, ε, ψ, φ, hU, hp, hR, hε, h, h'⟩ := exists_isMove_isMove he.of_chart he'.of_chart
    have hrad : ∀ j, ∀ q ∈ U, ∀ v ∈ E.vectors j (π q), ∀ c < k,
        (e j q v).1 c = (e' j q v).1 c ∧ (e j q v).2 c = (e' j q v).2 c := by
      intro j q hq v hv c hc
      have h1 := (h.collar j q hq).vectorMap_keep
        (((h.smooth j).1 q hq).differentiable (by simp)) hR (A.chart (π p) j (π q) v) hc
      have h2 := (h'.collar j q hq).vectorMap_keep
        (((h'.smooth j).1 q hq).differentiable (by simp)) hR (A.chart (π p) j (π q) v) hc
      rw [h.map j q hq v hv] at h1
      rw [h'.map j q hq v hv] at h2
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    have hlen : ∀ j, ∀ q ∈ U, ∀ v ∈ E.vectors j (π q), ∀ c, R ≤ c →
        (e' j q v).1 c = 0 ∧ (e' j q v).2 c = 0 := by
      intro j q hq v hv c hc
      rw [← h'.map j q hq v hv]
      simp [vectorMap, extendZero, hc.not_gt]
    by_cases htp : t p = 0
    · have htp' : 1 - t p ≠ 0 := by simp [htp]
      refine (isSmoothAlong_of_isPart (S := {c | c < k + M}) (continuous_const.sub ht) htp'
        (Nat.le_add_right k M) ?_).trans he.to_chart
      filter_upwards [hU.mem_nhds hp, hM] with q hq hqM j v hv
      obtain ⟨h1, h2⟩ := hqM j v hv
      have h3 := hrad j q hq v hv
      refine ⟨⟨fun c hc => ?_, fun c hc hc' => ?_, fun c _ hc => (h1 c (not_lt.1 hc)).1,
        fun c hc => (h1 c hc).1⟩, fun c hc => ?_, fun c hc hc' => ?_,
        fun c _ hc => (h1 c (not_lt.1 hc)).2, fun c hc => (h1 c hc).2⟩
      · simp only [segment, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (h3 c hc).1]
        ring
      · simp [segment, (h2 c hc hc').1]
      · simp only [segment, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (h3 c hc).2]
        ring
      · simp [segment, (h2 c hc hc').2]
    · refine (isSmoothAlong_of_isPart (S := {c | k + M ≤ c}) ht htp hR ?_).trans he'.to_chart
      filter_upwards [hU.mem_nhds hp, hM] with q hq hqM j v hv
      obtain ⟨h1, h2⟩ := hqM j v hv
      have h3 := hrad j q hq v hv
      refine ⟨⟨fun c hc => ?_, fun c _ hc => ?_, fun c hc hc' => (h2 c hc (not_le.1 hc')).1,
        fun c hc => (hlen j q hq v hv c hc).1⟩, fun c hc => ?_, fun c _ hc => ?_,
        fun c hc hc' => (h2 c hc (not_le.1 hc')).2, fun c hc => (hlen j q hq v hv c hc).2⟩
      · simp only [segment, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (h3 c hc).1]
        ring
      · simp [segment, (h1 c hc).1]
      · simp only [segment, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (h3 c hc).2]
        ring
      · simp [segment, (h1 c hc).2]

end FurtherNotions.LinkBundle
