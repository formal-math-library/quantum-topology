/-
Four-orbifolds which are cylinders over a closed three-orbifold far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks

/-!
# Four-orbifolds with a proper time

A four-orbifold with a bundle and a proper time is a cylinder over a closed three-orbifold far out.
If this consists of slices, the half cylinders over them are the ends.

## Main definitions

* `FurtherProofs.Orbifold.IsDivision N F y m`: closed three-orbifolds which consist of slices.
* `FurtherProofs.Orbifold.IsTimed F F₀ i t b`: four-orbifolds with a proper time, which are
  cylinders far out.

## Main results

* `FurtherProofs.Orbifold.isTimed_refl`: the cylinder.
* `FurtherProofs.Orbifold.IsTimed.exists_isMarkedSpace`: the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut)
open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y M : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓡 3) Y 3}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

/-- The closed three-orbifold `Y` with the bundle `F` consists of the slices `N`, by the maps `y`
and the isomorphisms `m` of the fibres. -/
structure IsDivision {ι : Type} (N : ι → 𝒮) (F : QuaternionBundle T)
    (y : ∀ i, (datum (N i)).Slice → Y) (m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Prop where
  isCoveredAt (i : ι) (x : (datum (N i)).Slice) :
    (datum (N i)).bundle.IsCoveredAt F.toMetricBundle (y i) (m i) x
  map_mul (i : ι) (x : (datum (N i)).Slice) (p q : ℍ[ℝ]) : m i x (p * q) = m i x p * m i x q
  bijective : Bijective fun p : Σ i, (datum (N i)).Slice => y p.1 p.2

/-- Outside the times between `-b` and `b` the four-orbifold `M` with the bundle `F₀` and the proper
time `t` is the cylinder over `Y`, by the map `i`. -/
structure IsTimed (F : QuaternionBundle T) (F₀ : QuaternionBundle T₀)
    (i : OpenPartialHomeomorph (ℝ × Y) M) (t : M → ℝ) (b : ℝ) : Prop where
  mem_source (q : ℝ × Y) : b < |q.1| → q ∈ i.source
  mem_target (z : M) : b < |t z| → z ∈ i.target
  agreesAlong : F.cylinder.AgreesAlong F₀.toMetricBundle i
  continuous_time : Continuous t
  time_apply (q : ℝ × Y) : q ∈ i.source → t (i q) = q.1
  isCompact_time (a b : ℝ) : IsCompact (t ⁻¹' Icc a b)
  /-- Each component of a stratum has points far out. -/
  exists_mem (V : Set M) : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) V → V.Nonempty →
    ∃ z ∈ V, b < |t z|

variable {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀} {i : OpenPartialHomeomorph (ℝ × Y) M}
  {t : M → ℝ} {b : ℝ}

/-- The cylinder. -/
theorem isTimed_refl [CompactSpace Y] (F : QuaternionBundle T) (b : ℝ) :
    IsTimed F F.cylinder (.refl (ℝ × Y)) Prod.fst b where
  mem_source _ _ := mem_univ _
  mem_target _ _ := mem_univ _
  agreesAlong := .refl F.cylinder.toMetricBundle
  continuous_time := continuous_fst
  time_apply _ _ := rfl
  isCompact_time a b := by
    rw [← prod_univ]
    exact isCompact_Icc.prod isCompact_univ
  exists_mem V hV := fun ⟨z, hz⟩ => ⟨(|b| + 1, z.2), (hV.mem_iff z.2 _ _).1 hz, by
    rw [abs_of_nonneg (by positivity)]
    linarith [le_abs_self b]⟩

/-- The part of a four-orbifold over an open set of times and a slice. -/
theorem exists_piece (h : F.cylinder.AgreesAlong F₀.toMetricBundle i) {N : 𝒮}
    [Nonempty (datum N).Slice] {y : (datum N).Slice → Y} {m : (datum N).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : ∀ x, (datum N).bundle.IsCoveredAt F.toMetricBundle y m x)
    (hm : ∀ x p q, m x (p * q) = m x p * m x q) (hi : Injective y) {s : ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hs : ∀ r ∈ S, ∀ y, (r + s, y) ∈ i.source) :
    ∃ e : OpenPartialHomeomorph (ℝ × (datum N).Slice) M, (∀ p, e p = i (p.1 + s, y p.2)) ∧
      e.source = {p | p.1 ∈ S} ∧ IsMark F₀ N e fun p => m p.2 := by
  have h0 (q : ℝ × Y) : F.cylinder.AgreesAt F.cylinder.toMetricBundle
      (fun q => (q.1 + s, q.2)) q := by
    refine MetricBundle.AgreesAlong.agreesAt
      (j := (Homeomorph.addRight s).toOpenPartialHomeomorph.prod (.refl Y))
      ((MetricBundle.AgreesAlong.refl F.toMetricBundle).prod
        (contDiff_id.add contDiff_const).contDiffOn (contDiff_id.add contDiff_const).contDiffOn
          fun r _ => ?_) ⟨mem_univ _, mem_univ _⟩
    have h1 : HasDerivAt (fun r : ℝ => r + s) 1 r := (hasDerivAt_id r).add_const s
    exact one_pos.trans_eq h1.deriv.symm
  obtain ⟨e, h1, h2, h3, h4⟩ := MetricBundle.exists_isCovered_of_isCoveredAt
    (S := {p : ℝ × (datum N).Slice | p.1 ∈ S}) (f := fun p => i (p.1 + s, y p.2))
    (hS.preimage continuous_fst) (fun p hp q hq hpq => by
      have h4 := i.injOn (hs _ hp _) (hs _ hq _) hpq
      exact Prod.ext (add_right_cancel (congrArg Prod.fst h4)) (hi (congrArg Prod.snd h4)))
    fun p hp => MetricBundle.AgreesAt.comp_isCoveredAt (a := fun p => (p.1 + s, y p.2)) (w := p)
      (h.agreesAt (hs _ hp _)) (MetricBundle.AgreesAt.comp_isCoveredAt (a := Prod.map id y)
        (w := p) (h0 (p.1, y p.2)) ((hy p.2).prodMap p.1))
  exact ⟨e, h2, h1, h3, fun p => hm p.2, h4⟩

/-- The ends at positive times or at negative ones. -/
private theorem IsTimed.exists_ends (h : IsTimed F F₀ i t b) {ε : ℝ} (hε : ε * ε = 1) {ι : Type}
    {N : ι → 𝒮} [∀ j, Nonempty (datum (N j)).Slice] {y : ∀ j, (datum (N j)).Slice → Y}
    {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hy : IsDivision N F y m) :
    ∃ e : ∀ j, OpenPartialHomeomorph (ℝ × (datum (N j)).Slice) M,
      (∀ j p, e j p = i (p.1 + ε * b, y j p.2)) ∧
        (∀ j, (e j).source = {p | 0 < ε * p.1} ∧ IsMark F₀ (N j) (e j) (fun p => m j p.2) ∧
          IsClosed (e j '' {p | 1 ≤ ε * p.1})) ∧
        Pairwise (onFun Disjoint fun j => (e j).target) ∧
        ∀ r, 0 ≤ r → ⋃ j, e j '' {p | r < ε * p.1} = {z | b + r < ε * t z} := by
  have habs (x : ℝ) : ε * x ≤ |x| := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · exact (one_mul x).trans_le (le_abs_self x)
    · exact (neg_one_mul x).trans_le (neg_le_abs x)
  have h1 (r : ℝ) : ε * (r + ε * b) = ε * r + b := by rw [mul_add, ← mul_assoc, hε, one_mul]
  have h2 (r : ℝ) (hr : 0 < ε * r) (y : Y) : (r + ε * b, y) ∈ i.source :=
    h.mem_source _ ((by linarith [h1 r] : b < _).trans_le (habs _))
  choose e he hs hp using fun j => exists_piece h.agreesAlong (hy.isCoveredAt j) (hy.map_mul j)
    (hy.bijective.1.comp (sigma_mk_injective (i := j)))
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)) h2
  have ht {j : ι} {p : ℝ × (datum (N j)).Slice} (hp : 0 < ε * p.1) :
      ε * t (e j p) = ε * p.1 + b := by
    rw [he, h.time_apply _ (h2 _ hp _), h1]
  have hd : Pairwise (onFun Disjoint fun j => (e j).target) := fun j k hjk => by
    refine disjoint_left.2 fun z hz hz' => hjk ?_
    obtain ⟨p, hp, rfl⟩ := (e j).image_source_eq_target.ge hz
    obtain ⟨q, hq, h3⟩ := (e k).image_source_eq_target.ge hz'
    rw [he, he] at h3
    have h4 := i.injOn (h2 _ ((hs k).le hq) _) (h2 _ ((hs j).le hp) _) h3
    exact congrArg Sigma.fst (@hy.bijective.1 ⟨j, p.2⟩ ⟨k, q.2⟩ (congrArg Prod.snd h4).symm)
  have hU (r : ℝ) (hr : 0 ≤ r) : ⋃ j, e j '' {p | r < ε * p.1} = {z | b + r < ε * t z} := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, p, hp, rfl⟩
      have hp : r < ε * p.1 := hp
      show _ < ε * t (e j p)
      linarith [ht (hr.trans_lt hp)]
    · intro hz
      have hz : b + r < ε * t z := hz
      have h3 := h.mem_target z ((by linarith : b < ε * t z).trans_le (habs _))
      have h4 := h.time_apply _ (i.map_target h3)
      rw [i.right_inv h3] at h4
      obtain ⟨⟨j, x⟩, hx⟩ := hy.bijective.2 (i.symm z).2
      refine ⟨j, (t z - ε * b, x), ?_, ?_⟩
      · show r < ε * (t z - ε * b)
        linarith [h1 (t z - ε * b), congrArg (ε * ·) (sub_add_cancel (t z) (ε * b))]
      · rw [he, sub_add_cancel]
        exact (congrArg i (Prod.ext h4 hx)).trans (i.right_inv h3)
  refine ⟨e, he, fun j => ⟨hs j, hp j, ?_⟩, hd, hU⟩
  have h3 : IsClosed {z | b + 1 ≤ ε * t z} :=
    isClosed_le continuous_const (continuous_const.mul h.continuous_time)
  refine (congrArg IsClosed (Set.ext fun z => ⟨fun hz => ?_, ?_⟩)).mp (h3.inter
    (isOpen_iUnion fun k : {k // k ≠ j} => (e k).open_target).isClosed_compl)
  · have hz' : b + 1 ≤ ε * t z := hz.1
    have h4 : z ∈ ⋃ j, e j '' {p | 0 < ε * p.1} := by
      rw [hU _ le_rfl]
      show _ < ε * t z
      linarith
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 h4
    obtain rfl : k = j := by_contra fun hk => hz.2 (mem_iUnion.2 ⟨⟨k, hk⟩,
      (e k).map_source ((hs k).ge hp)⟩)
    exact ⟨p, show 1 ≤ ε * p.1 by linarith [ht hp], rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hp : 1 ≤ ε * p.1 := hp
    have h4 := ht (one_pos.trans_le hp)
    refine ⟨show _ ≤ ε * t (e j p) by linarith, fun h5 => ?_⟩
    obtain ⟨⟨k, hk⟩, h5⟩ := mem_iUnion.1 h5
    exact disjoint_left.1 (hd hk) h5 ((e j).map_source ((hs j).ge (one_pos.trans_le hp)))

/-- **The ends of a four-orbifold with a proper time.** -/
theorem IsTimed.exists_isMarkedSpace (h : IsTimed F F₀ i t b) (hb : 0 ≤ b)
    (hM : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} [∀ j, Nonempty (datum (N j)).Slice]
    [∀ k, Nonempty (datum (N' k)).Slice] {y : ∀ j, (datum (N j)).Slice → Y}
    {y' : ∀ k, (datum (N' k)).Slice → Y} {m : ∀ j, (datum (N j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m' : ∀ k, (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hy : IsDivision N F y m)
    (hy' : IsDivision N' F y' m') :
    ∃ (e : ∀ j, OpenPartialHomeomorph (ℝ × (datum (N j)).Slice) M)
      (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M),
      (∀ j p, e j p = i (p.1 - b, y j p.2)) ∧ (∀ k p, e' k p = i (p.1 + b, y' k p.2)) ∧
        (∀ j, ∀ z ∈ (e j).target, t z < -b) ∧ (∀ k, ∀ z ∈ (e' k).target, b < t z) ∧
          IsMarkedSpace F₀ e e' (fun j p => m j p.2) fun k p => m' k p.2 := by
  have hlt (r x : ℝ) : r < -1 * x ↔ x < -r := by rw [neg_one_mul, lt_neg]
  have hle (r x : ℝ) : r ≤ -1 * x ↔ x ≤ -r := by rw [neg_one_mul, le_neg]
  obtain ⟨e, he, hs, hd, hU⟩ := h.exists_ends (ε := -1) (by norm_num) hy
  obtain ⟨e', he', hs', hd', hU'⟩ := h.exists_ends (ε := 1) (by norm_num) hy'
  simp only [hlt, hle, neg_zero] at hs hU
  simp only [neg_one_mul, ← sub_eq_add_neg] at he
  simp only [one_mul] at he' hs' hU'
  have hA : ⋃ j, (e j).target = {z | t z < -b} := by
    simp only [← (e _).image_source_eq_target, (hs _).1]
    simpa using hU 0 le_rfl
  have hA' : ⋃ k, (e' k).target = {z | b < t z} := by
    simp only [← (e' _).image_source_eq_target, (hs' _).1]
    simpa using hU' 0 le_rfl
  have hAA (j : ι) (k : κ) : Disjoint (e j).target (e' k).target :=
    (disjoint_left.2 fun z (hz : t z < -b) (hz' : b < t z) => by linarith).mono
      ((subset_iUnion _ j).trans hA.le) ((subset_iUnion _ k).trans hA'.le)
  refine ⟨e, e', he, he', fun j z hz => hA.le (mem_iUnion.2 ⟨j, hz⟩),
    fun k z hz => hA'.le (mem_iUnion.2 ⟨k, hz⟩), hM, fun j => (hs j).1, fun k => (hs' k).1,
    fun j => (hs j).2.1, fun k => (hs' k).2.1, fun j => (hs j).2.2, fun k => (hs' k).2.2, ?_,
    fun r hr => ?_, fun V hV hne => ?_⟩
  · rintro (j | k) (j' | k') hne
    · exact hd (ne_of_apply_ne _ hne)
    · exact hAA j k'
    · exact (hAA j' k).symm
    · exact hd' (ne_of_apply_ne _ hne)
  · rw [hU r hr, hU' r hr]
    refine (congrArg IsCompact (Set.ext fun z => ?_)).mp (h.isCompact_time (-(b + r)) (b + r))
    simp
  · obtain ⟨z, hz, h4⟩ := h.exists_mem V hV hne
    refine ⟨z, hz, ?_⟩
    rcases lt_abs.1 h4 with h4 | h4
    · exact .inr (mem_iUnion.1 (hA'.ge h4))
    · exact .inl (mem_iUnion.1 (hA.ge (lt_neg_of_lt_neg h4)))

/-- **A four-orbifold with a proper time is cut along necks** at which nothing happens far out. -/
theorem IsTimed.exists_isMarkedCut (h : IsTimed F F₀ i t b) (hb : 0 ≤ b)
    (hM : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    {ι₁ ι₂ κ₁ κ₂ η : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮} {K : η → 𝒮}
    [∀ j, Nonempty (datum (Sum.elim N₁ N₂ j)).Slice]
    [∀ k, Nonempty (datum (Sum.elim N₁' N₂' k)).Slice]
    {y : ∀ j, (datum (Sum.elim N₁ N₂ j)).Slice → Y}
    {y' : ∀ k, (datum (Sum.elim N₁' N₂' k)).Slice → Y}
    {m : ∀ j, (datum (Sum.elim N₁ N₂ j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m' : ∀ k, (datum (Sum.elim N₁' N₂' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : IsDivision (Sum.elim N₁ N₂) F y m) (hy' : IsDivision (Sum.elim N₁' N₂') F y' m')
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M}
    {n : ∀ k, ℝ × (datum (K k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hc : ∀ k, IsMark F₀ (K k) (c k) (n k))
    (hd : Pairwise (onFun Disjoint fun k => (c k).target))
    (hct : ∀ k, ∀ z ∈ (c k).target, |t z| ≤ b)
    {U V : Set M} (hUV : IsCut c
      (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) M) U V)
    (hU : U.Nonempty) (hV : V.Nonempty) (h₁ : ∀ j x s, s < -b → i (s, y (.inl j) x) ∈ U)
    (h₂ : ∀ j x s, s < -b → i (s, y (.inr j) x) ∈ V)
    (h₁' : ∀ k x s, b < s → i (s, y' (.inl k) x) ∈ U)
    (h₂' : ∀ k x s, b < s → i (s, y' (.inr k) x) ∈ V) :
    ∃ (e : ∀ j, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ j)).Slice) M)
      (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M),
      (∀ j p, e j p = i (p.1 - b, y j p.2)) ∧ (∀ k p, e' k p = i (p.1 + b, y' k p.2)) ∧
        IsMarkedCut F₀ e e' (fun j p => m j p.2) (fun k p => m' k p.2) c n U V := by
  obtain ⟨e, e', he, he', ht, ht', h0⟩ := h.exists_isMarkedSpace hb hM hy hy'
  have hin {W : Set M} (j) (hW : ∀ x s, s < -b → i (s, y j x) ∈ W) : (e j).target ⊆ W := by
    rw [← (e j).image_source_eq_target, h0.source_incoming]
    rintro _ ⟨p, hp, rfl⟩
    have hp : p.1 < 0 := hp
    exact he j p ▸ hW _ _ (by linarith)
  have hout {W : Set M} (k) (hW : ∀ x s, b < s → i (s, y' k x) ∈ W) : (e' k).target ⊆ W := by
    rw [← (e' k).image_source_eq_target, h0.source_outgoing]
    rintro _ ⟨p, hp, rfl⟩
    have hp : 0 < p.1 := hp
    exact he' k p ▸ hW _ _ (by linarith)
  have hend (q) {z : M} (hz : z ∈ Sum.elim (fun j => (e j).target) (fun k => (e' k).target) q) :
      b < |t z| := by
    rcases q with j | k
    · exact lt_abs.2 (.inr (lt_neg.1 (ht j z hz)))
    · exact lt_abs.2 (.inl (ht' k z hz))
  refine ⟨e, e', he, he', h0, hUV, hU, hV, hc, ?_, fun j => hin _ (h₁ j),
    fun j => hin _ (h₂ j), fun k => hout _ (h₁' k), fun k => hout _ (h₂' k)⟩
  rintro (k | q) (k' | q') hne
  · exact hd (ne_of_apply_ne _ hne)
  · exact disjoint_left.2 fun z hz hz' => (hct k z hz).not_gt (hend q' hz')
  · exact disjoint_right.2 fun z hz hz' => (hct k' z hz).not_gt (hend q hz')
  · exact h0.disjoint (ne_of_apply_ne _ hne)

section Division

variable {ι : Type} {N : ι → 𝒮} {y : ∀ i, (datum (N i)).Slice → Y}
  {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- An empty family of slices may be added after the others. -/
theorem IsDivision.elim_noSlice (h : IsDivision N F y m) : IsDivision (Sum.elim N noSlice) F
    (Sum.rec y fun k => k.elim : ∀ i, (datum (Sum.elim N noSlice i)).Slice → Y)
    (Sum.rec m fun k => k.elim) where
  isCoveredAt := Sum.rec h.isCoveredAt fun k => k.elim
  map_mul := Sum.rec h.map_mul fun k => k.elim
  bijective := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨i | i, x⟩ ⟨j | j, x'⟩ hij
      · obtain ⟨⟩ := @h.bijective.1 ⟨i, x⟩ ⟨j, x'⟩ hij
        rfl
      all_goals first | exact i.elim | exact j.elim
    · obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 x
      exact ⟨⟨.inl i, x⟩, rfl⟩

/-- An empty family of slices may be added before the others. -/
theorem IsDivision.noSlice_elim (h : IsDivision N F y m) : IsDivision (Sum.elim noSlice N) F
    (Sum.rec (fun k => k.elim) y : ∀ i, (datum (Sum.elim noSlice N i)).Slice → Y)
    (Sum.rec (fun k => k.elim) m) where
  isCoveredAt := Sum.rec (fun k => k.elim) h.isCoveredAt
  map_mul := Sum.rec (fun k => k.elim) h.map_mul
  bijective := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨i | i, x⟩ ⟨j | j, x'⟩ hij
      · exact i.elim
      · exact i.elim
      · exact j.elim
      · obtain ⟨⟩ := @h.bijective.1 ⟨i, x⟩ ⟨j, x'⟩ hij
        rfl
    · obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 x
      exact ⟨⟨.inr i, x⟩, rfl⟩

end Division

/-- The ends and the marks of a part may be given by other formulas. -/
theorem Bordism.IsPart.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X : Bordism N N'} {U V : Set M}
    {e f : ∀ i, ℝ × (datum (N i)).Slice → M} {e' f' : ∀ k, ℝ × (datum (N' k)).Slice → M}
    {m n : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m' n' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a : OpenPartialHomeomorph X.Space M}
    {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : X.IsPart F U e e' m m' a R) (hU : U = V)
    (he : ∀ i p, p.1 < -1 → e i p = f i p) (he' : ∀ k p, 1 < p.1 → e' k p = f' k p)
    (hm : ∀ i p, m i p = n i p) (hm' : ∀ k p, m' k p = n' k p) : X.IsPart F V f f' n n' a R where
  __ := h
  target_eq := h.target_eq.trans hU
  incoming i p hp := (h.incoming i p hp).trans (he i p hp)
  outgoing k p hp := (h.outgoing k p hp).trans (he' k p hp)
  eqOn_incoming i := funext (hm i) ▸ h.eqOn_incoming i
  eqOn_outgoing k := funext (hm' k) ▸ h.eqOn_outgoing k

end FurtherProofs.Orbifold
