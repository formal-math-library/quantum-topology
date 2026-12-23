/-
Automorphisms of the bundle of a composite of two bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LongNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsCount
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.JoinedGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ReindexedCounts

/-!
# Automorphisms of composites

A bordism is cut into two parts.  Groups of automorphisms act on the slices at its ends and on those
in the middle.  Then the automorphisms of its bundle consist of automorphisms on the two parts, and
their number is that of pairs of automorphisms, up to the automorphisms in the middle.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.mem_symmetries_iff`: **the automorphisms**.
* `FurtherProofs.Orbifold.Bordism.IsComposite.relIndex_mul_prod`: **their number**.
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

section Late

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I L] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₁ R] {T : MetricFrame I L 4}
  {T₁ : MetricFrame I₁ R 4} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

namespace QuaternionBundle.Ends

omit [I.Boundaryless] [J.Boundaryless] in
/-- Signs which are locally constant do not depend on the time on an end. -/
private theorem apply_map_eq {W : F.Ends N ε} {σ : L → ℤˣ} (hσ : IsLocallyConstant σ) (k : κ)
    (y : (N k).Slice) {s t : ℝ} (hs : 0 < ε k * s) (ht : 0 < ε k * t) :
    σ ((W.endAt k).map (s, y)) = σ ((W.endAt k).map (t, y)) := by
  have h1 : IsPreconnected {t : ℝ | 0 < ε k * t} :=
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mul ℝ ℝ (ε k))).isPreconnected
  exact hσ.apply_eq_of_isPreconnected (h1.image (fun t => (W.endAt k).map (t, y))
    ((W.endAt k).map.continuousOn.comp (by fun_prop)
      fun t ht => ((W.endAt k).mem_source_map _).2 ht)) ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩

/-- The signs at the necks do not depend on the time at which the ends begin. -/
theorem neckSigns_late (W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W₁ : F₁.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) {r : ℝ} (hr : 0 ≤ r) :
    (W.late hr).neckSigns (W₁.late hr) = W.neckSigns W₁ := by
  refine Subgroup.ext fun ζ => exists_congr fun σ => and_congr_right fun hσ => exists_congr fun τ =>
    and_congr_right fun hτ => forall₄_congr fun k t y ht => ?_
  refine Eq.congr_right (congrArg₂ (· * ·)
    (apply_map_eq (W := W) hσ (.inl k) y (s := t + 1 * r) ?_ ?_)
      (apply_map_eq (W := W₁) hτ (.inl k) y (s := -t + -1 * r) ?_ ?_)) <;>
    simp only [Sum.elim_inl] <;> linarith

end QuaternionBundle.Ends

end Late

namespace Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {S₁ : ∀ i, (N₁ i).Symmetry}
  {S₂ : ∀ i, (N₂ i).Symmetry} {S₁' : ∀ k, (N₁' k).Symmetry} {S₂' : ∀ k, (N₂' k).Symmetry}
  {SK : ∀ k, (K k).Symmetry} {SK' : ∀ k, (K' k).Symmetry} {left right c c'}

/-- **The automorphisms of a composite** consist of automorphisms of its parts, if their slices in
the middle of the necks are in the groups there. -/
theorem IsComposite.mem_symmetries_iff [IsEmpty η'] (h : X.IsComposite L R left right c c')
    (hX : ∀ U ∈ X.symmetries (Sum.rec S₁ S₂) (Sum.rec S₁' S₂'), ∀ k, ∃ ε > 0, ∀ t, |t| < ε →
      (fun y => U (c k (t, y))) ∈ (SK k).group) (U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    U ∈ X.symmetries (Sum.rec S₁ S₂) (Sum.rec S₁' S₂') ↔ U ∈ X.bundle.automorphisms ∧
      (fun x => U (left x)) ∈ L.symmetries (Sum.rec S₁ SK') (Sum.rec S₁' SK) ∧
        (fun x => U (right x)) ∈ R.symmetries (Sum.rec S₂ SK) (Sum.rec S₂' SK') := by
  have hinl (i : ι₁) {t : ℝ} (ht : t < 0) : (fun y => U (X.incoming (.inl i) (t, y))) =
      fun y => U (left (L.incoming (.inl i) (t, y))) :=
    funext fun y => congrArg U (h.incoming_inl i (t, y) ht)
  have hinr (i : ι₂) {t : ℝ} (ht : t < 0) : (fun y => U (X.incoming (.inr i) (t, y))) =
      fun y => U (right (R.incoming (.inl i) (t, y))) :=
    funext fun y => congrArg U (h.incoming_inr i (t, y) ht)
  have houtl (k : κ₁) {t : ℝ} (ht : 0 < t) : (fun y => U (X.outgoing (.inl k) (t, y))) =
      fun y => U (left (L.outgoing (.inl k) (t, y))) :=
    funext fun y => congrArg U (h.outgoing_inl k (t, y) ht)
  have houtr (k : κ₂) {t : ℝ} (ht : 0 < t) : (fun y => U (X.outgoing (.inr k) (t, y))) =
      fun y => U (right (R.outgoing (.inl k) (t, y))) :=
    funext fun y => congrArg U (h.outgoing_inr k (t, y) ht)
  constructor
  · intro hU
    obtain ⟨h0, h1, h2⟩ := id hU
    refine ⟨h0, ⟨QuaternionBundle.conj_mem_automorphisms h.agreesAlong_left.isCovered h.source_left
      (fun _ _ _ => rfl) h0, ?_, ?_⟩, ⟨QuaternionBundle.conj_mem_automorphisms
        h.agreesAlong_right.isCovered h.source_right (fun _ _ _ => rfl) h0, ?_, ?_⟩⟩
    · rintro (i | i)
      · obtain ⟨r, hr⟩ := h1 (.inl i)
        refine ⟨max r 0, fun t ht => ?_⟩
        have h3 := hr t (ht.trans_le (neg_le_neg (le_max_left r 0)))
        rwa [hinl i (ht.trans_le (neg_nonpos.2 (le_max_right r 0)))] at h3
      · exact isEmptyElim i
    · rintro (k | k)
      · obtain ⟨r, hr⟩ := h2 (.inl k)
        refine ⟨max r 0, fun t ht => ?_⟩
        have h3 := hr t ((le_max_left r 0).trans_lt ht)
        rwa [houtl k ((le_max_right r 0).trans_lt ht)] at h3
      · obtain ⟨ε, hε, h3⟩ := hX U hU k
        refine ⟨ε⁻¹, fun t ht => ?_⟩
        have ht0 : 0 < t := (inv_pos.2 hε).trans ht
        have h4 : (1 + t)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (by linarith)
        refine (funext fun y => congrArg U ?_ : _ = _) ▸
          h3 (-(1 + t)⁻¹) (by rwa [abs_neg, abs_of_pos (by positivity)])
        have h5 := (h.isNeck k).apply_neg (1 + t)⁻¹ y (by positivity)
          (inv_lt_one_of_one_lt₀ (by linarith))
        rwa [one_div, inv_inv, add_sub_cancel_left] at h5
    · rintro (i | k)
      · obtain ⟨r, hr⟩ := h1 (.inr i)
        refine ⟨max r 0, fun t ht => ?_⟩
        have h3 := hr t (ht.trans_le (neg_le_neg (le_max_left r 0)))
        rwa [hinr i (ht.trans_le (neg_nonpos.2 (le_max_right r 0)))] at h3
      · obtain ⟨ε, hε, h3⟩ := hX U hU k
        refine ⟨ε⁻¹, fun t ht => ?_⟩
        have ht0 : 0 < -t := (inv_pos.2 hε).trans (lt_neg.2 ht)
        have h4 : (1 + -t)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (by linarith)
        refine (funext fun y => congrArg U ?_ : _ = _) ▸
          h3 (1 + -t)⁻¹ (by rwa [abs_of_pos (by positivity)])
        have h5 := (h.isNeck k).apply_pos (1 + -t)⁻¹ y (by positivity)
          (inv_lt_one_of_one_lt₀ (by linarith))
        rwa [one_div, inv_inv, sub_add_cancel_left, neg_neg] at h5
    · rintro (k | k)
      · obtain ⟨r, hr⟩ := h2 (.inr k)
        refine ⟨max r 0, fun t ht => ?_⟩
        have h3 := hr t ((le_max_left r 0).trans_lt ht)
        rwa [houtr k ((le_max_right r 0).trans_lt ht)] at h3
      · exact isEmptyElim k
  · rintro ⟨h0, ⟨-, h1, h2⟩, -, h3, h4⟩
    refine ⟨h0, ?_, ?_⟩
    · rintro (i | i)
      · obtain ⟨r, hr⟩ := h1 (.inl i)
        refine ⟨max r 0, fun t ht => ?_⟩
        rw [hinl i (ht.trans_le (neg_nonpos.2 (le_max_right r 0)))]
        exact hr t (ht.trans_le (neg_le_neg (le_max_left r 0)))
      · obtain ⟨r, hr⟩ := h3 (.inl i)
        refine ⟨max r 0, fun t ht => ?_⟩
        rw [hinr i (ht.trans_le (neg_nonpos.2 (le_max_right r 0)))]
        exact hr t (ht.trans_le (neg_le_neg (le_max_left r 0)))
    · rintro (k | k)
      · obtain ⟨r, hr⟩ := h2 (.inl k)
        refine ⟨max r 0, fun t ht => ?_⟩
        rw [houtl k ((le_max_right r 0).trans_lt ht)]
        exact hr t ((le_max_left r 0).trans_lt ht)
      · obtain ⟨r, hr⟩ := h4 (.inl k)
        refine ⟨max r 0, fun t ht => ?_⟩
        rw [houtr k ((le_max_right r 0).trans_lt ht)]
        exact hr t ((le_max_left r 0).trans_lt ht)

/-- The bundle of a model has the same gauge transformations. -/
private theorem Model.innerAutomorphisms_eq {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} (m : X.Model) :
    m.bundle.innerAutomorphisms = X.bundle.innerAutomorphisms := by
  have h1 {v : X.Space → ℍ[ℝ]} : v ∈ m.bundle.gaugeGroup ↔ v ∈ X.bundle.gaugeGroup := by
    refine and_congr_left' ?_
    rw [MetricBundle.isSmooth_iff, MetricBundle.isSmooth_iff]
    exact forall_congr' fun x => (m.agreesAlong.isCovered.isSmoothAt_comp_iff (mem_univ x)).symm
  exact Subgroup.ext fun U => exists_congr fun v => and_congr_left' h1

variable [IsEmpty η']

/-- The automorphisms of the first part, for the ends of a long neck. -/
theorem Model.symmetries_leftEnds (m₁ : L.Model) :
    m₁.leftEnds.symmetries (Sum.rec (fun k => (SK k).group) (groups S₁ S₁')) =
      m₁.ends.symmetries (groups (Sum.rec S₁ SK') (Sum.rec S₁' SK)) :=
  m₁.isReindexed_leftEnds.symmetries_eq (by rintro (k | i | k) <;> rfl)

/-- The automorphisms of the second part. -/
theorem Model.symmetries_rightEnds (m₂ : R.Model) :
    m₂.rightEnds.symmetries (Sum.rec (fun k => (SK k).group) (groups S₂ S₂')) =
      m₂.ends.symmetries (groups (Sum.rec S₂ SK) (Sum.rec S₂' SK')) :=
  m₂.isReindexed_rightEnds.symmetries_eq (by rintro (k | i | k) <;> rfl)

omit [IsEmpty η'] in
/-- The automorphisms of the composite. -/
theorem Model.symmetries_outerEnds (m : X.Model) :
    m.outerEnds.symmetries (Sum.rec (groups S₁ S₁') (groups S₂ S₂')) =
      m.ends.symmetries (groups (Sum.rec S₁ S₂) (Sum.rec S₁' S₂')) :=
  m.isReindexed_outerEnds.symmetries_eq (by rintro ((i | k) | (i | k)) <;> rfl)

variable [Fintype ι₁] [Fintype κ₁] [Fintype η] [Fintype η']
  (hL : ∀ u : ∀ k, (K k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, u k ∈ (SK k).group) →
    ∃ U ∈ L.symmetries (Sum.rec S₁ SK') (Sum.rec S₁' SK), ∀ k, ∃ q, ∀ t > q,
      (fun y : (K k).Space => U (L.outgoing (.inr k) (t, y))) * (u k)⁻¹ ∈
        (K k).bundle.innerAutomorphisms)
include hL

omit [IsEmpty η'] in
/-- **Automorphisms of the first part** have given slices in the middle. -/
theorem Model.exists_hasSlice (m₁ : L.Model) {u : ∀ k, (K k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hu : ∀ k, u k ∈ (SK k).group) :
    ∃ U ∈ m₁.ends.symmetries (groups (Sum.rec S₁ SK') (Sum.rec S₁' SK)),
      ∀ k, m₁.ends.HasSlice U (.inr (.inr k)) (u k) := by
  obtain ⟨U, hU, hu'⟩ := hL u hu
  rw [← m₁.symmetries_eq] at hU
  refine ⟨U, hU, fun k => ?_⟩
  obtain ⟨q, hq⟩ := hu' k
  obtain ⟨r, hr⟩ := m₁.exists_outgoing (.inr k)
  obtain ⟨t, ht, htq, htr⟩ : ∃ t, 1 / 4 < 1 * t ∧ q < t ∧ r < t :=
    ⟨max 1 (max q r) + 1, by linarith [le_max_left 1 (max q r)],
      by linarith [le_max_right 1 (max q r), le_max_left q r],
      by linarith [le_max_right 1 (max q r), le_max_right q r]⟩
  have h3 : (fun y : (K k).Space => U ((m₁.ends.endAt (.inr (.inr k))).map (t, y))) =
      fun y => U (L.outgoing (.inr k) (t, y)) := funext fun y => congrArg U (hr (t, y) htr)
  have h4 : (fun y : (K k).Space => U ((m₁.ends.endAt (.inr (.inr k))).map (t, y))) / u k ∈
      (K k).bundle.innerAutomorphisms := by
    rw [h3]
    exact hq t htq
  exact .of_div_mem hU.1 ht h4

/-- **The number of automorphisms of a composite**: together with those of the slices in the middle
they are pairs of automorphisms of the parts. -/
theorem IsComposite.relIndex_mul_prod [Fintype ι₂] [Fintype κ₂] [Nonempty L.Space]
    [Nonempty R.Space] (h : X.IsComposite L R left right c c')
    (hX : ∀ U ∈ X.symmetries (Sum.rec S₁ S₂) (Sum.rec S₁' S₂'), ∀ k, ∃ ε > 0, ∀ t, |t| < ε →
      (fun y => U (c k (t, y))) ∈ (SK k).group) (m : X.Model) (m₁ : L.Model) (m₂ : R.Model) :
    m.bundle.innerAutomorphisms.relIndex
        (m.ends.symmetries (groups (Sum.rec S₁ S₂) (Sum.rec S₁' S₂'))) *
      ∏ k, (K k).bundle.innerAutomorphisms.relIndex (SK k).group =
        Nat.card ((η → ℤˣ) ⧸ m₁.leftEnds.neckSigns m₂.rightEnds) *
          (m₁.bundle.innerAutomorphisms.relIndex
              (m₁.ends.symmetries (groups (Sum.rec S₁ SK') (Sum.rec S₁' SK))) *
            m₂.bundle.innerAutomorphisms.relIndex
              (m₂.ends.symmetries (groups (Sum.rec S₂ SK) (Sum.rec S₂' SK')))) := by
  have (k : η) : ConnectedSpace (SliceType.datum (K k)).Slice := (K k).connectedSpace
  obtain ⟨s, hs⟩ := m₁.leftEnds.isEndSystem.exists_isEndTime (.inl : η → η ⊕ ι₁ ⊕ κ₁)
  obtain ⟨s', hs'⟩ := m₂.rightEnds.isEndSystem.exists_isEndTime (.inl : η → η ⊕ ι₂ ⊕ κ₂)
  obtain ⟨m', Y, hY, hW, -⟩ := h.exists_joinsEnds m₁ m₂ hs hs' one_pos
  rw [m.innerAutomorphisms_eq, m.symmetries_eq, ← m₁.symmetries_leftEnds,
    ← m₂.symmetries_rightEnds]
  refine (h.isJoin m₁ m₂).relIndex_mul_prod (fun g hg => Y.areJumps (fun U hU hne =>
    m'.exists_time_pos hU hne) hY hW hg) (fun k => (SK k).isSymmetryGroup.innerAutomorphisms_le)
    (Sum.rec (fun i => (S₁ i).isSymmetryGroup.innerAutomorphisms_le) fun k =>
      (S₁' k).isSymmetryGroup.innerAutomorphisms_le)
    (Sum.rec (fun i => (S₂ i).isSymmetryGroup.innerAutomorphisms_le) fun k =>
      (S₂' k).isSymmetryGroup.innerAutomorphisms_le) (fun u hu => ?_) fun U => ?_
  · obtain ⟨U, hU, hu'⟩ := m₁.exists_hasSlice hL hu
    exact ⟨U, m₁.symmetries_leftEnds.ge hU, hu'⟩
  · rw [m₁.symmetries_leftEnds (SK' := SK'), m₂.symmetries_rightEnds (SK' := SK'),
      m₁.symmetries_eq, m₂.symmetries_eq]
    exact h.mem_symmetries_iff hX U

end Bordism

end FurtherProofs.Orbifold
