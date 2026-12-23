/-
Discs with one parameter converge to buildings of at most two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Building
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Degrees

/-!
# Limits of discs with one parameter

A sequence of discs has a subsequence that converges to a building.  If the degrees of its ends
differ so little that the building has at most two levels, the discs converge at all points, to one
disc or to a disc with lower discs at some of its punctures.

## Main results

* `KnotContact.Compactness.IsSetting.nonempty_starLimit`: discs of one structure.
* `KnotContact.Compactness.IsSetting.nonempty_starLimit_of_levels`: discs of a cobordism.
-/

open Filter Function Set Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : ℕ → Target}
  {u : ℕ → ℂ → Phase} {k : ℕ} {a : ℕ → Fin k → ℝ} {c : ι} {e : Fin k → ι}

/-- A subsequence of discs with a building of at most two levels converges to it at all points. -/
theorem LimitDisc.nonempty_starLimit (h : IsSetting 𝒯 L R V) (ha : ∀ n, StrictMono (a n))
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {x ρ : ℕ → ℝ} (D : LimitDisc 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) x ρ c
      (fun n => a (φ n))) (hD : D.HasTwoLevels e) : Nonempty (StarLimit 𝒯 L R V T a u c e) := by
  classical
  have hpos := D.isDiscLimit.scale_pos
  let b : Fin D.points.card ↪o ℝ := D.points.orderEmbOfFin rfl
  have hbm : ∀ i, b i ∈ D.points := D.points.orderEmbOfFin_mem rfl
  have hbr : range b = D.points := D.points.range_orderEmbOfFin rfl
  obtain ⟨src, hsrc⟩ : ∃ src : Fin k → Fin D.points.card, ∀ j, b (src j) = D.point j :=
    Classical.skolem.1 fun j => (hbr ▸ D.mem_points j : D.point j ∈ range b)
  have hsrc' : ∀ i j, src j = i ↔ D.point j = b i := fun i j => by
    rw [← hsrc, b.injective.eq_iff]
  let A : Set (Fin D.points.card) := {i | ¬ D.IsFree e (b i)}
  choose D' hD' using fun i : A => (hD (b i) (hbm i)).resolve_left i.2
  -- the punctures keep their order
  let a' : ℕ → Fin k → ℝ := fun n j => (a (φ n) j - D.shift n) / D.unit n
  have ha' : ∀ n, StrictMono (a' n) := fun n j l hjl =>
    div_lt_div_of_pos_right (sub_lt_sub_right (ha _ hjl) _) (hpos n).1
  obtain ⟨b', hb'⟩ : ∃ b' : Fin k → ℝ, ∀ (i : A) (j : {j // D.point j = b i}),
      b' j = (D' i).point j := by
    refine ⟨fun j => if hj : src j ∈ A then (D' ⟨src j, hj⟩).point ⟨j, (hsrc j).symm⟩ else 0, ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl := (hsrc' i j).2 hj
    exact dif_pos hi
  have hord : ∀ j l, D.point j < D.point l → j < l := fun j l hjl => by
    by_contra! h1
    exact hjl.not_ge (le_of_tendsto_of_tendsto' (D.tendsto_point l) (D.tendsto_point j) fun n =>
      (ha' n).monotone h1)
  have hord' : ∀ (i : A) (j l : {j // D.point j = b i}), (D' i).point j < (D' i).point l →
      j.1 < l.1 := fun i j l hjl => by
    by_contra! h1
    exact hjl.not_ge (le_of_tendsto_of_tendsto' ((D' i).tendsto_point l) ((D' i).tendsto_point j)
      fun n => div_le_div_of_nonneg_right (sub_le_sub_right ((ha' n).monotone h1) _)
        ((D' i).isDiscLimit.scale_pos n).1.le)
  -- the lower discs
  have hv : Function.Injective (Subtype.val : A → Fin D.points.card) := Subtype.val_injective
  let T'' := Function.extend (Subtype.val : A → _) (fun i => (D' i).target) fun _ => D.target
  have hT'' : ∀ i : A, T'' i = (D' i).target := hv.extend_apply _ _
  let w' := Function.extend (Subtype.val : A → _) (fun i => (D' i).map) fun _ => D.map
  have hw' : ∀ i : A, w' i = (D' i).map := hv.extend_apply _ _
  let q := fun n => Function.extend (Subtype.val : A → _) (fun i => (D' i).shift n) 0
  have hq : ∀ n (i : A), q n i = (D' i).shift n := fun n => hv.extend_apply _ _
  let t := fun n => Function.extend (Subtype.val : A → _) (fun i => (D' i).unit n) 0
  have ht : ∀ n (i : A), t n i = (D' i).unit n := fun n => hv.extend_apply _ _
  let s := fun n => Function.extend (Subtype.val : A → _) (fun i => (D' i).factor n) 0
  have hs : ∀ n (i : A), s n i = (D' i).factor n := fun n => hv.extend_apply _ _
  have hend : IsEndDisc D.target L R V b c (fun i => D.chord (b i)) D.map :=
    ⟨b.injective, D.points, D.chord, hbr, fun _ => rfl, D.isDiscLimit.hasCylinderEnds⟩
  have hend' : ∀ i ∈ A, T'' i ∈ 𝒯 ∧ IsEndDisc (T'' i) L R V (fun j : {j // src j = i} => b' j)
      (D.chord (b i)) (fun j => e j) (w' i) := fun i hi => by
    rw [hT'' ⟨i, hi⟩, hw' ⟨i, hi⟩]
    refine ⟨(D' ⟨i, hi⟩).mem_target, ?_⟩
    have h1 := (LimitDisc.isEndDisc (hD' ⟨i, hi⟩)).comp_equiv
      (Equiv.subtypeEquivRight fun j => hsrc' i j)
    have h2 : (fun j : {j // src j = i} => b' j) = fun j => (D' ⟨i, hi⟩).point
        (Equiv.subtypeEquivRight (fun j => hsrc' i j) j) := funext fun j =>
      hb' ⟨i, hi⟩ ⟨j, (hsrc' i j).1 j.2⟩
    rwa [h2]
  have hfree : ∀ i ∉ A, ∃! j, src j = i := fun i hi => by
    obtain ⟨j, hj, -⟩ := not_not.1 hi
    exact ⟨j, (hsrc' i j).2 j.2, fun l hl => congrArg Subtype.val (hj ⟨l, (hsrc' i l).1 hl⟩)⟩
  have hchord : ∀ j, src j ∉ A → e j = D.chord (b (src j)) := fun j hj => by
    obtain ⟨l, hl, hl'⟩ := not_not.1 hj
    rw [← hl', ← hl ⟨j, (hsrc j).symm⟩]
  have hord'' : ∀ n j l, (b (src j) < b (src l) ∨ src j = src l ∧ b' j < b' l) →
      a' n j < a' n l := by
    rintro n j l (hjl | ⟨hjl, hjl'⟩)
    · rw [hsrc, hsrc] at hjl
      exact ha' n (hord _ _ hjl)
    · refine ha' n ?_
      by_cases hj : src l ∈ A
      · rw [hb' ⟨_, hj⟩ ⟨j, (hsrc' _ _).1 hjl⟩, hb' ⟨_, hj⟩ ⟨l, (hsrc' _ _).1 rfl⟩] at hjl'
        exact hord' _ _ _ hjl'
      · rw [(hfree _ hj).unique hjl rfl] at hjl'
        exact absurd hjl' (lt_irrefl _)
  have htar : ∀ i ∈ A, TendstoTarget
      (fun n => ((T (φ n)).scale (D.factor n)⁻¹).scale (s n i)⁻¹) (T'' i) := fun i hi => by
    rw [hT'' ⟨i, hi⟩]
    simpa only [hs _ ⟨i, hi⟩] using (D' ⟨i, hi⟩).isDiscLimit.tendsto_target
  obtain ⟨q', r, hq', hstar⟩ := h.exists_tendstoStar (a := a') (q := q) (t := t) (s := s)
    (fun n => ⟨h.isFamily.scale_mem _ (hu _).1 _ (inv_pos.2 (hpos n).2),
      (hu (φ n)).2.comp_affine h (hu _).1 (hpos n).1 _ (hpos n).2⟩) ⟨D.mem_target, hend⟩
    D.isDiscLimit.tendsto_target hend' htar hfree hchord hord'' D.tendstoLocallyUniformlyOn
    (fun n i hi => by
      rw [ht n ⟨i, hi⟩, hs n ⟨i, hi⟩]
      exact (D' ⟨i, hi⟩).isDiscLimit.scale_pos n)
    (fun i hi => by
      simpa only [hq _ ⟨i, hi⟩] using ((D' ⟨i, hi⟩).tendsto_shift D.isDiscLimit.tendsto_radius).1)
    (fun i hi => by
      simpa only [ht _ ⟨i, hi⟩] using ((D' ⟨i, hi⟩).tendsto_shift D.isDiscLimit.tendsto_radius).2)
    fun i hi => by
      rw [hw' ⟨i, hi⟩]
      simpa only [hq _ ⟨i, hi⟩, ht _ ⟨i, hi⟩, hs _ ⟨i, hi⟩] using
        (D' ⟨i, hi⟩).tendstoLocallyUniformlyOn
  refine ⟨{
    index := φ
    strictMono_index := hφ
    shift := D.shift
    unit := D.unit
    factor := D.factor
    pos := hpos
    target := D.target
    mem_target := D.mem_target
    tendsto_target := D.isDiscLimit.tendsto_target
    arity := D.points.card
    point := b
    strictMono_point := b.strictMono
    chord := fun i => D.chord (b i)
    map := D.map
    isEndDisc := hend
    action_lt := ?_
    source := src
    monotone_source := ?_
    broken := A
    chord_source := fun j hj => (hchord j hj).symm
    lowerPoint := b'
    lowerTarget := T''
    lower := w'
    isEndDisc_lower := hend'
    action_lt_lower := ?_
    place := q'
    size := t
    lowerFactor := s
    radius := r
    tendsto_lowerTarget := htar
    tendstoStar := hstar }⟩
  · exact fun h1 => (sum_eq_sum_of_range_eq b.injective hbr (fun _ => rfl) V.action).trans_lt
      (D.isDiscLimit.sum_action_lt h D.mem_target h1)
  · intro j l hjl
    rw [← b.le_iff_le, hsrc, hsrc]
    by_contra! h1
    exact (hord _ _ h1).not_ge hjl
  · intro i hi j hj
    exact LimitDisc.action_lt h (hD' ⟨i, hi⟩) (i := ⟨j, (hsrc' i j).1 ((hj j).2 rfl)⟩) fun l =>
      Subtype.ext ((hj l).1 ((hsrc' i l).2 l.2))

/-- A sequence of discs has a subsequence that converges to a building. -/
theorem IsSetting.exists_isBuilding (h : IsSetting 𝒯 L R V) (ha : ∀ n, StrictMono (a n))
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n)) (he : ∀ i, 0 < V.action (e i))
    (hc : 0 < V.action c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (x ρ : ℕ → ℝ) (r : ℕ → Fin k → ℝ),
      IsBuilding 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) x ρ c (fun n => a (φ n)) r e := by
  have h1 : ∀ n, ∃ e' : ℝ → ι, (∀ i, e' (a n i) = e i) ∧
      HasCylinderEnds (T n) L R V (Finset.univ.image (a n)) c e' (u n) := fun n => by
    obtain ⟨-, Z, e', hZ, he', hw⟩ := (hu n).2
    obtain rfl : Finset.univ.image (a n) = Z := Finset.coe_injective (by simpa using hZ)
    exact ⟨e', he', hw⟩
  choose e' he' hw using h1
  obtain ⟨ρ, r, hcl, -⟩ := IsCluster.of_isDisc (fun n => (hu n).1) ha he' hw
  obtain ⟨φ, hφ, hB⟩ := hcl.exists_isBuilding h hc he
  exact ⟨φ, hφ, _, _, _, hB⟩

/-- **Discs with one parameter.**  If every disc with positive ends that is no cylinder has a top of
larger degree than its other ends together, discs whose degrees differ by at most two converge to
buildings of at most two levels. -/
theorem IsSetting.nonempty_starLimit (h : IsSetting 𝒯 L R V) {deg : ι → ℤ}
    (hdeg : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
      IsEndDisc T L R V b c e w → 0 < V.action c → (∀ i, 0 < V.action (e i)) →
        (m = 1 → ∑ i, V.action (e i) < V.action c) → ∑ i, deg (e i) < deg c)
    (ha : ∀ n, StrictMono (a n)) (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (he : ∀ i, 0 < V.action (e i)) (hc : 0 < V.action c)
    (hne : k = 1 → ∑ i, V.action (e i) < V.action c) (hi : deg c ≤ ∑ i, deg (e i) + 2) :
    Nonempty (StarLimit 𝒯 L R V T a u c e) := by
  obtain ⟨φ, hφ, x, ρ, r, hB⟩ := h.exists_isBuilding ha hu he hc
  have hdeg' : IsDegree 𝒯 L R V deg univ := fun T hT Z c e w hw hc he hne _ => by
    have := hdeg T hT _ _ c _ w hw.isEndDisc hc (fun i => he _ (Z.orderEmbOfFin_mem rfl i))
      fun h1 => (sum_orderEmbOfFin Z e V.action).trans_lt (hne h1)
    rw [sum_orderEmbOfFin Z e deg] at this
    exact ⟨fun _ _ => mem_univ _, this⟩
  obtain ⟨D, hD⟩ := hB.exists_hasTwoLevels h hdeg' (mem_univ c) hc he (fun i hi hi' => by
    have hk : k = 1 := by
      rw [← Fintype.card_fin k]
      exact Fintype.card_eq_one_iff.2 ⟨i, hi⟩
    exact (hne hk).ne (sum_eq_of_forall_eq hi (congrArg V.action hi'))) hi
  exact D.nonempty_starLimit h ha hu hφ hD

/-- **Discs of a cobordism with one parameter.**  Let each disc with positive ends that is no
cylinder have all ends above or all below, and then a top of larger degree, or only its top above,
and then of at least the degree.  Discs of the last sort whose degrees differ by at most one
converge to buildings of at most two levels. -/
theorem IsSetting.nonempty_starLimit_of_levels (h : IsSetting 𝒯 L R V) {deg : ι → ℤ} {A : Set ι}
    (hdeg : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
      IsEndDisc T L R V b c e w → 0 < V.action c → (∀ i, 0 < V.action (e i)) →
        (m = 1 → ∑ i, V.action (e i) < V.action c) →
        (∀ i, e i ∈ A ↔ c ∈ A) ∧ ∑ i, deg (e i) < deg c ∨
          c ∈ A ∧ (∀ i, e i ∉ A) ∧ ∑ i, deg (e i) ≤ deg c)
    (ha : ∀ n, StrictMono (a n)) (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (he : ∀ i, 0 < V.action (e i)) (hc : 0 < V.action c) (hcA : c ∈ A) (heA : ∀ i, e i ∉ A)
    (hi : deg c ≤ ∑ i, deg (e i) + 1) :
    Nonempty (StarLimit 𝒯 L R V T a u c e) := by
  obtain ⟨φ, hφ, x, ρ, r, hB⟩ := h.exists_isBuilding ha hu he hc
  have hdeg' : IsLevelDegree 𝒯 L R V deg A := fun T hT Z c e w hw hc he hne => by
    have := hdeg T hT _ _ c _ w hw.isEndDisc hc (fun i => he _ (Z.orderEmbOfFin_mem rfl i))
      fun h1 => (sum_orderEmbOfFin Z e V.action).trans_lt (hne h1)
    rw [sum_orderEmbOfFin Z e deg] at this
    have hZ : ∀ P : ι → Prop, (∀ i, P (e (Z.orderEmbOfFin rfl i))) → ∀ a ∈ Z, P (e a) :=
      fun P hP a ha => by
        obtain ⟨i, rfl⟩ : a ∈ range (Z.orderEmbOfFin rfl) :=
          (Z.range_orderEmbOfFin rfl).symm ▸ ha
        exact hP i
    exact this.imp (And.imp_left (hZ fun i => i ∈ A ↔ c ∈ A))
      (And.imp_right (And.imp_left (hZ fun i => i ∉ A)))
  obtain ⟨D, hD⟩ := hB.exists_hasTwoLevels_of_isLevelDegree h hdeg' hcA heA hc he hi
  exact D.nonempty_starLimit h ha hu hφ hD

end KnotContact.Compactness
