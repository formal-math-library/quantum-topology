/-
Complements of boxes in strips of tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreeTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Energy

/-!
# Boxes in strips of tori

Terms in a strip of tori vanish far from an axis and its translates.  A connected open set which
contains the strip stays connected without the points near these axes at the times in a compact
interval.

## Main definition

* `FurtherProofs.PropertyP.TorusStrip.beam Φ J`: the points near the translates of the axis.

## Main results

* `FurtherProofs.PropertyP.TorusStrip.isCompact_beam`: these points form a compact set.
* `FurtherProofs.PropertyP.TorusStrip.isPreconnected_diff_beam`: the complement is connected.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A half space stays connected without the points of a proper cylinder at the heights in an
interval. -/
theorem isPreconnected_halfSpace_diff {n : ℕ} {B : Set (Fin (n + 1) → ℝ)}
    (hB : ∀ p ∈ B, ∀ t, Function.update p 0 t ∈ B) {c : Fin (n + 1) → ℝ} (hc : c ∉ B) {T a b : ℝ}
    (ha : T < a) : IsPreconnected {p : Fin (n + 1) → ℝ | T < p 0 ∧ ¬(p 0 ∈ Icc a b ∧ p ∈ B)} := by
  have hcont (y : Fin (n + 1) → ℝ) : Continuous fun t : ℝ => Function.update y 0 t :=
    continuous_const.update 0 continuous_id
  have hline (y : Fin (n + 1) → ℝ) : IsPreconnected ((fun t => Function.update y 0 t) '' Ioi T) :=
    isPreconnected_Ioi.image _ (hcont y).continuousOn
  have hline1 : ∀ y ∉ B, (fun t => Function.update y 0 t) '' Ioi T ⊆
      {p : Fin (n + 1) → ℝ | T < p 0 ∧ ¬(p 0 ∈ Icc a b ∧ p ∈ B)} := by
    rintro y hy _ ⟨t, ht, rfl⟩
    refine ⟨by simpa using ht, fun h => hy ?_⟩
    simpa using hB _ h.2 (y 0)
  have h0 : ∀ d : ℝ, Convex ℝ {p : Fin (n + 1) → ℝ | d < p 0} := fun d =>
    convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear d
  have h1 : Convex ℝ {p : Fin (n + 1) → ℝ | p 0 < a} :=
    convex_halfSpace_lt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear a
  set d := max T b
  have hup : {p : Fin (n + 1) → ℝ | d < p 0} ⊆
      {p : Fin (n + 1) → ℝ | T < p 0 ∧ ¬(p 0 ∈ Icc a b ∧ p ∈ B)} := fun p hp =>
    ⟨(le_max_left T b).trans_lt hp,
      fun h => (((le_max_right T b).trans_lt hp).trans_le h.1.2).false⟩
  have hdown : {p : Fin (n + 1) → ℝ | T < p 0} ∩ {p | p 0 < a} ⊆
      {p : Fin (n + 1) → ℝ | T < p 0 ∧ ¬(p 0 ∈ Icc a b ∧ p ∈ B)} := fun p hp =>
    ⟨hp.1, fun h => (hp.2.trans_le h.1.1).false⟩
  have hd1 : T < d + 1 := (le_max_left T b).trans_lt (lt_add_one d)
  have hd2 (y : Fin (n + 1) → ℝ) : d < Function.update y 0 (d + 1) 0 := by simp
  refine isPreconnected_of_forall (Function.update c 0 (d + 1)) fun x hx => ?_
  by_cases hxB : x ∈ B
  · by_cases hxa : x 0 < a
    · refine ⟨_, union_subset hdown (hline1 c hc), .inr ⟨_, hd1, rfl⟩, .inl ⟨hx.1, hxa⟩,
        ((h0 T).inter h1).isPreconnected.union (Function.update c 0 ((T + a) / 2)) ?_
          ⟨_, ?_, rfl⟩ (hline c)⟩
      · constructor <;> simp <;> linarith
      · simp only [mem_Ioi]
        linarith
    · exact ⟨_, hup, hd2 c, max_lt hx.1 (not_le.1 fun h => hx.2 ⟨⟨not_lt.1 hxa, h⟩, hxB⟩),
        (h0 d).isPreconnected⟩
  · exact ⟨_, union_subset (hline1 x hxB) hup, .inr (hd2 c), .inl ⟨x 0, hx.1, by simp⟩,
      (hline x).union (Function.update x 0 (d + 1)) ⟨_, hd1, rfl⟩ (hd2 x) (h0 d).isPreconnected⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace TorusStrip

variable (Φ : TorusStrip e G) {J : Set ℝ} {p : Fin 4 → ℝ}

/-- The points of the strip with a translate within a box round the axis, at the times in `J`. -/
def beam (J : Set ℝ) : Set M :=
  {x | ∃ (g : G) (p : Fin 4 → ℝ), 0 < p 0 ∧ p 0 ∈ J ∧ |p 1| ≤ 1 ∧ |p 2| ≤ 1 / 8 ∧ |p 3| ≤ 1 / 8 ∧
    g • x = Φ.coord p}

/-- The group acts by the translations by integers. -/
theorem exists_coord_add (m n : ℤ) : ∃ g : G, ∀ p : Fin 4 → ℝ, 0 < p 0 →
    Φ.coord (p + Pi.single 2 (m : ℝ) + Pi.single 3 (n : ℝ)) = g • Φ.coord p := by
  have h1 : ∀ n : ℤ, ∃ g : G, ∀ p : Fin 4 → ℝ, 0 < p 0 →
      Φ.coord (p + Pi.single 2 (n : ℝ)) = g • Φ.coord p := fun n => by
    induction n with
    | zero => exact ⟨1, fun p _ => by simp⟩
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨Φ.first * g, fun p hp => ?_⟩
      rw [mul_smul, ← hg p hp, ← Φ.coord_add_first (by simpa), add_assoc, ← Pi.single_add]
      simp
    | pred n ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨Φ.first⁻¹ * g, fun p hp => ?_⟩
      rw [mul_smul, eq_inv_smul_iff, ← hg p hp, ← Φ.coord_add_first (by simpa), add_assoc,
        ← Pi.single_add]
      simp
  have h2 : ∀ n : ℤ, ∃ g : G, ∀ p : Fin 4 → ℝ, 0 < p 0 →
      Φ.coord (p + Pi.single 3 (n : ℝ)) = g • Φ.coord p := fun n => by
    induction n with
    | zero => exact ⟨1, fun p _ => by simp⟩
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨Φ.second * g, fun p hp => ?_⟩
      rw [mul_smul, ← hg p hp, ← Φ.coord_add_second (by simpa), add_assoc, ← Pi.single_add]
      simp
    | pred n ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨Φ.second⁻¹ * g, fun p hp => ?_⟩
      rw [mul_smul, eq_inv_smul_iff, ← hg p hp, ← Φ.coord_add_second (by simpa), add_assoc,
        ← Pi.single_add]
      simp
  obtain ⟨g, hg⟩ := h1 m
  obtain ⟨k, hk⟩ := h2 n
  exact ⟨k * g, fun p hp => by rw [hk _ (by simpa), hg p hp, mul_smul]⟩

/-- The points near the translates of the axis in coordinates. -/
theorem coord_mem_beam (hp : 0 < p 0) : Φ.coord p ∈ Φ.beam J ↔
    p 0 ∈ J ∧ |p 1| ≤ 1 ∧ ∃ m n : ℤ, |p 2 + m| ≤ 1 / 8 ∧ |p 3 + n| ≤ 1 / 8 := by
  constructor
  · rintro ⟨g, p', h0, hJ, h1, h2, h3, h⟩
    obtain ⟨m, n, hg⟩ := Φ.exists_smul_eq g
    rw [hg p hp] at h
    obtain ⟨m', n', rfl⟩ := Φ.exists_eq_add (by simpa) h0 h.symm
    refine ⟨by simpa using hJ, by simpa using h1, m + m', n + n', ?_, ?_⟩
    · simpa [add_assoc] using h2
    · simpa [add_assoc] using h3
  · rintro ⟨hJ, h1, m, n, h2, h3⟩
    obtain ⟨g, hg⟩ := Φ.exists_coord_add m n
    exact ⟨g, _, by simpa using hp, by simpa using hJ, by simpa using h1, by simpa using h2,
      by simpa using h3, (hg p hp).symm⟩

/-- The points near the translates of the axis at the times in a compact interval form a compact
set. -/
theorem isCompact_beam [Finite G] {a b : ℝ} (ha : 0 < a) : IsCompact (Φ.beam (Icc a b)) := by
  choose m n h using Φ.exists_smul_eq
  set K : Set (Fin 4 → ℝ) := univ.pi ![Icc a b, Icc (-1) 1, Icc (-1 / 8) (1 / 8),
    Icc (-1 / 8) (1 / 8)] with hK
  have hKc : IsCompact K := isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have h0 : ∀ p ∈ K, 0 < p 0 := fun p hp => ha.trans_le (hp 0 (mem_univ _)).1
  have h1 : IsCompact (⋃ g : G, Φ.coord '' ((fun p => p + Pi.single 2 (m g : ℝ) +
      Pi.single 3 (n g : ℝ)) '' K)) := isCompact_iUnion fun g =>
    (hKc.image (by fun_prop)).image_of_continuousOn (Φ.contMDiffOn_coord.continuousOn.mono (by
      rintro _ ⟨p, hp, rfl⟩
      simpa using h0 p hp))
  convert h1 using 1
  ext x
  simp only [mem_iUnion, image_image]
  constructor
  · rintro ⟨g, p, hp, hpJ, hp1, hp2, hp3, hx⟩
    refine ⟨g⁻¹, p, fun i _ => ?_, ?_⟩
    · fin_cases i
      · exact hpJ
      · exact abs_le.1 hp1
      · simpa [neg_div] using abs_le.1 hp2
      · simpa [neg_div] using abs_le.1 hp3
    · show Φ.coord _ = x
      rw [← h _ p hp, ← hx, inv_smul_smul]
  · rintro ⟨g, p, hp, rfl⟩
    refine ⟨g⁻¹, p, h0 p hp, hp 0 (mem_univ _), abs_le.2 (hp 1 (mem_univ _)), abs_le.2 ?_,
      abs_le.2 ?_, ?_⟩
    · simpa [neg_div] using hp 2 (mem_univ _)
    · simpa [neg_div] using hp 3 (mem_univ _)
    · exact inv_smul_eq_iff.2 (h g p (h0 p hp)).symm

/-- **A connected open set which contains the strip stays connected** without the points near the
translates of the axis at the times in a compact interval. -/
theorem isPreconnected_diff_beam [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] [Finite G] (he : IsLocalFrameOn I E ∞ e univ)
    {W : Set M} (hW : IsOpen W) (hWc : IsPreconnected W) {T a b : ℝ} (hT : 0 ≤ T)
    (hΦW : ∀ p : Fin 4 → ℝ, T < p 0 → Φ.coord p ∈ W) (ha : T < a) :
    IsPreconnected (W \ Φ.beam (Icc a b)) := by
  have h0 : ∀ p ∈ {p : Fin 4 → ℝ | T < p 0}, 0 < p 0 := fun p hp => hT.trans_lt hp
  refine IsPreconnected.diff_of_subset hWc hW (Ω := Φ.coord '' {p | T < p 0})
    (Φ.isOpen_image_coord he (isOpen_lt continuous_const (continuous_apply 0)) h0)
    (Φ.isCompact_beam (hT.trans_lt ha)).isClosed ?_ ?_ ?_
  · rintro x ⟨g, p, hp, hpJ, -, -, -, h⟩
    obtain ⟨m, n, hg⟩ := Φ.exists_smul_eq g⁻¹
    refine ⟨_, ?_, ((hg p hp).symm.trans (by rw [← h, inv_smul_smul]))⟩
    simpa using ha.trans_le hpJ.1
  · have h1 := (isPreconnected_halfSpace_diff (T := T) (a := a) (b := b)
      (B := {p : Fin 4 → ℝ | |p 1| ≤ 1 ∧ ∃ m n : ℤ, |p 2 + m| ≤ 1 / 8 ∧ |p 3 + n| ≤ 1 / 8})
      (fun p hp t => by simpa using hp) (c := ![0, 2, 0, 0]) (fun h => by
        have h1 : |(2 : ℝ)| ≤ 1 := h.1
        norm_num at h1) ha).image _ (Φ.contMDiffOn_coord.continuousOn.mono fun p hp => h0 p hp.1)
    convert h1 using 1
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      exact ⟨p, ⟨hp, fun h => hx ((Φ.coord_mem_beam (h0 p hp)).2 ⟨h.1, h.2.1, h.2.2⟩)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun h => hpB (by
        have h2 := (Φ.coord_mem_beam (h0 p hp)).1 h
        exact ⟨h2.1, h2.2.1, h2.2.2⟩)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hΦW p hp

end TorusStrip

end FurtherProofs.PropertyP
