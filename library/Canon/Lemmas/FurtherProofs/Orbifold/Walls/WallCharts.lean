/-
Charts near the walls of the part between two links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallTerms

/-!
# Charts near the walls between two links

The part between two links of a cube has a metric and a time for given times of the changes.  Near
a wall it is a piece of the cylinder over the slice with this time, if the changes before the wall
come long before those after it.

## Main definition

* `FurtherProofs.Orbifold.Passage.IsWallChart p Q θ s e`: charts near the wall of the link `s`.

## Main results

* `FurtherProofs.Orbifold.IsClockCube.exists_isWallChart`: each time between the changes before
  a link and those after it lies in a chart.
* `FurtherProofs.Orbifold.IsClockCube.wallSlice_components_inv`: the slices of connections near
  the walls do not depend on the metric.
-/

open scoped Manifold Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube
open InstantonKnot (Slab)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin 6) → FloerSlice} {B : Set (Fin n → Fin 6)}
  {K : ∀ v : B, Wall F (S v).datum r} {v s u : B} {t : M → ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
  {q : (Fin n → Fin 6) → M → ℝ} {L : Slab r}

/-- **A chart near a wall** in the part between two links: a piece of the cylinder with the time
`θ`, for the metric `Q`. -/
structure Passage.IsWallChart (p : Passage (K v) (K u)) (Q : p.frame.Stretch) (θ : M → ℝ) (s : B)
    (e : OpenPartialHomeomorph (ℝ × (S s).Space) p.part) : Prop where
  isIdentification : (S s).bundle.cylinder.toMetricBundle.IsIdentification
    (p.bundle.stretch Q).toMetricBundle e
  abs_place_lt {x : p.part} : x ∈ e.target → |(K s).place x| < r + 4
  symm_eq {x : p.part} : x ∈ e.target → e.symm x = (θ x, ((K s).map.symm x).2)
  lt {x y : p.part} : x ∈ e.target → y ∈ e.target → (K s).place x < (K s).place y → θ x < θ y

/-- The time may begin earlier or later. -/
theorem Passage.IsWallChart.translate {p : Passage (K v) (K u)} {Q : p.frame.Stretch} {θ θ' : M → ℝ}
    {e : OpenPartialHomeomorph (ℝ × (S s).Space) p.part} (h : p.IsWallChart Q θ s e) {c : ℝ}
    (hθ : ∀ x ∈ e.target, θ' x = θ x - c) :
    p.IsWallChart Q θ' s ((InstantonKnot.translate _ c).trans e) where
  isIdentification := ((S s).bundle.toMetricBundle.isIdentification_translate c).trans
    h.isIdentification
  abs_place_lt hx := h.abs_place_lt hx.1
  symm_eq {x} hx := by
    have h1 : ((InstantonKnot.translate _ c).trans e).symm x =
        ((e.symm x).1 + -c, (e.symm x).2) := rfl
    rw [h1, h.symm_eq hx.1, hθ x hx.1, sub_eq_add_neg]
  lt hx hy hxy := by
    rw [hθ _ hx.1, hθ _ hy.1]
    exact sub_lt_sub_right (h.lt hx.1 hy.1 hxy) c

section Piece

variable {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}

omit [T2Space M] in
/-- The points of the slice are those of the wall. -/
private theorem WallPart.snd_symm_eq (X : WallPart w ε) (k : κ) (hr : 0 ≤ r) {x : X.part}
    (hx : x ∈ (X.ends.endAt k).map.target) :
    ((X.ends.endAt k).map.symm x).2 = ((w k).map.symm x).2 := by
  obtain ⟨a, ha, y, rfl⟩ := X.isPiece.exists_map_eq k hr ((X.isPiece.mem_target_iff k hr).1 hx)
  rw [(X.ends.endAt k).map.left_inv (((X.ends.endAt k).mem_source_map _).2 (by
    rwa [← mul_assoc, X.ends.sign_mul_self, one_mul])), X.isPiece.coe_map_sign_mul k ha,
    (w k).map.left_inv ((w k).sign_mul_mem_source hr (X.ends.sign_mul_self k) ha y)]

end Piece

/-- The cylinder of a wall is a chart with the place as time. -/
private theorem Passage.isWallChart_place {p : Passage (K v) (K u)} {Q : p.frame.Stretch}
    {j : OpenPartialHomeomorph (ℝ × (S s).Space) p.part}
    (hj : (S s).bundle.cylinder.toMetricBundle.IsIdentification
      (p.bundle.stretch Q).toMetricBundle j) (hjs : j.source ⊆ (K s).map.source)
    (hjc : ∀ z ∈ j.source, (j z : M) = (K s).map z) : p.IsWallChart Q (K s).place s j := by
  have h1 {x : p.part} (hx : x ∈ j.target) : (K s).map.symm x = j.symm x := by
    have h1 := j.map_target hx
    nth_rewrite 1 [← j.right_inv hx]
    rw [hjc _ h1, (K s).map.left_inv (hjs h1)]
  have h2 {x : p.part} (hx : x ∈ j.target) : (K s).place x = (j.symm x).1 := by
    have h1 := j.map_target hx
    nth_rewrite 1 [← j.right_inv hx]
    rw [hjc _ h1, (K s).place_map (hjs h1)]
  refine ⟨hj, fun hx => ?_, fun hx => ?_, fun _ _ => id⟩
  · rw [h2 hx]
    exact abs_lt.2 ((K s).source_eq.subset (hjs (j.map_target hx))).1
  · rw [h1 hx, h2 hx]

namespace IsClockCube

variable (h : IsClockCube t g q K) (hr : 0 < r) (hf : L.IsNeckClock g f) (huv : u < v)
  {p : Passage (K v) (K u)} {l : Times (changes v.1 u.1)} {Q : p.frame.Stretch}
  (hQ : p.HasClock t (cubeClock t f q v u l) Q) {t₀ : ℝ}
include h hr hf huv hQ

/-- **The first end** is a chart. -/
private theorem exists_isWallChart_inl (ht : t₀ < -(9 / 8)) :
    ∃ e, p.IsWallChart Q (passageTime t g f q r v u l) v e ∧ ∀ y, (t₀, y) ∈ e.source := by
  obtain ⟨e, he, hes, hei⟩ := h.exists_isIdentification_inl hr.le huv hf hQ
  have h1 {x : p.part} (hx : x ∈ e.target) : -(r + 3) < q v x ∧ q v x < r + 3 := by
    have h2 : -(r + 3) < -1 * (K v).place x :=
      (p.isPiece.mem_target_iff (.inl ()) hr.le).1 (he ▸ hx)
    rw [h.place_eq] at h2
    constructor <;> linarith [((h.mem_part_iff p).1 x.2).1]
  refine ⟨e, ⟨hei, fun hx => ?_, fun {x} hx => (hes _ hx).trans (Prod.ext rfl
    (p.snd_symm_eq (.inl ()) hr.le (he ▸ hx))), fun hx hy hxy => ?_⟩, fun y => ?_⟩
  · rw [h.place_eq]
    exact abs_lt.2 ⟨by linarith [(h1 hx).1], by linarith [(h1 hx).2]⟩
  · rw [h.place_eq] at hxy
    exact h.passageTime_lt_left hr.le hf huv (h1 hx).1 hxy (h1 hy).2
  · have h2 : (t₀ + 9 / 8, y) ∈ (p.ends.endAt (.inl ())).map.source :=
      ((p.ends.endAt (.inl ())).mem_source_map _).2 (show 0 < -1 * (t₀ + 9 / 8) by linarith)
    have h3 := he.symm.subset ((p.ends.endAt (.inl ())).map.map_source h2)
    have h4 := e.map_target h3
    rw [hes _ h3, h.passageTime_inl p hr.le hf huv (show t₀ + 9 / 8 < 0 by linarith),
      (p.ends.endAt (.inl ())).map.left_inv h2, add_sub_cancel_right] at h4
    exact h4

/-- **The last end** is a chart. -/
private theorem exists_isWallChart_inr (ht : 17 / 8 + (softMax (changes v.1 u.1) l.1 +
      softMax (changes v.1 u.1) (-l.1)) < t₀) :
    ∃ e, p.IsWallChart Q (passageTime t g f q r v u l) u e ∧ ∀ y, (t₀, y) ∈ e.source := by
  obtain ⟨e, he, hes, hei⟩ := h.exists_isIdentification_inr hr.le huv hf hQ
  have h1 {x : p.part} (hx : x ∈ e.target) : -(r + 3) < q u x ∧ q u x < r + 3 := by
    have h2 : -(r + 3) < 1 * (K u).place x :=
      (p.isPiece.mem_target_iff (.inr ()) hr.le).1 (he ▸ hx)
    rw [h.place_eq, one_mul] at h2
    exact ⟨h2, ((h.mem_part_iff p).1 x.2).2⟩
  refine ⟨e, ⟨hei, fun hx => ?_, fun {x} hx => (hes _ hx).trans (Prod.ext rfl
    (p.snd_symm_eq (.inr ()) hr.le (he ▸ hx))), fun hx hy hxy => ?_⟩, fun y => ?_⟩
  · rw [h.place_eq]
    exact abs_lt.2 ⟨by linarith [(h1 hx).1], by linarith [(h1 hx).2]⟩
  · rw [h.place_eq] at hxy
    exact h.passageTime_lt_right hr.le hf huv (h1 hx).1 hxy (h1 hy).2
  · rw [← sum_cutLength_Ioo (h.le_one v.2) huv] at ht
    generalize hc : ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1 = c
      at ht
    have h2 : (t₀ - (17 / 8 + c), y) ∈ (p.ends.endAt (.inr ())).map.source :=
      ((p.ends.endAt (.inr ())).mem_source_map _).2 (show 0 < 1 * (t₀ - (17 / 8 + c)) by linarith)
    have h3 := he.symm.subset ((p.ends.endAt (.inr ())).map.map_source h2)
    have h4 := e.map_target h3
    rw [hes _ h3, h.passageTime_inr p hr.le hf huv (show 0 < t₀ - (17 / 8 + c) by linarith), hc,
      (p.ends.endAt (.inr ())).map.left_inv h2, add_assoc, sub_add_cancel] at h4
    exact h4

/-- **The neighbourhood of the first wall** is a chart. -/
private theorem exists_isWallChart_left (ht : t₀ ∈ Icc (-(9 / 8)) (-(1 / 4))) :
    ∃ e, p.IsWallChart Q (passageTime t g f q r v u l) v e ∧ ∀ y, (t₀, y) ∈ e.source := by
  obtain ⟨j, hj, hjs, hjc⟩ := p.toWallPart.exists_isIdentification (k := K v) (G := Q)
    fun x hx => .inr ⟨.inl (), hx, rfl, h.toFun_eq_one_of_mem_core hr.le hf hQ (.inl hx)⟩
  have h1 := Passage.isWallChart_place hj (fun z hz => (hjs.subset hz).1) hjc
  refine ⟨_, h1.translate (c := r + 33 / 8) fun x hx => ?_, fun y => ⟨mem_univ _, ?_⟩⟩
  · have h2 : -1 * (K v).place ((K v).map (j.symm x)) < r + 1 :=
      (hjs.subset (j.map_target hx)).2 (.inl ())
    have h3 := (abs_lt.1 (h1.abs_place_lt hx)).2
    rw [← hjc _ (j.map_target hx), j.right_inv hx] at h2
    rw [h.place_eq] at h2 h3 ⊢
    exact h.passageTime_eq_left hr.le hf huv ⟨by linarith, h3.le⟩
  · have h2 : (t₀ + (r + 33 / 8), y) ∈ (K v).map.source :=
      (K v).source_eq.superset ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩
    refine hjs.superset ⟨h2, Sum.rec (fun _ => ?_) fun _ => ?_⟩
    · show -1 * (K v).place ((K v).map (t₀ + (r + 33 / 8), y)) < r + 1
      rw [(K v).place_map h2]
      linarith [ht.1]
    · show 1 * (K u).place ((K v).map (t₀ + (r + 33 / 8), y)) < r + 1
      rw [h.place_eq]
      linarith [h.lt_of_mem_core hr.le huv ((K v).target_subset ((K v).map.map_source h2))]

/-- **The neighbourhood of the last wall** is a chart. -/
private theorem exists_isWallChart_right (ht : t₀ - (softMax (changes v.1 u.1) l.1 +
      softMax (changes v.1 u.1) (-l.1)) ∈ Icc (5 / 4) (17 / 8)) :
    ∃ e, p.IsWallChart Q (passageTime t g f q r v u l) u e ∧ ∀ y, (t₀, y) ∈ e.source := by
  obtain ⟨j, hj, hjs, hjc⟩ := p.toWallPart.exists_isIdentification (k := K u) (G := Q)
    fun x hx => .inr ⟨.inr (), hx, rfl, h.toFun_eq_one_of_mem_core hr.le hf hQ (.inr hx)⟩
  have h1 := Passage.isWallChart_place hj (fun z hz => (hjs.subset hz).1) hjc
  rw [← sum_cutLength_Ioo (h.le_one v.2) huv] at ht
  refine ⟨_, h1.translate (c := -(r + 41 / 8 + ∑ w ∈ Finset.Ioo u.1 v.1,
    cutLength (changes v.1 w) (changes w u.1) l.1)) fun x hx => ?_, fun y => ⟨mem_univ _, ?_⟩⟩
  · have h2 : 1 * (K u).place ((K u).map (j.symm x)) < r + 1 :=
      (hjs.subset (j.map_target hx)).2 (.inr ())
    have h3 := (abs_lt.1 (h1.abs_place_lt hx)).1
    rw [← hjc _ (j.map_target hx), j.right_inv hx] at h2
    rw [h.place_eq] at h2 h3 ⊢
    rw [h.passageTime_eq_right hr.le hf huv ⟨h3.le, by linarith⟩]
    ring
  · generalize ∑ w ∈ Finset.Ioo u.1 v.1, cutLength (changes v.1 w) (changes w u.1) l.1 = c at ht ⊢
    have h2 : (t₀ + -(r + 41 / 8 + c), y) ∈ (K u).map.source :=
      (K u).source_eq.superset ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩
    refine hjs.superset ⟨h2, Sum.rec (fun _ => ?_) fun _ => ?_⟩
    · show -1 * (K v).place ((K u).map (t₀ + -(r + 41 / 8 + c), y)) < r + 1
      rw [h.place_eq]
      linarith [h.lt_of_mem_core_left hr.le huv ((K u).target_subset ((K u).map.map_source h2))]
    · show 1 * (K u).place ((K u).map (t₀ + -(r + 41 / 8 + c), y)) < r + 1
      rw [(K u).place_map h2]
      linarith [ht.2]

omit huv in
/-- **The neighbourhood of a wall in between** is a chart, if its neck is long. -/
private theorem exists_isWallChart_of_gap (h₁ : u < s) (h₂ : s < v) {a : ℝ} (ha : 0 ≤ a)
    (hl : gap (changes v.1 s.1) (changes s.1 u.1) l.1 = 4 * (r + 5) + a)
    (ht : softMax (changes v.1 s.1) l.1 + 5 / 4 ≤ t₀ - softMax (changes v.1 u.1) (-l.1))
    (ht' : t₀ - softMax (changes v.1 u.1) (-l.1) + 1 / 4 ≤ -softMax (changes s.1 u.1) (-l.1)) :
    ∃ e, p.IsWallChart Q (passageTime t g f q r v u l) s e ∧ ∀ y, (t₀, y) ∈ e.source := by
  obtain ⟨G, hG, hQG⟩ := hQ
  have hcore {x : M} (hx : |q s x| < r + 4) : x ∈ (K s).core := by
    rw [h.core_eq]
    exact hx.le.trans (by linarith)
  have hclock {x : M} (hx : |q s x| < r + 4) :
      passageTime t g f q r v u l x = cubeClock t f q v u l x :=
    h.passageTime_eq_cubeClock hr.le (h.lt_of_mem_core_left hr.le h₂ (hcore hx)).le
      (h.lt_of_mem_core hr.le h₁ (hcore hx)).le
  have hflow {x : M} (hx : |q s x| < r + 4) := h.passageTime_eq_flow hf h₁ h₂ ha hl hx.le
  have hlt {x y : M} (hx : |q s x| < r + 4) (hy : |q s y| < r + 4) (hxy : q s x < q s y) :
      passageTime t g f q r v u l x < passageTime t g f q r v u l y := by
    have h3 : StrictMono (L.flow (2 * (r + 5) + 3 / 4 + a)) := (L.left _).strictMono
    linarith [hflow hx, hflow hy, h3 (add_lt_add_left hxy r)]
  -- the cylinder with the time of the wall
  let c := (InstantonKnot.translate (S s).Space (-(r + 4 + 9 / 8))).trans (K s).map
  have hc : (S s).bundle.cylinder.toMetricBundle.IsIdentification
      (F.stretch (K s).metric).toMetricBundle c :=
    ((S s).bundle.toMetricBundle.isIdentification_translate _).trans (K s).isIdentification
  have hcq {z} (hz : z ∈ c.source) : q s (c z) = z.1 - (r + 4 + 9 / 8) := by
    rw [← h.place_eq]
    exact (K s).place_map hz.2
  have hU : IsOpen {x : M | |q s x| < r + 4} :=
    isOpen_lt (h.isSmoothFunction_place s.2).continuous.abs continuous_const
  have hrel := (h.isClock s).relative (G' := G) (θ' := cubeClock t f q v u l)
    ⟨fun _ => hG.toFun_eq (mem_univ _), fun _ => hG.eq_or_pos (mem_univ _)⟩
  obtain ⟨e, he, hes, hei⟩ := MetricFrame.IsClock.exists_isIdentification
    (T := T.stretch (K s).metric) (U := {x | |q s x| < r + 4}) (P := (S s).bundle.toMetricBundle)
    ⟨fun {x} (hx : |q s x| < r + 4) => hrel.toFun_eq (show |q s x| ≤ r + 5 by linarith),
      fun {x} (hx : |q s x| < r + 4) => hrel.eq_or_pos (show |q s x| ≤ r + 5 by linarith)⟩ hU
    ((h.contMDiff_cubeClock hf).comp (contMDiff_const.prodMk contMDiff_id)) hc
    (fun z hz => by
      have h3 : |q s (c z)| < r + 4 := by
        rw [hcq hz]
        exact abs_lt.2 ((K s).source_eq.subset hz.2).1
      rw [h.isWallClock.add_eq h3.le, hcq hz, sub_add_cancel])
    (fun x hx => ⟨(K s).mem_target_iff.2 (by rwa [h.place_eq]), mem_univ _⟩)
    fun a b y ha hb (hxa : |q s _| < r + 4) (hxb : |q s _| < r + 4) hab => by
      rw [← hclock hxa, ← hclock hxb]
      exact hlt hxa hxb (by rw [hcq ha, hcq hb]; exact sub_lt_sub_right hab _)
  -- the part near the wall
  have hvu {x : M} (hx : |q s x| < r + 4) :
      r + 4 + 1 / 20 < q v x ∧ q u x < -(r + 4 + 1 / 20) :=
    ⟨h.lt_of_mem_core_left hr.le h₂ (hcore hx), h.lt_of_mem_core hr.le h₁ (hcore hx)⟩
  obtain ⟨j, hjs, hjc, hj⟩ := p.isPiece.exists_isIdentification_stretch (G := G) (G₁ := Q) hU
    (fun x hx => Sum.rec
      (fun _ => by
        show -1 * (K v).place x < r + 1
        rw [h.place_eq]
        linarith [(hvu hx).1])
      fun _ => by
        show 1 * (K u).place x < r + 1
        rw [h.place_eq]
        linarith [(hvu hx).2])
    (fun x hx => Sum.rec
      (fun _ hxv => (disjoint_left.1 (h.areApart h₂).disjoint_core hxv (hcore hx)).elim)
      fun _ hxu => (disjoint_left.1 (h.areApart h₁).disjoint_core (hcore hx) hxu).elim)
    fun x _ _ => (hQG x).symm
  have h3 {x : p.part} (hx : x ∈ (e.trans ((OpenPartialHomeomorph.refl M).trans j)).target) :
      |q s x| < r + 4 ∧ j.symm x = x := by
    have h3 := j.map_target hx.1.1
    rw [hjs] at h3
    have h4 := hjc _ h3
    rw [j.right_inv hx.1.1] at h4
    exact ⟨h4 ▸ h3, h4.symm⟩
  refine ⟨_, ⟨hei.trans ((F.toMetricBundle.isIdentification_relative (K s).metric G).trans hj),
    fun hx => ?_, fun {x} hx => ?_, fun hx hy hxy => ?_⟩, fun y => ?_⟩
  · rw [h.place_eq]
    exact (h3 hx).1
  · have h4 : (e.trans ((OpenPartialHomeomorph.refl M).trans j)).symm x = e.symm (j.symm x) := rfl
    rw [h4, (h3 hx).2, hes _ (h3 hx).1, hclock (h3 hx).1]
    rfl
  · rw [h.place_eq] at hxy
    exact hlt (h3 hx).1 (h3 hy).1 hxy
  · rw [gap] at hl
    have h4 : 0 ≤ 2 * (r + 5) + 3 / 4 + a := by linarith
    obtain ⟨z, hz, hzt⟩ := intermediate_value_Ioo (show -(r + 4) ≤ r + 4 by linarith)
      (((L.left (2 * (r + 5) + 3 / 4 + a)).contDiff_toFun.continuous.comp
        (continuous_add_const r)).continuousOn)
      (show t₀ - softMax (changes v.1 u.1) (-l.1) - (softMax (changes v.1 s.1) l.1 + 41 / 8) ∈
        Ioo (L.flow _ (-(r + 4) + r)) (L.flow _ (r + 4 + r)) by
          rw [L.flow_of_le (by linarith [L.nonneg]), L.flow_of_ge h4 (by linarith [L.le])]
          constructor <;> linarith)
    have h5 : (z, y) ∈ (K s).map.source := (K s).source_eq.superset ⟨hz, mem_univ _⟩
    have h6 : q s ((K s).map (z, y)) = z := by
      rw [← h.place_eq]
      exact (K s).place_map h5
    have h7 : |q s ((K s).map (z, y))| < r + 4 := by
      rw [h6]
      exact abs_lt.2 hz
    have h8 : e.symm ((K s).map (z, y)) = (t₀, y) := by
      rw [hes _ h7, ← hclock h7]
      refine Prod.ext ?_ (Prod.ext_iff.1 ((K s).map.left_inv h5)).2
      have h9 := hflow h7
      rw [h6] at h9
      have h10 : L.flow (2 * (r + 5) + 3 / 4 + a) (z + r) = _ := hzt
      show passageTime t g f q r v u l _ = t₀
      linarith
    have h9 : (K s).map (z, y) ∈ e.target := he ▸ h7
    rw [← h8]
    refine ⟨e.map_target h9, mem_univ _, ?_⟩
    show e (e.symm _) ∈ j.source
    rw [e.right_inv h9, hjs]
    exact h7

/-- **Charts near the walls**: if it is not too early or too late, the slice at the time `t₀` lies
in a chart. -/
theorem exists_isWallChart (hu : u ≤ s) (hv : s ≤ v)
    (hl : u < s → s < v → 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1)
    (ht : s < v → softMax (changes v.1 s.1) l.1 + 5 / 4 ≤ t₀)
    (ht' : u < s → t₀ + 1 / 4 ≤ -softMax (changes s.1 u.1) (-l.1)) :
    ∃ e, p.IsWallChart Q (fun x => passageTime t g f q r v u l x -
      softMax (changes v.1 u.1) (-l.1)) s e ∧ ∀ y, (t₀, y) ∈ e.source := by
  have h1 : ∃ e, p.IsWallChart Q (passageTime t g f q r v u l) s e ∧
      ∀ y, (t₀ + softMax (changes v.1 u.1) (-l.1), y) ∈ e.source := by
    rcases hv.eq_or_lt with rfl | hv
    · have h1 := ht' huv
      rcases lt_or_ge (t₀ + softMax (changes s.1 u.1) (-l.1)) (-(9 / 8)) with h2 | h2
      · exact h.exists_isWallChart_inl hr hf huv hQ h2
      · exact h.exists_isWallChart_left hr hf huv hQ ⟨h2, by linarith⟩
    rcases hu.eq_or_lt with rfl | hu
    · have h1 := ht huv
      rcases lt_or_ge (17 / 8 + (softMax (changes v.1 u.1) l.1 + softMax (changes v.1 u.1) (-l.1)))
        (t₀ + softMax (changes v.1 u.1) (-l.1)) with h2 | h2
      · exact h.exists_isWallChart_inr hr hf huv hQ h2
      · exact h.exists_isWallChart_right hr hf huv hQ ⟨by linarith, by linarith⟩
    · exact h.exists_isWallChart_of_gap hr hf hQ hu hv (sub_nonneg.2 (hl hu hv)) (by ring)
        (by linarith [ht hv]) (by linarith [ht' hu])
  obtain ⟨e, he, hes⟩ := h1
  exact ⟨_, he.translate fun _ _ => rfl, fun y => ⟨mem_univ _, hes y⟩⟩

omit hr huv in
open Classical in
/-- **The slices of connections** near the walls do not depend on the metric. -/
theorem wallSlice_components_inv (hu : u ≤ s) (hv : s ≤ v)
    (hl : u < s → s < v → 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1) {x : p.part}
    {a : ℝ} {y : (S s).Space} (hx : (x : M) = (K s).map (a, y)) (ha : |a| < r + 4)
    (A : p.part → FormSpace) :
    p.wallSlice s (Q.inv.components A) a y = WithLp.toLp 2 fun i => A x i.succ := by
  have hr : 0 ≤ r := by linarith [L.nonneg, L.lt, L.le]
  have h0 : (a, y) ∈ (K s).map.source := (K s).source_eq.superset ⟨abs_lt.1 ha, mem_univ _⟩
  have h1 : ↑x ∈ (K s).map.target := hx ▸ (K s).map.map_source h0
  have h2 (i : Fin 3) : Q.toFun x i.succ = (if s = v ∨ s = u then
      (1 : Matrix (Fin 4) (Fin 4) ℝ) else (K s).metric.toFun x) i.succ := by
    by_cases hs : s = v ∨ s = u
    · have h2 := (K s).target_subset h1
      rw [if_pos hs, h.toFun_eq_one_of_mem_core hr hf hQ (hs.imp (· ▸ h2) (· ▸ h2))]
    · rw [if_neg hs]
      push Not at hs
      obtain ⟨G, hG, hQG⟩ := hQ
      rw [hQG]
      exact h.toFun_succ_eq_of_gap hf (hu.lt_of_ne' hs.2) (hv.lt_of_ne hs.1)
        (hl (hu.lt_of_ne' hs.2) (hv.lt_of_ne hs.1)) hG ((K s).mem_target_iff.1 h1) i
  have h3 : (K s).map (a, y) ∈ p.part := hx ▸ x.2
  obtain rfl : x = ⟨_, h3⟩ := Subtype.ext hx
  refine (dif_pos h3).trans (PiLp.ext fun i => ?_)
  refine Eq.trans ?_ (congrArg (fun B : p.part → FormSpace => B ⟨_, h3⟩ i.succ)
    (Q.components_components_inv A))
  show _ = ∑ j, Q.toFun _ i.succ j • Q.inv.components A _ j
  rw [h2]

end IsClockCube

end FurtherProofs.Orbifold
