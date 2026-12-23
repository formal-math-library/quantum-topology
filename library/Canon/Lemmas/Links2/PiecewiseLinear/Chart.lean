/-
Piecewise-linear charts of subsets of a vector space and germs of piecewise-linear sets.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Germs
import Canon.Published2.PiecewiseLinear.Chart

/-!
# Charts and germs

A subset of a normed space has a piecewise-linear chart at a point if and only if it is there,
piecewise linearly, a cube.

## Main results

* `Published2.PiecewiseLinear.exists_chart_iff`: charts at a point and cubes at this point.
* `Published2.PiecewiseLinear.exists_chart_of_sameGerm`: a set with the germ of the half-space.
* `Published2.PiecewiseLinear.mem_boundarySet_iff`: boundary points are read in any chart.
-/

open Set Filter Topology PLBlob PLTopology

namespace Published2.PiecewiseLinear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {n k : ℕ}

/-! ### Open neighbourhoods -/

/-- A subset that is a neighbourhood of each of its points is relatively open. -/
theorem exists_isOpen_inter_eq {E : Type*} [TopologicalSpace E] {R S : Set E} (hSR : S ⊆ R)
    (hS : ∀ v ∈ S, S ∈ 𝓝[R] v) : ∃ U, IsOpen U ∧ R ∩ U = S := by
  refine ⟨⋃₀ {U | IsOpen U ∧ R ∩ U ⊆ S}, isOpen_sUnion fun U hU => hU.1, ?_⟩
  ext v
  constructor
  · rintro ⟨hvR, U, ⟨-, hU⟩, hv⟩
    exact hU ⟨hvR, hv⟩
  · intro hv
    obtain ⟨U, hU, hvU, hUS⟩ := mem_nhdsWithin.1 (hS v hv)
    exact ⟨hSR hv, U, ⟨hU, by rwa [inter_comm]⟩, hvU⟩

/-- Sets with isomorphic germs have open neighbourhoods that are piecewise linearly
homeomorphic. -/
theorem exists_plHomeo_of_sameGerm {P : Set V} {x : V} {Q : Set W} {y : W}
    (h : SameGerm P x Q y) : ∃ U W', IsOpen U ∧ IsOpen W' ∧ ∃ (e : PLHomeo (P ∩ U) (Q ∩ W'))
      (hx : x ∈ P ∩ U), (e ⟨x, hx⟩ : W) = y := by
  obtain ⟨B, hBP, C, hCQ, hB, hC, e, hx, rfl⟩ := sameGerm_iff.1 h
  let B₀ : Set V := {v | ∃ h : v ∈ B, B ∈ 𝓝[P] v ∧ C ∈ 𝓝[Q] (e ⟨v, h⟩ : W)}
  let C₀ : Set W := {w | ∃ h : w ∈ C, C ∈ 𝓝[Q] w ∧ B ∈ 𝓝[P] (e.symm ⟨w, h⟩ : V)}
  have hB₀ : ∀ v ∈ B₀, B₀ ∈ 𝓝[P] v := fun v ⟨hv, h1, h2⟩ =>
    mem_nhdsWithin_germ hBP hCQ e ⟨v, hv⟩ h1 h2
  have hC₀ : ∀ w ∈ C₀, C₀ ∈ 𝓝[Q] w := fun w ⟨hw, h1, h2⟩ =>
    mem_nhdsWithin_germ hCQ hBP e.symm ⟨w, hw⟩ h1 h2
  have key : ∀ v : B, (v : V) ∈ B₀ ↔ (e v : W) ∈ C₀ := fun v => by
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨(e v).2, h2, by simpa using h1⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨v.2, by simpa using h2, h1⟩
  obtain ⟨U, hU, hPU⟩ := exists_isOpen_inter_eq (R := P) (S := B₀) (fun v hv => hBP hv.1) hB₀
  obtain ⟨W', hW', hQW⟩ := exists_isOpen_inter_eq (R := Q) (S := C₀) (fun w hw => hCQ hw.1) hC₀
  have hx₀ : x ∈ P ∩ U := hPU ▸ ⟨hx, hB, hC⟩
  exact ⟨U, W', hU, hW', e.restrict (hPU ▸ fun v hv => hv.1) (hQW ▸ fun w hw => hw.1)
    fun v => by rw [hPU, hQW]; exact key v, hx₀, rfl⟩

/-! ### The half-space -/

/-- The half-space is near each of its points a cube, and its boundary points there are those of
the bounding hyperplane. -/
theorem exists_box_halfSpace {y : Fin n → ℝ} (hy : ∀ i : Fin n, i.val = 0 → 0 ≤ y i) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ y ∈ Icc a b ∧
      Icc a b ⊆ {z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i} ∧
      Icc a b ∈ 𝓝[{z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i}] y ∧
      ((∃ i, y i = a i ∨ y i = b i) ↔ ∃ i : Fin n, i.val = 0 ∧ y i = 0) := by
  refine ⟨fun i => if i.val = 0 then max 0 (y i - 1) else y i - 1, fun i => y i + 1,
    fun i => ?_, ⟨fun i => ?_, fun i => (lt_add_one (y i)).le⟩, fun z hz i hi => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact max_lt (by have := hy i hi; linarith) (by linarith)
    · linarith
  · dsimp only
    split_ifs with hi
    · exact max_le (hy i hi) (by linarith)
    · linarith
  · have := hz.1 i
    dsimp only at this
    rw [if_pos hi] at this
    exact (le_max_left _ _).trans this
  · have h : (⋂ i, {z : Fin n → ℝ | y i - 1 < z i ∧ z i < y i + 1}) ∈ 𝓝 y :=
      Filter.iInter_mem.2 fun i => ((isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)).mem_nhds
          ⟨sub_one_lt (y i), lt_add_one (y i)⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with z hz hz0
    refine ⟨fun i => ?_, fun i => (mem_iInter.1 hz i).2.le⟩
    dsimp only
    split_ifs with hi
    · exact max_le (hz0 i hi) (mem_iInter.1 hz i).1.le
    · exact (mem_iInter.1 hz i).1.le
  · refine exists_congr fun i => ?_
    have h1 : ¬ y i = y i + 1 := by linarith
    have h2 : ¬ y i = y i - 1 := by linarith
    by_cases hi : i.val = 0
    · simp only [hi, if_true, h1, or_false, true_and]
      rcases (hy i hi).eq_or_lt with h | h
      · simp [← h]
      · have : max 0 (y i - 1) < y i := max_lt h (by linarith)
        exact ⟨fun h' => absurd h' this.ne', fun h' => absurd h' h.ne'⟩
    · simp [hi, h1, h2]

/-- The half-space is a manifold. -/
theorem isLocallyCube_halfSpace {y : Fin n → ℝ} (hy : ∀ i : Fin n, i.val = 0 → 0 ≤ y i) :
    IsLocallyCube n {z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i} y := by
  obtain ⟨a, b, hab, -, hsub, hnhds, -⟩ := exists_box_halfSpace hy
  exact ⟨Icc a b, hsub, hnhds, ⟨boxToCube hab⟩⟩

/-- The boundary points of the half-space. -/
theorem mem_boundarySet_halfSpace_iff [NeZero n] {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, i.val = 0 → 0 ≤ y i) :
    y ∈ boundarySet n {z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i} ↔
      ∃ i : Fin n, i.val = 0 ∧ y i = 0 := by
  obtain ⟨a, b, hab, hmem, hsub, hnhds, hiff⟩ := exists_box_halfSpace hy
  rw [mem_boundarySet_iff_of_germ hsub subset_rfl (.refl _) ⟨y, hmem⟩ hnhds self_mem_nhdsWithin]
  exact (mem_boundarySet_Icc_iff hab hmem).trans hiff

/-- The orthant is piecewise linearly the half-space. -/
theorem exists_sameGerm_halfSpace {y : Fin n → ℝ} (hy : y ∈ orthant n) :
    ∃ z : Fin n → ℝ, SameGerm (orthant n) y
      {z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i} z := by
  cases n with
  | zero => exact ⟨y, sameGerm_of_eventually hy (.of_forall fun z => by simp [orthant])⟩
  | succ k =>
    let f : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ := fun w =>
      Fin.cons (minCoord w) fun j => w j.succ - w 0
    let g : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ := fun z i =>
      (Fin.cons (α := fun _ => ℝ) 0 (fun j => z j.succ) i -
        minCoord (Fin.cons (α := fun _ => ℝ) 0 fun j => z j.succ)) + z 0
    have hsub : ∀ (w : Fin (k + 1) → ℝ) (c : ℝ), minCoord (fun i => w i + c) = minCoord w + c := by
      intro w c
      obtain ⟨i, hi⟩ := exists_eq_minCoord w
      obtain ⟨j, hj⟩ := exists_eq_minCoord (fun i => w i + c)
      refine le_antisymm ((minCoord_le _ i).trans_eq (by simp [hi])) ?_
      rw [← hj]
      simpa using minCoord_le w j
    have hcons : ∀ w : Fin (k + 1) → ℝ,
        (Fin.cons (α := fun _ => ℝ) 0 fun j => w j.succ - w 0) = fun i => w i + -w 0 := fun w => by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [sub_eq_add_neg]
    have hgf : ∀ w, g (f w) = w := fun w => by
      ext i
      simp only [f, g, Fin.cons_succ, Fin.cons_zero, hcons, hsub]
      ring
    have hfg : ∀ z, f (g z) = z := fun z => by
      have h0 : minCoord (g z) = z 0 := by
        have : g z = fun i => (Fin.cons (α := fun _ => ℝ) 0 (fun j => z j.succ) : Fin (k + 1) → ℝ) i
            + (-minCoord (Fin.cons (α := fun _ => ℝ) 0 fun j => z j.succ) + z 0) := by
          ext i
          simp only [g]
          ring
        rw [this, hsub]
        ring
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · simp [f, g]
    have hmin : ∀ w ∈ orthant (k + 1), 0 ≤ minCoord w := fun w hw => by
      obtain ⟨i, hi⟩ := exists_eq_minCoord w
      exact hi ▸ hw i
    refine ⟨f y, f, g, .of_affine hy rfl ⟨univ, univ_mem, isPLOn_pi fun i => ?_⟩
      ⟨univ, univ_mem, isPLOn_pi fun i => ?_⟩ (.of_forall fun w hw => ⟨fun i hi => ?_, hgf w⟩)
      (.of_forall fun z hz => ⟨fun i => ?_, hfg z⟩)⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact isPLOn_minCoord _
      · exact (isPLOn_apply j.succ _).sub (isPLOn_apply 0 _)
    · have hc : ∀ i : Fin (k + 1), IsPLOn (fun z : Fin (k + 1) → ℝ =>
          (Fin.cons (α := fun _ => ℝ) 0 (fun j => z j.succ) : Fin (k + 1) → ℝ) i) univ := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact isPLOn_const 0 _
        · exact isPLOn_apply j.succ _
      exact ((hc i).sub ((isPLOn_minCoord univ).comp (isPLOn_pi hc) (mapsTo_univ _ _))).add
        (isPLOn_apply 0 _)
    · obtain rfl : i = 0 := Fin.ext hi
      exact hmin w hw
    · have := minCoord_le (Fin.cons (α := fun _ => ℝ) 0 fun j => z j.succ) i
      have h0 := hz 0 rfl
      simp only [g, Pi.zero_apply]
      linarith

/-! ### Charts -/

/-- A chart is an isomorphism of germs. -/
theorem Chart.sameGerm {P : Set V} (c : Chart n P) {x : V} (hx : x ∈ P ∩ c.source) :
    SameGerm P x {z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i} (c.toPLHomeo ⟨x, hx⟩) :=
  sameGerm_iff.2 ⟨_, inter_subset_left, _, inter_subset_left,
    inter_mem_nhdsWithin _ (c.isOpen_source.mem_nhds hx.2),
    inter_mem_nhdsWithin _ (c.isOpen_target.mem_nhds (c.toPLHomeo ⟨x, hx⟩).2.2),
    c.toPLHomeo, hx, rfl⟩

/-- A set with the germ of the half-space has a chart. -/
theorem exists_chart_of_sameGerm {P : Set V} {x : V} {y : Fin n → ℝ}
    (h : SameGerm P x {z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i} y) :
    ∃ (c : Chart n P) (hx : x ∈ P ∩ c.source), (c.toPLHomeo ⟨x, hx⟩ : Fin n → ℝ) = y := by
  obtain ⟨U, W', hU, hW', e, hx, he⟩ := exists_plHomeo_of_sameGerm h
  exact ⟨⟨U, hU, W', hW', e⟩, hx, he⟩

/-- A set has a chart at one of its points if and only if it is a cube there. -/
theorem exists_chart_iff {P : Set V} {x : V} (hx : x ∈ P) :
    (∃ c : Chart n P, x ∈ c.source) ↔ IsLocallyCube n P x := by
  constructor
  · rintro ⟨c, hc⟩
    exact isLocallyCube_of_sameGerm (c.sameGerm ⟨hx, hc⟩)
      (isLocallyCube_halfSpace (c.toPLHomeo ⟨x, hx, hc⟩).2.1)
  · intro h
    obtain ⟨y, hy⟩ := exists_sameGerm_orthant h hx
    obtain ⟨f, g, hfg⟩ := hy
    obtain ⟨z, hz⟩ := exists_sameGerm_halfSpace hfg.mem_right
    obtain ⟨c, hc, -⟩ := exists_chart_of_sameGerm (SameGerm.trans ⟨f, g, hfg⟩ hz)
    exact ⟨c, hc.2⟩

/-- Boundary points are read in any chart. -/
theorem mem_boundarySet_iff [NeZero n] {P : Set V} (c : Chart n P) {x : V}
    (hx : x ∈ P ∩ c.source) :
    x ∈ boundarySet n P ↔ ∃ i : Fin n, i.val = 0 ∧ (c.toPLHomeo ⟨x, hx⟩).1 i = 0 :=
  (mem_boundarySet_iff_of_sameGerm (c.sameGerm hx)).trans
    (mem_boundarySet_halfSpace_iff (c.toPLHomeo ⟨x, hx⟩).2.1)

end Published2.PiecewiseLinear
