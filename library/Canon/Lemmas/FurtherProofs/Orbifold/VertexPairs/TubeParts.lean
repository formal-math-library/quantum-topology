/-
Four-orbifolds with a static part whose other parts are tubes and cones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidParts
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidTubes
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidUnion

/-!
# Tubes and cones

The vertices of a closed three-orbifold come in pairs.  Round them lie balls with collars of the
two-sphere with three cone points.  A four-orbifold consists of the product of the line and the
complement of the middles of the collars, and of one product of the plane and the two-sphere for
each pair.  So off a static part it consists of parts over which flat connections are rigid.

## Main definition

* `FurtherProofs.Orbifold.IsTubed j D w k`: such four-orbifolds.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.hasRigidParts`
-/

open scoped Manifold ContDiff Topology
open Set Function
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The space `M` consists of the product of the line and the complement of the middles of the
collars `w b` of the balls `D b`, by the map `j`, and of the products of the plane and the
two-sphere with three cone points, by the maps `k m`.  Each of these joins the collars of a pair. -/
structure IsTubed {Y M μ : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    (j : OpenPartialHomeomorph (ℝ × Y) M) (D : Bool × μ → Set Y)
    (w : Bool × μ → OpenPartialHomeomorph (ℝ × Turnover) Y)
    (k : μ → OpenPartialHomeomorph (ℝ × ℝ × Turnover) M) : Prop where
  source_collar (b : Bool × μ) : (w b).source = univ
  notMem_ball (b : Bool × μ) (s : Turnover) : w b (0, s) ∉ D b
  disjoint_ball : Pairwise (Disjoint on fun b => D b ∪ (w b).target)
  source_left : j.source = {q | ∀ b s, w b (0, s) ≠ q.2}
  source_right (m : μ) : (k m).source = univ
  mem_target (b : Bool) (m : μ) (t : ℝ) {x : ℝ} (s : Turnover) : x ≠ 0 →
    j (t, w (b, m) (x, s)) ∈ (k m).target
  exists_eq (m : μ) (p : ℝ × ℝ × Turnover) : k m p ∈ j.target →
    ∃ b t x, x ≠ 0 ∧ k m p = j (t, w (b, m) (x, p.2.2))
  compl_target : j.targetᶜ ⊆ ⋃ m, (k m).target
  disjoint_tube : Pairwise (Disjoint on fun m => (k m).target)

namespace IsTubed

variable {Y M μ : Type*} [TopologicalSpace Y] [TopologicalSpace M]
  {j : OpenPartialHomeomorph (ℝ × Y) M} {D : Bool × μ → Set Y}
  {w : Bool × μ → OpenPartialHomeomorph (ℝ × Turnover) Y}
  {k : μ → OpenPartialHomeomorph (ℝ × ℝ × Turnover) M} (h : IsTubed j D w k)
  {b b' : Bool × μ} {t : ℝ} {y : Y}
include h

private theorem mem_ball (b : Bool × μ) (p : ℝ × Turnover) : w b p ∈ D b ∪ (w b).target :=
  .inr ((w b).map_source (h.source_collar b ▸ mem_univ p))

private theorem eq_of_mem_ball (hb : y ∈ D b ∪ (w b).target) (hb' : y ∈ D b' ∪ (w b').target) :
    b = b' :=
  h.disjoint_ball.eq (not_disjoint_iff.2 ⟨y, hb, hb'⟩)

private theorem apply_eq_iff {p p' : ℝ × Turnover} : w b p = w b' p' ↔ b = b' ∧ p = p' := by
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1.1, h1.2]⟩
  obtain rfl : b = b' := h.eq_of_mem_ball (h.mem_ball b p) (h1 ▸ h.mem_ball b' p')
  exact ⟨rfl, (w b).injOn (h.source_collar b ▸ mem_univ p) (h.source_collar b ▸ mem_univ p') h1⟩

private theorem mem_source : (t, y) ∈ j.source ↔ ∀ b s, w b (0, s) ≠ y := by
  rw [h.source_left]
  rfl

private theorem collar_mem_source {p : ℝ × Turnover} (hp : p.1 ≠ 0) : (t, w b p) ∈ j.source :=
  h.mem_source.2 fun _ _ h1 => hp (congrArg Prod.fst (h.apply_eq_iff.1 h1).2).symm

private theorem ball_mem_source (hy : y ∈ D b) : (t, y) ∈ j.source :=
  h.mem_source.2 fun b' s h1 => by
    subst h1
    exact h.notMem_ball b s (h.eq_of_mem_ball (.inl hy) (h.mem_ball b' _) ▸ hy)

private theorem exists_of_mem_tube {m : μ} (hy : (t, y) ∈ j.source) (h1 : j (t, y) ∈ (k m).target) :
    ∃ q b x, x ≠ 0 ∧ k m q = j (t, y) ∧ w (b, m) (x, q.2.2) = y := by
  obtain ⟨q, -, hq⟩ := (k m).image_source_eq_target.ge h1
  obtain ⟨b, t', x, hx, h2⟩ := h.exists_eq m q (hq ▸ j.map_source hy)
  exact ⟨q, b, x, hx, hq,
    congrArg Prod.snd (j.injOn (h.collar_mem_source (p := (x, q.2.2)) hx) hy (h2.symm.trans hq))⟩

/-- The tube and the two cones of the pair `m`. -/
private theorem mem_part_iff {m : μ} (hy : (t, y) ∈ j.source) :
    j (t, y) ∈ (k m).target ∪ ⋃ b, j '' (univ ×ˢ D (b, m)) ↔
      ∃ b, y ∈ D (b, m) ∪ (w (b, m)).target := by
  constructor
  · rintro (h1 | h1)
    · obtain ⟨q, b, x, -, -, rfl⟩ := h.exists_of_mem_tube hy h1
      exact ⟨b, h.mem_ball _ _⟩
    · obtain ⟨b, ⟨t', y'⟩, hy', h2⟩ := mem_iUnion.1 h1
      exact ⟨b, .inl (mem_of_eq_of_mem
        (congrArg Prod.snd (j.injOn (h.ball_mem_source hy'.2) hy h2)).symm hy'.2)⟩
  · rintro ⟨b, h1 | h1⟩
    · exact .inr (mem_iUnion.2 ⟨b, _, ⟨mem_univ t, h1⟩, rfl⟩)
    · obtain ⟨p, -, rfl⟩ := (w (b, m)).image_source_eq_target.ge h1
      exact .inl (h.mem_target b m t p.2 fun h2 => h.mem_source.1 hy (b, m) p.2 (by rw [← h2]))

end IsTubed

/-- The half line from `a` on, in the direction `c`, is the range of an increasing function. -/
private theorem exists_range_eq {c : ℝ} (hc : c * c = 1) (a : ℝ) : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧
    (∀ t, 0 < deriv μ t) ∧ range μ = {x | a < c * x} := by
  have h1 (t : ℝ) : HasDerivAt (fun t => c * (a + Real.exp (c * t))) (Real.exp (c * t)) t := by
    refine ((((hasDerivAt_id t).const_mul c).exp.const_add a).const_mul c).congr_deriv ?_
    rw [id, mul_one, mul_left_comm, hc, mul_one]
  refine ⟨_, by fun_prop, fun t => (h1 t).deriv ▸ Real.exp_pos _, ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    show a < c * (c * _)
    rw [← mul_assoc, hc, one_mul]
    exact lt_add_of_pos_right a (Real.exp_pos _)
  · intro hx
    refine ⟨c * Real.log (c * x - a), ?_⟩
    beta_reduce
    rw [← mul_assoc, hc, one_mul, Real.exp_log (sub_pos.2 hx), add_sub_cancel, ← mul_assoc, hc,
      one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {TS : MetricFrame (𝓡 2) Turnover 2} {c : ℝ}

/-- **Rigid strips**: the product of an interval of times and a part of a collar. -/
private theorem isRigidOver_strip {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    {TY : MetricFrame (𝓡 3) Y 3} {j : OpenPartialHomeomorph (ℝ × Y) M}
    (hj : TY.cylinder.IsPositive T j) {w : OpenPartialHomeomorph (ℝ × Turnover) Y}
    (hw : TS.cylinder.IsPositive TY w) (hws : w.source = univ) {κ μ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 < deriv κ t) (hμ : ContDiff ℝ ∞ μ)
    (hμ' : ∀ t, 0 < deriv μ t) (hwj : ∀ t ∈ range κ, ∀ p, p.1 ∈ range μ → (t, w p) ∈ j.source)
    (hF : ∀ t ∈ range κ, ∀ p, p.1 ∈ range μ → (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F.toMetricBundle.IsTwistedAt (j (t, w p))) :
    F.IsRigidOver (j '' (range κ ×ˢ (w '' {p | p.1 ∈ range μ}))) := by
  have h1 := hw.prod (τ := .refl ℝ) contDiff_id.contDiffOn contDiff_id.contDiffOn fun t _ => by
    show 0 < deriv id t
    simp
  convert Turnover.isRigidOver_image (k := ((OpenPartialHomeomorph.refl ℝ).prod w).trans j) hκ hκ'
    hμ hμ' (fun p hp => ⟨⟨mem_univ _, hws ▸ mem_univ _⟩, hwj _ hp.1 p.2 hp.2.1⟩) (h1.trans hj)
      (fun p hp => hF _ hp.1 p.2 hp.2.1) using 1
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, ⟨ht, p, hp, rfl⟩, rfl⟩
    exact ⟨(t, p), ⟨ht, hp, mem_univ _⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨hp.1, p.2, hp.2.1, rfl⟩, rfl⟩

namespace QuaternionBundle.Ends

variable {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε}
  {τ : (M → FormSpace) → M → FormSpace} {Y : SliceDatum (𝓡 3)}
  {j j₀ : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} {μ : Type*} {D : Bool × μ → Set Y.Slice}
  {w : Bool × μ → OpenPartialHomeomorph (ℝ × Turnover) Y.Slice}
  {k : μ → OpenPartialHomeomorph (ℝ × ℝ × Turnover) M}

/-- **Rigid parts.**  Off the static part the four-orbifold consists of tubes and cones, over which
flat connections are rigid.  On the end `e f` each tube is the cylinder over the neck `n m`. -/
theorem HasStaticPart.hasRigidParts (h : W.HasStaticPart τ Y j O K e i) (hM : IsTubed j₀ D w k)
    {c : Bool → ℝ} (hc : ∀ b, c b * c b = 1) (hwD : ∀ b p, w b p ∈ D b ↔ 0 < c b.1 * p.1)
    (hK : K = (⋃ b, D b ∪ (w b).target)ᶜ)
    (hO : O = (⋃ b, D b ∪ w b '' {p | -1 ≤ c b.1 * p.1})ᶜ) {γ : ℝ → ℝ}
    (hγ : Surjective γ) (hj : ∀ t y, j (t, y) = j₀ (γ t, y))
    (hjT : Y.frame.cylinder.IsPositive T j₀) (hw : ∀ b, TS.cylinder.IsPositive Y.frame (w b))
    (hk : ∀ m, TS.cylinder.cylinder.IsPositive T (k m))
    (hF : ∀ m (p : ℝ × ℝ × Turnover), (lift p.2.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F.toMetricBundle.IsTwistedAt (k m p))
    (hC : ∀ b, F.IsRigidOver (j₀ '' (univ ×ˢ D b)))
    {f : Bool} {n : μ → OpenPartialHomeomorph (ℝ × Turnover) (N (e f)).Slice}
    (hn : ∀ m, (n m).source = univ) (hnT : ∀ m, TS.cylinder.IsPositive (N (e f)).frame (n m))
    (hnF : ∀ m (p : ℝ × Turnover), (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular →
      (N (e f)).bundle.toMetricBundle.IsTwistedAt (n m p))
    (hni : ∀ b m (p : ℝ × Turnover), c b * p.1 < -1 → n m p = i f (w (b, m) p))
    (hnK : ∀ m, Disjoint (n m).target (i f '' K)) :
    W.HasRigidParts j K (e f) fun m => (k m).target ∪ ⋃ b, j₀ '' (univ ×ˢ D (b, m)) := by
  set Z : μ → Set M := fun m => (k m).target ∪ ⋃ b, j₀ '' (univ ×ˢ D (b, m))
  have hZ {t : ℝ} {y : Y.Slice} (hy : (t, y) ∈ j₀.source) {m : μ} :
      j₀ (t, y) ∈ Z m ↔ ∃ b, y ∈ D (b, m) ∪ (w (b, m)).target := hM.mem_part_iff hy
  have hZ' {x : M} (hx : x ∉ j₀.target) {m : μ} : x ∈ Z m ↔ x ∈ (k m).target := by
    refine or_iff_left fun h1 => hx ?_
    obtain ⟨b, ⟨t, y⟩, hy, rfl⟩ := mem_iUnion.1 h1
    exact j₀.map_source (hM.ball_mem_source hy.2)
  have hKs {y : Y.Slice} (t : ℝ) (hy : y ∈ K) : (t, y) ∈ j₀.source :=
    hM.mem_source.2 fun b s h1 => (hK.le hy) (mem_iUnion.2 ⟨b, h1 ▸ hM.mem_ball b (0, s)⟩)
  have hjK : j '' (univ ×ˢ K) = j₀ '' (univ ×ˢ K) := by
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, hy, rfl⟩
      exact ⟨(γ t, y), ⟨mem_univ _, hy.2⟩, (hj t y).symm⟩
    · rintro ⟨⟨t, y⟩, hy, rfl⟩
      obtain ⟨t, rfl⟩ := hγ t
      exact ⟨(t, y), ⟨mem_univ _, hy.2⟩, hj t y⟩
  have hmem {x : M} (hx : x ∈ j₀.target) : ∃ t y, (t, y) ∈ j₀.source ∧ j₀ (t, y) = x :=
    ⟨_, _, j₀.map_target hx, j₀.right_inv hx⟩
  have hU : ⋃ m, Z m = (j '' (univ ×ˢ K))ᶜ := by
    rw [hjK]
    ext x
    rw [mem_iUnion]
    by_cases hx : x ∈ j₀.target
    · obtain ⟨t, y, hy, rfl⟩ := hmem hx
      have h1 : j₀ (t, y) ∈ j₀ '' (univ ×ˢ K) ↔ y ∈ K := by
        refine ⟨?_, fun h1 => ⟨_, ⟨mem_univ t, h1⟩, rfl⟩⟩
        rintro ⟨⟨t', y'⟩, hy', h1⟩
        exact mem_of_eq_of_mem (congrArg Prod.snd (j₀.injOn (hKs t' hy'.2) hy h1)).symm hy'.2
      rw [mem_compl_iff, h1, hK, mem_compl_iff, not_not, mem_iUnion]
      exact ⟨fun ⟨m, hm⟩ => ((hZ hy).1 hm).imp' (·, m) fun _ => id,
        fun ⟨b, hb⟩ => ⟨b.2, (hZ hy).2 ⟨b.1, hb⟩⟩⟩
    · refine iff_of_true ?_ ?_
      · obtain ⟨m, hm⟩ := mem_iUnion.1 (hM.compl_target hx)
        exact ⟨m, .inl hm⟩
      · rintro ⟨⟨t, y⟩, hy, rfl⟩
        exact hx (j₀.map_source (hKs t hy.2))
  have hD : Pairwise (Disjoint on Z) := fun m m' hm => disjoint_left.2 fun x hx hx' => by
    by_cases h1 : x ∈ j₀.target
    · obtain ⟨t, y, hy, rfl⟩ := hmem h1
      obtain ⟨b, hb⟩ := (hZ hy).1 hx
      obtain ⟨b', hb'⟩ := (hZ hy).1 hx'
      exact hm (congrArg Prod.snd (hM.eq_of_mem_ball hb hb'))
    · exact disjoint_left.1 (hM.disjoint_tube hm) ((hZ' h1).1 hx) ((hZ' h1).1 hx')
  have hkF {t : ℝ} {b : Bool} {m : μ} {p : ℝ × Turnover} (hp : p.1 ≠ 0)
      (hpr : (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular) :
      F.toMetricBundle.IsTwistedAt (j₀ (t, w (b, m) p)) := by
    obtain ⟨q, b', x, -, hq, h1⟩ :=
      hM.exists_of_mem_tube (hM.collar_mem_source hp) (hM.mem_target b m t p.2 hp)
    have h2 : q.2.2 = p.2 := (Prod.ext_iff.1 (hM.apply_eq_iff.1 h1).2).2
    exact hq ▸ hF m q (h2 ▸ hpr)
  -- the ends of the collars
  have key (b : Bool) (m : μ) {d a : ℝ} (hd : d * d = 1) (ha : 0 ≤ a) :
      F.IsRigidOver (j₀ '' (univ ×ˢ (w (b, m) '' {p | a < d * p.1}))) := by
    obtain ⟨μ, hμ, hμ', hμr⟩ := exists_range_eq hd a
    have h0 {p : ℝ × Turnover} (hp : p.1 ∈ range μ) : p.1 ≠ 0 :=
      right_ne_zero_of_mul (ha.trans_lt (hμr.le hp)).ne'
    have h1 := isRigidOver_strip hjT (hw (b, m)) (hM.source_collar _) (F := F) contDiff_id
      (fun t => by simp) hμ hμ' (fun t _ p hp => hM.collar_mem_source (h0 hp))
      fun t _ p hp hpr => hkF (h0 hp) hpr
    rwa [range_id, hμr] at h1
  have hR (m : μ) : F.IsRigidOver (Z m) := by
    have h1 (b : Bool) : (k m).target ∩ j₀ '' (univ ×ˢ D (b, m)) =
        j₀ '' (univ ×ˢ (w (b, m) '' {p | 0 < c b * p.1})) := by
      ext x
      constructor
      · rintro ⟨hx, ⟨t, y⟩, ⟨-, hy⟩, rfl⟩
        obtain ⟨q, b', x, -, -, rfl⟩ := hM.exists_of_mem_tube (hM.ball_mem_source hy) hx
        obtain rfl : b' = b :=
          congrArg Prod.fst (hM.eq_of_mem_ball (hM.mem_ball (b', m) _) (.inl hy))
        exact ⟨_, ⟨mem_univ t, _, (hwD _ _).1 hy, rfl⟩, rfl⟩
      · rintro ⟨⟨t, y⟩, ⟨-, p, hp, rfl⟩, rfl⟩
        exact ⟨hM.mem_target b m t p.2 (right_ne_zero_of_mul (show 0 < c b * p.1 from hp).ne'),
          _, ⟨mem_univ t, (hwD (b, m) p).2 hp⟩, rfl⟩
    have h2 (b : Bool) := h1 b ▸ key b m (hc b) le_rfl
    have h3 := ((Turnover.isRigidOver_target (hM.source_right m) (hk m) (hF m)).union (hC (true, m))
      (h2 true)).union (hC (false, m)) (by
        rw [union_inter_distrib_right]
        convert h2 false using 1
        refine union_eq_left.2 ?_
        rintro _ ⟨⟨⟨t, y⟩, hy, rfl⟩, ⟨t', y'⟩, hy', h3⟩
        obtain rfl : y' = y :=
          congrArg Prod.snd (j₀.injOn (hM.ball_mem_source hy'.2) (hM.ball_mem_source hy.2) h3)
        have h4 := hM.eq_of_mem_ball (.inl hy.2) (.inl hy'.2)
        exact absurd (congrArg Prod.fst h4) (by simp))
    rw [union_assoc] at h3
    exact (congrArg (fun S => F.IsRigidOver ((k m).target ∪ S)) (iSup_bool_eq (f := fun b =>
      j₀ '' (univ ×ˢ D (b, m)))).symm).mp h3
  refine ⟨hU, hD, hR, fun m => ?_⟩
  have hwO {b : Bool} {p : ℝ × Turnover} (hp : 1 < -c b * p.1) : w (b, m) p ∈ O := by
    rw [hO, mem_compl_iff, mem_iUnion]
    rintro ⟨b', h1 | ⟨p', hp', h1⟩⟩
    · obtain rfl := hM.eq_of_mem_ball (hM.mem_ball _ p) (.inl h1)
      linarith [(hwD _ _).1 h1]
    · obtain ⟨rfl, rfl⟩ := hM.apply_eq_iff.1 h1
      have hp' : -1 ≤ c b * p'.1 := hp'
      linarith
  have hmap (t : ℝ) (y : (N (e f)).Slice) :
      (t, y) ∈ (W.endAt (e f)).map.source ↔ 0 < ε (e f) * t := (W.endAt (e f)).mem_source_map _
  -- the late part of the tube
  obtain ⟨κ₁, hκ, hκ', hκr⟩ := exists_range_eq (W.sign_mul_self (e f)) 1
  have hκ₁ {t : ℝ} (h1 : t ∈ range κ₁) : 1 < ε (e f) * t := hκr.le h1
  have hQ := isRigidOver_strip (F := F)
    (W.endAt (e f)).isIdentification.toIsIdentification.isPositive (hnT m) (hn m) hκ hκ'
    contDiff_id (fun t => by simp) (fun t ht p _ => (hmap t _).2 (one_pos.trans (hκ₁ ht)))
    fun t ht p _ hp => by
      have h1 := (W.endAt (e f)).map.map_source ((hmap t (n m p)).2 (one_pos.trans (hκ₁ ht)))
      refine MetricBundle.IsCovered.isTwistedAt (W.endAt (e f)).isIdentification.isCovered.symm
        h1 ?_
      rw [(W.endAt (e f)).map.left_inv ((hmap t (n m p)).2 (one_pos.trans (hκ₁ ht)))]
      exact (hnF m p hp).cylinder t
  have hQK {t : ℝ} (h1 : 0 < ε (e f) * t) (p : ℝ × Turnover) :
      (W.endAt (e f)).map (t, n m p) ∉ j '' (univ ×ˢ K) := by
    rintro ⟨⟨t', y⟩, ⟨-, hy⟩, h2⟩
    have h3 : W.time (j (t', y)) = ε (e f) * t :=
      h2 ▸ W.isEndSystem.apply_map (e f) (t, n m p) ((hmap _ _).2 h1)
    have h4 : 1 < |t'| := not_le.1 fun h4 => (h3 ▸ h.time_le (h.subset hy) h4).not_gt h1
    obtain ⟨b, hb⟩ : ∃ b, 0 < ε (e b) * (t' - ε (e b)) := by
      obtain h5 | h5 := lt_abs.1 h4
      · exact ⟨true, by rw [h.sign_eq, cond_true]; linarith⟩
      · exact ⟨false, by rw [h.sign_eq, cond_false]; linarith⟩
    have h5 : (W.endAt (e b)).map (t' - ε (e b), i b y) = (W.endAt (e f)).map (t, n m p) :=
      (h.endAt_map b (h.subset hy) hb).trans ((by rw [sub_add_cancel] : _ = j (t', y)).trans h2)
    have h6 := ((W.endAt (e b)).mem_source_map (t' - ε (e b), i b y)).2 hb
    have h7 := (hmap t (n m p)).2 h1
    have h8 : e b = e f := W.isEndSystem.disjoint.eq (not_disjoint_iff.2
      ⟨_, (W.endAt (e b)).map.map_source h6, h5 ▸ (W.endAt (e f)).map.map_source h7⟩)
    obtain rfl : b = f := by
      have h9 := (h.sign_eq b).symm.trans ((congrArg ε h8).trans (h.sign_eq f))
      cases b <;> cases f <;> first | rfl | norm_num at h9
    exact disjoint_left.1 (hnK m) ((n m).map_source (hn m ▸ mem_univ p))
      ⟨y, hy, congrArg Prod.snd ((W.endAt (e b)).map.injOn h6 h7 h5)⟩
  have hZw (t : ℝ) {b : Bool} {p : ℝ × Turnover} (hp : 1 < -c b * p.1) : j₀ (t, w (b, m) p) ∈ Z m :=
    (hZ (hM.collar_mem_source (right_ne_zero_of_mul (one_pos.trans hp).ne'))).2 ⟨b, hM.mem_ball _ p⟩
  have hPQ {t : ℝ} (h1 : 0 < ε (e f) * t) {b : Bool} {p : ℝ × Turnover} (hp : 1 < -c b * p.1) :
      (W.endAt (e f)).map (t, n m p) = j₀ (γ (t + ε (e f)), w (b, m) p) := by
    rw [hni b m p (by linarith), ← hj]
    exact h.endAt_map f (hwO hp) h1
  obtain ⟨-, -, ⟨-, p₀, -, -⟩, -⟩ := hQ.nonempty
  have hp₀ (b : Bool) : 1 < -c b * (-2 * c b) := by linarith [hc b]
  refine ⟨_, hQ, subset_inter ?_ ?_, fun x hx => ?_⟩
  · have : PreconnectedSpace Turnover := Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
    refine IsPreconnected.subset_left_of_subset_union (hR m).isOpen
      (isOpen_iUnion fun m' : {m' // m' ≠ m} => (hR m').isOpen)
      (disjoint_iUnion_right.2 fun m' => hD m'.2.symm) ?_ ?_ ?_
    · rintro _ ⟨⟨t, -⟩, ⟨h1, p, -, rfl⟩, rfl⟩
      obtain ⟨m', hm'⟩ := mem_iUnion.1 (hU.ge (hQK (one_pos.trans (hκ₁ h1)) p))
      by_cases h2 : m' = m
      exacts [.inl (h2 ▸ hm'), .inr (mem_iUnion.2 ⟨⟨m', h2⟩, hm'⟩)]
    · have h1 := hPQ (t := κ₁ 0) (one_pos.trans (hκ₁ ⟨0, rfl⟩)) (p := (_, p₀.2)) (hp₀ true)
      exact ⟨_, ⟨_, ⟨⟨0, rfl⟩, _, ⟨_, rfl⟩, rfl⟩, rfl⟩, h1 ▸ hZw _ (hp₀ true)⟩
    · refine IsPreconnected.image ((isPreconnected_range hκ.continuous).prod ?_) _
        ((W.endAt (e f)).map.continuousOn.mono fun p hp =>
          (hmap p.1 p.2).2 (one_pos.trans (hκ₁ hp.1)))
      rw [range_id]
      exact isPreconnected_univ.image _ (hn m ▸ (n m).continuousOn)
  · rintro _ ⟨⟨t, y⟩, ⟨h1, -⟩, rfl⟩
    exact ⟨_, hκ₁ h1, rfl⟩
  · obtain ⟨⟨t, y⟩, hy, rfl⟩ := j.image_source_eq_target.ge hx.2
    have hyO : y ∈ O := (h.source_eq ▸ hy : (t, y) ∈ univ ×ˢ O).2
    have h1 (b : Bool × μ) : y ∉ D b ∪ w b '' {p | -1 ≤ c b.1 * p.1} := fun h1 =>
      hO.le hyO (mem_iUnion.2 ⟨b, h1⟩)
    have h2 := hx.1
    rw [hj, hZ (hM.mem_source.2 fun b s h2 => h1 b (.inr ⟨(0, s), by simp, h2⟩))] at h2
    obtain ⟨b, h2 | h2⟩ := h2
    · exact (h1 (b, m) (.inl h2)).elim
    obtain ⟨p, -, rfl⟩ := (w (b, m)).image_source_eq_target.ge h2
    have hp : 1 < -c b * p.1 := by
      by_contra hp
      exact h1 (b, m) (.inr ⟨p, show -1 ≤ c b * p.1 by linarith, rfl⟩)
    refine ⟨_, key b m (d := -c b) (by rw [neg_mul_neg, hc]) zero_le_one,
      hj t _ ▸ ⟨_, ⟨mem_univ _, p, hp, rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨⟨t', -⟩, ⟨-, q, hq, rfl⟩, rfl⟩
      refine ⟨hZw t' hq, ?_⟩
      obtain ⟨s, rfl⟩ := hγ t'
      exact hj s _ ▸ j.map_source (h.mem_source (hwO hq))
    · exact ⟨_, ⟨_, ⟨mem_univ _, (_, p₀.2), hp₀ b, rfl⟩, rfl⟩, _, ⟨⟨0, rfl⟩, _, ⟨_, rfl⟩, rfl⟩,
        hPQ (one_pos.trans (hκ₁ ⟨0, rfl⟩)) (hp₀ b)⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
