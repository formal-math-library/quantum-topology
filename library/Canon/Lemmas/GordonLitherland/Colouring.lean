/-
A two-colouring of the complement of two crossing surfaces with one edge.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Topology.ConstantCocycle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Colouring the complement of a crossed pair of surfaces

Two compact surfaces with one edge which cross transversally in circles and leave the edge in
different directions cut space into regions that can be coloured in two colours so that the
colour changes across both surfaces.  Near each point there is such a colouring, read in a chart;
two of them differ by a constant on each connected overlap, because the complement of the common
part of the two surfaces is connected near each point; and on the simply connected space the
constants are differences of locally constant functions.

## Main results

* `Knot.GordonLitherland.IsCrossedPair.exists_isColouring`: the colouring.
* `Knot.GordonLitherland.mem_iff_of_image_eq`, `Knot.GordonLitherland.mem_closure_of_chart`,
  `Knot.GordonLitherland.mem_closure_of_segment`: reading sets and closures in a chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

/-- The function `e` colours the complement of `X` in `V`, changing at the points of `X` that are
not in `K`. -/
private structure IsLocalColouring (X K V : Set (E3))
    (e : E3 → ZMod 2) : Prop where
  eventually_eq : ∀ x ∈ V \ X, ∀ᶠ y in 𝓝 x, e y = e x
  mem_closure : ∀ x ∈ (V ∩ X) \ K, ∀ b : ZMod 2, x ∈ closure {y | y ∉ X ∧ e y = b}

/-- A local colouring restricts to smaller sets. -/
private theorem IsLocalColouring.mono {X K V W : Set (E3)}
    {e : E3 → ZMod 2} (h : IsLocalColouring X K V e) (hW : W ⊆ V) :
    IsLocalColouring X K W e :=
  ⟨fun x hx => h.eventually_eq x ⟨hW hx.1, hx.2⟩,
    fun x hx => h.mem_closure x ⟨⟨hW hx.1.1, hx.1.2⟩, hx.2⟩⟩

/-- A locally constant function on a preconnected set takes one value there. -/
private theorem eq_of_eventually_eq {α β : Type*} [TopologicalSpace α] {A : Set α}
    (hA : IsPreconnected A) {f : α → β} (hf : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ A → f y = f x) {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) : f x = f y := by
  refine hA.induction₂ (fun a b => f a = f b) (fun a ha => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) hx hy
  exact eventually_nhdsWithin_of_eventually_nhds (hf a ha) |>.mp
    (eventually_nhdsWithin_of_forall fun b hb h => (h hb).symm)

/-- A point is adherent to the points of a set that lie on a short segment issuing from it. -/
theorem mem_closure_of_segment {z v : E3}
    {S : Set (E3)} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ S) :
    z ∈ closure S := by
  refine mem_closure_of_tendsto (f := fun t : ℝ => z + t • v) (b := 𝓝[>] (0 : ℝ)) ?_ h
  exact tendsto_nhdsWithin_of_tendsto_nhds
    ((by fun_prop : Continuous fun t : ℝ => z + t • v).tendsto' 0 z (by simp))

/-- A closure statement in a chart is one in space. -/
theorem mem_closure_of_chart
    {φ : OpenPartialHomeomorph (E3) (E3)}
    {x : E3} (hx : x ∈ φ.source) {S T : Set (E3)}
    (hST : ∀ y ∈ φ.source, φ y ∈ T → y ∈ S) (h : φ x ∈ closure T) : x ∈ closure S := by
  rw [mem_closure_iff_nhds] at h ⊢
  intro u hu
  have h1 : φ.symm ⁻¹' u ∩ φ.target ∈ 𝓝 (φ x) :=
    inter_mem (φ.tendsto_symm hx hu) (φ.open_target.mem_nhds (φ.map_source hx))
  obtain ⟨w, ⟨hwu, hwt⟩, hwT⟩ := h _ h1
  exact ⟨φ.symm w, hwu, hST _ (φ.map_target hwt) (by rwa [φ.right_inv hwt])⟩

/-- A set carried by a chart onto the part of a model in its range is read in the chart. -/
theorem mem_iff_of_image_eq
    {φ : OpenPartialHomeomorph (E3) (E3)}
    {A M : Set (E3)} (h : φ '' (φ.source ∩ A) = φ.target ∩ M)
    {y : E3} (hy : y ∈ φ.source) : y ∈ A ↔ φ y ∈ M := by
  refine ⟨fun hA => (h.subset (mem_image_of_mem _ ⟨hy, hA⟩)).2, fun hM => ?_⟩
  obtain ⟨w, ⟨hw, hwA⟩, hwy⟩ := h.superset ⟨φ.map_source hy, hM⟩
  rwa [← φ.injOn hw hy hwy]

/-- What is known of the two sets near one point: the point is adherent to the complement of `X`,
`X` has a colouring near it, and any two colourings near it differ by a constant. -/
private structure IsGoodPoint (X K : Set (E3))
    (p : E3) : Prop where
  mem_closure_compl : p ∈ closure Xᶜ
  exists_colouring : ∃ V ∈ 𝓝 p, ∃ e, IsLocalColouring X K V e
  exists_sub_eq : ∀ V ∈ 𝓝 p, ∀ e e', IsLocalColouring X K V e → IsLocalColouring X K V e' →
    ∃ d : ZMod 2, ∀ᶠ y in 𝓝 p, y ∉ X → e y - e' y = d

/-- A coordinate of a point of space. -/
private abbrev coord (y : E3) (i : Fin 3) : ℝ := y i

/-- There are only two colours. -/
private theorem zmodTwo_eq_or (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Two colourings that both change across a wall differ by the same amount on either side of it. -/
private theorem zmodTwo_sub_eq {a b a' b' : ZMod 2} (h : a ≠ b) (h' : a' ≠ b') :
    a - a' = b - b' := by
  revert a b a' b'; decide

/-- The part of a ball where a coordinate is positive is connected. -/
private theorem isPreconnected_pos (i : Fin 3) (c : E3) (r : ℝ) :
    IsPreconnected (ball c r ∩ {y | 0 < coord y i}) :=
  ((convex_ball c r).inter (convex_halfSpace_gt
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).toLinearMap.isLinear 0)).isPreconnected

/-- The part of a ball where a coordinate is negative is connected. -/
private theorem isPreconnected_neg (i : Fin 3) (c : E3) (r : ℝ) :
    IsPreconnected (ball c r ∩ {y | coord y i < 0}) :=
  ((convex_ball c r).inter (convex_halfSpace_lt
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).toLinearMap.isLinear 0)).isPreconnected

/-- A ball about a point of an axis, less the axis, is connected. -/
private theorem isPreconnected_ball_diff_axis {c : E3} {r : ℝ} (hr : 0 < r)
    (h0 : c 0 = 0) (h1 : c 1 = 0) :
    IsPreconnected (ball c r \ {y | coord y 0 = 0 ∧ coord y 1 = 0}) := by
  have hmem : ∀ a b : ℝ, |a| + |b| < r →
      c + (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) ∈ ball c r := by
    intro a b hab
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hab
    simp [norm_smul]
  have hq : |r / 4| + |r / 4| < r := by rw [abs_of_pos (by positivity)]; linarith
  have hq' : |(-(r / 4))| + |r / 4| < r := by rwa [abs_neg]
  have hq'' : |r / 4| + |(-(r / 4))| < r := by rwa [abs_neg]
  have e : ball c r \ {y | coord y 0 = 0 ∧ coord y 1 = 0} =
      ((ball c r ∩ {y | 0 < coord y 0}) ∪ (ball c r ∩ {y | 0 < coord y 1})) ∪
        ((ball c r ∩ {y | coord y 0 < 0}) ∪ (ball c r ∩ {y | coord y 1 < 0})) := by
    ext y
    have h0' := lt_trichotomy (coord y 0) 0
    have h1' := lt_trichotomy (coord y 1) 0
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hy, h⟩
      rcases h0' with h0' | h0' | h0' <;> rcases h1' with h1' | h1' | h1' <;> simp_all
    · rintro ((⟨hy, h⟩ | ⟨hy, h⟩) | (⟨hy, h⟩ | ⟨hy, h⟩)) <;>
        exact ⟨hy, fun h' => by simp_all⟩
  rw [e]
  refine IsPreconnected.union (c + ((-(r / 4)) • EuclideanSpace.single 0 1 +
    (r / 4) • EuclideanSpace.single 1 1)) ?_ ?_ ?_ ?_
  · exact .inr ⟨hmem _ _ hq', by simp [coord, h1, hr]⟩
  · exact .inl ⟨hmem _ _ hq', by simp [coord, h0, hr]⟩
  · exact IsPreconnected.union _
      (⟨hmem _ _ hq, by simp [coord, h0, hr]⟩)
      (⟨hmem _ _ hq, by simp [coord, h1, hr]⟩) (isPreconnected_pos 0 c r) (isPreconnected_pos 1 c r)
  · exact IsPreconnected.union _
      (⟨hmem (-(r / 4)) (-(r / 4)) (by rw [abs_neg]; exact hq), by simp [coord, h0, hr]⟩)
      (⟨hmem _ _ (by rw [abs_neg]; exact hq), by simp [coord, h1, hr]⟩)
      (isPreconnected_neg 0 c r) (isPreconnected_neg 1 c r)

/-- A point at which the union is a plane in a chart is good. -/
private theorem isGoodPoint_of_plane {X K : Set (E3)}
    {φ : OpenPartialHomeomorph (E3) (E3)}
    {p : E3} (hp : p ∈ φ.source) (hpX : φ p 0 = 0)
    (hX : ∀ y ∈ φ.source, y ∈ X ↔ φ y 0 = 0) (hK : ∀ y ∈ φ.source, y ∈ X → y ∉ K) :
    IsGoodPoint X K p := by
  have hup : ∀ (x : E3), x ∈ φ.source → φ x 0 = 0 →
      x ∈ closure {y | y ∈ φ.source ∧ 0 < φ y 0} ∧
        x ∈ closure {y | y ∈ φ.source ∧ φ y 0 < 0} := by
    intro x hx hx0
    constructor
    · refine mem_closure_of_chart hx (T := {w | 0 < w 0}) (fun y hy h => ⟨hy, h⟩)
        (mem_closure_of_segment (v := EuclideanSpace.single 0 1) ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [hx0] using ht
    · refine mem_closure_of_chart hx (T := {w | w 0 < 0}) (fun y hy h => ⟨hy, h⟩)
        (mem_closure_of_segment (v := -EuclideanSpace.single 0 1) ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [hx0] using ht
  refine ⟨closure_mono (fun y hy => fun hyX => hy.2.ne' ((hX y hy.1).1 hyX)) (hup p hp hpX).1,
    ⟨φ.source, φ.open_source.mem_nhds hp, fun y => if φ y 0 < 0 then 1 else 0, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hc : ContinuousAt (fun y => φ y 0) x :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.comp (φ.continuousAt hx.1)
    rcases lt_or_gt_of_ne (fun h => hx.2 ((hX x hx.1).2 h)) with h | h
    · filter_upwards [hc.eventually (eventually_lt_nhds h)] with y hy
      simp [h, hy]
    · filter_upwards [hc.eventually (eventually_gt_nhds h)] with y hy
      simp [not_lt_of_ge h.le, not_lt_of_ge hy.le]
  · rintro x ⟨⟨hx, hxX⟩, -⟩ b
    rcases zmodTwo_eq_or b with rfl | rfl
    · refine closure_mono (fun y hy => ?_) (hup x hx ((hX x hx).1 hxX)).1
      exact ⟨fun hyX => hy.2.ne' ((hX y hy.1).1 hyX), if_neg (not_lt_of_ge hy.2.le)⟩
    · refine closure_mono (fun y hy => ?_) (hup x hx ((hX x hx).1 hxX)).2
      exact ⟨fun hyX => hy.2.ne ((hX y hy.1).1 hyX), if_pos hy.2⟩
  · intro V hV e e' he he'
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
      (inter_mem (φ.open_target.mem_nhds (φ.map_source hp)) (φ.tendsto_symm hp hV))
    set W := φ.source ∩ φ ⁻¹' ball (φ p) r with hW
    have hWo : W ∈ 𝓝 p := inter_mem (φ.open_source.mem_nhds hp)
      ((φ.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hr))
    have hWV : W ⊆ V := fun y hy => by
      have := (hrV hy.2).2
      rwa [mem_preimage, φ.left_inv hy.1] at this
    -- on either side a colouring is constant, and the two sides have different colours
    have hside : ∀ (f : E3 → ZMod 2), IsLocalColouring X K V f →
        ∃ a b, a ≠ b ∧ ∀ y ∈ W, y ∉ X → (φ y 0 < 0 → f y = a) ∧ (0 < φ y 0 → f y = b) := by
      intro f hf
      have hconst : ∀ (P : Set (E3)), IsPreconnected (ball (φ p) r ∩ P) →
          (∀ w ∈ P, w 0 ≠ 0) → ∀ y ∈ W, φ y ∈ P → ∀ y' ∈ W, φ y' ∈ P → f y = f y' := by
        intro P hP hP0 y hy hyP y' hy' hyP'
        have key : f (φ.symm (φ y)) = f (φ.symm (φ y')) := by
          refine eq_of_eventually_eq hP (f := fun w => f (φ.symm w)) (fun w hw => ?_)
            ⟨hy.2, hyP⟩ ⟨hy'.2, hyP'⟩
          have hwt := (hrV hw.1).1
          have hwX : φ.symm w ∉ X := fun h => hP0 w hw.2 (by
            have := (hX _ (φ.map_target hwt)).1 h
            rwa [φ.right_inv hwt] at this)
          exact ((φ.continuousAt_symm hwt).eventually
            (hf.eventually_eq _ ⟨(hrV hw.1).2, hwX⟩)).mono fun _ h _ => h
        rwa [φ.left_inv hy.1, φ.left_inv hy'.1] at key
      obtain ⟨y₀, ⟨hy₀W, hy₀⟩⟩ := mem_closure_iff_nhds.1 (hup p hp hpX).2 _ hWo
      obtain ⟨y₁, ⟨hy₁W, hy₁⟩⟩ := mem_closure_iff_nhds.1 (hup p hp hpX).1 _ hWo
      have hn : ∀ y ∈ W, φ y 0 < 0 → f y = f y₀ := fun y hy h =>
        hconst {w | coord w 0 < 0} (isPreconnected_neg 0 _ r) (fun w hw => ne_of_lt hw)
          y hy h y₀ hy₀W hy₀.2
      have hpos : ∀ y ∈ W, 0 < φ y 0 → f y = f y₁ := fun y hy h =>
        hconst {w | 0 < coord w 0} (isPreconnected_pos 0 _ r) (fun w hw => ne_of_gt hw)
          y hy h y₁ hy₁W hy₁.2
      refine ⟨f y₀, f y₁, fun heq => ?_, fun y hy _ => ⟨hn y hy, hpos y hy⟩⟩
      obtain ⟨y, hyW, hy, hyb⟩ := mem_closure_iff_nhds.1
        (hf.mem_closure p ⟨⟨mem_of_mem_nhds hV, (hX p hp).2 hpX⟩,
          hK p hp ((hX p hp).2 hpX)⟩ (f y₀ + 1)) _ hWo
      have : f y = f y₀ := by
        rcases lt_or_gt_of_ne (fun h => hy ((hX y hyW.1).2 h)) with h | h
        · exact hn y hyW h
        · exact (hpos y hyW h).trans heq.symm
      exact absurd (this.symm.trans hyb) (by simp)
    obtain ⟨a, b, hab, h⟩ := hside e he
    obtain ⟨a', b', hab', h'⟩ := hside e' he'
    refine ⟨a - a', mem_of_superset hWo fun y hy hyX => ?_⟩
    rcases lt_or_gt_of_ne (fun h0 => hyX ((hX y hy.1).2 h0)) with hy0 | hy0
    · rw [(h y hy hyX).1 hy0, (h' y hy hyX).1 hy0]
    · rw [(h y hy hyX).2 hy0, (h' y hy hyX).2 hy0, zmodTwo_sub_eq hab hab']

/-- A point of the common part is good when the neighbouring points off the common part are, the
common part is an axis in a chart and the model colouring of the chart changes everywhere else. -/
private theorem isGoodPoint_of_axis {X K Z : Set (E3)}
    {φ : OpenPartialHomeomorph (E3) (E3)}
    {p : E3} (hp : p ∈ φ.source) (hpK : p ∈ K)
    (hX : ∀ y ∈ φ.source, y ∈ X ↔ φ y ∈ Z)
    (hK : ∀ y ∈ φ.source, y ∈ K ↔ φ y 0 = 0 ∧ φ y 1 = 0)
    (hgood : ∀ x ∈ X \ K, IsGoodPoint X K x) (hKX : K ⊆ X)
    (hpX : φ p ∈ closure Zᶜ)
    (g : E3 → ZMod 2) (hg : ∀ w ∉ Z, ∀ᶠ w' in 𝓝 w, g w' = g w)
    (hgc : ∀ w ∈ Z, ¬(w 0 = 0 ∧ w 1 = 0) → ∀ b, w ∈ closure {w' | w' ∉ Z ∧ g w' = b}) :
    IsGoodPoint X K p := by
  refine ⟨mem_closure_of_chart hp (T := Zᶜ) (fun y hy h hyX => h ((hX y hy).1 hyX)) hpX,
    ⟨φ.source, φ.open_source.mem_nhds hp, g ∘ φ, ?_, ?_⟩, ?_⟩
  · rintro x ⟨hx, hxX⟩
    exact (φ.continuousAt hx).eventually (hg _ fun h => hxX ((hX x hx).2 h))
  · rintro x ⟨⟨hx, hxX⟩, hxK⟩ b
    exact mem_closure_of_chart hx
      (fun y hy h => ⟨fun hyX => h.1 ((hX y hy).1 hyX), h.2⟩)
      (hgc _ ((hX x hx).1 hxX) (fun h => hxK ((hK x hx).2 h)) b)
  · intro V hV e e' he he'
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (φ.open_target.mem_nhds (φ.map_source hp)) (φ.tendsto_symm hp (interior_mem_nhds.2 hV)))
    have hz := (hK p hp).1 hpK
    set A := ball (φ p) r \ {y | coord y 0 = 0 ∧ coord y 1 = 0} with hA
    -- the difference extends over the surfaces off the axis
    have hloc : ∀ w ∈ A, ∃ d, ∀ᶠ y in 𝓝 (φ.symm w), y ∉ X → e y - e' y = d := by
      intro w hw
      have hwV := (hrV hw.1).2
      by_cases hwX : φ.symm w ∈ X
      · refine (hgood _ ⟨hwX, fun h => hw.2 ?_⟩).exists_sub_eq _
          (mem_interior_iff_mem_nhds.1 hwV) e e' he he'
        have := (hK _ (φ.map_target (hrV hw.1).1)).1 h
        rwa [φ.right_inv (hrV hw.1).1] at this
      · refine ⟨e (φ.symm w) - e' (φ.symm w), ?_⟩
        filter_upwards [he.eventually_eq _ ⟨interior_subset hwV, hwX⟩,
          he'.eventually_eq _ ⟨interior_subset hwV, hwX⟩] with y h h' _
        rw [h, h']
    choose! D hD using hloc
    have hclo : ∀ w ∈ A, φ.symm w ∈ closure Xᶜ := by
      intro w hw
      by_cases hwX : φ.symm w ∈ X
      · refine (hgood _ ⟨hwX, fun h => hw.2 ?_⟩).mem_closure_compl
        have := (hK _ (φ.map_target (hrV hw.1).1)).1 h
        rwa [φ.right_inv (hrV hw.1).1] at this
      · exact subset_closure hwX
    have hDc : ∀ w ∈ A, ∀ᶠ w' in 𝓝 w, w' ∈ A → D w' = D w := by
      intro w hw
      have := (φ.continuousAt_symm (hrV hw.1).1).eventually
        (eventually_eventually_nhds.2 (hD w hw))
      filter_upwards [this] with w' hw' hw'A
      obtain ⟨y, ⟨h1, h2⟩, hyX⟩ :=
        mem_closure_iff_nhds.1 (hclo w' hw'A) _ ((hD w' hw'A).and hw')
      exact (h1 hyX).symm.trans (h2 hyX)
    obtain ⟨w₀, hw₀⟩ : A.Nonempty := by
      refine ⟨φ p + (r / 2) • EuclideanSpace.single 0 1, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        simp [abs_of_pos hr]; linarith
      · simp [coord, hz.1, hr.ne']
    refine ⟨D w₀, mem_of_superset (inter_mem (φ.open_source.mem_nhds hp)
      ((φ.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hr))) fun y hy hyX => ?_⟩
    have hyA : φ y ∈ A := ⟨hy.2, fun h => hyX (hKX ((hK y hy.1).2 h))⟩
    rw [← eq_of_eventually_eq (isPreconnected_ball_diff_axis hr hz.1 hz.2) hDc hyA hw₀]
    have := (hD _ hyA).self_of_nhds
    rw [φ.left_inv hy.1] at this
    exact this hyX

/-- The common part of two sets lies in their union. -/
private theorem inter_subset_left_union {F S : Set E3} : F ∩ S ⊆ F ∪ S :=
  inter_subset_left.trans subset_union_left

/-- A colour is open. -/
private theorem isOpen_colour {X K : Set E3} (hX : IsClosed X) {f : E3 → ZMod 2}
    (hf : IsLocalColouring X K univ f) (b : ZMod 2) : IsOpen {y | y ∉ X ∧ f y = b} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hy, rfl⟩
  filter_upwards [hX.isOpen_compl.mem_nhds hy, hf.eventually_eq y ⟨trivial, hy⟩] with z hz hz'
    using ⟨hz, hz'⟩

/-- A set all of whose points are good is coloured globally, space being simply connected. -/
private theorem exists_isLocalColouring_univ {X K : Set E3} (hXc : IsClosed X)
    (hgood : ∀ x ∈ X, IsGoodPoint X K x) : ∃ f, IsLocalColouring X K univ f := by
  have hloc : ∀ p : E3, ∃ r, 0 < r ∧ ∃ e, IsLocalColouring X K (ball p r) e := by
    intro p
    by_cases hp : p ∈ X
    · obtain ⟨V, hV, e, he⟩ := (hgood p hp).exists_colouring
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
      exact ⟨r, hr, e, he.mono hrV⟩
    · obtain ⟨r, hr, hrX⟩ := Metric.mem_nhds_iff.1 (hXc.isOpen_compl.mem_nhds hp)
      exact ⟨r, hr, 0, fun _ _ => Eventually.of_forall fun _ => rfl,
        fun x hx => absurd hx.1.2 (hrX hx.1.1)⟩
  choose r hr e he using hloc
  have hclo : ∀ x : E3, x ∈ closure Xᶜ := fun x => by
    by_cases hx : x ∈ X
    · exact (hgood x hx).mem_closure_compl
    · exact subset_closure hx
  -- on an overlap two colourings differ by one constant
  have hdiff : ∀ i j : E3, ∀ x ∈ ball i (r i) ∩ ball j (r j),
      ∃ d, ∀ᶠ y in 𝓝 x, y ∉ X → e j y - e i y = d := by
    intro i j x hx
    have hn := (isOpen_ball.inter isOpen_ball).mem_nhds hx
    by_cases hxX : x ∈ X
    · exact (hgood x hxX).exists_sub_eq _ hn _ _ ((he j).mono inter_subset_right)
        ((he i).mono inter_subset_left)
    · refine ⟨e j x - e i x, ?_⟩
      filter_upwards [(he j).eventually_eq x ⟨hx.2, hxX⟩, (he i).eventually_eq x ⟨hx.1, hxX⟩]
        with y h h' _
      rw [h, h']
  choose! D hD using hdiff
  have hDc : ∀ i j, ∀ x ∈ ball i (r i) ∩ ball j (r j), ∀ y ∈ ball i (r i) ∩ ball j (r j),
      D i j x = D i j y := by
    intro i j x hx y hy
    refine eq_of_eventually_eq ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (f := D i j) (fun w hw => ?_) hx hy
    filter_upwards [eventually_eventually_nhds.2 (hD i j w hw)] with w' hw' hw'A
    obtain ⟨z, ⟨h1, h2⟩, hz⟩ :=
      mem_closure_iff_nhds.1 (hclo w') _ ((hD i j w' hw'A).and hw')
    exact (h1 hz).symm.trans (h2 hz)
  classical
  let c : E3 → E3 → ZMod 2 := fun i j =>
    if hne : (ball i (r i) ∩ ball j (r j)).Nonempty then D i j hne.some else 0
  have hc : ∀ i j, ∀ x ∈ ball i (r i) ∩ ball j (r j), c i j = D i j x := fun i j x hx => by
    have hne : (ball i (r i) ∩ ball j (r j)).Nonempty := ⟨x, hx⟩
    show dite _ _ _ = _
    rw [dif_pos hne]
    exact hDc i j _ (Set.Nonempty.some_mem ⟨x, hx⟩) x hx
  obtain ⟨h, hh, hsub⟩ := exists_locallyConstant_sub_eq_of_cocycle (fun i => ball i (r i))
    (fun i => isOpen_ball) (fun q => ⟨q, mem_ball_self (hr q)⟩) c (by
      rintro i j k q ⟨⟨hi, hj⟩, hk⟩
      obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, hz⟩ := mem_closure_iff_nhds.1 (hclo q) _
        (((hD i j q ⟨hi, hj⟩).and (hD j k q ⟨hj, hk⟩)).and (hD i k q ⟨hi, hk⟩))
      rw [hc i j q ⟨hi, hj⟩, hc j k q ⟨hj, hk⟩, hc i k q ⟨hi, hk⟩, ← h1 hz, ← h2 hz, ← h3 hz]
      abel)
  let f : E3 → ZMod 2 := fun y => e y y - h y y
  have hf : ∀ i, ∀ y ∈ ball i (r i), y ∉ X → f y = e i y - h i y := by
    intro i y hy hyX
    have h1 := (hD i y y ⟨hy, mem_ball_self (hr y)⟩).self_of_nhds hyX
    rw [← hc i y y ⟨hy, mem_ball_self (hr y)⟩] at h1
    simp only [f]
    rw [← hsub i y y ⟨hy, mem_ball_self (hr y)⟩, ← h1]
    abel
  refine ⟨f, fun x hx => ?_, fun x hx b => ?_⟩
  · filter_upwards [(he x).eventually_eq x ⟨mem_ball_self (hr x), hx.2⟩,
      hh x x (mem_ball_self (hr x)), ball_mem_nhds x (hr x), hXc.isOpen_compl.mem_nhds hx.2]
      with y h1 h2 h3 h4
    rw [hf x y h3 h4, hf x x (mem_ball_self (hr x)) hx.2, h1, h2]
  · rw [mem_closure_iff_nhds]
    intro u hu
    obtain ⟨y, ⟨⟨hyu, h2⟩, h3⟩, hy, hyb⟩ := mem_closure_iff_nhds.1
      ((he x).mem_closure x ⟨⟨mem_ball_self (hr x), hx.1.2⟩, hx.2⟩ (b + h x x)) _
      (inter_mem (inter_mem hu (hh x x (mem_ball_self (hr x)))) (ball_mem_nhds x (hr x)))
    exact ⟨y, hyu, hy, by rw [hf x y h3 hy, hyb, show h x y = h x x from h2, add_sub_cancel_right]⟩

/-- Two surfaces and their common part in a chart. -/
private theorem mem_union_iff {F S : Set E3} {φ : OpenPartialHomeomorph E3 E3} {A B : Set E3}
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ A) (hS : φ '' (φ.source ∩ S) = φ.target ∩ B) :
    (∀ y ∈ φ.source, y ∈ F ∪ S ↔ φ y ∈ A ∪ B) ∧ ∀ y ∈ φ.source, y ∈ F ∩ S ↔ φ y ∈ A ∩ B :=
  ⟨fun _ hy => or_congr (mem_iff_of_image_eq hF hy) (mem_iff_of_image_eq hS hy),
    fun _ hy => and_congr (mem_iff_of_image_eq hF hy) (mem_iff_of_image_eq hS hy)⟩

/-- A point of one surface off the other is good. -/
private theorem isGoodPoint_of_isSurfaceAt {F S : Set E3} (hS : IsClosed S) {p : E3}
    (hp : p ∈ F \ S) (h : IsSurfaceAt F p) : IsGoodPoint (F ∪ S) (F ∩ S) p := by
  obtain ⟨φ, -, hpφ, hφ⟩ := h
  refine isGoodPoint_of_plane (φ := φ.restrOpen Sᶜ hS.isOpen_compl) ⟨hpφ, hp.2⟩
    ((mem_iff_of_image_eq hφ hpφ).1 hp.1) (fun y hy => ?_) fun y hy _ h => hy.2 h.2
  exact ⟨fun h => (mem_iff_of_image_eq hφ hy.1).1 (h.resolve_right hy.2),
    fun h => .inl ((mem_iff_of_image_eq hφ hy.1).2 h)⟩

/-- A segment issuing from a point is eventually on one side of a coordinate plane. -/
private theorem eventually_sign {z v : E3} {i : Fin 3} :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 < z i ∨ z i = 0 ∧ 0 < v i → 0 < (z + t • v) i) ∧
      (z i < 0 ∨ z i = 0 ∧ v i < 0 → (z + t • v) i < 0) := by
  have hc : Tendsto (fun t : ℝ => (z + t • v) i) (𝓝[>] 0) (𝓝 (z i)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => (z + t • v) i).tendsto'
      0 _ (by simp))
  rcases lt_trichotomy (z i) 0 with h | h | h
  · filter_upwards [hc.eventually (eventually_lt_nhds h)] with t ht
    exact ⟨fun h' => absurd h' (by rintro (h' | h') <;> linarith [h']), fun _ => ht⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h, zero_add, lt_irrefl, false_or,
      true_and]
    exact ⟨mul_pos ht, mul_neg_of_pos_of_neg ht⟩
  · filter_upwards [hc.eventually (eventually_gt_nhds h)] with t ht
    exact ⟨fun _ => ht, fun h' => absurd h' (by rintro (h' | h') <;> linarith [h'])⟩

/-- The model colouring of two transverse planes. -/
private theorem isGoodPoint_of_crossing {F S : Set E3} {p : E3}
    (hgood : ∀ x ∈ (F ∪ S) \ (F ∩ S), IsGoodPoint (F ∪ S) (F ∩ S) x)
    {φ : OpenPartialHomeomorph E3 E3} (hp : p ∈ φ.source) (hpK : p ∈ F ∩ S)
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0})
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 1 = 0}) :
    IsGoodPoint (F ∪ S) (F ∩ S) p := by
  obtain ⟨hX, hK⟩ := mem_union_iff hF hS
  have hz : φ p 0 = 0 ∧ φ p 1 = 0 := (hK p hp).1 hpK
  refine isGoodPoint_of_axis (Z := {y | y 0 = 0} ∪ {y | y 1 = 0}) hp hpK hX hK hgood
    inter_subset_left_union (mem_closure_of_segment
      (v := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) ?_)
    (fun w => if 0 < w 0 * w 1 then 0 else 1) (fun w hw => ?_) (fun w hw hw' b => ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [hz.1, hz.2, (mem_Ioi.1 ht).ne']
  · simp only [mem_union, mem_ofPred_eq, not_or] at hw
    have hc : ContinuousAt (fun y : E3 => y 0 * y 1) w := by fun_prop
    rcases lt_or_gt_of_ne (mul_ne_zero hw.1 hw.2) with h | h
    · filter_upwards [hc.eventually (eventually_lt_nhds h)] with y hy
      simp [not_lt_of_ge h.le, not_lt_of_ge hy.le]
    · filter_upwards [hc.eventually (eventually_gt_nhds h)] with y hy
      simp [h, hy]
  · -- along the normal of the plane through `w` the sign of the product takes both values
    have key : ∀ i j : Fin 3, (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) → w i = 0 → w j ≠ 0 →
        ∀ s : ℝ, s ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
          (w + t • (s • EuclideanSpace.single i (1 : ℝ))) 0 *
            (w + t • (s • EuclideanSpace.single i (1 : ℝ))) 1 = t * s * w j := by
      rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hi - s - <;> filter_upwards with t <;> simp [hi] <;> ring
    have hpick : ∀ i j : Fin 3, (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) → w i = 0 → w j ≠ 0 →
        w ∈ closure {w' | w' ∉ ({y | y 0 = 0} ∪ {y | y 1 = 0} : Set E3) ∧
          (if 0 < w' 0 * w' 1 then 0 else 1 : ZMod 2) = b} := by
      intro i j hij hi hj
      refine mem_closure_of_segment (v := (if b = 0 then w j else -w j) •
        EuclideanSpace.single i (1 : ℝ)) ?_
      filter_upwards [key i j hij hi hj (if b = 0 then w j else -w j)
          (by split_ifs <;> simpa using hj),
        self_mem_nhdsWithin] with t ht ht0
      have htpos : 0 < t := ht0
      have hsq : 0 < t * (w j * w j) := mul_pos htpos (mul_self_pos.2 hj)
      refine ⟨fun h => ?_, ?_⟩
      · have : (w + t • ((if b = 0 then w j else -w j) • EuclideanSpace.single i (1 : ℝ))) 0 *
            (w + t • ((if b = 0 then w j else -w j) • EuclideanSpace.single i (1 : ℝ))) 1 = 0 := by
          rcases h with h | h <;> simp only [mem_ofPred_eq] at h <;> rw [h] <;> ring
        rw [ht] at this
        split_ifs at this <;> nlinarith
      · rw [ht]
        rcases zmodTwo_eq_or b with rfl | rfl
        · rw [if_pos]; simp; nlinarith
        · rw [if_neg]; simp; nlinarith
    rcases hw with hw | hw
    · exact hpick 0 1 (.inl ⟨rfl, rfl⟩) hw fun h => hw' ⟨hw, h⟩
    · exact hpick 1 0 (.inr ⟨rfl, rfl⟩) hw fun h => hw' ⟨h, hw⟩

/-- The model colouring of two perpendicular half-planes with one edge. -/
private theorem isGoodPoint_of_edge {F S : Set E3} {p : E3}
    (hgood : ∀ x ∈ (F ∪ S) \ (F ∩ S), IsGoodPoint (F ∪ S) (F ∩ S) x)
    {φ : OpenPartialHomeomorph E3 E3} (hp : p ∈ φ.source) (hpK : p ∈ F ∩ S)
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1})
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 1 = 0 ∧ 0 ≤ y 0}) :
    IsGoodPoint (F ∪ S) (F ∩ S) p := by
  obtain ⟨hX, hK⟩ := mem_union_iff hF hS
  have hK' : ∀ y ∈ φ.source, y ∈ F ∩ S ↔ φ y 0 = 0 ∧ φ y 1 = 0 := fun y hy =>
    (hK y hy).trans ⟨fun h => ⟨h.1.1, h.2.1⟩,
      fun h => ⟨⟨h.1, h.2.ge⟩, h.2, h.1.ge⟩⟩
  have hz := (hK' p hp).1 hpK
  refine isGoodPoint_of_axis (Z := {y | y 0 = 0 ∧ 0 ≤ y 1} ∪ {y | y 1 = 0 ∧ 0 ≤ y 0}) hp hpK hX
    hK' hgood inter_subset_left_union (mem_closure_of_segment
      (v := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) ?_)
    (fun w => if 0 < w 0 ∧ 0 < w 1 then 0 else 1) (fun w hw => ?_) (fun w hw hw' b => ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [hz.1, hz.2, (mem_Ioi.1 ht).ne']
  · simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_le] at hw
    by_cases h : 0 < w 0 ∧ 0 < w 1
    · filter_upwards [((by fun_prop : Continuous fun y : E3 => y 0).continuousAt).eventually
        (eventually_gt_nhds h.1), ((by fun_prop : Continuous fun y : E3 => y 1).continuousAt
        ).eventually (eventually_gt_nhds h.2)] with y hy hy'
      simp [h, hy, hy']
    · have hor : w 0 < 0 ∨ w 1 < 0 := by
        rcases lt_trichotomy (w 0) 0 with h0 | h0 | h0
        · exact .inl h0
        · exact .inr (hw.1 h0)
        · rcases lt_trichotomy (w 1) 0 with h1 | h1 | h1
          · exact .inr h1
          · exact absurd (hw.2 h1) (not_lt_of_ge h0.le)
          · exact absurd ⟨h0, h1⟩ h
      rcases hor with h0 | h0
      · filter_upwards [((by fun_prop : Continuous fun y : E3 => y 0).continuousAt).eventually
          (eventually_lt_nhds h0)] with y hy
        simp [not_lt_of_ge h0.le, not_lt_of_ge hy.le]
      · filter_upwards [((by fun_prop : Continuous fun y : E3 => y 1).continuousAt).eventually
          (eventually_lt_nhds h0)] with y hy
        simp [not_lt_of_ge h0.le, not_lt_of_ge hy.le]
  · have hs : ∃ v : E3, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        w + t • v ∉ ({y | y 0 = 0 ∧ 0 ≤ y 1} ∪ {y | y 1 = 0 ∧ 0 ≤ y 0} : Set E3) ∧
          (if 0 < (w + t • v) 0 ∧ 0 < (w + t • v) 1 then 0 else 1 : ZMod 2) = b := by
      rcases hw with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · have h1' : 0 < w 1 := lt_of_le_of_ne h1 fun h => hw' ⟨h0, h.symm⟩
        refine ⟨(if b = 0 then (1 : ℝ) else -1) • EuclideanSpace.single 0 1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rcases zmodTwo_eq_or b with rfl | rfl
        · simp [h0, h1', h1'.ne', ht, ht.ne', ht.le]
        · simp [h0, h1', h1'.ne', ht.ne', ht.le]
      · have h0' : 0 < w 0 := lt_of_le_of_ne h0 fun h => hw' ⟨h.symm, h1⟩
        refine ⟨(if b = 0 then (1 : ℝ) else -1) • EuclideanSpace.single 1 1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rcases zmodTwo_eq_or b with rfl | rfl
        · simp [h1, h0', h0'.ne', ht, ht.ne', ht.le]
        · simp [h1, h0', h0'.ne', ht.ne', ht.le]
    exact mem_closure_of_segment hs.choose_spec

/-- **The complement of a crossed pair is two-coloured.** -/
theorem IsCrossedPair.exists_isColouring {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}
    {F S : Set E3} (h : IsCrossedPair L c F S) : ∃ B C : Set E3, IsColouring F S B C := by
  have hF := h.isCompact_left.isClosed
  have hS := h.isCompact_right.isClosed
  have hLK : L.carrier ⊆ F ∩ S := h.inter_eq ▸ subset_union_left
  have hgood' : ∀ x ∈ (F ∪ S) \ (F ∩ S), IsGoodPoint (F ∪ S) (F ∩ S) x := by
    rintro x ⟨hx | hx, hx'⟩
    · exact isGoodPoint_of_isSurfaceAt hS ⟨hx, fun hxS => hx' ⟨hx, hxS⟩⟩
        (h.isSurfaceAt_left x ⟨hx, fun hL => hx' (hLK hL)⟩)
    · rw [union_comm, inter_comm]
      exact isGoodPoint_of_isSurfaceAt hF ⟨hx, fun hxF => hx' ⟨hxF, hx⟩⟩
        (h.isSurfaceAt_right x ⟨hx, fun hL => hx' (hLK hL)⟩)
  have hgood : ∀ x ∈ F ∪ S, IsGoodPoint (F ∪ S) (F ∩ S) x := by
    intro x hx
    by_cases hxK : x ∈ F ∩ S
    · have hxK' := hxK
      rw [h.inter_eq] at hxK'
      rcases hxK' with hxL | hxc
      · obtain ⟨φ, -, hxφ, hφF, hφS, -⟩ := h.exists_chart_edge x hxL
        exact isGoodPoint_of_edge hgood' hxφ hxK hφF hφS
      · obtain ⟨φ, -, hxφ, hφF, hφS⟩ := h.exists_chart_crossing x hxc
        exact isGoodPoint_of_crossing hgood' hxφ hxK hφF hφS
    · exact hgood' x ⟨hx, hxK⟩
  obtain ⟨f, hf⟩ := exists_isLocalColouring_univ (hF.union hS) hgood
  refine ⟨{y | y ∉ F ∪ S ∧ f y = 0}, {y | y ∉ F ∪ S ∧ f y = 1}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_colour (hF.union hS) hf 0
  · exact isOpen_colour (hF.union hS) hf 1
  · exact disjoint_left.2 fun y h0 h1 => zero_ne_one (h0.2.symm.trans h1.2)
  · ext y
    rcases zmodTwo_eq_or (f y) with hy | hy <;> simp [hy]
  · exact fun p hp => ⟨hf.mem_closure p ⟨⟨trivial, .inl hp.1⟩, fun h => hp.2 h.2⟩ 0,
      hf.mem_closure p ⟨⟨trivial, .inl hp.1⟩, fun h => hp.2 h.2⟩ 1⟩
  · exact fun p hp => ⟨hf.mem_closure p ⟨⟨trivial, .inr hp.1⟩, fun h => hp.2 h.1⟩ 0,
      hf.mem_closure p ⟨⟨trivial, .inr hp.1⟩, fun h => hp.2 h.1⟩ 1⟩

end Knot.GordonLitherland
