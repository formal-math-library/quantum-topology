/-
The crossing word of a curve with a cut system and its official cutting word.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Lemmas.Skein.FiniteGeneration.CrossingWord
import Canon.Published2.CuttingWord

/-!
# The crossing word of a curve with a cut system

A cut system of an oriented surface has finitely many edges, each given with a chart of the plane
around it.  `Skein.CutSystem.HasWord` describes a closed curve by the edges it crosses from a
starting point on, by whether it passes each time to the upper or to the lower side in the chart,
and by the order of the places on the edges.  The official cutting word
`Published2.CuttingWord.HasWord` is a cyclic word, it reads the directions of the crossings from the
orientation of the surface, and it contains the places themselves.

## Main definitions

* `Published2.Links.CuttingWord.edgeCurve`: the edges of a cut system as curves.
* `Published2.Links.CuttingWord.direction`: the official direction of a crossing.

## Main results

* `Published2.Links.CuttingWord.hasWord_iff`: a curve has a given word, up to the choice of the
  first letter, exactly when it has an official cutting word with the same letters.
-/

open Module Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.CuttingWord

open Manifold.WhitneyPlane (planeOrientation oPlane)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear isomorphism `A` from the plane preserves the orientation if `τ = 1` and reverses it if
`τ = -1`.  So the images of two vectors form a positive basis when `τ` times their determinant is
positive. -/
private theorem exists_basis_iff (A : (ℝ × ℝ) ≃ₗ[ℝ] E)
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {τ : ℤˣ}
    (hw : _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A planeOrientation) = if τ = 1 then w else -w) (x y : ℝ × ℝ) :
    (∃ b : Basis (Fin (finrank ℝ E)) ℝ E, b.orientation = w ∧ List.ofFn b = [A x, A y]) ↔
      0 < ((τ : ℤ) : ℝ) * (x.1 * y.2 - x.2 * y.1) := by
  have h2 : finrank ℝ E = 2 := by rw [← A.finrank_eq]; simp
  set c : Basis (Fin 2) ℝ E := (Basis.finTwoProd ℝ).map A
  have hdet : c.det ![A x, A y] = x.1 * y.2 - x.2 * y.1 := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, c]
    ring
  set e : Fin 2 ≃ Fin (finrank ℝ E) := finCongr h2.symm
  have hc : _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A planeOrientation) = (c.reindex e).orientation := by
    rw [planeOrientation, ← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    ext i
    simp [c, e]
  have key : ∀ b : Basis (Fin (finrank ℝ E)) ℝ E,
      b.orientation = w ↔ 0 < ((τ : ℤ) : ℝ) * c.det (b ∘ e) := fun b => by
    have h1 : (c.reindex e).orientation = b.orientation ↔ 0 < c.det (b ∘ e) := by
      rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    rw [hc] at hw
    rcases Int.units_eq_one_or τ with rfl | rfl
    · rw [if_pos rfl] at hw
      rw [← hw, eq_comm, h1]
      simp
    · rw [if_neg (by decide)] at hw
      rw [show w = -(c.reindex e).orientation from
          ((neg_eq_iff_eq_neg (G := Module.Ray ℝ (E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ))).2 hw).symm,
        ← Basis.orientation_ne_iff_eq_neg, ne_comm, Ne, h1]
      have h0 : c.det (b ∘ e) ≠ 0 := by
        have := c.isUnit_det (b.reindex e.symm)
        rw [show ⇑(b.reindex e.symm) = b ∘ e from funext fun i => by simp] at this
        exact this.ne_zero
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Left.neg_pos_iff, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h h0, le_of_lt⟩
  have hlist : ∀ b : Fin (finrank ℝ E) → E, List.ofFn b = [b (e 0), b (e 1)] := fun b => by
    rw [List.ofFn_congr h2 b]
    simp [List.ofFn_succ, e]
  constructor
  · rintro ⟨b, hb, hl⟩
    rw [hlist, List.cons.injEq, List.cons.injEq] at hl
    rw [← hdet, ← hl.1, ← hl.2.1]
    convert (key b).1 hb using 3
    funext i
    fin_cases i <;> rfl
  · intro h
    have hu : IsUnit (c.det ![A x, A y]) := by
      rw [hdet]
      exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h.ne')
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det c).2 hu
    refine ⟨(Basis.mk hli hsp.ge).reindex e, (key _).2 ?_, ?_⟩
    · rw [← hdet] at h
      convert h using 3
      funext i
      simp
    · rw [hlist]
      simp

/-- The parameter on an edge of a cut system that corresponds to `0 < p < 1`.  The inner points of a
segment have parameters in `(-1, 1)`, those of a ray in `(-1, ∞)`. -/
def edgeParam (ray : Bool) (p : ℝ) : ℝ :=
  bif ray then (2 * p - 1) / (1 - p) else 2 * p - 1

/-- The parameters of the inner points of an edge. -/
private theorem image_edgeParam (ray : Bool) :
    edgeParam ray '' Ioo 0 1 = Skein.edgeDom ray \ Skein.edgeEnds ray := by
  ext x
  cases ray
  · simp only [edgeParam, cond_false, mem_image, mem_Ioo, Skein.edgeDom_false, Skein.edgeEnds_false,
      mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      refine ⟨(x + 1) / 2, ⟨?_, ?_⟩, by ring⟩
      · linarith [lt_of_le_of_ne h0 (Ne.symm h2)]
      · linarith [lt_of_le_of_ne h1 h3]
  · simp only [edgeParam, cond_true, mem_image, mem_Ioo, Skein.edgeDom_true, Skein.edgeEnds_true,
      mem_sdiff, mem_Ici, mem_singleton_iff]
    constructor
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      have h2 : 0 < 1 - p := by linarith
      have h3 : -1 < (2 * p - 1) / (1 - p) := by rw [lt_div_iff₀ h2]; linarith
      exact ⟨h3.le, h3.ne'⟩
    · rintro ⟨h0, h1⟩
      have h2 : 0 < x + 2 := by linarith
      have h3 : 0 < x + 1 := by linarith [lt_of_le_of_ne h0 (Ne.symm h1)]
      refine ⟨(x + 1) / (x + 2), ⟨by positivity, by rw [div_lt_one h2]; linarith⟩, ?_⟩
      field_simp
      ring

/-- The parameter on the edge grows with positive speed. -/
private theorem exists_hasDerivAt_edgeParam (ray : Bool) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (edgeParam ray) c p := by
  have h2 : HasDerivAt (fun p : ℝ => 2 * p - 1) 2 p := by
    simpa using ((hasDerivAt_id p).const_mul 2).sub_const 1
  cases ray
  · exact ⟨2, two_pos, h2⟩
  · have h1 : 0 < 1 - p := by linarith [hp.2]
    refine ⟨_, ?_, h2.div ((hasDerivAt_id p).const_sub 1) h1.ne'⟩
    refine div_pos ?_ (by positivity)
    linarith

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*}
  [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

open scoped Classical in
/-- The sign of a chart of the plane: `1` if it preserves the orientation and `-1` if it reverses
it. -/
def chartSign (o : Manifold.Orientation I F) (ε : ℝ × ℝ → F) : ℤˣ :=
  if oPlane.Preserves o ε then 1 else -1

/-- The differential of a chart of the plane preserves or reverses the orientation at all points. -/
private theorem exists_differential (o : Manifold.Orientation I F) {ε : ℝ × ℝ → F}
    (hε : Skein.IsPlaneChart I ε) (z : ℝ × ℝ) : ∃ A : (ℝ × ℝ) ≃ₗ[ℝ] E,
      (∀ v, A v = mfderiv 𝓘(ℝ, ℝ × ℝ) I ε z v) ∧
      _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A planeOrientation) =
          if chartSign o ε = 1 then o.toFun (ε z) else -o.toFun (ε z) := by
  have h := oPlane.forall_preservesAt_or_forall_neg o (f := ε) (n := ∞) (by simp)
    isPreconnected_univ fun x _ => hε.2 x
  by_cases hp : oPlane.Preserves o ε
  · rw [chartSign, if_pos hp, if_pos rfl]
    exact hp z
  · rw [chartSign, if_neg hp, if_neg (by decide)]
    exact h.resolve_left (fun h => hp fun x => h x (mem_univ x)) z (mem_univ z)

/-- The edges of a cut system as curves; the parameters between `0` and `1` give the inner
points. -/
def edgeCurve (cs : Skein.CutSystem I F) (a : cs.Edge) (p : ℝ) : F :=
  cs.edge a (edgeParam (cs.ray a) p, 0)

/-- A transverse crossing of an edge in the coordinates of the chart around it. -/
private theorem crosses_iff (o : Manifold.Orientation I F) (cs : Skein.CutSystem I F) {k : ℝ → F}
    {s : ℝ} (hk : MDifferentiableAt 𝓘(ℝ, ℝ) I k s) (a : cs.Edge) (η : ℤˣ) (p : ℝ) :
    Published2.CuttingWord.Crosses o (edgeCurve cs) k s (a, η, p) ↔
      p ∈ Ioo 0 1 ∧ k s = edgeCurve cs a p ∧ 0 < -(((chartSign o (cs.edge a) * η : ℤˣ) : ℤ) : ℝ) *
        deriv (fun r => (Skein.planeCoord (cs.edge a) (k r)).2) s := by
  refine and_congr_right fun hp => and_congr_right fun hks => ?_
  have hε := cs.isPlaneChart_edge a
  set ε := cs.edge a with hεa
  set z : ℝ × ℝ := (edgeParam (cs.ray a) p, 0)
  obtain ⟨A, hA, hAo⟩ := exists_differential o hε z
  obtain ⟨c, hc, hcp⟩ := exists_hasDerivAt_edgeParam (cs.ray a) hp
  have hmem : k s ∈ range ε := ⟨z, hks.symm⟩
  have hz : Skein.planeCoord ε (k s) = z := by
    rw [hks]
    exact hε.planeCoord_apply z
  have hd : DifferentiableAt ℝ (fun r => Skein.planeCoord ε (k r)) s :=
    (MDifferentiableAt.comp s ((hε.contMDiffAt_planeCoord hmem).mdifferentiableAt (by simp))
      hk).differentiableAt
  set v := deriv (fun r => Skein.planeCoord ε (k r)) s
  have hεz : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I ε z := hε.contMDiff.mdifferentiableAt (by simp)
  have h1 : Published2.CuttingWord.velocity I k s = A v := by
    have h := HasMFDerivAt.comp s (f := fun r => Skein.planeCoord ε (k r)) (hz.symm ▸
      hεz.hasMFDerivAt) hd.hasDerivAt.hasFDerivAt.hasMFDerivAt
    have h' : ε ∘ (fun r => Skein.planeCoord ε (k r)) =ᶠ[𝓝 s] k := by
      filter_upwards [hk.continuousAt.eventually_mem (hε.isOpen_range.mem_nhds hmem)] with r hr
      exact hε.apply_planeCoord hr
    rw [Published2.CuttingWord.velocity, ← h'.mfderiv_eq, h.mfderiv, hA, ← hz]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I ε _) (one_smul ℝ v)
  have h2 : Published2.CuttingWord.velocity I (edgeCurve cs a) p = A (c, 0) := by
    have h := HasMFDerivAt.comp p (f := fun p => ((edgeParam (cs.ray a) p, 0) : ℝ × ℝ))
      hεz.hasMFDerivAt (hcp.prodMk (hasDerivAt_const p (0 : ℝ))).hasFDerivAt.hasMFDerivAt
    rw [Published2.CuttingWord.velocity]
    refine (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans ?_
    rw [hA]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I ε z) (one_smul ℝ ((c, 0) : ℝ × ℝ))
  have h3 : η • A (c, 0) = A (η • ((c, 0) : ℝ × ℝ)) :=
    (map_zsmul A (η : ℤ) ((c, 0) : ℝ × ℝ)).symm
  have h4 : ∀ x, x = ε z → (o.toFun x : _root_.Orientation ℝ E (Fin (finrank ℝ E))) =
      o.toFun (ε z) := by
    rintro _ rfl
    rfl
  have h5 : v.2 = deriv (fun r => (Skein.planeCoord ε (k r)).2) s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv.symm
  have h6 := exists_basis_iff A hAo v (η • ((c, 0) : ℝ × ℝ))
  rw [← h3, ← h1, ← h2, ← h4 _ hks, h5] at h6
  refine h6.trans ?_
  have h7 : η • ((c, 0) : ℝ × ℝ) = (((η : ℤ) : ℝ) * c, 0) :=
    Prod.ext (zsmul_eq_mul _ _) (smul_zero (η : ℤ) : (η : ℤ) • (0 : ℝ) = 0)
  rw [h7]
  simp only
  rw [mul_zero, zero_sub, Units.val_mul, Int.cast_mul,
    show ((chartSign o ε : ℤ) : ℝ) * -(deriv (fun r => (Skein.planeCoord ε (k r)).2) s *
      (((η : ℤ) : ℝ) * c)) = (-(((chartSign o ε : ℤ) : ℝ) * ((η : ℤ) : ℝ)) *
        deriv (fun r => (Skein.planeCoord ε (k r)).2) s) * c by ring]
  exact mul_pos_iff_of_pos_right hc

omit [IsManifold I ∞ F] in
/-- In the interior of the surface the closure of the inner points of the edges is the graph. -/
private theorem mem_closure_iff (cs : Skein.CutSystem I F) {x : F} (hx : I.IsInteriorPoint x) :
    x ∈ closure (⋃ a, edgeCurve cs a '' Ioo 0 1) ↔ x ∈ cs.graph := by
  have himg : ∀ a, edgeCurve cs a '' Ioo 0 1 =
      (fun y => cs.edge a (y, 0)) '' (cs.dom a \ Skein.edgeEnds (cs.ray a)) := fun a => by
    rw [Skein.CutPiece.dom, ← image_edgeParam, image_image]
    rfl
  rw [closure_iUnion_of_finite, cs.mem_graph_iff, mem_iUnion]
  refine exists_congr fun a => ?_
  rw [himg]
  constructor
  · intro h
    refine (cs.closure_edgeSet_subset a (closure_mono ?_ h)).resolve_right fun hb =>
      (I.disjoint_interior_boundary).notMem_of_mem_left hx hb
    rintro _ ⟨y, hy, rfl⟩
    exact cs.mem_edgeSet_iff.2 ⟨y, hy.1, rfl⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := cs.mem_edgeSet_iff.1 h
    have hc : Continuous fun y : ℝ => cs.edge a (y, 0) :=
      (cs.isPlaneChart_edge a).contMDiff.continuous.comp (by fun_prop)
    refine image_closure_subset_closure_image hc (mem_image_of_mem _ ?_)
    rw [Skein.CutPiece.dom] at hy ⊢
    revert hy
    cases cs.ray a <;> intro hy
    · rw [Skein.edgeDom_false, Skein.edgeEnds_false, Icc_sdiff_both, closure_Ioo (by norm_num)]
      exact hy
    · rw [Skein.edgeDom_true, Skein.edgeEnds_true, Ici_sdiff_left, closure_Ioi]
      exact hy

/-- The cyclic shift of `n` letters by `m` places. -/
def shift {n : ℕ} (m : ℕ) (t : Fin n) : Fin n :=
  ⟨(t + m) % n, Nat.mod_lt _ t.pos⟩

/-- The rotations of a list. -/
private theorem rotate_ofFn {α : Type*} {n : ℕ} (c : Fin n → α) (m : ℕ) :
    (List.ofFn c).rotate m = List.ofFn (c ∘ shift m) :=
  List.ext_getElem (by simp) fun i h h' => by
    simp [List.getElem_rotate, shift]

open scoped Classical in
/-- The official direction in which a curve crosses the edge `a` when, in the chart around the edge,
it passes to the upper side if `up` holds and to the lower side otherwise.  It is `1` if the curve
passes from the left of the edge to its right. -/
def direction (o : Manifold.Orientation I F) (cs : Skein.CutSystem I F) (a : cs.Edge)
    (up : Prop) : ℤˣ :=
  chartSign o (cs.edge a) * if up then -1 else 1

/-- A transverse crossing of an edge in a given direction. -/
private theorem crosses_direction_iff (o : Manifold.Orientation I F) (cs : Skein.CutSystem I F)
    {k : ℝ → F} {s : ℝ} (hk : MDifferentiableAt 𝓘(ℝ, ℝ) I k s) (a : cs.Edge) (up : Prop) (p : ℝ) :
    Published2.CuttingWord.Crosses o (edgeCurve cs) k s (a, direction o cs a up, p) ↔
      p ∈ Ioo 0 1 ∧ k s = edgeCurve cs a p ∧
        deriv (fun r => (Skein.planeCoord (cs.edge a) (k r)).2) s ≠ 0 ∧
        (up ↔ 0 < deriv (fun r => (Skein.planeCoord (cs.edge a) (k r)).2) s) := by
  rw [crosses_iff o cs hk, direction, ← mul_assoc, Int.units_mul_self, one_mul]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  generalize deriv (fun r => (Skein.planeCoord (cs.edge a) (k r)).2) s = d
  by_cases hu : up
  · rw [if_pos hu, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
    exact ⟨fun h => ⟨h.ne', fun _ => h, fun _ => hu⟩, fun h => h.2.1 hu⟩
  · rw [if_neg hu, Units.val_one, Int.cast_one, neg_mul, one_mul, Left.neg_pos_iff]
    exact ⟨fun h => ⟨h.ne, fun h' => absurd h' hu, fun h' => absurd h' h.not_gt⟩,
      fun h => lt_of_le_of_ne (not_lt.1 fun h' => hu (h.2.2 h')) h.1⟩

/-- The cyclic shifts are injective. -/
private theorem injective_shift {n : ℕ} (m : ℕ) : Injective (shift m : Fin n → Fin n) :=
  fun t t' h => Fin.ext ((Nat.ModEq.add_right_cancel' m (congrArg Fin.val h)).eq_of_lt_of_lt
    t.2 t'.2)

/-- Two lists of the same length are related letter by letter. -/
private theorem forall₂_ofFn {α β : Type*} {R : α → β → Prop} {n : ℕ} {f : Fin n → α}
    {g : Fin n → β} : List.Forall₂ R (List.ofFn f) (List.ofFn g) ↔ ∀ i, R (f i) (g i) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, true_and, List.get_ofFn]
  exact ⟨fun h i => h i i.2 i.2, fun h i h₁ _ => h ⟨i, h₁⟩⟩

omit [IsManifold I ∞ F] in
/-- The parameters at which a closed curve meets the graph. -/
private theorem forall_mem_graph_iff (cs : Skein.CutSystem I F) {k : ℝ → F} (hper : Periodic k 1)
    (hint : ∀ s, I.IsInteriorPoint (k s)) {n : ℕ} {s : Fin n → ℝ} :
    (∀ r, r ∈ List.ofFn s ↔ r ∈ Ico 0 1 ∧ k r ∈ closure (⋃ a, edgeCurve cs a '' Ioo 0 1)) ↔
      (∀ t, s t ∈ Ico (0 : ℝ) 1) ∧ ∀ r, k r ∈ cs.graph ↔ ∃ t, ∃ m : ℤ, r = s t + m := by
  simp only [mem_closure_iff cs (hint _), List.mem_ofFn]
  have hk : ∀ r (m : ℤ), k (r + m) = k r := fun r m => by
    simpa using hper.int_mul m r
  constructor
  · intro h
    refine ⟨fun t => ((h _).1 ⟨t, rfl⟩).1, fun r => ⟨fun hr => ?_, ?_⟩⟩
    · rw [← Int.fract_add_floor r, hk] at hr
      obtain ⟨t, ht⟩ := (h _).2 ⟨⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, hr⟩
      exact ⟨t, ⌊r⌋, by rw [ht, Int.fract_add_floor]⟩
    · rintro ⟨t, m, rfl⟩
      rw [hk]
      exact ((h _).1 ⟨t, rfl⟩).2
  · rintro ⟨h1, h2⟩ r
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨h1 t, (h2 _).2 ⟨t, 0, by simp⟩⟩
    · rintro ⟨hr, h⟩
      obtain ⟨t, m, rfl⟩ := (h2 r).1 h
      have h3 : (-1 : ℝ) < m := by linarith [(h1 t).2, hr.1]
      have h4 : (m : ℝ) < 1 := by linarith [(h1 t).1, hr.2]
      have h5 : m = 0 := by
        have h6 : -1 < m := by exact_mod_cast h3
        have h7 : m < 1 := by exact_mod_cast h4
        omega
      exact ⟨t, by simp [h5]⟩

/-- **The two words of a closed curve.**  Let `k` be a differentiable closed curve in the interior
of an oriented surface with a cut system `cs`.  The curve has the crossing word `(a, up, ord)` with
`cs` up to the choice of the first letter if and only if there are places `p t` on the edges, in the
order given by `ord`, such that the official cutting word of `k` along the edges is the cyclic word
of the letters `(a t, ε t, p t)`, where the direction `ε t` is given by `up t`. -/
theorem hasWord_iff (o : Manifold.Orientation I F) (cs : Skein.CutSystem I F) {k : ℝ → F}
    (hk : MDifferentiable 𝓘(ℝ, ℝ) I k) (hper : Periodic k 1) (hint : ∀ s, I.IsInteriorPoint (k s))
    {n : ℕ} (a : Fin n → cs.Edge) (up : Fin n → Prop) (ord : Fin n → Fin n → Prop) :
    (∃ m, cs.HasWord k (a ∘ shift m) (up ∘ shift m) fun t t' => ord (shift m t) (shift m t')) ↔
      ∃ p : Fin n → ℝ, (∀ t t', ord t t' ↔
          edgeParam (cs.ray (a t)) (p t) < edgeParam (cs.ray (a t')) (p t')) ∧
        Published2.CuttingWord.HasWord o (edgeCurve cs) k
          (List.ofFn fun t => (a t, direction o cs (a t) (up t), p t) : List _) := by
  constructor
  · rintro ⟨m, s, ξ, hs, hsI, hcross, hξ, hks, hd, hup, hord⟩
    have hsurj : Surjective (shift m : Fin n → Fin n) :=
      Finite.injective_iff_surjective.1 (injective_shift m)
    have hq : ∀ t, ∃ q ∈ Ioo (0 : ℝ) 1, edgeParam (cs.ray (a (shift m t))) q = ξ t := fun t => by
      have h := hξ t
      rw [Skein.CutPiece.dom, ← image_edgeParam] at h
      exact h
    choose q hq hqξ using hq
    obtain ⟨p, hp⟩ : ∃ p : Fin n → ℝ, ∀ t, p (shift m t) = q t :=
      ⟨q ∘ surjInv hsurj, fun t => congrArg q (injective_shift m (surjInv_eq hsurj _))⟩
    refine ⟨p, hsurj.forall.2 fun t => hsurj.forall.2 fun t' => ?_, hper, List.ofFn s, _,
      Quotient.sound (List.IsRotated.symm ⟨m, rotate_ofFn _ m⟩), List.sortedLT_ofFn_iff.2 hs,
      (forall_mem_graph_iff cs hper hint).2 ⟨hsI, hcross⟩, forall₂_ofFn.2 fun t => ?_⟩
    · rw [hp, hp, hqξ, hqξ]
      exact hord t t'
    · refine (crosses_direction_iff o cs (hk _) _ _ _).2 ⟨hp t ▸ hq t, ?_, hd t, hup t⟩
      rw [edgeCurve, hp, hqξ]
      exact hks t
  · rintro ⟨p, hord, -, t, l, hl, ht, hcross, hf⟩
    obtain ⟨m, rfl⟩ := (Quotient.exact hl).symm
    rw [rotate_ofFn] at hf
    obtain ⟨s, rfl⟩ : ∃ s : Fin n → ℝ, t = List.ofFn s := by
      have h : t.length = n := hf.length_eq.trans (List.length_ofFn)
      subst h
      exact ⟨t.get, (List.ofFn_get t).symm⟩
    obtain ⟨hsI, hcr⟩ := (forall_mem_graph_iff cs hper hint).1 hcross
    have hc := fun t => (crosses_direction_iff o cs (hk _) _ _ _).1 (forall₂_ofFn.1 hf t)
    refine ⟨m, s, fun t => edgeParam (cs.ray (a (shift m t))) (p (shift m t)),
      List.sortedLT_ofFn_iff.1 ht, hsI, hcr, fun t => ?_, fun t => (hc t).2.1,
      fun t => (hc t).2.2.1, fun t => (hc t).2.2.2, fun t t' => hord _ _⟩
    rw [Skein.CutPiece.dom, comp_apply, ← image_edgeParam]
    exact mem_image_of_mem _ (hc t).1

end Published2.Links.CuttingWord
