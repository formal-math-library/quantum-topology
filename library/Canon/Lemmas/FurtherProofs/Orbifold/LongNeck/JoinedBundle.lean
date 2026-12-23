/-
Four-orbifolds with bundles which consist of two others whose ends are joined.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Stretched

/-!
# Joined ends and bundles

Let a four-orbifold `M` with a bundle consist of two others, whose metrics and connections are
products on the ends, and of slices between them.  Then `M` has metrics and connections with necks
of every length between the two parts.  The orbifold `M` may be closed.

## Main definitions

* `FurtherProofs.Orbifold.IsJoin F W' W'' a a' c`: the bundle `F` consists of
  two others, whose ends are joined.
* `FurtherProofs.Orbifold.neckMap W' W'' a a' c k`: the neck `k` of the orbifold.
* `FurtherProofs.Orbifold.neckSlices W' W'' a a' c k`: its slices.
* `FurtherProofs.Orbifold.LongNeck.LiesAlong X W' W'' a a' c`: the long neck `X` lies along the
  necks of the orbifold.

## Main results

* `FurtherProofs.Orbifold.LongNeck.LiesAlong.map_inl`,
  `FurtherProofs.Orbifold.LongNeck.LiesAlong.map_inr`: the ends which are not joined.
* `FurtherProofs.Orbifold.IsJoin.exists_joinsEnds`: the long necks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open FurtherProofs.InstantonKnot (exists_neckPlace)
open FurtherProofs.PropertyP (lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.Orbifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I' N] {S : MetricFrame I' N n} {F : MetricBundle T V}
  {B : MetricBundle S V}

omit [I.Boundaryless] in
private theorem agreesAlong {j : OpenPartialHomeomorph N M} (h : B.IsIdentification F j) :
    B.AgreesAlong F j :=
  ⟨h.toIsIdentification.isPositive, h.isCovered⟩

omit [FiniteDimensional ℝ V] [I.Boundaryless] [I'.Boundaryless] in
/-- Bundles agree if they do so near each point. -/
private theorem agreesAlong_of_forall {j : OpenPartialHomeomorph N M} (h : ∀ x ∈ j.source,
    ∃ i : OpenPartialHomeomorph N M, x ∈ i.source ∧ i =ᶠ[𝓝 x] j ∧ B.AgreesAlong F i) :
    B.AgreesAlong F j :=
  ⟨.of_forall fun x hx =>
    let ⟨i, hi, he, h⟩ := h x hx
    ⟨i, hi, he, h.isPositive⟩, .of_forall fun x hx =>
    let ⟨i, hi, he, h⟩ := h x hx
    ⟨_, .rfl, i, hi, he, h.isCovered⟩⟩

omit [I.Boundaryless] in
/-- A cylinder does not see a change of the time. -/
theorem exists_agreesAlong_cylinder (F : MetricBundle T V) {f : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hc : Convex ℝ S) (hf : ContDiffOn ℝ ∞ f S) (hd : ∀ t ∈ S, 0 < deriv f t) :
    ∃ φ : OpenPartialHomeomorph (ℝ × M) (ℝ × M), (∀ p, p ∈ φ.source ↔ p.1 ∈ S) ∧
      (∀ p, φ p = (f p.1, p.2)) ∧ F.cylinder.AgreesAlong F.cylinder φ := by
  obtain ⟨φ, h1, -, h2, h3⟩ := PropertyP.exists_smooth_inverse hS hc hf hd
  refine ⟨φ.prod (.refl M), fun p => ?_, fun p => ?_, (MetricBundle.AgreesAlong.refl F).prod ?_ h3
    ?_⟩
  · rw [← h1]
    exact and_iff_left (mem_univ _)
  · rw [← h2]
    rfl
  · rwa [h1, h2]
  · rwa [h1, h2]

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The four-orbifold `M` with the bundle `F` consists of the images of `L` and `R` and of slices
between them: the ends `.inl k` of `W'` and `W''` are the two sides of the neck `c k`. -/
structure IsJoin (F : QuaternionBundle T)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (a : OpenPartialHomeomorph L M) (a' : OpenPartialHomeomorph R M)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M) : Prop where
  source_left : a.source = univ
  source_right : a'.source = univ
  agreesAlong_left : F'.AgreesAlong F.toMetricBundle a
  agreesAlong_right : F''.AgreesAlong F.toMetricBundle a'
  disjoint : Disjoint a.target a'.target
  mem_source_neck (k : η) (y : (K k).Slice) : (0, y) ∈ (c k).source
  agreesAlong_neck (k : η) : (K k).bundle.cylinder.AgreesAlong F.toMetricBundle (c k)
  exists_neck_left (k : η) : ∃ r, ∀ t > r, ∀ y,
    c k (-(1 + t)⁻¹, y) = a ((W'.endAt (.inl k)).map (t, y))
  exists_neck_right (k : η) : ∃ r, ∀ t > r, ∀ y,
    c k ((1 + t)⁻¹, y) = a' ((W''.endAt (.inl k)).map (-t, y))
  injective_neck : Injective fun p : Σ k, (K k).Slice => c p.1 (0, p.2)
  /-- The slices in the middle of the necks are the rest of the orbifold. -/
  compl_eq : (a.target ∪ a'.target)ᶜ = ⋃ k, range fun y => c k (0, y)

open scoped Classical in
/-- The necks between the ends of the metrics: the slice at the place `u` is that of the first part
at the time `-u⁻¹ - 1` if `u` is negative, and that of the second one if `u` is positive. -/
def neckMap (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (a : L → M) (a' : R → M)
    (c : ∀ k, ℝ × (K k).Slice → M) (k : η) (p : ℝ × (K k).Slice) : M :=
  if p.1 < 0 then a ((W'.endAt (.inl k)).map (-p.1⁻¹ - 1, p.2))
  else if 0 < p.1 then a' ((W''.endAt (.inl k)).map (1 - p.1⁻¹, p.2)) else c k p

section

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : L → M} {a' : R → M}
  {c : ∀ k, ℝ × (K k).Slice → M} {k : η} {p : ℝ × (K k).Slice}

omit [TopologicalSpace M] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
theorem neckMap_of_neg (hp : p.1 < 0) :
    neckMap W' W'' a a' c k p = a ((W'.endAt (.inl k)).map (-p.1⁻¹ - 1, p.2)) :=
  if_pos hp

omit [TopologicalSpace M] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
theorem neckMap_of_pos (hp : 0 < p.1) :
    neckMap W' W'' a a' c k p = a' ((W''.endAt (.inl k)).map (1 - p.1⁻¹, p.2)) :=
  (if_neg hp.not_gt).trans (if_pos hp)

omit [TopologicalSpace M] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
theorem neckMap_zero {y : (K k).Slice} : neckMap W' W'' a a' c k (0, y) = c k (0, y) :=
  (if_neg (lt_irrefl _)).trans (if_neg (lt_irrefl _))

variable (W' W'' a a' c k) in
/-- The slices of the neck `k`. -/
def neckSlices : Set ((K k).Slice → M) :=
  {φ | φ = (fun y => c k (0, y)) ∨ ∃ t, 0 < t ∧
    (φ = (fun y => a ((W'.endAt (.inl k)).map (t, y))) ∨
      φ = fun y => a' ((W''.endAt (.inl k)).map (-t, y)))}

omit [TopologicalSpace M] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
theorem neckMap_mem_neckSlices {u : ℝ} (hu : |u| < 1) :
    (fun y => neckMap W' W'' a a' c k (u, y)) ∈ neckSlices W' W'' a a' c k := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · have h1 := (one_lt_inv₀ (neg_pos.2 h0)).2 (by linarith)
    rw [inv_neg] at h1
    exact .inr ⟨-u⁻¹ - 1, by linarith, .inl (funext fun _ => neckMap_of_neg h0)⟩
  · exact .inl (funext fun _ => neckMap_zero)
  · have h1 := (one_lt_inv₀ h0).2 hu2
    refine .inr ⟨u⁻¹ - 1, by linarith, .inr (funext fun _ => (neckMap_of_pos h0).trans ?_)⟩
    rw [neg_sub]

end

/-- Up to the time `r` of the joined ends the halves of the long neck `X` lie where `a` and `a'` map
them, and the slices at later times are moved along the necks. -/
structure LongNeck.LiesAlong {T₁ : MetricFrame I M 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
    (X : LongNeck T' s T'' s' T₁ r) (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (a : L → M) (a' : R → M)
    (c : ∀ k, ℝ × (K k).Slice → M) : Prop where
  left_eq {x : L} : (∀ k, x ∈ (W'.endAt (.inl k)).map.target → W'.time x ≤ r) → X.left x = a x
  right_eq {x : R} : (∀ k, x ∈ (W''.endAt (.inl k)).map.target → W''.time x ≤ r) → X.right x = a' x
  exists_left_eq {k : η} {t : ℝ} {y : (K k).Slice} : 0 < t →
    (W'.endAt (.inl k)).map (t, y) ∈ X.left.source →
      ∃ u, |u| < 1 ∧ ∀ y, X.left ((W'.endAt (.inl k)).map (t, y)) = neckMap W' W'' a a' c k (u, y)
  exists_right_eq {k : η} {t : ℝ} {y : (K k).Slice} : 0 < t →
    (W''.endAt (.inl k)).map (-t, y) ∈ X.right.source →
      ∃ u, |u| < 1 ∧ ∀ y,
        X.right ((W''.endAt (.inl k)).map (-t, y)) = neckMap W' W'' a a' c k (u, y)
  /-- In the middle the places change smoothly. -/
  exists_place : ∃ b : ℝ → ℝ, (∀ q ≥ 0, ∀ t ∈ Ioo q (2 * r - q),
    |b t| < (1 + q)⁻¹ ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t) ∧ ∀ t ∈ Ioo 0 (2 * r), ∀ k y,
      X.left ((W'.endAt (.inl k)).map (t, y)) = neckMap W' W'' a a' c k (b t, y)

namespace LongNeck.LiesAlong

variable {T₁ : MetricFrame I M 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T₁ r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : L → M} {a' : R → M}
  {c : ∀ k, ℝ × (K k).Slice → M} (hX : X.LiesAlong W' W'' a a' c) {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends (Sum.elim N N') (Sum.elim ε ε')} (hW : X.HasOuterEnds W' W'' W)
include hX

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- The slices on the first half. -/
theorem left_mem {k : η} {t : ℝ} {y : (K k).Slice} (ht : 0 < t)
    (hx : (W'.endAt (.inl k)).map (t, y) ∈ X.left.source) :
    (fun y => X.left ((W'.endAt (.inl k)).map (t, y))) ∈ neckSlices W' W'' a a' c k := by
  obtain ⟨u, hu, h⟩ := hX.exists_left_eq ht hx
  exact (funext h : _ = _) ▸ neckMap_mem_neckSlices hu

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- The slices on the second half. -/
theorem right_mem {k : η} {t : ℝ} {y : (K k).Slice} (ht : 0 < t)
    (hx : (W''.endAt (.inl k)).map (-t, y) ∈ X.right.source) :
    (fun y => X.right ((W''.endAt (.inl k)).map (-t, y))) ∈ neckSlices W' W'' a a' c k := by
  obtain ⟨u, hu, h⟩ := hX.exists_right_eq ht hx
  exact (funext h : _ = _) ▸ neckMap_mem_neckSlices hu

include hW

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- The other ends of the first part. -/
theorem map_inl {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    (W.endAt (.inl k)).map p = a ((W'.endAt (.inr k)).map p) := by
  refine (hW.apply_left k p hp).trans (hX.left_eq fun l hl => ?_)
  exact (disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl l) (j := .inr k) (by simp)) hl
    ((W'.endAt (.inr k)).map.map_source (((W'.endAt (.inr k)).mem_source_map p).2 hp))).elim

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- The other ends of the second part. -/
theorem map_inr {k : κ'} {p : ℝ × (N' k).Slice} (hp : 0 < ε' k * p.1) :
    (W.endAt (.inr k)).map p = a' ((W''.endAt (.inr k)).map p) := by
  refine (hW.apply_right k p hp).trans (hX.right_eq fun l hl => ?_)
  exact (disjoint_left.1 (W''.isEndSystem.disjoint (i := .inl l) (j := .inr k) (by simp)) hl
    ((W''.endAt (.inr k)).map.map_source (((W''.endAt (.inr k)).mem_source_map p).2 hp))).elim

end LongNeck.LiesAlong

namespace IsJoin

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}

/-- The ends of the first part which are joined. -/
private def leftEnd (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)) (k : η) : T'.End J :=
  (W'.toEnd (.inl k)).toEnd

/-- The ends of the second part which are joined. -/
private def rightEnd (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (k : η) :
    T''.End J :=
  (W''.toEnd (.inl k)).toEnd

variable (h : IsJoin F W' W'' a a' c)
include h

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- Near the middle the necks are those of the orbifold. -/
private theorem neckMap_eventuallyEq (k : η) (y : (K k).Slice) :
    neckMap W' W'' a a' (fun k => c k) k =ᶠ[𝓝 (0, y)] c k := by
  obtain ⟨r₁, h₁⟩ := h.exists_neck_left k
  obtain ⟨r₂, h₂⟩ := h.exists_neck_right k
  have h1 : {p : ℝ × (K k).Slice | |p.1| < (|r₁| + |r₂| + 1)⁻¹} ∈ 𝓝 (0, y) :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds (by
      show |(0 : ℝ)| < _
      rw [abs_zero]
      positivity)
  filter_upwards [h1] with p (hp : |p.1| < _)
  have h2 (h0 : p.1 ≠ 0) : |r₁| + |r₂| + 1 < |p.1|⁻¹ :=
    (lt_inv_comm₀ (by positivity) (abs_pos.2 h0)).2 hp
  rcases lt_trichotomy p.1 0 with h0 | h0 | h0
  · have h4 := h2 h0.ne
    rw [abs_of_neg h0, inv_neg] at h4
    have h5 := h₁ (-p.1⁻¹ - 1) (by linarith [le_abs_self r₁, abs_nonneg r₂]) p.2
    rw [add_sub_cancel, inv_neg, inv_inv, neg_neg] at h5
    exact (neckMap_of_neg h0).trans h5.symm
  · exact (if_neg h0.not_lt).trans (if_neg h0.not_gt)
  · have h4 := h2 h0.ne'
    rw [abs_of_pos h0] at h4
    have h5 := h₂ (p.1⁻¹ - 1) (by linarith [le_abs_self r₂, abs_nonneg r₁]) p.2
    rw [add_sub_cancel, inv_inv, neg_sub] at h5
    exact (neckMap_of_pos h0).trans h5.symm

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
private theorem isJoined :
    IsJoined I (leftEnd W') (rightEnd W'') (fun k => .refl (K k).Slice)
      a a' (neckMap W' W'' a a' (fun k => c k)) := by
  have hl (x : L) : x ∈ a.source := h.source_left ▸ mem_univ x
  have hr (x : R) : x ∈ a'.source := h.source_right ▸ mem_univ x
  have hl' : range a = a.target := by
    rw [← a.image_source_eq_target, h.source_left, image_univ]
  have hr' : range a' = a'.target := by
    rw [← a'.image_source_eq_target, h.source_right, image_univ]
  have h0 (k : η) (y : (K k).Slice) :
      neckMap W' W'' a a' (fun k => c k) k (0, y) = c k (0, y) := neckMap_zero
  refine ⟨⟨?_, ?_, fun _ => rfl, fun k =>
    (K k).bundle.toMetricBundle.isIdentification_refl.toIsIdentification⟩, fun x => ?_, fun x => ?_,
      fun x y hxy => a.injOn (hl x) (hl y) hxy, fun x y hxy => a'.injOn (hr x) (hr y) hxy,
        ?_, fun k y => ?_, ?_, ?_, fun k t y ht ht1 => ?_, fun k t y ht ht1 => ?_⟩
  · exact W'.isEndSystem.disjoint.comp_of_injective Sum.inl_injective
  · exact W''.isEndSystem.disjoint.comp_of_injective Sum.inl_injective
  · obtain ⟨e, he, -⟩ := h.agreesAlong_left.isPositive x (hl x)
    exact he.isLocalDiffeomorphAt
  · obtain ⟨e, he, -⟩ := h.agreesAlong_right.isPositive x (hr x)
    exact he.isLocalDiffeomorphAt
  · rw [hl', hr']
    exact h.disjoint
  · obtain ⟨e, he, -⟩ := (h.agreesAlong_neck k).isPositive _ (h.mem_source_neck k y)
    exact he.isLocalDiffeomorphAt.congr_of_eventuallyEq (neckMap_eventuallyEq h k y)
  · exact fun p q hpq => h.injective_neck ((h0 _ _).symm.trans (hpq.trans (h0 _ _)))
  · rw [hl', hr', h.compl_eq]
    exact iUnion_congr fun k => congrArg range (funext fun y => (h0 k y).symm)
  · have h1 : (leftEnd W' k).sign = 1 := rfl
    rw [h1, one_mul, neg_mul, one_mul]
    refine (neckMap_of_neg (neg_lt_zero.2 ht)).trans ?_
    rw [inv_neg, neg_neg, one_div]
    rfl
  · have h1 : (leftEnd W' k).sign = 1 := rfl
    rw [h1, one_mul, neg_mul, one_mul, neg_sub, one_div]
    exact neckMap_of_pos ht

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- On the necks the bundle is that of the slices. -/
private theorem exists_agreesAlong_neckMap (k : η) {u : ℝ} (hu : |u| < 1) (y : (K k).Slice) :
    ∃ j : OpenPartialHomeomorph (ℝ × (K k).Slice) M, (u, y) ∈ j.source ∧
      j =ᶠ[𝓝 (u, y)] neckMap W' W'' a a' (fun k => c k) k ∧
        (K k).bundle.toMetricBundle.cylinder.AgreesAlong F.toMetricBundle j := by
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · obtain ⟨φ, hφ, hφ', h1⟩ := exists_agreesAlong_cylinder (K k).bundle.toMetricBundle
      (f := fun u => -u⁻¹ - 1) isOpen_Iio (convex_Iio 0)
        ((contDiffOn_id.inv fun t (ht : t < 0) => ht.ne).neg.sub contDiffOn_const)
          fun t (ht : t < 0) => by
            rw [((hasDerivAt_inv ht.ne).fun_neg.sub_const 1).deriv, neg_neg]
            exact inv_pos.2 (even_two.pow_pos ht.ne)
    have h2 := agreesAlong (W'.endAt (.inl k)).isIdentification
    refine ⟨φ.trans ((leftEnd W' k).map.trans a), ⟨(hφ _).2 h0, ?_, h.source_left ▸
      mem_univ _⟩, ?_, h1.trans (h2.trans h.agreesAlong_left)⟩
    · refine ((leftEnd W' k).mem_source_map (φ (u, y))).2 ?_
      rw [hφ']
      have h3 := (one_lt_inv₀ (neg_pos.2 h0)).2 (by linarith)
      rw [inv_neg] at h3
      show 0 < (1 : ℝ) * (-u⁻¹ - 1)
      linarith
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h0] with p hp
      exact (congrArg (fun q => a ((leftEnd W' k).map q)) (hφ' p)).trans
        (neckMap_of_neg hp).symm
  · exact ⟨c k, h.mem_source_neck k y, (neckMap_eventuallyEq h k y).symm, h.agreesAlong_neck k⟩
  · obtain ⟨φ, hφ, hφ', h1⟩ := exists_agreesAlong_cylinder (K k).bundle.toMetricBundle
      (f := fun u => 1 - u⁻¹) isOpen_Ioi (convex_Ioi 0)
        (contDiffOn_const.sub (contDiffOn_id.inv fun t (ht : 0 < t) => ht.ne'))
          fun t (ht : 0 < t) => by
            rw [((hasDerivAt_inv ht.ne').const_sub 1).deriv, neg_neg]
            exact inv_pos.2 (pow_pos ht 2)
    have h2 := agreesAlong (W''.endAt (.inl k)).isIdentification
    refine ⟨φ.trans ((rightEnd W'' k).map.trans a'), ⟨(hφ _).2 h0, ?_, h.source_right ▸
      mem_univ _⟩, ?_, h1.trans (h2.trans h.agreesAlong_right)⟩
    · refine ((rightEnd W'' k).mem_source_map (φ (u, y))).2 ?_
      rw [hφ']
      have h3 := (one_lt_inv₀ h0).2 hu2
      show 0 < (-1 : ℝ) * (1 - u⁻¹)
      linarith
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h0] with p hp
      exact (congrArg (fun q => a' ((rightEnd W'' k).map q)) (hφ' p)).trans
        (neckMap_of_pos hp).symm

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- A map which runs through a neck agrees with the bundle there. -/
private theorem exists_agreesAlong_of_neck {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [FiniteDimensional ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [I₃.Boundaryless] {P : Type*} [TopologicalSpace P] [OrbifoldSpace I₃ P] {S : MetricFrame I₃ P 4}
    {B : MetricBundle S ℍ[ℝ]} {k : η} {e : OpenPartialHomeomorph (ℝ × (K k).Slice) P}
    (he : (K k).bundle.toMetricBundle.cylinder.IsIdentification B e) {f : ℝ → ℝ} {A : Set ℝ}
    (hA : IsOpen A) (hc : Convex ℝ A)
    (hf : ∀ t ∈ A, |f t| < 1 ∧ ContDiffAt ℝ ∞ f t ∧ 0 < deriv f t) {j : OpenPartialHomeomorph P M}
    (hj : ∀ t ∈ A, ∀ y, j (e (t, y)) = neckMap W' W'' a a' (fun k => c k) k (f t, y)) {t : ℝ}
    (ht : t ∈ A) {y : (K k).Slice} (hy : (t, y) ∈ e.source) :
    ∃ i : OpenPartialHomeomorph P M, e (t, y) ∈ i.source ∧ i =ᶠ[𝓝 (e (t, y))] j ∧
      B.AgreesAlong F.toMetricBundle i := by
  obtain ⟨i, hi, hi', h3⟩ := exists_agreesAlong_neckMap h k (hf t ht).1 y
  obtain ⟨φ, hφ, hφ', h4⟩ := exists_agreesAlong_cylinder (K k).bundle.toMetricBundle (f := f)
    hA hc (fun t ht => (hf t ht).2.1.contDiffWithinAt) fun t ht => (hf t ht).2.2
  have h5 : φ.trans i =ᶠ[𝓝 (t, y)] fun p => j (e p) := by
    have h6 : Filter.Tendsto φ (𝓝 (t, y)) (𝓝 (f t, y)) :=
      hφ' (t, y) ▸ φ.continuousAt ((hφ _).2 ht)
    filter_upwards [h6.eventually hi', (hA.preimage continuous_fst).mem_nhds ht] with p hp hpA
    exact hp.trans ((congrArg _ (hφ' p)).trans (hj p.1 hpA p.2).symm)
  have h6 : (t, y) ∈ (φ.trans i).source := ⟨(hφ _).2 ht, by
    show φ (t, y) ∈ i.source
    rwa [hφ']⟩
  refine ⟨e.symm.trans (φ.trans i), ⟨e.map_source hy, ?_⟩, ?_,
    (agreesAlong he).symm.trans (h4.trans h3)⟩
  · show e.symm (e (t, y)) ∈ (φ.trans i).source
    rwa [e.left_inv hy]
  · have h7 := (e.continuousAt_symm (e.map_source hy)).eventually (by rwa [e.left_inv hy])
    filter_upwards [h7, e.open_target.mem_nhds (e.map_source hy)] with p hp hp'
    exact hp.trans (congrArg j (e.right_inv hp'))

variable {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

omit h [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- A long neck whose slices are slices of the necks lies along them. -/
private theorem liesAlong {T₁ : MetricFrame I M 4} {X : LongNeck T' s T'' s' T₁ r} {b : ℝ → ℝ}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s')
    (hb : ∀ t ∈ Ioo 0 (2 * r + 6), |b t| < 1 ∧ ContDiffAt ℝ ∞ b t ∧ 0 < deriv b t)
    (hb0 : ∀ t ∈ Ioc 0 (r + 2), b t = -(1 / (1 + t)))
    (hb1 : ∀ t ∈ Ioc 0 (r + 2), b (2 * r + 6 - t) = 1 / (1 + t))
    (hl : ∀ x ∉ ⋃ k, (leftEnd W' k).map.target, X.left x = a x)
    (hr : ∀ x ∉ ⋃ k, (rightEnd W'' k).map.target, X.right x = a' x)
    (hl' : ∀ k, ∀ t ∈ Ioo 0 (2 * r + 3), ∀ y, X.left ((W'.endAt (.inl k)).map (t, y)) =
      neckMap W' W'' a a' (fun k => c k) k (b t, y))
    (hr' : ∀ k, ∀ t ∈ Ioo 0 (2 * r + 3), ∀ y, X.right ((W''.endAt (.inl k)).map (-t, y)) =
      neckMap W' W'' a a' (fun k => c k) k (b (2 * r + 6 - t), y)) :
    X.LiesAlong W' W'' a a' fun k => c k := by
  have hr₀ := X.pos
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun {k t y} ht hx => ?_, fun {k t y} ht hx => ?_,
    b, fun q hq t ht => ?_, fun t ht k y => hl' k t ⟨ht.1, by linarith [ht.2]⟩ y⟩
  · by_cases hxe : x ∈ ⋃ k, (leftEnd W' k).map.target
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
      rw [show (leftEnd W' k).sign = 1 from rfl, one_mul] at hx ⊢
      have h1 := ((leftEnd W' k).mem_source_map (t, y)).2 (ht.trans_eq (one_mul t).symm)
      have h2 : 1 * t ≤ r := (W'.isEndSystem.apply_map (.inl k) (t, y) h1).symm.trans_le
        (hx k ((leftEnd W' k).map.map_source h1))
      rw [one_mul] at h2
      refine (hl' k t ⟨ht, by linarith⟩ y).trans ?_
      have h3 := hb0 t ⟨ht, by linarith⟩
      rw [neckMap_of_neg (by rw [h3, neg_lt_zero]; positivity), h3, inv_neg, neg_neg, one_div,
        inv_inv, add_sub_cancel_left]
      rfl
    · exact hl x hxe
  · by_cases hxe : x ∈ ⋃ k, (rightEnd W'' k).map.target
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
      have h1 := ((rightEnd W'' k).mem_source_sign_mul y).2 ht
      rw [show (rightEnd W'' k).sign = -1 from rfl, neg_one_mul] at hx h1 ⊢
      have h2 : -1 * -t ≤ r := (W''.isEndSystem.apply_map (.inl k) (-t, y) h1).symm.trans_le
        (hx k ((rightEnd W'' k).map.map_source h1))
      rw [neg_one_mul, neg_neg] at h2
      refine (hr' k t ⟨ht, by linarith⟩ y).trans ?_
      have h3 := hb1 t ⟨ht, by linarith⟩
      rw [neckMap_of_pos (by rw [h3]; positivity), h3, one_div, inv_inv, sub_add_cancel_left]
      rfl
    · exact hr x hxe
  · have h3 := X.isNeckHalf_left.source_eq.subset hx
    have h4 := (lateTime_lt_iff (by linarith)).1 ((hs.apply_map_sign_mul k ht y).symm.trans_lt
      ((congrArg (fun u => s ((leftEnd W' k).map (u, y)) < 2 * r) (one_mul t)).mpr h3))
    exact ⟨b t, (hb t ⟨ht, by linarith⟩).1, hl' k t ⟨ht, by linarith⟩⟩
  · have h3 := X.isNeckHalf_right.source_eq.subset hx
    have h4 := (lateTime_lt_iff (by linarith)).1 ((hs'.apply_map_sign_mul k ht y).symm.trans_lt
      ((congrArg (fun u => s' ((rightEnd W'' k).map (u, y)) < 2 * r) (neg_one_mul t)).mpr h3))
    exact ⟨_, (hb _ ⟨by linarith, by linarith⟩).1, hr' k t ⟨ht, by linarith⟩⟩
  · have hq' : (0 : ℝ) < 1 + q := by linarith
    have ht₁ := ht.1
    have ht₂ := ht.2
    refine ⟨?_, (hb t ⟨by linarith, by linarith⟩).2⟩
    rcases le_or_gt t (r + 2) with h1 | h1
    · rw [hb0 t ⟨by linarith, h1⟩, abs_neg, one_div, abs_of_pos (inv_pos.2 (by linarith))]
      exact inv_strictAnti₀ hq' (by linarith)
    rcases le_or_gt (r + 4) t with h2 | h2
    · have h3 := hb1 (2 * r + 6 - t) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at h3
      rw [h3, one_div, abs_of_pos (inv_pos.2 (by linarith))]
      exact inv_strictAnti₀ hq' (by linarith)
    · have hm : StrictMonoOn b (Ioo 0 (2 * r + 6)) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun t ht => (hb t ht).2.1.continuousAt.continuousWithinAt) fun t ht =>
          (hb t (interior_subset ht)).2.2
      have h3 := hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
      have h4 := hm (b := 2 * r + 6 - (r + 2)) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (show t < _ by linarith)
      rw [hb0 (r + 2) ⟨by linarith, le_rfl⟩] at h3
      rw [hb1 (r + 2) ⟨by linarith, le_rfl⟩] at h4
      refine (abs_lt.2 ⟨h3, h4⟩).trans ?_
      rw [one_div]
      exact inv_strictAnti₀ hq' (by linarith)

/-- **Necks of every length**: metrics and connections on the orbifold whose halves are those of the
two parts.  They lie along the necks of the orbifold. -/
theorem exists_joinsEnds [T2Space M] [Nonempty L] [Nonempty R]
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') (hr : 0 < r) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (X : LongNeck T' s T'' s' T₁ r),
      X.JoinsEnds F₁ W' W'' ∧ F.AgreesAlong F₁.toMetricBundle (.refl M) ∧
        X.LiesAlong W' W'' a a' fun k => c k := by
  obtain ⟨b, hb, hb0', hb1'⟩ := exists_neckPlace (ℓ := 2 * r + 6) (T := r + 2) (by linarith)
  have hb0 (t : ℝ) (ht : t ∈ Ioc 0 2) := hb0' t ⟨ht.1, by linarith [ht.2]⟩
  have hb1 (t : ℝ) (ht : t ∈ Ioc 0 2) := hb1' t ⟨ht.1, by linarith [ht.2]⟩
  have h0 := isJoined h
  obtain ⟨j, j', st, hj, hj', hcov⟩ := h0.exists_isStretched hs hs' hr hb hb0 hb1
  have hF : F'.toMetricBundle.IsIdentification F''.toMetricBundle (j.trans j'.symm) :=
    st.isIdentification h0.toAreOpposite (B := fun k => (K k).bundle.toMetricBundle)
      (B' := fun k => (K k).bundle.toMetricBundle)
      (fun k => (W'.endAt (.inl k)).isIdentification)
      (fun k => (W''.endAt (.inl k)).isIdentification)
      fun k => (K k).bundle.toMetricBundle.isIdentification_refl
  have hl : F'.AgreesAlong F.toMetricBundle j := agreesAlong_of_forall fun x hx => by
    by_cases hxe : x ∈ ⋃ k, (leftEnd W' k).map.target
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
      have h1 : (leftEnd W' k).sign = 1 := rfl
      have h2 := (lateTime_lt_iff (by linarith)).1
        ((hs.apply_map_sign_mul k ht y).symm.trans_lt (hj.le hx))
      rw [h1, one_mul]
      refine exists_agreesAlong_of_neck h (W'.endAt (.inl k)).isIdentification (f := b) isOpen_Ioo
        (convex_Ioo 0 (2 * r + 3)) (fun t ht => hb t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht y => ?_)
          ⟨ht, by linarith⟩ (((leftEnd W' k).mem_source_map _).2 (by rwa [h1, one_mul]))
      have h3 := (st.apply_map_left k t y ht).2
      rwa [h1, one_mul, one_mul] at h3
    · exact ⟨a, h.source_left ▸ mem_univ x, (h0.eventuallyEq_left st hr hs hb0 hxe).symm,
        h.agreesAlong_left⟩
  have hr' : F''.AgreesAlong F.toMetricBundle j' := agreesAlong_of_forall fun x hx => by
    by_cases hxe : x ∈ ⋃ k, (rightEnd W'' k).map.target
    · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
      have h1 : (rightEnd W'' k).sign = -1 := rfl
      have h2 := (lateTime_lt_iff (by linarith)).1
        ((hs'.apply_map_sign_mul k ht y).symm.trans_lt (hj'.le hx))
      refine exists_agreesAlong_of_neck h (W''.endAt (.inl k)).isIdentification
        (f := fun u => b (u + (2 * r + 6))) isOpen_Ioo (convex_Ioo (-(2 * r + 3)) 0)
          (fun u hu => ?_) (fun u hu y => ?_) ?_ (((rightEnd W'' k).mem_source_sign_mul y).2 ht)
      · obtain ⟨h3, h4, h5⟩ := hb (u + (2 * r + 6)) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact ⟨h3, h4.comp u (contDiffAt_id.add contDiffAt_const), by rwa [deriv_comp_add_const]⟩
      · have h3 := (st.apply_map_right k (u + (2 * r + 6)) y
          ⟨by linarith [hu.1], by linarith [hu.2]⟩).2
        rwa [show (leftEnd W' k).sign = 1 from rfl, one_mul, one_mul, add_sub_cancel_right] at h3
      · rw [h1, neg_one_mul]
        exact ⟨by linarith, by linarith⟩
    · exact ⟨a', h.source_right ▸ mem_univ x, (h0.eventuallyEq_right st hr hs' hb1 hxe).symm,
        h.agreesAlong_right⟩
  obtain ⟨T₁, F₁, ⟨hT₁, hF₁⟩, h1, h2⟩ := QuaternionBundle.exists_isIdentification_pair
    hl.isPositive hl.isCovered hr'.isPositive hr'.isCovered hcov hF
  obtain ⟨X, hX, hX'⟩ := st.exists_longNeck h0.toAreOpposite hs hs' hr hj hj'
    h1.toIsIdentification h2.toIsIdentification hcov
  subst hX hX'
  have hl₁ (k : η) (t : ℝ) (y : (K k).Slice) (ht : t ∈ Ioo 0 (2 * r + 3)) :
      X.left ((W'.endAt (.inl k)).map (t, y)) =
        neckMap W' W'' a a' (fun k => c k) k (b t, y) := by
    have h3 := (st.apply_map_left k t y ht).2
    rwa [show (leftEnd W' k).sign = 1 from rfl, one_mul, one_mul] at h3
  have hr₁ (k : η) (t : ℝ) (y : (K k).Slice) (ht : t ∈ Ioo 0 (2 * r + 3)) :
      X.right ((W''.endAt (.inl k)).map (-t, y)) =
        neckMap W' W'' a a' (fun k => c k) k (b (2 * r + 6 - t), y) := by
    have h3 := (st.apply_map_right k (2 * r + 6 - t) y ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
    rwa [show (leftEnd W' k).sign = 1 from rfl, one_mul, one_mul, sub_sub_cancel_left] at h3
  refine ⟨T₁, F₁, X, ⟨h1, h2, hs, hs', fun k t y ht => ?_⟩, ⟨hT₁.symm, hF₁⟩, ?_⟩
  · have h3 := hr₁ k (2 * r + 6 - t) y ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [neg_sub, sub_sub_cancel] at h3
    exact (hl₁ k t y ⟨by linarith [ht.1], ht.2⟩).trans h3.symm
  · exact liesAlong hs hs' hb hb0' hb1' (fun x hx => (st.apply_left x hx).2)
      (fun x hx => (st.apply_right x hx).2) (fun k t ht y => hl₁ k t y ht)
        fun k t ht y => hr₁ k t y ht

end IsJoin

end FurtherProofs.Orbifold
