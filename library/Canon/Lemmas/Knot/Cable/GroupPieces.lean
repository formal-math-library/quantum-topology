/-
The complement of a cable curve as the union of an outer and an inner piece.
-/
import Canon.Knot.Cable
import Canon.Lemmas.Knot.Cable.GroupModel
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.TubeOpenEmbedding

/-!
# The two pieces of the complement of a cable curve

Let `C` be the curve of type `(p, q)` on the boundary torus of a tube `T` of a knot `K`, `q > 0`.
The inner piece is the solid torus of radius `3` without the outer parts of the fins over the
curve, and the outer piece is everything off the inner parts of the fins, which contain the core
`K`.  They cover the complement of `C`, and pushing radially out to radius `2` makes the outer
piece homotopy equivalent to the complement of `K`.

* `Knot.Tube.IsTorusCurve.outerPush`: the radial push, from the complement of `K` to that of `C`.
* `Knot.Tube.IsTorusCurve.outerHomotopyEquiv`: the outer piece and the complement of `K`.
-/

open Set Metric Topology unitInterval
open scoped Manifold

namespace Knot.Tube

open CableModel

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1}

/-- A tube of a knot read on `Circle × ℂ`. -/
noncomputable def solidMap (T : Tube L) (m : Circle × ℂ) : M :=
  T 0 (Complex.arg (m.1 : ℂ), m.2)

/-- The value of the solid torus map at `(e^{it}, w)`. -/
theorem solidMap_exp (T : Tube L) (t : ℝ) (w : ℂ) : T.solidMap (Circle.exp t, w) = T 0 (t, w) :=
  T.apply_arg_exp 0 t w

/-- The solid torus map is an open embedding. -/
theorem isOpenEmbedding_solidMap (T : Tube L) : IsOpenEmbedding T.solidMap :=
  T.isOpenEmbedding_apply_arg

/-- Two points of the solid torus with one image are equal. -/
theorem solidMap_injective (T : Tube L) : Function.Injective T.solidMap :=
  T.isOpenEmbedding_solidMap.injective

/-- Shrinking towards the doubled solid torus moves a point radially outwards, and at parameter
`s` at least to radius `2 s`. -/
theorem exists_shrink_scale_two (T : Tube L) (s : ℝ) (z : Circle) {w : ℂ}
    (hw : w ≠ 0) :
    ∃ c : ℝ, 1 ≤ c ∧ (T.scale 2 two_ne_zero).shrink s (T.solidMap (z, w)) =
      T.solidMap (z, (c : ℂ) * w) ∧ 2 * s ≤ ‖(c : ℂ) * w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨max (‖w‖ / 2) s / (‖w‖ / 2), ?_, ?_, ?_⟩
  · rw [one_le_div (by positivity)]
    exact le_max_left _ _
  · have h1 : T.solidMap (z, w) =
        (T.scale 2 two_ne_zero) 0 (Complex.arg (z : ℂ), w / 2) := by
      rw [scale_apply]
      show T 0 _ = T 0 _
      congr 2
      push_cast
      ring
    rw [h1, shrink_apply, scale_apply]
    show T 0 _ = T 0 _
    congr 2
    have h2 : ‖w / 2‖ = ‖w‖ / 2 := by simp
    simp only [radial, h2, Complex.real_smul]
    push_cast
    ring
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 2 * s ≤ 2 * max (‖w‖ / 2) s := by linarith [le_max_right (‖w‖ / 2) s]
      _ = max (‖w‖ / 2) s / (‖w‖ / 2) * ‖w‖ := by
        field_simp

/-- Off the image of a tube the shrinking maps towards the doubled solid torus do nothing. -/
theorem shrink_scale_two_of_notMem (T : Tube L) (s : ℝ) {x : M} (hx : x ∉ range T.solidMap) :
    (T.scale 2 two_ne_zero).shrink s x = x := by
  refine (T.scale 2 two_ne_zero).shrink_of_forall_ne s fun i a ha => hx ?_
  refine ⟨(Circle.exp a.1, ((2 : ℝ) : ℂ) * a.2), ?_⟩
  rw [solidMap_exp, ← ha, Subsingleton.elim i 0]
  rfl

end Coordinates

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {p q : ℤ}

/-- A point of the complement of a knot is off the core of every tube of it. -/
theorem solidMap_snd_ne_zero (T : Tube K) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ K.complement) {m : Circle × ℂ} (hm : T.solidMap m = x) : m.2 ≠ 0 := by
  intro h
  refine (K.mem_complement x).1 hx 0 (Complex.arg (m.1 : ℂ)) ?_
  rw [← T.core, ← hm]
  show T 0 _ = T 0 _
  rw [h]

namespace IsTorusCurve

/-- The points of the curve of type `(p, q)` are the points of the fins of radius `1`. -/
theorem mem_carrier_iff (h : T.IsTorusCurve p q C)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ C.carrier ↔ ∃ m : Circle × ℂ, ‖m.2‖ = 1 ∧ IsDir p q m ∧ T.solidMap m = x := by
  have hexp : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = (Circle.exp θ : ℂ) := fun θ =>
    (Circle.coe_exp θ).symm
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ : ∃ i, ∃ t, C i t = x := by simpa [Link.carrier] using hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨(Circle.exp ((q : ℝ) * t), (Circle.exp ((p : ℝ) * t) : ℂ)), Circle.norm_coe _, ?_,
      ?_⟩
    · have h1 := (isDir_mul_coe_iff (p := p) (q := q) one_pos (Circle.exp ((q : ℝ) * t))
        (Circle.exp ((p : ℝ) * t))).2 (by
          rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, zsmul_eq_mul, zsmul_eq_mul]
          congr 1
          ring)
      simpa using h1
    · rw [solidMap_exp, h, hexp]
  · rintro ⟨⟨z, w⟩, hn, hd, rfl⟩
    have hn' : ‖w‖ = 1 := hn
    let d : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hn'⟩
    have hd' : d ^ q = z ^ p := by
      refine (isDir_mul_coe_iff one_pos z d).1 ?_
      rw [Complex.ofReal_one, one_mul]
      exact hd
    obtain ⟨u, v, huv⟩ : IsCoprime p q := by
      by_contra hc
      exact T.not_torus_of_not_isCoprime 0 1 hc C fun t => by rw [h t, one_mul]
    let s : Circle := d ^ u * z ^ v
    have hs1 : s ^ q = z := by
      rw [mul_zpow, ← zpow_mul, mul_comm u q, zpow_mul, hd', ← zpow_mul, ← zpow_mul, ← zpow_add,
        show p * u + v * q = 1 by linear_combination huv, zpow_one]
    have hs2 : s ^ p = d := by
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm v p, zpow_mul z, ← hd', ← zpow_mul,
        ← zpow_add, show u * p + q * v = 1 by linear_combination huv, zpow_one]
    refine mem_iUnion.2 ⟨0, Complex.arg (s : ℂ), ?_⟩
    rw [h, hexp, ← T.solidMap_exp, ← zsmul_eq_mul, ← zsmul_eq_mul, Circle.exp_zsmul,
      Circle.exp_zsmul, Circle.exp_arg, hs1, hs2]

/-- A point that is pushed radially out to radius at least `2` is off the curve. -/
theorem shrink_mem_complement (h : T.IsTorusCurve p q C) {x : K.complement} :
    (T.scale 2 two_ne_zero).shrink 1 x.1 ∈ C.complement := by
  intro hx
  obtain ⟨m, hn, -, hm⟩ := h.mem_carrier_iff.1 hx
  by_cases hr : x.1 ∈ range T.solidMap
  · obtain ⟨⟨z, w⟩, hw⟩ := hr
    have hw0 : w ≠ 0 := T.solidMap_snd_ne_zero x.2 hw
    obtain ⟨c, -, hc, hc2⟩ := T.exists_shrink_scale_two 1 z hw0
    rw [← hw, hc] at hm
    rw [T.solidMap_injective hm] at hn
    dsimp only at hn
    rw [hn] at hc2
    norm_num at hc2
  · rw [T.shrink_scale_two_of_notMem 1 hr] at hm
    exact hr ⟨m, hm⟩

/-- The push of the complement of the knot out of the solid torus of radius `2` of the tube, as a
map to the complement of a curve on the boundary torus. -/
noncomputable def outerPush (h : T.IsTorusCurve p q C) : C(K.complement, C.complement) where
  toFun x := ⟨(T.scale 2 two_ne_zero).shrink 1 x.1, h.shrink_mem_complement⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp
      ((T.scale 2 two_ne_zero).shrinkHomotopy.continuous.comp (Continuous.prodMk_right (1 : I)))

end IsTorusCurve

/-- The outer piece of the complement of a curve on the boundary torus of the tube `T`: the
points off the parts of radius at most `1` of the fins. -/
def cableOuter (T : Tube K) (p q : ℤ)
    (C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Set C.complement :=
  {x | x.1 ∉ T.solidMap '' {m | ‖m.2‖ ≤ 1 ∧ IsDir p q m}}

/-- The inner piece of the complement of a curve on the boundary torus of the tube `T`. -/
def cableInner (T : Tube K) (p q : ℤ)
    (C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Set C.complement :=
  {x | x.1 ∈ T.solidMap '' inner p q}

/-- The outer piece is open. -/
theorem isOpen_cableOuter (T : Tube K) (p : ℤ) {q : ℤ} (hq : 0 < q)
    (C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsOpen (cableOuter T p q C) := by
  refine IsOpen.preimage continuous_subtype_val
    ((IsCompact.image ?_ T.isOpenEmbedding_solidMap.continuous).isClosed.isOpen_compl)
  refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    ((isClosed_le continuous_snd.norm continuous_const).inter (isClosed_isDir hq)) ?_
  rintro m ⟨hm, -⟩
  exact ⟨mem_univ _, mem_closedBall_zero_iff.2 hm⟩

/-- The inner piece is open. -/
theorem isOpen_cableInner (T : Tube K) (p : ℤ) {q : ℤ} (hq : 0 < q)
    (C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsOpen (cableInner T p q C) :=
  (T.isOpenEmbedding_solidMap.isOpenMap _ (isOpen_inner hq)).preimage continuous_subtype_val

/-- The outer piece is off the core of the tube. -/
theorem cableOuter_mem_complement (hq : 0 < q) (x : ↥(cableOuter T p q C)) :
    x.1.1 ∈ K.complement := by
  rw [Link.mem_complement]
  intro i t ht
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine x.2 ⟨(Circle.exp t, 0), ⟨by simp, isDir_zero hq _⟩, ?_⟩
  rw [solidMap_exp, T.core, ht]

/-- The inclusion of the outer piece into the complement of the knot. -/
def ofCableOuter (hq : 0 < q) :
    C(↥(cableOuter T p q C), K.complement) :=
  ⟨fun x => ⟨x.1.1, cableOuter_mem_complement hq x⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

namespace IsTorusCurve

/-- The two pieces cover the complement of the curve. -/
theorem cableOuter_union_cableInner (h : T.IsTorusCurve p q C) :
    cableOuter T p q C ∪ cableInner T p q C = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  by_cases hx : x.1 ∈ T.solidMap '' {m | ‖m.2‖ ≤ 1 ∧ IsDir p q m}
  · obtain ⟨m, ⟨hm, hd⟩, hmx⟩ := hx
    have hne : ‖m.2‖ ≠ 1 := fun he => x.2 (h.mem_carrier_iff.2 ⟨m, he, hd, hmx⟩)
    exact Or.inr ⟨m, ⟨by linarith, fun _ => lt_of_le_of_ne hm hne⟩, hmx⟩
  · exact Or.inl hx

/-- The image of the inner model lies in the complement of the curve. -/
theorem solidMap_inner_mem (h : T.IsTorusCurve p q C) {m : Circle × ℂ} (hm : m ∈ inner p q) :
    T.solidMap m ∈ C.complement := by
  intro hx
  obtain ⟨m', hn, hd, hm'⟩ := h.mem_carrier_iff.1 hx
  rw [T.solidMap_injective hm'] at hn hd
  exact absurd (hm.2 hd) hn.not_lt

/-- The inner piece is a copy of its model. -/
noncomputable def innerHomeomorph (h : T.IsTorusCurve p q C) :
    ↥(inner p q) ≃ₜ ↥(cableInner T p q C) :=
  let f : ↥(inner p q) → C.complement := fun m => ⟨T.solidMap m.1, h.solidMap_inner_mem m.2⟩
  have hf : IsEmbedding f :=
    (T.isOpenEmbedding_solidMap.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _
  hf.toHomeomorph.trans (Homeomorph.setCongr (by
    ext x
    exact ⟨fun ⟨m, hm⟩ => ⟨m.1, m.2, congrArg Subtype.val hm⟩,
      fun ⟨m, hm, hmx⟩ => ⟨⟨m, hm⟩, Subtype.ext hmx⟩⟩))

/-- The common part of the two pieces is a copy of the model off the fins. -/
noncomputable def offHomeomorph (h : T.IsTorusCurve p q C) :
    ↥(offFins p q) ≃ₜ ↥(cableOuter T p q C ∩ cableInner T p q C) :=
  let f : ↥(offFins p q) → C.complement := fun m =>
    ⟨T.solidMap m.1, h.solidMap_inner_mem (offFins_subset_inner m.2)⟩
  have hf : IsEmbedding f :=
    (T.isOpenEmbedding_solidMap.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _
  hf.toHomeomorph.trans (Homeomorph.setCongr (by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨?_, ⟨m.1, offFins_subset_inner m.2, rfl⟩⟩
      rintro ⟨m', ⟨-, hd⟩, hm'⟩
      exact m.2.2 (T.solidMap_injective hm' ▸ hd)
    · rintro ⟨hA, ⟨m, ⟨hm3, hm1⟩, hmx⟩⟩
      exact ⟨⟨m, hm3, fun hd => hA ⟨m, ⟨(hm1 hd).le, hd⟩, hmx⟩⟩, Subtype.ext hmx⟩))

/-- The pushed points lie in the outer piece. -/
theorem outerPush_mem_cableOuter (h : T.IsTorusCurve p q C) (x : K.complement) :
    h.outerPush x ∈ cableOuter T p q C := by
  rintro ⟨m, ⟨hn, -⟩, hm⟩
  replace hm : T.solidMap m = (T.scale 2 two_ne_zero).shrink 1 x.1 := hm
  by_cases hr : x.1 ∈ range T.solidMap
  · obtain ⟨⟨z, w⟩, hw⟩ := hr
    obtain ⟨c, -, hc, hc2⟩ :=
      T.exists_shrink_scale_two 1 z (T.solidMap_snd_ne_zero x.2 hw)
    rw [← hw, hc] at hm
    rw [T.solidMap_injective hm] at hn
    dsimp only at hn
    linarith
  · rw [T.shrink_scale_two_of_notMem 1 hr] at hm
    exact hr ⟨m, hm⟩

/-- Pushing radially outwards keeps the outer piece off the curve and off the inner fins. -/
theorem shrink_mem_cableOuter (h : T.IsTorusCurve p q C) (hq : 0 < q) (s : ℝ)
    (x : ↥(cableOuter T p q C)) :
    ∃ hC : (T.scale 2 two_ne_zero).shrink s x.1.1 ∈ C.complement,
      (⟨_, hC⟩ : C.complement) ∈ cableOuter T p q C := by
  by_cases hr : x.1.1 ∈ range T.solidMap
  · obtain ⟨⟨z, w⟩, hw⟩ := hr
    obtain ⟨c, hc1, hc, -⟩ := T.exists_shrink_scale_two s z
      (T.solidMap_snd_ne_zero (cableOuter_mem_complement hq x) hw)
    have key : ∀ m : Circle × ℂ, ‖m.2‖ ≤ 1 → IsDir p q m →
        T.solidMap m ≠ (T.scale 2 two_ne_zero).shrink s x.1.1 := by
      intro m hn hd hm
      rw [← hw, hc] at hm
      rw [T.solidMap_injective hm] at hn hd
      refine x.2 ⟨(z, w), ⟨?_, (isDir_smul_iff (lt_of_lt_of_le one_pos hc1) z w).1 hd⟩, hw⟩
      refine le_trans ?_ hn
      show ‖w‖ ≤ ‖(c : ℂ) * w‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hc1)]
      exact le_mul_of_one_le_left (norm_nonneg _) hc1
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨m, hn, hd, hm⟩ := h.mem_carrier_iff.1 hx
      exact key m hn.le hd hm
    · rintro ⟨m, ⟨hn, hd⟩, hm⟩
      exact key m hn hd hm
  · have he := T.shrink_scale_two_of_notMem s hr
    refine ⟨by rw [he]; exact x.1.2, ?_⟩
    rintro ⟨m, -, hm⟩
    exact hr ⟨m, hm.trans he⟩

/-- The push, as a map into the outer piece. -/
noncomputable def toCableOuter (h : T.IsTorusCurve p q C) :
    C(K.complement, ↥(cableOuter T p q C)) :=
  ⟨fun x => ⟨h.outerPush x, h.outerPush_mem_cableOuter x⟩, h.outerPush.continuous.subtype_mk _⟩

/-- The outer piece is homotopy equivalent to the complement of the knot. -/
noncomputable def outerHomotopyEquiv (h : T.IsTorusCurve p q C) (hq : 0 < q) :
    ContinuousMap.HomotopyEquiv K.complement ↥(cableOuter T p q C) where
  toFun := h.toCableOuter
  invFun := ofCableOuter hq
  left_inv := by
    refine ContinuousMap.Homotopic.symm
      ⟨⟨(T.scale 2 two_ne_zero).shrinkHomotopy, fun x => ?_, fun x => rfl⟩⟩
    exact Subtype.ext ((T.scale 2 two_ne_zero).shrink_zero x.1)
  right_inv := by
    have hc : Continuous fun a : I × ↥(cableOuter T p q C) =>
        (T.scale 2 two_ne_zero).shrink a.1 a.2.1.1 :=
      continuous_subtype_val.comp ((T.scale 2 two_ne_zero).shrinkHomotopy.continuous.comp
        (continuous_fst.prodMk ((ofCableOuter (T := T) (C := C) hq).continuous.comp continuous_snd)))
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun a => ⟨⟨_,
        (h.shrink_mem_cableOuter hq a.1 a.2).1⟩,
        (h.shrink_mem_cableOuter hq a.1 a.2).2⟩,
      (hc.subtype_mk _).subtype_mk _⟩, fun x => ?_, fun x => rfl⟩⟩
    exact Subtype.ext (Subtype.ext ((T.scale 2 two_ne_zero).shrink_zero x.1.1))

end IsTorusCurve

end Knot.Tube
