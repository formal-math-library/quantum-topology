/-
The reflection of the closed disk that exchanges its two boundary arcs, and Whitney disks.
-/
import Canon.Lemmas.HeegaardFloer.MaslovTransport

/-!
# Conjugate Whitney disks

The reflection `z ↦ -z̄` of the closed unit disk fixes `±i`, exchanges the two boundary arcs
between them, commutes with the translations and sends the strip coordinate `s` to `1 - s`.
Composed with it on the right and with a map of the target on the left, a Whitney disk for a
pair of sets becomes one for a pair of sets in the other order.

## Main results

* `HeegaardFloer.Conjugation.stripCoordinate_reflect`: the strip coordinate of a reflected point.
* `HeegaardFloer.Conjugation.isTranslate_conjDisk_iff`: translates correspond.
* `HeegaardFloer.Conjugation.classEquiv`: the bijection of the classes of Whitney disks given
  by a homeomorphism that exchanges the two sets.
-/

open Metric Complex
open scoped ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

/-- The reflection `z ↦ -z̄` of the closed unit disk. -/
noncomputable def reflect : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨-conj (z : ℂ), by simpa using mem_closedBall_zero_iff.1 z.2⟩
  continuous_toFun := by fun_prop

/-- The reflection of a point is minus its conjugate. -/
@[simp] theorem coe_reflect (z : closedBall (0 : ℂ) 1) : (reflect z : ℂ) = -conj (z : ℂ) := rfl

/-- The reflection is an involution. -/
@[simp] theorem reflect_reflect (z : closedBall (0 : ℂ) 1) : reflect (reflect z) = z :=
  Subtype.ext (by simp)

/-- The strip coordinate of a reflected point of the open disk. -/
theorem stripCoordinate_reflect {z : ℂ} (hz : ‖z‖ < 1) :
    stripCoordinate (-conj z) = 1 - stripCoordinate z := by
  set w : ℂ := I * (1 + I * z) / (1 - I * z) with hw
  have hd : 1 - I * z ≠ 0 := fun h => by
    have h1 : (1 : ℂ) = I * z := sub_eq_zero.1 h
    have h2 := congrArg norm h1
    simp only [norm_one, norm_mul, norm_I, one_mul] at h2
    exact hz.ne h2.symm
  have hw' : I * (1 + I * -conj z) / (1 - I * -conj z) = -conj w := by
    simp only [hw, map_div₀, map_mul, map_add, map_sub, map_one, conj_I]
    ring
  have him : 0 < w.im := by
    have hs : z.re ^ 2 + z.im ^ 2 < 1 := by
      have h1 := Complex.sq_norm z
      rw [Complex.normSq_apply] at h1
      nlinarith [norm_nonneg z]
    have hn : 0 < normSq (1 - I * z) := normSq_pos.2 hd
    rw [hw, div_im]
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im, I_re, I_im]
    rw [div_sub_div_same]
    refine div_pos ?_ hn
    nlinarith
  have harg : arg (-conj w) = Real.pi - arg w := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg (by simpa using him), arg_conj,
      if_neg fun h => him.ne' (arg_eq_pi_iff.1 h).2]
    ring
  unfold stripCoordinate
  rw [hw', harg, sub_div, div_self Real.pi_ne_zero]

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- The disk `z ↦ f (u (-z̄))`. -/
noncomputable def conjDisk (f : C(X, X')) (u : C(closedBall (0 : ℂ) 1, X)) :
    C(closedBall (0 : ℂ) 1, X') :=
  f.comp (u.comp reflect)

/-- The value of a conjugate disk. -/
theorem conjDisk_apply (f : C(X, X')) (u : C(closedBall (0 : ℂ) 1, X))
    (z : closedBall (0 : ℂ) 1) : conjDisk f u z = f (u (reflect z)) := rfl

/-- The extension to the plane of a conjugate disk. -/
theorem diskExtension_conjDisk (f : C(X, X')) (u : C(closedBall (0 : ℂ) 1, X)) (z : ℂ) :
    diskExtension (conjDisk f u) z = f (diskExtension u (-conj z)) := by
  have hiff : -conj z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1 := by simp
  unfold diskExtension
  by_cases h : z ∈ closedBall (0 : ℂ) 1
  · rw [dif_pos h, dif_pos (hiff.2 h)]
    rfl
  · rw [dif_neg h, dif_neg fun h' => h (hiff.1 h'), conjDisk_apply]
    exact congrArg (fun t => f (u t)) (Subtype.ext (by simp))

/-- Conjugation by mutually inverse maps is undone by conjugation by the other map. -/
theorem conjDisk_conjDisk (e : X ≃ₜ X') (u : C(closedBall (0 : ℂ) 1, X)) :
    conjDisk (e.symm : C(X', X)) (conjDisk (e : C(X, X')) u) = u :=
  ContinuousMap.ext fun z => by simp [conjDisk_apply]

/-- The conjugation of disks by a homeomorphism, as a bijection. -/
noncomputable def diskEquiv (e : X ≃ₜ X') :
    C(closedBall (0 : ℂ) 1, X) ≃ C(closedBall (0 : ℂ) 1, X') where
  toFun := conjDisk (e : C(X, X'))
  invFun := conjDisk (e.symm : C(X', X))
  left_inv := conjDisk_conjDisk e
  right_inv u := conjDisk_conjDisk e.symm u

/-- The value of the bijection of disks. -/
theorem diskEquiv_apply (e : X ≃ₜ X') (u : C(closedBall (0 : ℂ) 1, X)) :
    diskEquiv e u = conjDisk (e : C(X, X')) u := rfl

/-- The conjugate of a translate is a translate of the conjugate. -/
theorem IsTranslate.conjDisk {f : C(X, X')} {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : IsTranslate u v) : IsTranslate (conjDisk f u) (Conjugation.conjDisk f v) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun z z' hz => congrArg f (h (reflect z) (reflect z') ?_)⟩
  have h1 := congrArg (fun w : ℂ => -conj w) hz
  simp only [map_mul, map_add, map_sub, map_one, conj_I, conj_ofReal] at h1
  simp only [coe_reflect]
  linear_combination h1

/-- Translates correspond under conjugation by a homeomorphism. -/
theorem isTranslate_conjDisk_iff (e : X ≃ₜ X') {u v : C(closedBall (0 : ℂ) 1, X)} :
    IsTranslate (conjDisk (e : C(X, X')) u) (conjDisk (e : C(X, X')) v) ↔ IsTranslate u v := by
  refine ⟨fun h => ?_, IsTranslate.conjDisk⟩
  simpa only [conjDisk_conjDisk] using IsTranslate.conjDisk (f := (e.symm : C(X', X))) h

/-- A map that carries each of two sets into the other set of a second pair carries a Whitney
disk, reflected, to a Whitney disk. -/
theorem isWhitneyDisk_conjDisk {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X} {x' y' : X'}
    (f : C(X, X')) (ha : Set.MapsTo f Tβ Tα') (hb : Set.MapsTo f Tα Tβ') (hx : f x = x')
    (hy : f y = y') {u : C(closedBall (0 : ℂ) 1, X)} (h : IsWhitneyDisk Tα Tβ x y u) :
    IsWhitneyDisk Tα' Tβ' x' y' (conjDisk f u) :=
  ⟨fun z hz => (congrArg f (h.1 (reflect z) (by simp [hz]))).trans hx,
    fun z hz => (congrArg f (h.2.1 (reflect z) (by simp [hz]))).trans hy,
    fun z h1 h2 => ha (h.2.2.2 (reflect z) (by simp [h1]) (by simpa using h2)),
    fun z h1 h2 => hb (h.2.2.1 (reflect z) (by simp [h1]) (by simpa using h2))⟩

/-- A homotopy through Whitney disks gives a homotopy through the conjugate disks. -/
theorem homotopicWith_conjDisk {P : C(closedBall (0 : ℂ) 1, X) → Prop}
    {P' : C(closedBall (0 : ℂ) 1, X') → Prop} (f : C(X, X'))
    (hP : ∀ v, P v → P' (conjDisk f v)) {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : ContinuousMap.HomotopicWith u v P) :
    ContinuousMap.HomotopicWith (conjDisk f u) (conjDisk f v) P' := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun p => f (H (p.1, reflect p.2))
           continuous_toFun := by fun_prop
           map_zero_left := fun z => congrArg f (H.apply_zero (reflect z))
           map_one_left := fun z => congrArg f (H.apply_one (reflect z))
           prop' := fun t => hP _ (H.prop t) }⟩

variable (e : X ≃ₜ X') {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- The inverse of a homeomorphism maps the image of a set into the set. -/
theorem mapsTo_symm {T : Set X} {T' : Set X'} (h : e '' T = T') :
    Set.MapsTo (e.symm : C(X', X)) T' T := by
  rintro _ hx
  obtain ⟨x, hx', rfl⟩ := h.ge hx
  simpa using hx'

/-- The bijection of the classes of Whitney disks from `x` to `y` with those from `e x` to `e y`
for a homeomorphism `e` that exchanges the two sets. -/
noncomputable def classEquiv (ha : e '' Tβ = Tα') (hb : e '' Tα = Tβ') (x y : X) :
    WhitneyClass Tα Tβ x y ≃ WhitneyClass Tα' Tβ' (e x) (e y) where
  toFun := Quot.map
    (fun u => ⟨conjDisk (e : C(X, X')) u.1, isWhitneyDisk_conjDisk _
      (Set.mapsTo_iff_image_subset.2 ha.le) (Set.mapsTo_iff_image_subset.2 hb.le) rfl rfl u.2⟩)
    fun u v h => homotopicWith_conjDisk _ (fun w hw => isWhitneyDisk_conjDisk _
      (Set.mapsTo_iff_image_subset.2 ha.le) (Set.mapsTo_iff_image_subset.2 hb.le) rfl rfl hw) h
  invFun := Quot.map
    (fun u => ⟨conjDisk (e.symm : C(X', X)) u.1, isWhitneyDisk_conjDisk _
      (mapsTo_symm e hb)
      (mapsTo_symm e ha)
      (e.symm_apply_apply x) (e.symm_apply_apply y) u.2⟩)
    fun u v h => homotopicWith_conjDisk _ (fun w hw => isWhitneyDisk_conjDisk _
      (mapsTo_symm e hb)
      (mapsTo_symm e ha)
      (e.symm_apply_apply x) (e.symm_apply_apply y) hw) h
  left_inv φ := by
    induction φ using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (Subtype.ext (conjDisk_conjDisk e u.1))
  right_inv φ := by
    induction φ using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (Subtype.ext (conjDisk_conjDisk e.symm u.1))

/-- The class of a disk goes to the class of its conjugate. -/
theorem classEquiv_mk (ha : e '' Tβ = Tα') (hb : e '' Tα = Tβ') {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hu' : IsWhitneyDisk Tα' Tβ' (e x) (e y) (conjDisk (e : C(X, X')) u)) :
    classEquiv e ha hb x y (Quot.mk _ ⟨u, hu⟩) = Quot.mk _ ⟨conjDisk (e : C(X, X')) u, hu'⟩ :=
  rfl

end Conjugation
end HeegaardFloer
