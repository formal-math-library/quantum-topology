/-
Lemmas on the conjugacy class of the fundamental group determined by a free loop.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Contractible

/-!
# Free loops and the fundamental group: lemmas

Lemmas on `FundamentalGroup.RepresentsLoop g γ`, the relation between an element `g` of the
fundamental group `π₁(X, x₀)` and a free loop `γ : C(Circle, X)` that says that `g` lies in the
conjugacy class determined by `γ`.

## Main results

* `FundamentalGroup.representsLoop_iff_exists_hom`: reformulation in the fundamental groupoid.
* `FundamentalGroup.RepresentsLoop.conj`, `FundamentalGroup.RepresentsLoop.isConj`,
  `FundamentalGroup.RepresentsLoop.iff_isConj`: the representatives of a free loop form a full
  conjugacy class.
* `FundamentalGroup.representsLoop_mulEquivOfPath_iff`: independence of the base point.
* `FundamentalGroup.RepresentsLoop.map`: naturality under continuous maps.
* `FundamentalGroup.representsLoop_map_homeomorph_iff`: invariance under homeomorphisms.
* `FundamentalGroup.exists_representsLoop`: existence in a path-connected space.
* `FundamentalGroup.circleLoop_homotopic_refl_iff`,
  `FundamentalGroup.RepresentsLoop.eq_one_iff_nullhomotopic`: a representative is trivial exactly
  when the free loop is homotopic to a constant map.
* `FundamentalGroup.RepresentsLoop.inv`: the inverse represents the loop run backwards.
-/

open CategoryTheory Topology unitInterval

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of the loop `t ↦ γ (exp (2πit))` in the fundamental group at `γ 1`. -/
noncomputable def circleClass (γ : C(Circle, X)) : FundamentalGroup X (γ 1) :=
  fromPath (Path.Homotopic.Quotient.mk (circleLoop γ))

/-- The change of base point along a path `q` from `x₀` to `x₁` sends the class `g` to the class
of the loop running back along `q`, around `g`, and forth along `q`. -/
theorem fundamentalGroupMulEquivOfPath_eq_comp {x₀ x₁ : X} (q : Path x₀ x₁)
    (g : FundamentalGroup X x₀) :
    fundamentalGroupMulEquivOfPath q g =
      Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) ≫ toArrow g ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) :=
  rfl

/-- An element `g` represents the free loop `γ` exactly when some morphism `q` of the fundamental
groupoid from the base point to `γ 1` conjugates `g` to the class of the loop. -/
theorem representsLoop_iff_exists_hom {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)} :
    RepresentsLoop g γ ↔
      ∃ q : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (γ 1),
        Groupoid.inv q ≫ toArrow g ≫ q = toArrow (circleClass γ) := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q), hq⟩
  · rintro ⟨q, hq⟩
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact ⟨q, hq⟩

/-- The class of the loop around `γ` represents `γ`. -/
theorem representsLoop_circleClass (γ : C(Circle, X)) : RepresentsLoop (circleClass γ) γ := by
  refine representsLoop_iff_exists_hom.2 ⟨𝟙 _, ?_⟩
  simp

/-- Conjugates of a representative of a free loop represent the same free loop. -/
theorem RepresentsLoop.conj {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) (a : FundamentalGroup X x₀) : RepresentsLoop (a * g * a⁻¹) γ := by
  obtain ⟨q, hq⟩ := representsLoop_iff_exists_hom.1 h
  refine representsLoop_iff_exists_hom.2 ⟨Groupoid.inv (toArrow a) ≫ q, ?_⟩
  rw [← hq]
  show Groupoid.inv (Groupoid.inv (toArrow a) ≫ q) ≫
    (Groupoid.inv (toArrow a) ≫ toArrow g ≫ toArrow a) ≫ Groupoid.inv (toArrow a) ≫ q = _
  simp

/-- Any two representatives of a free loop are conjugate. -/
theorem RepresentsLoop.isConj {x₀ : X} {g g' : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) (h' : RepresentsLoop g' γ) : IsConj g g' := by
  obtain ⟨q, hq⟩ := representsLoop_iff_exists_hom.1 h
  obtain ⟨q', hq'⟩ := representsLoop_iff_exists_hom.1 h'
  refine isConj_iff.2 ⟨fromArrow (q ≫ Groupoid.inv q'), ?_⟩
  have h1 : toArrow g' = q' ≫ toArrow (circleClass γ) ≫ Groupoid.inv q' := by
    rw [← hq']; simp
  have h2 : toArrow g = q ≫ toArrow (circleClass γ) ≫ Groupoid.inv q := by
    rw [← hq]; simp
  show Groupoid.inv (q ≫ Groupoid.inv q') ≫ toArrow g ≫ (q ≫ Groupoid.inv q') = toArrow g'
  rw [h1, h2]
  simp

/-- The representatives of a free loop form a full conjugacy class. -/
theorem RepresentsLoop.iff_isConj {x₀ : X} {g g' : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) : RepresentsLoop g' γ ↔ IsConj g g' := by
  refine ⟨fun h' => h.isConj h', fun hc => ?_⟩
  obtain ⟨a, ha⟩ := isConj_iff.1 hc
  rw [← ha]
  exact h.conj a

/-- Representing a free loop is compatible with the change of base point along a path. -/
theorem representsLoop_mulEquivOfPath_iff {x₀ x₁ : X} (p : Path x₀ x₁)
    {g : FundamentalGroup X x₀} {γ : C(Circle, X)} :
    RepresentsLoop (fundamentalGroupMulEquivOfPath p g) γ ↔ RepresentsLoop g γ := by
  rw [representsLoop_iff_exists_hom, representsLoop_iff_exists_hom]
  have key : toArrow (fundamentalGroupMulEquivOfPath p g) =
      Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) ≫ toArrow g ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) := rfl
  rw [key]
  generalize FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = P
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨P ≫ q, ?_⟩
    rw [← hq]
    simp
  · rintro ⟨q, hq⟩
    refine ⟨Groupoid.inv P ≫ q, ?_⟩
    rw [← hq]
    simp

/-- A continuous map carries representatives of a free loop to representatives of its image. -/
theorem RepresentsLoop.map {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) (f : C(X, Y)) :
    RepresentsLoop (FundamentalGroup.map f x₀ g) (f.comp γ) := by
  obtain ⟨q, hq⟩ := representsLoop_iff_exists_hom.1 h
  refine representsLoop_iff_exists_hom.2 ⟨(FundamentalGroupoid.map f).map q, ?_⟩
  have key : Groupoid.inv ((FundamentalGroupoid.map f).map q) ≫
      (FundamentalGroupoid.map f).map (toArrow g) ≫ (FundamentalGroupoid.map f).map q =
      (FundamentalGroupoid.map f).map (toArrow (circleClass γ)) := by
    rw [← hq, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_comp, Functor.map_comp,
      Functor.map_inv]
  exact key

/-- In a path-connected space every free loop is represented at every base point. -/
theorem exists_representsLoop [PathConnectedSpace X] (x₀ : X) (γ : C(Circle, X)) :
    ∃ g : FundamentalGroup X x₀, RepresentsLoop g γ := by
  let q : Path x₀ (γ 1) := PathConnectedSpace.somePath x₀ (γ 1)
  exact ⟨(fundamentalGroupMulEquivOfPath q).symm (circleClass γ), q, by
    rw [MulEquiv.apply_symm_apply]; rfl⟩

/-- The map `(s, t) ↦ (s, exp (2πit))` from the unit square onto the cylinder. -/
noncomputable def squareToCylinder : C(I × I, I × Circle) :=
  ⟨fun p => (p.1, Circle.exp (2 * Real.pi * p.2)), by fun_prop⟩

/-- Every point of the circle is `exp (2πit)` for some `t` in the unit interval. -/
theorem exists_unitInterval_exp_eq (z : Circle) : ∃ t : I, Circle.exp (2 * Real.pi * t) = z := by
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := Complex.arg_le_pi (z : ℂ)
  rcases le_or_gt 0 (Complex.arg (z : ℂ)) with h | h
  · refine ⟨⟨Complex.arg (z : ℂ) / (2 * Real.pi), by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · show Circle.exp (2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi))) = z
      rw [mul_div_cancel₀ _ (by positivity)]
      exact Circle.exp_arg z
  · refine ⟨⟨Complex.arg (z : ℂ) / (2 * Real.pi) + 1, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ Complex.arg (z : ℂ) / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · have : Complex.arg (z : ℂ) / (2 * Real.pi) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      linarith
    · show Circle.exp (2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi) + 1)) = z
      rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one, Circle.exp_add_two_pi]
      exact Circle.exp_arg z

theorem squareToCylinder_surjective : Function.Surjective squareToCylinder := by
  rintro ⟨s, z⟩
  obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
  exact ⟨(s, t), rfl⟩

theorem isQuotientMap_squareToCylinder : IsQuotientMap squareToCylinder :=
  (squareToCylinder.continuous.isClosedMap).isQuotientMap squareToCylinder.continuous
    squareToCylinder_surjective

/-- Two points of the unit interval with the same image under `t ↦ exp (2πit)` are equal or are
the two end points. -/
theorem eq_or_of_exp_eq {t t' : I} (h : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t')) :
    t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hm' : (t : ℝ) = t' + m := by
    have : 2 * Real.pi * ((t : ℝ) - (t' + m)) = 0 := by linarith
    have h2 : (t : ℝ) - (t' + m) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · exact h
    linarith
  have ht := t.2
  have ht' := t'.2
  have hm1 : (m : ℝ) ≤ 1 := by linarith [ht.2, ht'.1]
  have hm2 : (-1 : ℝ) ≤ m := by linarith [ht.1, ht'.2]
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm2' : -1 ≤ m := by exact_mod_cast hm2
  have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl | rfl
  · right; left
    push_cast at hm'
    exact ⟨Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, ht'.2]),
      Subtype.ext (show (t' : ℝ) = 1 by linarith [ht.1, ht'.2])⟩
  · left
    exact Subtype.ext (by simpa using hm')
  · right; right
    push_cast at hm'
    exact ⟨Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, ht'.1]),
      Subtype.ext (show (t' : ℝ) = 0 by linarith [ht.2, ht'.1])⟩

/-- The loop around a circle map `γ` is homotopic to a constant loop, relative to its end points,
exactly when `γ` is freely homotopic to a constant map. -/
theorem circleLoop_homotopic_refl_iff (γ : C(Circle, X)) :
    (circleLoop γ).Homotopic (Path.refl (γ 1)) ↔ γ.Nullhomotopic := by
  constructor
  · rintro ⟨H⟩
    have hfac : Function.FactorsThrough H.toContinuousMap squareToCylinder := by
      rintro ⟨s, t⟩ ⟨s', t'⟩ h
      have hs : s = s' := congrArg Prod.fst h
      have ht : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') := congrArg Prod.snd h
      subst hs
      rcases eq_or_of_exp_eq ht with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · show H (s, 0) = H (s, 1)
        rw [H.source, H.target]
      · show H (s, 1) = H (s, 0)
        rw [H.source, H.target]
    let K : C(I × Circle, X) := isQuotientMap_squareToCylinder.lift H.toContinuousMap hfac
    have hK : ∀ (s t : I), K (s, Circle.exp (2 * Real.pi * t)) = H (s, t) := fun s t =>
      congrFun (congrArg DFunLike.coe
        (isQuotientMap_squareToCylinder.lift_comp H.toContinuousMap hfac)) (s, t)
    refine ⟨γ 1, ⟨{ toContinuousMap := K, map_zero_left := fun z => ?_, map_one_left := fun z => ?_ }⟩⟩
    · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      exact (hK 0 t).trans (H.apply_zero t)
    · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      exact (hK 1 t).trans (H.apply_one t)
  · rintro ⟨c, ⟨F⟩⟩
    have h := Path.Homotopic.map_trans_evalAt F (circleLoop (ContinuousMap.id Circle))
    have e1 : (circleLoop (ContinuousMap.id Circle)).map (map_continuous γ) = circleLoop γ := rfl
    have e2 : (circleLoop (ContinuousMap.id Circle)).map
        (map_continuous (ContinuousMap.const Circle c)) = Path.refl c := by
      ext t; rfl
    rw [e2] at h
    have h' : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (circleLoop γ)) :
        FundamentalGroupoid.mk (γ 1) ⟶ FundamentalGroupoid.mk (γ 1)) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt 1)) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt 1)) ≫ 𝟙 _ :=
      Quotient.sound h
    rw [Category.comp_id] at h'
    have h'' : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (circleLoop γ)) :
        FundamentalGroupoid.mk (γ 1) ⟶ FundamentalGroupoid.mk (γ 1)) = 𝟙 _ := by
      have := congrArg (· ≫ Groupoid.inv
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt 1)))) h'
      simpa using this
    exact Quotient.exact h''


/-- A representative of a free loop is trivial exactly when the loop is freely homotopic to a
constant map. -/
theorem RepresentsLoop.eq_one_iff_nullhomotopic {x₀ : X} {g : FundamentalGroup X x₀}
    {γ : C(Circle, X)} (h : RepresentsLoop g γ) : g = 1 ↔ γ.Nullhomotopic := by
  obtain ⟨q, hq⟩ := h
  rw [← circleLoop_homotopic_refl_iff, ← (fundamentalGroupMulEquivOfPath q).map_eq_one_iff, hq]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- If `g` represents the free loop `γ`, then `g⁻¹` represents the loop run backwards: any circle
map `γ'` with `γ' z = γ z⁻¹`. -/
theorem RepresentsLoop.inv {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (h : RepresentsLoop g γ) (hγ' : ∀ z, γ' z = γ z⁻¹) : RepresentsLoop g⁻¹ γ' := by
  obtain ⟨q, hq⟩ := h
  have key : ∀ (y : X) (c' : Path y y) (e : y = γ 1), (∀ t, c' t = (circleLoop γ).symm t) →
      ∃ q' : Path x₀ y, fundamentalGroupMulEquivOfPath q' g⁻¹ =
        fromPath (Path.Homotopic.Quotient.mk c') := by
    intro y c' e hc'
    subst e
    refine ⟨q, ?_⟩
    have : c' = (circleLoop γ).symm := by ext t; exact hc' t
    rw [map_inv, hq, this]
    rfl
  refine key (γ' 1) (circleLoop γ') (by rw [hγ', inv_one]) fun t => ?_
  show γ' (Circle.exp (2 * Real.pi * t)) = γ (Circle.exp (2 * Real.pi * (σ t : I)))
  rw [hγ']
  congr 1
  rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]


/-- A homeomorphism preserves and reflects the relation between elements of the fundamental
group and free loops. -/
theorem representsLoop_map_homeomorph_iff (e : X ≃ₜ Y) {x₀ : X} {g : FundamentalGroup X x₀}
    {γ : C(Circle, X)} :
    RepresentsLoop (FundamentalGroup.map (e : C(X, Y)) x₀ g) ((e : C(X, Y)).comp γ) ↔
      RepresentsLoop g γ := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨q', -⟩ := id h
  -- a path from the base point to the loop, and the element that it determines
  let q : Path x₀ (γ 1) := (q'.map e.symm.continuous).cast (e.symm_apply_apply x₀).symm
    (e.symm_apply_apply (γ 1)).symm
  have h₂ : RepresentsLoop ((fundamentalGroupMulEquivOfPath q).symm (circleClass γ)) γ :=
    ⟨q, by rw [MulEquiv.apply_symm_apply]; rfl⟩
  obtain ⟨a, ha⟩ := isConj_iff.1 ((h₂.map (e : C(X, Y))).isConj h)
  obtain ⟨b, rfl⟩ := (map_homeomorph_bijective e x₀).2 a
  rw [← map_inv, ← map_mul, ← map_mul] at ha
  have hg : b * (fundamentalGroupMulEquivOfPath q).symm (circleClass γ) * b⁻¹ = g :=
    (map_homeomorph_bijective e x₀).1 ha
  rw [← hg]
  exact h₂.conj b

end FundamentalGroup
