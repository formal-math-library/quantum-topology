import Canon.Lemmas.StableHomotopy.Loop
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Families of closed paths

A family of closed paths in a space `Z`, with parameters in `X`, is a map from the product of `X`
with the circle to `Z`. If the points at which the paths begin can be joined to a base point,
continuously in the parameter, then the family is homotopic to a family of loops at the base point.
-/

open Topology
open scoped unitInterval

noncomputable section

namespace FurtherTheory

namespace CircleFamily

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

variable (X) in
/-- The map of the cylinder over `X` onto the product of `X` with the circle. -/
def glue : C(X × I, X × UnitAddCircle) :=
  ⟨fun a => (a.1, ((a.2 : ℝ) : UnitAddCircle)), by fun_prop⟩

/-- The product with the circle is a quotient of the cylinder. -/
theorem isQuotientMap_glue : IsQuotientMap (glue X) := by
  have h : Continuous fun t : I => ((t : ℝ) : UnitAddCircle) := by fun_prop
  refine (isProperMap_id.prodMap h.isProperMap).isClosedMap.isQuotientMap (glue X).continuous
    (Function.surjective_id.prodMap fun k => ?_)
  have h := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
  rw [zero_add] at h
  obtain ⟨t, ht, rfl⟩ := h.ge (Set.mem_univ k)
  exact ⟨⟨t, ht⟩, rfl⟩

omit [TopologicalSpace Z] in
/-- Maps out of the product with the circle agree if they agree on the cylinder. -/
theorem ext {f g : X × UnitAddCircle → Z} (h : ∀ a, f (glue X a) = g (glue X a)) : f = g :=
  isQuotientMap_glue.surjective.injective_comp_right (funext h)

section Lift

variable (w : C(X × I, Z)) (hw : ∀ x, w (x, 0) = w (x, 1))

include hw in
/-- A map from the cylinder that agrees on the two ends factors through the product with the
circle. -/
theorem factorsThrough_glue : Function.FactorsThrough w (glue X) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain rfl : x = y := congrArg Prod.fst h
  replace h : ((s : ℝ) : UnitAddCircle) = (t : ℝ) := congrArg Prod.snd h
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  rw [zsmul_one] at hm
  obtain ⟨s, hs, hs'⟩ := s
  obtain ⟨t, ht, ht'⟩ := t
  replace hm : (m : ℝ) = -s + t := hm
  have h₁ : -2 < m := by exact_mod_cast (show (-2 : ℝ) < m by linarith)
  have h₂ : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · obtain rfl : s = 1 := by push_cast at hm; linarith
    obtain rfl : t = 0 := by push_cast at hm; linarith
    exact (hw x).symm
  · obtain rfl : s = t := by push_cast at hm; linarith
    rfl
  · obtain rfl : s = 0 := by push_cast at hm; linarith
    obtain rfl : t = 1 := by push_cast at hm; linarith
    exact hw x

/-- The map out of the product with the circle given by a family of closed paths. -/
def lift : C(X × UnitAddCircle, Z) := isQuotientMap_glue.lift w (factorsThrough_glue w hw)

/-- The map given by a family of closed paths extends it. -/
theorem lift_glue (a : X × I) : lift w hw (glue X a) = w a :=
  DFunLike.congr_fun (isQuotientMap_glue.lift_comp w (factorsThrough_glue w hw)) a

end Lift

variable {b : Z}

/-- The map out of the product with the circle given by a family of loops. -/
def freeLoop (v : C(X, Path b b)) : C(X × UnitAddCircle, Z) :=
  lift ⟨fun a => v a.1 a.2, Path.continuous_uncurry_iff.2 v.continuous⟩ fun x =>
    (v x).source.trans (v x).target.symm

/-- The map given by a family of loops extends it. -/
theorem freeLoop_glue (v : C(X, Path b b)) (a : X × I) : freeLoop v (glue X a) = v a.1 a.2 :=
  lift_glue _ _ a

/-- Loops are homotopic to the loops that wait during the first and the last third of the time. -/
theorem homotopic_of_apply_eq {u v : C(X, Path b b)}
    (h : ∀ x (t : I), u x t = v x (Set.projIcc 0 1 zero_le_one (3 * t - 1))) : u.Homotopic v := by
  let f (t : I) : I := Set.projIcc 0 1 zero_le_one (3 * t - 1)
  have hf : Continuous f := continuous_projIcc.comp (by fun_prop)
  have hf₀ : f 0 = 0 := Set.projIcc_of_le_left _ (by simp)
  have hf₁ : f 1 = 1 := Set.projIcc_of_right_le _ (by norm_num)
  let Φ := Path.loopReparam (w := b) (Path.reparamFamily f hf hf₀ hf₁)
    (fun r => .inl (Path.reparamFamily_source f hf hf₀ hf₁ r))
    (fun r => .inr (Path.reparamFamily_target f hf hf₀ hf₁ r))
  exact .symm ⟨{ toFun := fun a => Φ (v a.2, a.1)
                 continuous_toFun := Φ.continuous.comp (by fun_prop)
                 map_zero_left := fun x => Path.ext (funext fun t =>
                   congrArg (v x) (Path.reparamFamily_zero f hf hf₀ hf₁ t))
                 map_one_left := fun x => Path.ext (funext fun t =>
                   (congrArg (v x) (Path.reparamFamily_one f hf hf₀ hf₁ t)).trans (h x t).symm) }⟩

variable (g : C(X × UnitAddCircle, Z)) (n : C(X × I, Z))

/-- The closed paths of the family `g`, preceded by the paths `n` and followed by their reverses, on
the interval from `-1` to `2`. -/
def conjugate (x : X) (r : ℝ) : Z :=
  if r ≤ 0 then n (x, Set.projIcc 0 1 zero_le_one (1 + r))
  else if r ≤ 1 then g (x, (r : UnitAddCircle)) else n (x, Set.projIcc 0 1 zero_le_one (2 - r))

/-- Before the time `0` the conjugated path runs through `n`. -/
theorem conjugate_of_nonpos (x : X) {r : ℝ} (h : r ≤ 0) :
    conjugate g n x r = n (x, Set.projIcc 0 1 zero_le_one (1 + r)) := if_pos h

variable (h₁ : ∀ x, n (x, 1) = g (x, 0))

include h₁

/-- After the time `1` the conjugated path runs backwards through `n`. -/
theorem conjugate_of_one_le (x : X) {r : ℝ} (h : 1 ≤ r) :
    conjugate g n x r = n (x, Set.projIcc 0 1 zero_le_one (2 - r)) := by
  rw [conjugate, if_neg (by linarith)]
  refine ite_eq_right_iff.2 fun h' => ?_
  obtain rfl := le_antisymm h' h
  have h : (2 - 1 : ℝ) = 1 := by norm_num
  simp [h, h₁, AddCircle.coe_period]

/-- Between the times `0` and `1` the conjugated path runs through the closed path of `g`. -/
theorem conjugate_coe (x : X) (t : I) : conjugate g n x t = g (glue X (x, t)) := by
  by_cases h : (t : ℝ) ≤ 0
  · obtain rfl : t = 0 := Subtype.ext (le_antisymm h t.2.1)
    rw [conjugate, if_pos h]
    simp [h₁, glue]
  · exact (if_neg h).trans (if_pos t.2.2)

/-- The conjugated paths depend continuously on the parameter. -/
theorem continuous_conjugate : Continuous fun a : X × ℝ => conjugate g n a.1 a.2 := by
  have h : Continuous fun r : ℝ => (r : UnitAddCircle) := by fun_prop
  refine Continuous.if_le (n.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp
    (continuous_const.add continuous_snd)))) (Continuous.if_le
      (g.continuous.comp (continuous_fst.prodMk (h.comp continuous_snd)))
      (n.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp
        (continuous_const.sub continuous_snd)))) continuous_snd continuous_const ?_)
      continuous_snd continuous_const ?_
  · rintro ⟨x, r⟩ (rfl : r = 1)
    have h : (2 - 1 : ℝ) = 1 := by norm_num
    simp [h, h₁, AddCircle.coe_period]
  · rintro ⟨x, r⟩ (rfl : r = 0)
    simp [h₁]

/-- A map that is constant on the paths `n` and sends the closed paths of `g` to loops sends the
conjugated paths to the loops that wait before the time `0` and after the time `1`. -/
theorem apply_conjugate {Z' : Type*} [TopologicalSpace Z'] {b' : Z'} (f : Z → Z')
    (v : C(X, Path b' b')) (hn : ∀ a, f (n a) = b') (hg : ∀ a : X × I, f (g (glue X a)) = v a.1 a.2)
    (x : X) (r : ℝ) : f (conjugate g n x r) = v x (Set.projIcc 0 1 zero_le_one r) := by
  rcases le_total r 0 with h | h
  · rw [conjugate_of_nonpos g n x h, hn, Set.projIcc_of_le_left _ h]
    exact (v x).source.symm
  · rcases le_total 1 r with h' | h'
    · rw [conjugate_of_one_le g n h₁ x h', hn, Set.projIcc_of_right_le _ h']
      exact (v x).target.symm
    · exact (congrArg f (conjugate_coe g n h₁ x ⟨r, h, h'⟩)).trans ((hg (x, ⟨r, h, h'⟩)).trans
        (congrArg (v x) (Set.projIcc_of_mem zero_le_one ⟨h, h'⟩).symm))

variable (h₀ : ∀ x, n (x, 0) = b)

/-- The closed paths of the family `g`, made loops at the base point by the paths `n`. -/
def loops : C(X, Path b b) where
  toFun x :=
    { toFun := fun t => conjugate g n x (3 * t - 1)
      continuous_toFun := (continuous_conjugate g n h₁).comp
        (continuous_const.prodMk (by fun_prop))
      source' := by
        rw [conjugate_of_nonpos g n x (by simp)]
        simp [h₀]
      target' := by
        have h : 3 * ((1 : I) : ℝ) - 1 = 2 := by norm_num
        rw [h, conjugate_of_one_le g n h₁ x (by norm_num)]
        simp [h₀] }
  continuous_toFun := Path.continuous_uncurry_iff.1 ((continuous_conjugate g n h₁).comp
    (continuous_fst.prodMk (by fun_prop)))

/-- The loops at the base point are homotopic, as closed paths, to the given ones. -/
theorem homotopic_freeLoop_loops : (freeLoop (loops g n h₁ h₀)).Homotopic g := by
  let r (s t : I) : ℝ := (1 - s) * (3 * t - 1) + s * t
  let w : C((X × I) × I, Z) := ⟨fun a => conjugate g n a.1.1 (r a.1.2 a.2),
    (continuous_conjugate g n h₁).comp ((by fun_prop : Continuous fun a : (X × I) × I =>
      (a.1.1, r a.1.2 a.2)))⟩
  have hw (a : X × I) : w (a, 0) = w (a, 1) := by
    obtain ⟨x, s⟩ := a
    show conjugate g n x _ = conjugate g n x _
    rw [conjugate_of_nonpos g n x (by simp [r, s.2.2]),
      conjugate_of_one_le g n h₁ x (by simp only [r, Set.Icc.coe_one]; linarith [s.2.2])]
    congr 3
    simp only [r, Set.Icc.coe_zero, Set.Icc.coe_one]
    ring
  refine ⟨{ toFun := fun a => lift w hw ((a.2.1, a.1), a.2.2)
            continuous_toFun := (lift w hw).continuous.comp (by fun_prop)
            map_zero_left := fun a => ?_
            map_one_left := fun a => ?_ }⟩
  · refine congrFun (ext (f := fun a : X × UnitAddCircle => lift w hw ((a.1, 0), a.2)) fun a =>
      (lift_glue w hw ((a.1, 0), a.2)).trans ((freeLoop_glue _ a).trans ?_).symm) a
    show conjugate g n a.1 _ = conjugate g n a.1 _
    simp [r]
  · refine congrFun (ext (f := fun a : X × UnitAddCircle => lift w hw ((a.1, 1), a.2)) fun a =>
      (lift_glue w hw ((a.1, 1), a.2)).trans (Eq.trans ?_ (conjugate_coe g n h₁ a.1 a.2))) a
    show conjugate g n a.1 _ = conjugate g n a.1 _
    simp [r]

end CircleFamily

end FurtherTheory
