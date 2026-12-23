/-
Continuous functions on a homotopy colimit over a partially ordered set that separate its
points.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimWeight
import Canon.Lemmas.HomotopyCoherent.NormalForm
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Compactness.Compact

/-!
# Separating the points of a homotopy colimit

Let `F` be a homotopy coherent diagram on a category `C` in which there is at most one
morphism between two objects and two objects with morphisms in both directions are equal: a
partially ordered set. This file gives real functions on the homotopy colimit of `F` that
are continuous and separate its points.

For an object `w`, the *weight* of `w` at the point `(fₙ, …, f₁; t₁, …, tₙ; a)` over the
objects `x₀, …, xₙ` is the sum of the numbers `(1 - tⱼ) tⱼ₊₁ ⋯ tₙ` over the `j` with
`xⱼ = w`, where `1 - t₀` is read as `1`: these are the barycentric coordinates of the
simplex of the chain. The weights are not changed by the identifications of the homotopy
colimit, except that they are not constant on the points over a base point.

For an object `c` and a function `φ` on `F c` that vanishes at the base point, the *cut-off
value* at the same point is `tᵢ₊₁ ⋯ tₙ φ(b)`, where `xᵢ` is the last object with a morphism to
`c` and `b ∈ F c` is the image of `a` under the map of the diagram for `f₁, …, fᵢ` and the
morphism `xᵢ ⟶ c`, at the parameters `t₁, …, tᵢ`; it is `0` if `x₀` has no morphism to `c`.
The cut-off values are not changed by any of the identifications, and the product of a weight
and a cut-off value is a continuous function on the homotopy colimit.

A reduced chain is determined by these functions. So two reduced chains with the same point
are equal, no reduced chain has the base point as its point, and the homotopy colimit of a
diagram of compact Hausdorff spaces is a Hausdorff space.

## Main definitions

* `HomotopyCoherentDiagram.occ w p t`: the weight of the object `w`.
* `HomotopyCoherentDiagram.cut F c φ p t a`: the cut-off value.
* `HomotopyCoherentDiagram.Hocolim.psi F w c φ hφ`: the function on the homotopy colimit
  that is the product of the weight of `w`, or `1`, and the cut-off value of `c` and `φ`.

## Main results

* `HomotopyCoherentDiagram.Chain.toPoint_ne_pt`: the point of a reduced chain is not the base
  point.
* `HomotopyCoherentDiagram.Chain.sigma_eq_of_toPoint_eq`: two reduced chains with the same
  point are equal.
* `HomotopyCoherentDiagram.Hocolim.t2Space`: the homotopy colimit is a Hausdorff space.
* `HomotopyCoherentDiagram.Hocolim.compactSpace`: the homotopy colimit is compact if the
  category is finite with bounded chains.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

section Occ

open Classical in
/-- The weight of the object `w` on a sequence of composable morphisms with parameters `t`:
over the objects `x₀, …, xₙ` of the sequence it is the sum of the numbers
`(1 - tⱼ) tⱼ₊₁ ⋯ tₙ` over the `j` with `xⱼ = w`, where `1 - t₀` is read as `1`. The parameter
`tⱼ` of the morphism into `xⱼ` is the term of index `j - 1` of `t`. -/
noncomputable def occ (w : C) {x : C} : ∀ {y : C}, Quiver.Path x y → (ℕ → unitInterval) → ℝ
  | _, .nil, _ => if x = w then 1 else 0
  | z, .cons p _, t => t p.length * occ w p t + if z = w then 1 - (t p.length : ℝ) else 0

variable (w : C)

open Classical in
/-- On the empty sequence at `x` the weight of `w` is `1` if `x = w` and `0` if not. -/
theorem occ_nil (x : C) (t : ℕ → unitInterval) :
    occ w (Quiver.Path.nil : Quiver.Path x x) t = if x = w then 1 else 0 :=
  rfl

open Classical in
/-- The weight on a sequence with one more morphism: the last parameter times the weight on the
sequence, plus one minus the last parameter if the sequence now ends at `w`. -/
theorem occ_cons {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) (t : ℕ → unitInterval) :
    occ w (p.cons f) t = t p.length * occ w p t + if z = w then 1 - (t p.length : ℝ) else 0 :=
  rfl

/-- The weight depends only on the parameters of the sequence. -/
theorem occ_congr {x y : C} (p : Quiver.Path x y) {t t' : ℕ → unitInterval}
    (h : ∀ j, j < p.length → t j = t' j) : occ w p t = occ w p t' := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [occ_cons, occ_cons, ih fun j hj => h j (Nat.lt_succ_of_lt hj),
      h p.length (Nat.lt_succ_self _)]

/-- An object without a morphism to the last object of a sequence has weight `0`. -/
theorem occ_eq_zero_of_not {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval)
    (h : ¬ Nonempty (w ⟶ y)) : occ w p t = 0 := by
  induction p with
  | nil =>
    rw [occ_nil, if_neg]
    rintro rfl
    exact h ⟨𝟙 _⟩
  | cons p f ih =>
    rw [occ_cons, ih fun ⟨g⟩ => h ⟨g ≫ f⟩, mul_zero, zero_add, if_neg]
    rintro rfl
    exact h ⟨𝟙 _⟩

/-- The weight is not changed when the last morphism, with parameter `1`, is removed. -/
theorem occ_one_last {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) (t : ℕ → unitInterval)
    (ht : t p.length = 1) : occ w (p.cons f) t = occ w p t := by
  rw [occ_cons, ht]
  simp

/-- The weight is not changed when an identity in first place is removed. -/
theorem occ_id_first {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval) :
    occ w ((𝟙 x : x ⟶ x).toPath.comp q) t = occ w q (skip 0 t) := by
  induction q with
  | nil =>
    change occ w ((Quiver.Path.nil : Quiver.Path x x).cons (𝟙 x)) t = _
    rw [occ_cons, occ_nil, occ_nil]
    split_ifs <;> simp
  | cons q e ih =>
    change occ w (((𝟙 x : x ⟶ x).toPath.comp q).cons e) t = _
    rw [occ_cons, occ_cons, ih, Quiver.Path.length_comp, skip_of_le t (Nat.zero_le _)]
    rw [show (𝟙 x : x ⟶ x).toPath.length + q.length = q.length + 1 from Nat.add_comm _ _]

open Classical in
/-- The weight is not changed when an identity after a morphism is removed and the two
parameters next to it are multiplied. -/
theorem occ_id_later {w' x y z : C} (p : Quiver.Path w' x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) :
    occ w ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) t =
      occ w ((p.cons f).comp q) (merge p.length t) := by
  induction q with
  | nil =>
    change occ w ((p.cons f).cons (𝟙 y)) t = occ w (p.cons f) (merge p.length t)
    have h₁ : occ w ((p.cons f).cons (𝟙 y)) t = t (p.length + 1) * occ w (p.cons f) t +
        if y = w then 1 - (t (p.length + 1) : ℝ) else 0 := rfl
    have h₂ : ((merge p.length t p.length : unitInterval) : ℝ) =
        (t p.length : ℝ) * (t (p.length + 1) : ℝ) := by
      rw [merge_self]
      rfl
    rw [h₁, occ_cons, occ_cons, h₂,
      occ_congr w p (t := merge p.length t) (t' := t) fun j hj => merge_of_lt t hj]
    split_ifs <;> ring
  | cons q e ih =>
    change occ w (((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)).cons e) t =
      occ w (((p.cons f).comp q).cons e) (merge p.length t)
    rw [occ_cons, occ_cons, ih, Quiver.Path.length_comp, Quiver.Path.length_comp,
      Quiver.Path.length_comp,
      merge_of_gt t (show p.length < (p.cons f).length + q.length from
        Nat.lt_add_right _ (Nat.lt_succ_self _))]
    rw [show (p.cons f).length + ((𝟙 y : y ⟶ y).toPath.length + q.length) =
      (p.cons f).length + q.length + 1 from by
        change _ + (1 + _) = _
        omega]

/-- Where the parameter of a morphism is `0`, the weight is that of the sequence that follows
the morphism. -/
theorem occ_zero {w' x y z : C} (p : Quiver.Path w' x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (ht : t p.length = 0) :
    occ w ((p.cons f).comp q) t = occ w q fun j => t (p.length + 1 + j) := by
  induction q with
  | nil =>
    change occ w (p.cons f) t = _
    rw [occ_cons, occ_nil, ht]
    simp
  | cons q e ih =>
    change occ w (((p.cons f).comp q).cons e) t = _
    rw [occ_cons, occ_cons, ih, Quiver.Path.length_comp]
    rfl

/-- Where the parameter of a morphism is `1` and another morphism follows, the weight is not
changed when the two morphisms are composed. -/
theorem occ_one {w' x y z z' : C} (p : Quiver.Path w' x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (ht : t p.length = 1) :
    occ w ((p.cons f).comp (g.toPath.comp q)) t =
      occ w ((p.cons (f ≫ g)).comp q) (skip p.length t) := by
  induction q with
  | nil =>
    change occ w ((p.cons f).cons g) t = occ w (p.cons (f ≫ g)) (skip p.length t)
    rw [occ_cons, occ_one_last w p f t ht, occ_cons, skip_of_le t le_rfl,
      occ_congr w p (t := skip p.length t) (t' := t) fun j hj => skip_of_lt t hj]
    rfl
  | cons q e ih =>
    change occ w (((p.cons f).comp (g.toPath.comp q)).cons e) t =
      occ w (((p.cons (f ≫ g)).comp q).cons e) (skip p.length t)
    rw [occ_cons, occ_cons, ih, Quiver.Path.length_comp, Quiver.Path.length_comp,
      Quiver.Path.length_comp,
      skip_of_le t (show p.length ≤ (p.cons (f ≫ g)).length + q.length from
        Nat.le_add_right_of_le (Nat.le_succ _))]
    rw [show (p.cons f).length + (g.toPath.length + q.length) =
      (p.cons (f ≫ g)).length + q.length + 1 from by
        change _ + 1 + (1 + _) = _ + 1 + _ + 1
        omega]

/-- The weight is continuous in the parameters. -/
theorem continuous_occ {x y : C} (p : Quiver.Path x y) :
    Continuous fun t : ℕ → unitInterval => occ w p t := by
  induction p with
  | nil => exact continuous_const
  | cons p f ih =>
    simp only [occ_cons]
    refine ((continuous_subtype_val.comp (continuous_apply _)).mul ih).add ?_
    split_ifs
    · exact continuous_const.sub (continuous_subtype_val.comp (continuous_apply _))
    · exact continuous_const

/-- The weight of an object, or the constant `1` where no object is given. -/
noncomputable def occOpt (w : Option C) {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    ℝ :=
  w.elim 1 fun w => occ w p t

/-- Where no object is given the weight is read as `1`. -/
theorem occOpt_none {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    occOpt none p t = 1 :=
  rfl

/-- For a given object `w` the function is the weight of `w`. -/
theorem occOpt_some {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    occOpt (some w) p t = occ w p t :=
  rfl

/-- The weight of an object, or `1`, depends only on the parameters of the sequence. -/
theorem occOpt_congr (w : Option C) {x y : C} (p : Quiver.Path x y) {t t' : ℕ → unitInterval}
    (h : ∀ j, j < p.length → t j = t' j) : occOpt w p t = occOpt w p t' := by
  cases w with
  | none => rfl
  | some w => exact occ_congr w p h

/-- The weight of an object, or `1`, is not changed when the last morphism, with parameter `1`, is
removed. -/
theorem occOpt_one_last (w : Option C) {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z)
    (t : ℕ → unitInterval) (ht : t p.length = 1) : occOpt w (p.cons f) t = occOpt w p t := by
  cases w with
  | none => rfl
  | some w => exact occ_one_last w p f t ht

/-- The weight of an object, or `1`, is not changed when an identity in first place is removed. -/
theorem occOpt_id_first (w : Option C) {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval) :
    occOpt w ((𝟙 x : x ⟶ x).toPath.comp q) t = occOpt w q (skip 0 t) := by
  cases w with
  | none => rfl
  | some w => exact occ_id_first w q t

/-- The weight of an object, or `1`, is not changed when an identity after a morphism is removed and
the two parameters next to it are multiplied. -/
theorem occOpt_id_later (w : Option C) {w' x y z : C} (p : Quiver.Path w' x) (f : x ⟶ y)
    (q : Quiver.Path y z) (t : ℕ → unitInterval) :
    occOpt w ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) t =
      occOpt w ((p.cons f).comp q) (merge p.length t) := by
  cases w with
  | none => rfl
  | some w => exact occ_id_later w p f q t

/-- Where the parameter of a morphism is `0`, the weight of an object, or `1`, is that of the
sequence that follows the morphism. -/
theorem occOpt_zero (w : Option C) {w' x y z : C} (p : Quiver.Path w' x) (f : x ⟶ y)
    (q : Quiver.Path y z) (t : ℕ → unitInterval) (ht : t p.length = 0) :
    occOpt w ((p.cons f).comp q) t = occOpt w q fun j => t (p.length + 1 + j) := by
  cases w with
  | none => rfl
  | some w => exact occ_zero w p f q t ht

/-- Where the parameter of a morphism is `1` and another morphism follows, the weight of an object,
or `1`, is not changed when the two morphisms are composed. -/
theorem occOpt_one (w : Option C) {w' x y z z' : C} (p : Quiver.Path w' x) (f : x ⟶ y)
    (g : y ⟶ z) (q : Quiver.Path z z') (t : ℕ → unitInterval) (ht : t p.length = 1) :
    occOpt w ((p.cons f).comp (g.toPath.comp q)) t =
      occOpt w ((p.cons (f ≫ g)).comp q) (skip p.length t) := by
  cases w with
  | none => rfl
  | some w => exact occ_one w p f g q t ht

/-- The weight of an object, or `1`, is continuous in the parameters. -/
theorem continuous_occOpt (w : Option C) {x y : C} (p : Quiver.Path x y) :
    Continuous fun t : ℕ → unitInterval => occOpt w p t := by
  cases w with
  | none => exact continuous_const
  | some w => exact continuous_occ w p

end Occ

section Cut

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (F : HomotopyCoherentDiagram X pt) (c : C) (φ : X c → ℝ)

open Classical in
/-- The cut-off value at the object `c` of a function `φ` on `F c`, at the point
`(fₙ, …, f₁; t₁, …, tₙ; a)` over the objects `x₀, …, xₙ`: if `xₙ` has a morphism `h` to `c`
it is the value of `φ` at the image of `a` under the map of the diagram for `f₁, …, fₙ, h`;
if not, it is `tₙ` times the cut-off value at the point without its last morphism, and `0`
if there is no morphism left. -/
noncomputable def cut {x : C} : ∀ {y : C}, Quiver.Path x y → (ℕ → unitInterval) → X x → ℝ
  | _, .nil, t, a =>
    if h : Nonempty (x ⟶ c) then
      φ (F.map ((Quiver.Path.nil : Quiver.Path x x).cons h.some) (fun j => t j, a))
    else 0
  | z, .cons p f, t, a =>
    if h : Nonempty (z ⟶ c) then φ (F.map ((p.cons f).cons h.some) (fun j => t j, a))
    else t p.length * cut p t a

/-- The cut-off value at a point whose last object has a morphism to `c`. -/
theorem cut_of_hom [Quiver.IsThin C] {x y : C} (p : Quiver.Path x y) (h : y ⟶ c)
    (t : ℕ → unitInterval) (a : X x) :
    cut F c φ p t a = φ (F.map (p.cons h) (fun j => t j, a)) := by
  have e : (⟨h⟩ : Nonempty (y ⟶ c)).some = h := Subsingleton.elim _ _
  cases p with
  | nil => rw [cut, dif_pos ⟨h⟩, e]
  | cons p f => rw [cut, dif_pos ⟨h⟩, e]

/-- On the empty sequence at an object without a morphism to `c` the cut-off value is `0`. -/
theorem cut_nil_of_not {x : C} (h : ¬ Nonempty (x ⟶ c)) (t : ℕ → unitInterval) (a : X x) :
    cut F c φ (Quiver.Path.nil : Quiver.Path x x) t a = 0 := by
  rw [cut, dif_neg h]

/-- On a sequence whose last object has no morphism to `c` the cut-off value is the last parameter
times the cut-off value of the sequence without its last morphism. -/
theorem cut_cons_of_not {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z)
    (h : ¬ Nonempty (z ⟶ c)) (t : ℕ → unitInterval) (a : X x) :
    cut F c φ (p.cons f) t a = t p.length * cut F c φ p t a := by
  rw [cut, dif_neg h]

/-- The cut-off value depends only on the parameters of the sequence. -/
theorem cut_congr {x y : C} (p : Quiver.Path x y) {t t' : ℕ → unitInterval}
    (h : ∀ j, j < p.length → t j = t' j) (a : X x) : cut F c φ p t a = cut F c φ p t' a := by
  induction p with
  | nil =>
    by_cases hc : Nonempty (x ⟶ c)
    · rw [cut, cut, dif_pos hc, dif_pos hc]
      exact congrArg φ (map_congr_of_eq F rfl (fun j hj => absurd hj (by simp)) rfl)
    · rw [cut_nil_of_not F c φ hc, cut_nil_of_not F c φ hc]
  | @cons y z p f ih =>
    by_cases hc : Nonempty (z ⟶ c)
    · rw [cut, cut, dif_pos hc, dif_pos hc]
      exact congrArg φ (map_congr_of_eq F rfl
        (fun j hj => h j (Nat.lt_of_succ_lt_succ hj)) rfl)
    · rw [cut_cons_of_not F c φ p f hc, cut_cons_of_not F c φ p f hc,
        ih fun j hj => h j (Nat.lt_succ_of_lt hj), h p.length (Nat.lt_succ_self _)]

/-- The cut-off value of a function that vanishes at the base point is `0` at the points over
a base point. -/
theorem cut_base (hφ : φ (pt c) = 0) {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    cut F c φ p t (pt x) = 0 := by
  induction p with
  | nil =>
    by_cases hc : Nonempty (x ⟶ c)
    · rw [cut, dif_pos hc, F.map_base, hφ]
    · exact cut_nil_of_not F c φ hc t _
  | @cons y z p f ih =>
    by_cases hc : Nonempty (z ⟶ c)
    · rw [cut, dif_pos hc, F.map_base, hφ]
    · rw [cut_cons_of_not F c φ p f hc, ih, mul_zero]

/-- The cut-off value at `c` is `0` at the points over an object without a morphism to
`c`. -/
theorem cut_eq_zero_of_not {x y : C} (p : Quiver.Path x y) (h : ¬ Nonempty (x ⟶ c))
    (t : ℕ → unitInterval) (a : X x) : cut F c φ p t a = 0 := by
  induction p with
  | nil => exact cut_nil_of_not F c φ h t a
  | @cons y z p f ih =>
    rw [cut_cons_of_not F c φ p f (fun ⟨g⟩ => h ⟨composePath p ≫ f ≫ g⟩), ih, mul_zero]

variable [Quiver.IsThin C]

/-- The cut-off value is not changed when the last morphism, with parameter `1`, is
removed. -/
theorem cut_one_last {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) (t : ℕ → unitInterval)
    (a : X x) (ht : t p.length = 1) : cut F c φ (p.cons f) t a = cut F c φ p t a := by
  by_cases hc : Nonempty (z ⟶ c)
  · obtain ⟨h⟩ := hc
    rw [cut_of_hom F c φ (p.cons f) h, cut_of_hom F c φ p (f ≫ h)]
    have h₁ := F.map_one p f h Quiver.Path.nil t a ht
    exact congrArg φ (h₁.trans (map_congr_of_eq F rfl
      (fun j hj => skip_of_lt t (Nat.lt_of_succ_lt_succ hj)) rfl))
  · rw [cut_cons_of_not F c φ p f hc, ht]
    simp

/-- The cut-off value is not changed when an identity in first place is removed. -/
theorem cut_id_first {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    cut F c φ ((𝟙 x : x ⟶ x).toPath.comp q) t a = cut F c φ q (skip 0 t) a := by
  induction q with
  | nil =>
    by_cases hc : Nonempty (x ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_id_first h.toPath t a)
    · change cut F c φ ((Quiver.Path.nil : Quiver.Path x x).cons (𝟙 x)) t a = _
      rw [cut_cons_of_not F c φ _ _ hc, cut_nil_of_not F c φ hc, cut_nil_of_not F c φ hc,
        mul_zero]
  | @cons y z q e ih =>
    by_cases hc : Nonempty (z ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_id_first ((q.cons e).cons h) t a)
    · change cut F c φ (((𝟙 x : x ⟶ x).toPath.comp q).cons e) t a = _
      rw [cut_cons_of_not F c φ _ _ hc, cut_cons_of_not F c φ _ _ hc, ih,
        Quiver.Path.length_comp, skip_of_le t (Nat.zero_le _)]
      rw [show (𝟙 x : x ⟶ x).toPath.length + q.length = q.length + 1 from Nat.add_comm _ _]

/-- The cut-off value is not changed when an identity after a morphism is removed and the two
parameters next to it are multiplied. -/
theorem cut_id_later {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : X w) :
    cut F c φ ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) t a =
      cut F c φ ((p.cons f).comp q) (merge p.length t) a := by
  induction q with
  | nil =>
    by_cases hc : Nonempty (y ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_id_middle (p.cons f) h.toPath t a (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _))
    · change cut F c φ ((p.cons f).cons (𝟙 y)) t a = cut F c φ (p.cons f) (merge p.length t) a
      have h₂ : ((merge p.length t p.length : unitInterval) : ℝ) =
          (t p.length : ℝ) * (t (p.length + 1) : ℝ) := by
        rw [merge_self]
        rfl
      rw [cut_cons_of_not F c φ _ _ hc, cut_cons_of_not F c φ _ _ hc,
        cut_cons_of_not F c φ _ _ hc, h₂,
        cut_congr F c φ p (t := merge p.length t) (t' := t) (fun j hj => merge_of_lt t hj)]
      change (t (p.length + 1) : ℝ) * _ = _
      ring
  | @cons z z' q e ih =>
    by_cases hc : Nonempty (z' ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_id_middle (p.cons f) ((q.cons e).cons h) t a (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _))
    · change cut F c φ (((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)).cons e) t a =
        cut F c φ (((p.cons f).comp q).cons e) (merge p.length t) a
      rw [cut_cons_of_not F c φ _ _ hc, cut_cons_of_not F c φ _ _ hc, ih,
        Quiver.Path.length_comp, Quiver.Path.length_comp, Quiver.Path.length_comp,
        merge_of_gt t (show p.length < (p.cons f).length + q.length from
          Nat.lt_add_right _ (Nat.lt_succ_self _))]
      rw [show (p.cons f).length + ((𝟙 y : y ⟶ y).toPath.length + q.length) =
        (p.cons f).length + q.length + 1 from by
          change _ + (1 + _) = _
          omega]

/-- Where the parameter of a morphism is `0`, the cut-off value is that of the sequence that
follows the morphism, at the image of the point. -/
theorem cut_zero {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : X w) (ht : t p.length = 0) :
    cut F c φ ((p.cons f).comp q) t a =
      cut F c φ q (fun j => t (p.length + 1 + j)) (F.map (p.cons f) (fun j => t j, a)) := by
  induction q with
  | nil =>
    by_cases hc : Nonempty (y ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_zero (p.cons f) h.toPath t a ht)
    · change cut F c φ (p.cons f) t a = _
      rw [cut_cons_of_not F c φ _ _ hc, cut_nil_of_not F c φ hc, ht]
      simp
  | @cons z z' q e ih =>
    by_cases hc : Nonempty (z' ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_zero (p.cons f) ((q.cons e).cons h) t a ht)
    · change cut F c φ (((p.cons f).comp q).cons e) t a = _
      rw [cut_cons_of_not F c φ _ _ hc, cut_cons_of_not F c φ _ _ hc, ih,
        Quiver.Path.length_comp]
      rfl

/-- Where the parameter of a morphism is `1` and another morphism follows, the cut-off value
is not changed when the two morphisms are composed. -/
theorem cut_one {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (a : X w) (ht : t p.length = 1) :
    cut F c φ ((p.cons f).comp (g.toPath.comp q)) t a =
      cut F c φ ((p.cons (f ≫ g)).comp q) (skip p.length t) a := by
  induction q with
  | nil =>
    by_cases hc : Nonempty (z ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_one p f g h.toPath t a ht)
    · change cut F c φ ((p.cons f).cons g) t a = cut F c φ (p.cons (f ≫ g)) (skip p.length t) a
      rw [cut_cons_of_not F c φ _ _ hc, cut_one_last F c φ p f t a ht,
        cut_cons_of_not F c φ _ _ hc, skip_of_le t le_rfl,
        cut_congr F c φ p (t := skip p.length t) (t' := t) (fun j hj => skip_of_lt t hj)]
      rfl
  | @cons z' z'' q e ih =>
    by_cases hc : Nonempty (z'' ⟶ c)
    · obtain ⟨h⟩ := hc
      rw [cut_of_hom F c φ _ h, cut_of_hom F c φ _ h]
      exact congrArg φ (F.map_one p f g ((q.cons e).cons h) t a ht)
    · change cut F c φ (((p.cons f).comp (g.toPath.comp q)).cons e) t a =
        cut F c φ (((p.cons (f ≫ g)).comp q).cons e) (skip p.length t) a
      rw [cut_cons_of_not F c φ _ _ hc, cut_cons_of_not F c φ _ _ hc, ih,
        Quiver.Path.length_comp, Quiver.Path.length_comp, Quiver.Path.length_comp,
        skip_of_le t (show p.length ≤ (p.cons (f ≫ g)).length + q.length from
          Nat.le_add_right_of_le (Nat.le_succ _))]
      rw [show (p.cons f).length + (g.toPath.length + q.length) =
        (p.cons (f ≫ g)).length + q.length + 1 from by
          change _ + 1 + (1 + _) = _ + 1 + _ + 1
          omega]

omit [Quiver.IsThin C] in
/-- The cut-off value of a continuous function is continuous in the parameters and the
point. -/
theorem continuous_cut (hφ : Continuous φ) {x y : C} (p : Quiver.Path x y) :
    Continuous fun q : (ℕ → unitInterval) × X x => cut F c φ p q.1 q.2 := by
  have hmap : ∀ {y' : C} (r : Quiver.Path x y'),
      Continuous fun q : (ℕ → unitInterval) × X x => F.map r (fun j => q.1 j, q.2) :=
    fun r => (F.map r).continuous.comp
      ((continuous_pi fun j => (continuous_apply _).comp continuous_fst).prodMk continuous_snd)
  induction p with
  | nil =>
    by_cases hc : Nonempty (x ⟶ c)
    · simp only [cut, dif_pos hc]
      exact hφ.comp (hmap _)
    · simp only [cut, dif_neg hc]
      exact continuous_const
  | @cons y z p f ih =>
    by_cases hc : Nonempty (z ⟶ c)
    · simp only [cut, dif_pos hc]
      exact hφ.comp (hmap _)
    · simp only [cut, dif_neg hc]
      exact (continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)).mul ih

end Cut

namespace Hocolim

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (F : HomotopyCoherentDiagram X pt) [Quiver.IsThin C] (w : Option C) (c : C) (φ : X c → ℝ)

/-- The function on the pieces of the homotopy colimit that is the product of the weight of an
object, or `1`, and a cut-off value. -/
noncomputable def psiCell ⦃x y : C⦄ (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
    (a : X x) : ℝ :=
  occOpt w p (extendSeq t) * cut F c φ p (extendSeq t) a

omit [Quiver.IsThin C] in
/-- On the parameters of a piece read off a sequence `t`, the function on the piece is the product
of the weight and the cut-off value at `t`. -/
theorem psiCell_restrict {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    psiCell F w c φ p (fun j => t j) a = occOpt w p t * cut F c φ p t a := by
  rw [psiCell, occOpt_congr w p fun j hj => extendSeq_restrict t hj,
    cut_congr F c φ p (fun j hj => extendSeq_restrict t hj)]

/-- The products of a weight and a cut-off value respect the identifications of the homotopy
colimit. -/
theorem psiCell_rel (hφ : φ (pt c) = 0) (a b : HocolimCells X) (h : HocolimRel F a b) :
    cellsLift 0 (psiCell F w c φ) a = cellsLift 0 (psiCell F w c φ) b :=
  cellsLift_eq_of_hocolimRel F 0 (psiCell F w c φ)
    (fun q t a => by
      rw [psiCell_restrict, psiCell_restrict, occOpt_id_first, cut_id_first])
    (fun p f q t a => by
      rw [psiCell_restrict, psiCell_restrict, occOpt_id_later, cut_id_later])
    (fun p f q t a ht => by
      rw [psiCell_restrict, psiCell_restrict F w c φ q fun j => t (p.length + 1 + j),
        occOpt_zero w p f q t ht, cut_zero F c φ p f q t a ht])
    (fun p f g q t a ht => by
      rw [psiCell_restrict, psiCell_restrict, occOpt_one w p f g q t ht,
        cut_one F c φ p f g q t a ht])
    (fun p f t a ht => by
      rw [psiCell_restrict, psiCell_restrict, occOpt_one_last w p f t ht,
        cut_one_last F c φ p f t a ht])
    (fun p t => by rw [psiCell, cut_base F c φ hφ, mul_zero]) a b h

/-- The function on the homotopy colimit that is the product of the weight of an object, or
`1`, and the cut-off value at `c` of a function `φ` that vanishes at the base point. -/
noncomputable def psi (hφ : φ (pt c) = 0) : (Hocolim F).right → ℝ :=
  lift F 0 (psiCell F w c φ) (psiCell_rel F w c φ hφ)

/-- The value of the function at the point of a piece: the product of the weight and the cut-off
value. -/
theorem psi_mk (hφ : φ (pt c) = 0) {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval)
    (a : X x) :
    psi F w c φ hφ (mk F p (fun j => t j) a) = occOpt w p t * cut F c φ p t a :=
  psiCell_restrict F w c φ p t a

/-- The value of the function at the point of a chain. -/
theorem psi_toPoint (hφ : φ (pt c) = 0) {x y : C} (ch : Chain X x y) :
    psi F w c φ hφ (ch.toPoint F) =
      occOpt w ch.path ch.par * cut F c φ ch.path ch.par ch.point :=
  psi_mk F w c φ hφ ch.path ch.par ch.point

/-- The function is continuous if `φ` is. -/
theorem continuous_psi (hφ : φ (pt c) = 0) (hc : Continuous φ) : Continuous (psi F w c φ hφ) :=
  continuous_lift F 0 _ _ fun _ _ p =>
    ((continuous_occOpt w p).comp (continuous_extendSeq.comp continuous_fst)).mul
      ((continuous_cut F c φ hc p).comp
        ((continuous_extendSeq.comp continuous_fst).prodMk continuous_snd))

end Hocolim

/-- On a compact Hausdorff space there is a continuous real function that is `0` at a point
`y₀`, `1` at a point `a` other than `y₀`, and `0` at a point `b` other than `a`. -/
theorem exists_continuous_eq_zero_eq_one {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {y₀ a b : Y} (ha : a ≠ y₀) (hab : a ≠ b) :
    ∃ φ : C(Y, ℝ), φ y₀ = 0 ∧ φ a = 1 ∧ φ b = 0 := by
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (s := {y₀, b}) (t := {a})
    (Set.toFinite _).isClosed isClosed_singleton (by
      rw [Set.disjoint_singleton_right]
      rintro (h | h)
      · exact ha h
      · exact hab h)
  exact ⟨f, h0 (Set.mem_insert _ _), h1 rfl, h0 (Set.mem_insert_of_mem _ rfl)⟩

namespace Chain

variable {X : C → Type w}

/-- The product of the parameters of a chain. -/
def prodPar {x : C} : ∀ {y : C}, Chain X x y → ℝ
  | _, nil _ => 1
  | _, cons c _ s => prodPar c * s

/-- The product of the parameters of a chain without morphisms is `1`. -/
theorem prodPar_nil {x : C} (a : X x) : prodPar (nil a) = 1 :=
  rfl

/-- The product of the parameters of a chain with one more morphism: that of the chain times the new
parameter. -/
theorem prodPar_cons {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval) :
    prodPar (cons c f s) = prodPar c * s :=
  rfl

/-- The product of the parameters of a reduced chain is positive. -/
theorem prodPar_pos {pt : ∀ c, X c} {x y : C} {c : Chain X x y} (hc : c.IsReduced pt) :
    0 < prodPar c := by
  induction c with
  | nil a => exact zero_lt_one
  | cons c f s ih => exact mul_pos (ih hc.1) hc.2.2.1

open Classical in
/-- The weight of an object on a chain that ends with the morphism `f` with parameter `s`. -/
theorem occ_cons_chain (w : C) {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval) :
    occ w (cons c f s).path (cons c f s).par =
      s * occ w c.path c.par + if z = w then 1 - (s : ℝ) else 0 := by
  change occ w (c.path.cons f) (cons c f s).par = _
  rw [occ_cons, par_cons_self, occ_congr w c.path fun j hj => par_cons_of_lt c f s hj]

variable [Quiver.IsThin C] (hC : ∀ ⦃x y : C⦄, (x ⟶ y) → (y ⟶ x) → x = y)

include hC in
/-- In a partially ordered set, a morphism that is not an identity has no morphism back. -/
theorem not_nonempty_hom_of_not_isIdentity {y z : C} {f : y ⟶ z} (hf : ¬ IsIdentity f) :
    ¬ Nonempty (z ⟶ y) := by
  rintro ⟨g⟩
  obtain rfl := hC f g
  exact hf ⟨rfl, Subsingleton.elim _ _⟩

include hC in
/-- The weight of the last object of a reduced chain that ends with a morphism with parameter
`s` is `1 - s`. -/
theorem occ_last {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval)
    (hf : ¬ IsIdentity f) :
    occ z (cons c f s).path (cons c f s).par = 1 - (s : ℝ) := by
  rw [occ_cons_chain, occ_eq_zero_of_not z c.path c.par
    (not_nonempty_hom_of_not_isIdentity hC hf), mul_zero, zero_add, if_pos rfl]

include hC in
/-- **A reduced chain is determined by its starting point and the weights of the objects.**
Two reduced chains that start at the same point and give the same weight to every object are
equal. -/
theorem sigma_eq_of_occ_eq {pt : ∀ c, X c} {x y y' : C} (c : Chain X x y) (c' : Chain X x y')
    (hc : c.IsReduced pt) (hc' : c'.IsReduced pt) (hpt : c.point = c'.point)
    (hocc : ∀ w, occ w c.path c.par = occ w c'.path c'.par) :
    (⟨y, c⟩ : Σ y, Chain X x y) = ⟨y', c'⟩ := by
  classical
  induction c generalizing y' with
  | nil a =>
    cases c' with
    | nil a' =>
      obtain rfl : a = a' := hpt
      rfl
    | @cons y₁' _ c₀' f' s' =>
      exfalso
      have h₁ := hocc y'
      rw [occ_last hC c₀' f' s' hc'.2.1] at h₁
      change (if _ = y' then (1 : ℝ) else 0) = _ at h₁
      have hne : ¬ (x = y') := by
        rintro rfl
        exact not_nonempty_hom_of_not_isIdentity hC hc'.2.1 ⟨composePath c₀'.path⟩
      rw [if_neg hne] at h₁
      have := hc'.2.2.2
      have h₂ : (s' : ℝ) < 1 := this
      linarith
  | @cons y₁ z c₀ f s ih =>
    cases c' with
    | nil a' =>
      exfalso
      have h₁ := hocc z
      rw [occ_last hC c₀ f s hc.2.1] at h₁
      change _ = (if _ = z then (1 : ℝ) else 0) at h₁
      have hne : ¬ (x = z) := by
        rintro rfl
        exact not_nonempty_hom_of_not_isIdentity hC hc.2.1 ⟨composePath c₀.path⟩
      rw [if_neg hne] at h₁
      have h₂ : (s : ℝ) < 1 := hc.2.2.2
      linarith
    | @cons y₁' _ c₀' f' s' =>
      have hs : (s : ℝ) < 1 := hc.2.2.2
      have hs' : (s' : ℝ) < 1 := hc'.2.2.2
      have hs0 : (0 : ℝ) < s := hc.2.2.1
      -- the last objects agree
      have hzy' : Nonempty (z ⟶ y') := by
        by_contra hn
        have h₁ := hocc z
        rw [occ_last hC c₀ f s hc.2.1, occ_eq_zero_of_not z _ _ hn] at h₁
        linarith
      have hy'z : Nonempty (y' ⟶ z) := by
        by_contra hn
        have h₁ := hocc y'
        rw [occ_last hC c₀' f' s' hc'.2.1, occ_eq_zero_of_not y' _ _ hn] at h₁
        linarith
      obtain rfl : z = y' := hC hzy'.some hy'z.some
      -- the last parameters agree
      have hss' : s = s' := by
        have h₁ := hocc z
        rw [occ_last hC c₀ f s hc.2.1, occ_last hC c₀' f' s' hc'.2.1] at h₁
        exact Subtype.ext (by linarith)
      subst hss'
      -- the weights of the shorter chains agree
      have hocc₀ : ∀ w, occ w c₀.path c₀.par = occ w c₀'.path c₀'.par := by
        intro w
        have h₁ := hocc w
        rw [occ_cons_chain, occ_cons_chain] at h₁
        have h₂ : (s : ℝ) * occ w c₀.path c₀.par = s * occ w c₀'.path c₀'.par := by linarith
        exact mul_left_cancel₀ (ne_of_gt hs0) h₂
      have h₀ := ih c₀' hc.1 hc'.1 hpt hocc₀
      obtain rfl : y₁ = y₁' := congrArg Sigma.fst h₀
      obtain rfl : c₀ = c₀' := eq_of_heq (Sigma.mk.inj h₀).2
      obtain rfl : f = f' := Subsingleton.elim _ _
      rfl

variable [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

include hC in
/-- The cut-off value at the first object of a reduced chain is the product of the parameters
times the value of the function at the point of the chain. -/
theorem cut_start {x y : C} (φ : X x → ℝ) (c : Chain X x y) (hc : c.IsReduced pt) :
    cut F x φ c.path c.par c.point = prodPar c * φ c.point := by
  induction c with
  | nil a =>
    rw [cut_of_hom F _ φ _ (𝟙 _), prodPar_nil, one_mul]
    exact congrArg φ ((F.map_id_last Quiver.Path.nil _ a).trans (F.map_nil _ _ a))
  | @cons y z c f s ih =>
    have hz : ¬ Nonempty (z ⟶ _) := fun ⟨g⟩ =>
      not_nonempty_hom_of_not_isIdentity hC hc.2.1 ⟨g ≫ composePath c.path⟩
    change cut F _ φ (c.path.cons f) (cons c f s).par c.point = _
    rw [cut_cons_of_not F _ φ c.path f hz, par_cons_self,
      cut_congr F _ φ c.path (fun j hj => par_cons_of_lt c f s hj), ih hc.1, prodPar_cons]
    change _ = prodPar c * s * φ c.point
    ring

include hC in
/-- **The point of a reduced chain is determined by the separating functions.** Two reduced
chains at whose points all the functions `Hocolim.psi` take the same values are equal. -/
theorem sigma_eq_of_psi_eq [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)] {x y x' y' : C}
    (c : Chain X x y) (c' : Chain X x' y') (hc : c.IsReduced pt) (hc' : c'.IsReduced pt)
    (h : ∀ (w : Option C) (d : C) (φ : C(X d, ℝ)) (hφ : φ (pt d) = 0),
      Hocolim.psi F w d φ hφ (c.toPoint F) = Hocolim.psi F w d φ hφ (c'.toPoint F)) :
    (⟨x, y, c⟩ : Σ x y, Chain X x y) = ⟨x', y', c'⟩ := by
  -- the value at the first object of a chain
  have hval : ∀ {x y : C} (c : Chain X x y), c.IsReduced pt → ∀ (w : Option C) (φ : C(X x, ℝ))
      (hφ : φ (pt x) = 0), Hocolim.psi F w x φ hφ (c.toPoint F) =
        occOpt w c.path c.par * (prodPar c * φ c.point) := fun c hc w φ hφ => by
    rw [Hocolim.psi_toPoint, cut_start hC F φ c hc]
  have hpoint : ∀ {x y : C} (c : Chain X x y), c.IsReduced pt → c.point ≠ pt x := by
    intro x y c hc
    induction c with
    | nil a => exact hc
    | cons c f s ih => exact ih hc.1
  -- the first objects agree
  have hx : ∀ {x y x' y' : C} (c : Chain X x y) (c' : Chain X x' y'), c.IsReduced pt →
      (∀ (w : Option C) (d : C) (φ : C(X d, ℝ)) (hφ : φ (pt d) = 0),
        Hocolim.psi F w d φ hφ (c.toPoint F) = Hocolim.psi F w d φ hφ (c'.toPoint F)) →
      Nonempty (x' ⟶ x) := by
    intro x y x' y' c c' hc h
    by_contra hn
    obtain ⟨φ, hφ, hφ1, -⟩ := exists_continuous_eq_zero_eq_one (hpoint c hc) (hpoint c hc)
    have h₁ := h none x φ hφ
    rw [hval c hc, Hocolim.psi_toPoint, cut_eq_zero_of_not F x φ c'.path hn, hφ1, occOpt_none,
      occOpt_none, mul_one, one_mul, one_mul] at h₁
    exact absurd h₁ (ne_of_gt (prodPar_pos hc))
  obtain rfl : x = x' := hC (hx c' c hc' fun w d φ hφ => (h w d φ hφ).symm).some (hx c c' hc h).some
  -- the points agree
  have ha : c.point = c'.point := by
    by_contra hne
    obtain ⟨φ, hφ, hφ1, hφ0⟩ := exists_continuous_eq_zero_eq_one (hpoint c hc) hne
    have h₁ := h none x φ hφ
    rw [hval c hc, hval c' hc', hφ1, hφ0, occOpt_none, occOpt_none, mul_one, one_mul, mul_zero,
      mul_zero] at h₁
    exact absurd h₁ (ne_of_gt (prodPar_pos hc))
  obtain ⟨φ, hφ, hφ1, -⟩ := exists_continuous_eq_zero_eq_one (hpoint c hc) (hpoint c hc)
  have hφ1' : φ c'.point = 1 := ha ▸ hφ1
  -- the products of the parameters agree
  have hprod : prodPar c = prodPar c' := by
    have h₁ := h none x φ hφ
    rw [hval c hc, hval c' hc', hφ1, hφ1', occOpt_none, occOpt_none, mul_one, one_mul, mul_one,
      one_mul] at h₁
    exact h₁
  -- the weights agree
  have hocc : ∀ w, occ w c.path c.par = occ w c'.path c'.par := by
    intro w
    have h₁ := h (some w) x φ hφ
    rw [hval c hc, hval c' hc', hφ1, hφ1', occOpt_some, occOpt_some, mul_one, mul_one,
      ← hprod] at h₁
    exact mul_right_cancel₀ (ne_of_gt (prodPar_pos hc)) h₁
  exact congrArg (Sigma.mk x) (sigma_eq_of_occ_eq hC c c' hc hc' ha hocc)

include hC in
/-- **Reduced chains are unique.** Two reduced chains with the same point in the homotopy
colimit of a diagram of compact Hausdorff spaces on a partially ordered set are equal. -/
theorem sigma_eq_of_toPoint_eq [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)] {x y x' y' : C}
    (c : Chain X x y) (c' : Chain X x' y') (hc : c.IsReduced pt) (hc' : c'.IsReduced pt)
    (h : c.toPoint F = c'.toPoint F) : (⟨x, y, c⟩ : Σ x y, Chain X x y) = ⟨x', y', c'⟩ :=
  sigma_eq_of_psi_eq hC F c c' hc hc' fun w d φ hφ => by rw [h]

include hC in
/-- Some separating function does not vanish at the point of a reduced chain. -/
theorem exists_psi_ne_zero [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)] {x y : C}
    (c : Chain X x y) (hc : c.IsReduced pt) :
    ∃ (φ : C(X x, ℝ)) (hφ : φ (pt x) = 0), Hocolim.psi F none x φ hφ (c.toPoint F) ≠ 0 := by
  have hpoint : ∀ {y : C} (c : Chain X x y), c.IsReduced pt → c.point ≠ pt x := by
    intro y c hc
    induction c with
    | nil a => exact hc
    | cons c f s ih => exact ih hc.1
  obtain ⟨φ, hφ, hφ1, -⟩ := exists_continuous_eq_zero_eq_one (hpoint c hc) (hpoint c hc)
  refine ⟨φ, hφ, ?_⟩
  rw [Hocolim.psi_toPoint, cut_start hC F φ c hc, hφ1, occOpt_none, mul_one, one_mul]
  exact ne_of_gt (prodPar_pos hc)

include hC in
/-- The point of a reduced chain is not the base point of the homotopy colimit. -/
theorem toPoint_ne_pt [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)] {x y : C}
    (c : Chain X x y) (hc : c.IsReduced pt) : c.toPoint F ≠ (Hocolim F).pt := by
  obtain ⟨φ, hφ, h⟩ := exists_psi_ne_zero hC F c hc
  intro e
  rw [e] at h
  exact h rfl

end Chain

namespace Hocolim

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (F : HomotopyCoherentDiagram X pt)

/-- **The homotopy colimit is a Hausdorff space**, for a homotopy coherent diagram of compact
Hausdorff spaces on a partially ordered set. -/
theorem t2Space [Quiver.IsThin C] (hC : ∀ ⦃x y : C⦄, (x ⟶ y) → (y ⟶ x) → x = y)
    [∀ c, T2Space (X c)] [∀ c, CompactSpace (X c)] : T2Space (Hocolim F).right := by
  refine ⟨fun z z' hne => ?_⟩
  by_contra hsep
  have key : ∀ (w : Option C) (d : C) (φ : C(X d, ℝ)) (hφ : φ (pt d) = 0),
      psi F w d φ hφ z = psi F w d φ hφ z' := by
    intro w d φ hφ
    by_contra hne'
    exact hsep (separated_by_continuous (continuous_psi F w d φ hφ φ.continuous) hne')
  rcases eq_pt_or_eq_toPoint F z with rfl | ⟨x, y, c, hc, rfl⟩
  · rcases eq_pt_or_eq_toPoint F z' with rfl | ⟨x', y', c', hc', rfl⟩
    · exact hne rfl
    · obtain ⟨φ, hφ, h⟩ := Chain.exists_psi_ne_zero hC F c' hc'
      exact h (key none x' φ hφ).symm
  · rcases eq_pt_or_eq_toPoint F z' with rfl | ⟨x', y', c', hc', rfl⟩
    · obtain ⟨φ, hφ, h⟩ := Chain.exists_psi_ne_zero hC F c hc
      exact h (key none x φ hφ)
    · exact hne (congrArg (fun s : Σ x y, Chain X x y => s.2.2.toPoint F)
        (Chain.sigma_eq_of_psi_eq hC F c c' hc hc' key))

/-- A finite category with finite sets of morphisms has finitely many sequences of composable
morphisms of a given length. -/
theorem finite_paths_of_length [Finite C] [∀ x y : C, Finite (x ⟶ y)] (m : ℕ) :
    Finite {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length = m} := by
  induction m with
  | zero =>
    refine Finite.of_injective (fun s => s.1.1) ?_
    rintro ⟨⟨x, y, p⟩, h⟩ ⟨⟨x', y', p'⟩, h'⟩ (e : x = x')
    subst e
    cases p with
    | cons p f => exact absurd h (Nat.succ_ne_zero _)
    | nil =>
      cases p' with
      | cons p' f' => exact absurd h' (Nat.succ_ne_zero _)
      | nil => rfl
  | succ m ih =>
    refine Finite.of_surjective
      (fun u : Σ (s : {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length = m}) (z : C),
          (s.1.2.1 ⟶ z) =>
        (⟨⟨u.1.1.1, u.2.1, u.1.1.2.2.cons u.2.2⟩, congrArg (· + 1) u.1.2⟩ :
          {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length = m + 1})) ?_
    rintro ⟨⟨x, z, p⟩, h⟩
    cases p with
    | nil => exact absurd h (Nat.succ_ne_zero _).symm
    | @cons y _ p f => exact ⟨⟨⟨⟨x, y, p⟩, Nat.succ.inj h⟩, z, f⟩, rfl⟩

/-- A finite category with finite sets of morphisms in which the sequences of composable
non-identity morphisms have bounded length has finitely many such sequences. -/
theorem finite_noIdentity_paths [Finite C] [∀ x y : C, Finite (x ⟶ y)] {m : ℕ}
    (hC : Burnside.ChainLengthLE C m) :
    Finite {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2} := by
  have := fun k : Fin (m + 1) => finite_paths_of_length (C := C) k
  refine Finite.of_injective
    (fun s => (⟨⟨s.1.2.2.length, Nat.lt_succ_of_le (hC s.1.2.2 s.2)⟩, ⟨s.1, rfl⟩⟩ :
      Σ k : Fin (m + 1), {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length = k})) ?_
  intro s s' e
  have h₁ := congrArg (fun u : Σ k : Fin (m + 1),
    {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length = k} => u.2.1) e
  exact Subtype.ext h₁

/-- **The homotopy colimit is compact**, for a homotopy coherent diagram of compact spaces on
a finite category with finite sets of morphisms in which the sequences of composable
non-identity morphisms have bounded length. -/
theorem compactSpace [Finite C] [∀ x y : C, Finite (x ⟶ y)] {m : ℕ}
    (hC : Burnside.ChainLengthLE C m) [∀ c, CompactSpace (X c)] :
    CompactSpace (Hocolim F).right := by
  have hfin : Finite {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length ≤ m} := by
    have := fun k : Fin (m + 1) => finite_paths_of_length (C := C) k
    refine Finite.of_injective
      (fun s => (⟨⟨s.1.2.2.length, Nat.lt_succ_of_le s.2⟩, ⟨s.1, rfl⟩⟩ :
        Σ k : Fin (m + 1), {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length = k})) ?_
    intro s s' e
    have h₁ := congrArg (fun u : Σ k : Fin (m + 1),
      {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length = k} => u.2.1) e
    exact Subtype.ext h₁
  have hcover : (Set.univ : Set (Hocolim F).right) = {(Hocolim F).pt} ∪
      ⋃ s : {s : Σ (x : C) (y : C), Quiver.Path x y // s.2.2.length ≤ m},
        Set.range fun q : (Fin s.1.2.2.length → unitInterval) × X s.1.1 =>
          mk F s.1.2.2 q.1 q.2 := by
    refine (Set.eq_univ_of_forall fun z => ?_).symm
    rcases exists_noIdentity F z with rfl | ⟨x, y, p, t, a, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.2 ⟨⟨⟨x, y, p⟩, hC p hp⟩, ⟨(t, a), rfl⟩⟩)
  refine ⟨?_⟩
  rw [hcover]
  exact isCompact_singleton.union (isCompact_iUnion fun s => isCompact_range (continuous_mk F _))

end Hocolim

end HomotopyCoherentDiagram
