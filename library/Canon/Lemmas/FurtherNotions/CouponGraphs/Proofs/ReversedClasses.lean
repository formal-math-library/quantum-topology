/-
Classes of framed tangles whose components are all run backwards.
-/
import Canon.Lemmas.Links2.Proofs.RibbonTangle.Moves
import Canon.Lemmas.Tangle.Ribbon.StackingTangles

/-!
# Reversed classes of framed tangles

When all components of the members of a class of framed tangles are run backwards, the members of
another class arise.  This respects composites and tensor products, and it carries vertical
strands, crossings, cups, caps and full turns to those of the opposite signs.

## Main definitions and results

* `FurtherNotions.CouponGraphs.IsReverse f f'`: the class `f'` is the class `f` run backwards.
* `FurtherNotions.CouponGraphs.IsReverse.comp`, `FurtherNotions.CouponGraphs.IsReverse.tensor`.
-/

open Set TangleB TangleB.FramedHom Published2.Links.RibbonTangle

noncomputable section

namespace FurtherNotions.CouponGraphs

variable {a c a₁ c₁ a₂ c₂ : ℕ} {u v w z u' v' w' z' : List Bool}

/-! ### Framed tangles -/

theorem mem_orientedCarrier_reversed_iff {T : FramedTangleB a c} {p q : ℝ × ℝ × ℝ} :
    (p, q) ∈ (reversed T).orientedCarrier ↔ (p, -q) ∈ T.orientedCarrier := by
  rw [orientedCarrier_reversed]
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rwa [neg_neg]
  · exact fun h => ⟨_, h, by simp⟩

/-- The reverse of a product is the product of the reverses. -/
theorem isProduct_reversed {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : T₁.IsProduct T₂ T) :
    (reversed T₁).IsProduct (reversed T₂) (reversed T) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  refine ⟨⟨h1, h2, h3, fun x q => ?_, ?_⟩, ?_⟩
  · rw [mem_orientedCarrier_reversed_iff, mem_orientedCarrier_reversed_iff]
    exact h4 x (-q)
  · rw [orientedCarrier_reversed, orientedCarrier_reversed, orientedCarrier_reversed, h5,
      image_union, image_image, image_image]
    rfl
  · rw [framing_reversed, framing_reversed, framing_reversed]
    exact h6

/-- The reverse of a tensor product is the tensor product of the reverses. -/
theorem isTensor_reversed {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : T₁.IsTensor T₂ T) :
    (reversed T₁).IsTensor (reversed T₂) (reversed T) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨h1, h2, h3, ?_⟩, ?_⟩
  · rw [orientedCarrier_reversed, orientedCarrier_reversed, orientedCarrier_reversed, h4,
      image_union, image_image, image_image]
    rfl
  · rw [framing_reversed, framing_reversed, framing_reversed]
    exact h5

/-! ### Classes -/

/-- The class `f'` of framed tangles is the class `f` with all components run backwards. -/
def IsReverse (f : FramedHom v w) (f' : FramedHom v' w') : Prop :=
  ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T ∧ f'.IsClassOf (reversed T)

namespace IsReverse

/-- The members of the reversed class are the reversed members. -/
theorem isClassOf {f : FramedHom v w} {f' : FramedHom v' w'} (h : IsReverse f f')
    {T : FramedTangleB a c} (hT : f.IsClassOf T) : f'.IsClassOf (reversed T) := by
  obtain ⟨a', c', S, hS, hS'⟩ := h
  obtain ⟨rfl, rfl⟩ := hS.components hT
  exact hS'.of_freeEndIsotopic (freeEndIsotopic_reversed (hS.freeEndIsotopic hT))

theorem symm {f : FramedHom v w} {f' : FramedHom v' w'} (h : IsReverse f f') : IsReverse f' f := by
  obtain ⟨a, c, T, hT, hT'⟩ := h
  exact ⟨a, c, _, hT', (reversed_reversed T).symm ▸ hT⟩

/-- A composite of reverses is the reverse of the composite. -/
theorem isComp {f : FramedHom u v} {g : FramedHom v w} {f' : FramedHom u' v'} {g' : FramedHom v' w'}
    {h' : FramedHom u' w'} (hf : IsReverse f f') (hg : IsReverse g g') (h : f'.IsComp g' h') :
    IsReverse (FramedHom.comp f g) h' := by
  obtain ⟨_, _, _, _, a, c, S, T, U, hS, hT, hU, hP⟩ := h
  have hS' := hf.symm.isClassOf hS
  have hT' := hg.symm.isClassOf hT
  have hP' := isProduct_reversed hP
  have e := hP'.hasEnds hS'.1 hT'.1
  exact ⟨a, c, _, ⟨e, ((isComp_iff _ _ _).1 ⟨_, _, _, _, _, _, _, _, _, hS', hT',
    isClassOf_mk _ e, hP'⟩).symm⟩, (reversed_reversed U).symm ▸ hU⟩

/-- **The reverse of a composite is the composite of the reverses.** -/
theorem comp {f : FramedHom u v} {g : FramedHom v w} {f' : FramedHom u' v'} {g' : FramedHom v' w'}
    (hf : IsReverse f f') (hg : IsReverse g g') :
    IsReverse (FramedHom.comp f g) (FramedHom.comp f' g') :=
  hf.isComp hg (isComp_comp f' g')

/-- A tensor product of reverses is the reverse of the tensor product. -/
theorem isTensor {x y : List Bool} {f : FramedHom u v} {g : FramedHom w z} {f' : FramedHom u' v'}
    {g' : FramedHom w' z'} {h' : FramedHom x y} (hf : IsReverse f f') (hg : IsReverse g g')
    (h : f'.IsTensor g' h') : IsReverse (FramedHom.tensor f g) h' := by
  obtain ⟨_, _, _, _, a, c, S, T, U, hS, hT, hU, hP⟩ := h
  have hS' := hf.symm.isClassOf hS
  have hT' := hg.symm.isClassOf hT
  have hP' := isTensor_reversed hP
  have e := hP'.hasEnds hS'.1 hT'.1
  exact ⟨a, c, _, ⟨e, ((isTensor_iff _ _ _).1 ⟨_, _, _, _, _, _, _, _, _, hS', hT',
    isClassOf_mk _ e, hP'⟩).symm⟩, (reversed_reversed U).symm ▸ hU⟩

/-- **The reverse of a tensor product is the tensor product of the reverses.** -/
theorem tensor {f : FramedHom u v} {g : FramedHom w z} {f' : FramedHom u' v'}
    {g' : FramedHom w' z'} (hf : IsReverse f f') (hg : IsReverse g g') :
    IsReverse (FramedHom.tensor f g) (FramedHom.tensor f' g') :=
  hf.isTensor hg (isTensor_tensor f' g')

end IsReverse

/-! ### Elementary framed tangles -/

theorem isReverse_mk {T T' : FramedTangleB a c} (h : T.HasEnds v w) (h' : T'.HasEnds v' w')
    (e : reversed T = T') : IsReverse (FramedHom.mk T h) (FramedHom.mk T' h') :=
  ⟨a, c, T, isClassOf_mk T h, e ▸ isClassOf_mk T' h'⟩

theorem isReverse_strands : ∀ v : List Bool, IsReverse (strands v) (strands (v.map not))
  | [] => isReverse_mk _ _ (FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i => i.elim0)
      fun j => j.elim0) (fun i => i.elim0) fun j => j.elim0)
  | s :: v => by
    have h : IsReverse (strands [s]) (strands [!s]) := isReverse_mk _ _ <|
      FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i t => by
        obtain ⟨i, hi⟩ := i
        obtain rfl : i = 0 := by simpa using hi
        change Curve.strand _ 1 s (1 - t) = Curve.strand _ 1 (!s) t
        cases s <;> simp [Curve.strand]) fun j => j.elim0)
        (fun _ _ => rfl) fun j => j.elim0
    have := h.tensor (isReverse_strands v)
    rwa [tensor_strands, tensor_strands] at this

theorem directed_one_sub (s : Bool) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    Curve.directed s γ (1 - t) = Curve.directed (!s) γ t := by
  cases s <;> simp [Curve.directed]

theorem isReverse_crossing (p s t : Bool) : IsReverse (crossing p s t) (crossing p (!s) (!t)) :=
  isReverse_mk _ _ <| FramedTangleB.ext_of (TangleB.ext_of rfl rfl
    (Fin.forall_fin_two.2 ⟨directed_one_sub (!s) (Curve.crossArc (1 / 2) 1 (crossSign p)),
      directed_one_sub (!t) (Curve.crossArc (3 / 2) (-1) (-crossSign p))⟩) fun j => j.elim0)
    (fun _ _ => rfl) fun j => j.elim0

theorem isReverse_cup (s : Bool) : IsReverse (cup s) (cup (!s)) :=
  isReverse_mk _ _ <| FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun _ =>
    directed_one_sub s (Curve.bendArc (1 / 2) 1 true)) fun j => j.elim0) (fun _ _ => rfl)
      fun j => j.elim0

theorem isReverse_cap (s : Bool) : IsReverse (cap s) (cap (!s)) :=
  isReverse_mk _ _ <| FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun _ =>
    directed_one_sub s (Curve.bendArc (1 / 2) 1 false)) fun j => j.elim0) (fun _ _ => rfl)
      fun j => j.elim0

/-- The reverse of the full turn of a strand is the full turn of the strand of the opposite
sign. -/
theorem isReverse_twist (s : Bool) : IsReverse (stacking.real (RibbonCat.twistPt s).hom)
    (stacking.real (RibbonCat.twistPt (!s)).hom) := by
  have e (s : Bool) : stacking.real (RibbonCat.twistPt s).hom =
      stacking.eval (RibbonCat.Diag.curlR true s) := rfl
  rw [e, e, stacking.eval_curlR, stacking.eval_curlR]
  have hc (s : Bool) : IsReverse (cap' s) (cap' (!s)) := by
    cases s
    exacts [isReverse_cap true, isReverse_cap false]
  exact ((isReverse_strands [s]).tensor (isReverse_cup s)).comp
    (((isReverse_crossing true s s).tensor (isReverse_strands [!s])).comp
      ((isReverse_strands [s]).tensor (hc s)))

end FurtherNotions.CouponGraphs
