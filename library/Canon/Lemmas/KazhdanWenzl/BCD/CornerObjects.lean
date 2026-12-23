/-
The simple summands of the tensor powers of the generating object of a power tower with a corner
rule.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CornerRule
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The objects of the vertices of a corner rule

For a corner rule of a power tower of an object `X`, the images of the idempotents in the tensor
powers of `X` are simple, different vertices of one level give objects without morphisms between
them, tensoring with `X` gives the sum of the objects of the neighbours, and the object of a
vertex does not depend on the level.

* `TubaWenzl.Tower.CornerRule.obj`: the object of a vertex at a level, with `incl`, `proj`.
* `TubaWenzl.Tower.CornerRule.exists_decomposition`: the rule for tensoring with `X`.
* `TubaWenzl.Tower.CornerRule.nonempty_iso_obj_deg`: the independence of the level.
* `TubaWenzl.Tower.CornerRule.exists_iso_of_simple`: a simple retract of a power is one of them.
-/

namespace TubaWenzl.Tower.CornerRule

open CategoryTheory MonoidalCategory Limits KazhdanWenzl

universe w v u

variable {k : Type w} [Field k] {P : Param k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {X : C} {T : Tower P fun n => End (lpow X n)} {Γ : WalkRule P} (K : T.CornerRule Γ)

/-- The idempotent of a vertex, as an endomorphism of the tensor power. -/
@[reassoc]
theorem unit_comp_unit {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) :
    K.unit n a ≫ K.unit n a = K.unit n a :=
  K.mul_self h

variable [IsIdempotentComplete C]

/-- The object of a vertex at a level: the image of its idempotent. -/
noncomputable def obj {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) : C :=
  (IsIdempotentComplete.idempotents_split (lpow X n) (K.unit n a) (K.unit_comp_unit h)).choose

/-- The inclusion of the object of a vertex in the tensor power. -/
noncomputable def incl {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) : K.obj h ⟶ lpow X n :=
  (IsIdempotentComplete.idempotents_split (lpow X n) (K.unit n a) (K.unit_comp_unit
    h)).choose_spec.choose

/-- The projection onto the object of a vertex. -/
noncomputable def proj {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) : lpow X n ⟶ K.obj h :=
  (IsIdempotentComplete.idempotents_split (lpow X n) (K.unit n a) (K.unit_comp_unit
    h)).choose_spec.choose_spec.choose

/-- The inclusion is a section of the projection. -/
@[reassoc (attr := simp)]
theorem incl_proj {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) : K.incl h ≫ K.proj h = 𝟙 _ :=
  (IsIdempotentComplete.idempotents_split (lpow X n) (K.unit n a)
    (K.unit_comp_unit h)).choose_spec.choose_spec.choose_spec.1

/-- The projection followed by the inclusion is the idempotent. -/
@[reassoc]
theorem proj_incl {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) : K.proj h ≫ K.incl h = K.unit n a :=
  (IsIdempotentComplete.idempotents_split (lpow X n) (K.unit n a)
    (K.unit_comp_unit h)).choose_spec.choose_spec.choose_spec.2

/-- The idempotent fixes the inclusion. -/
@[reassoc]
theorem incl_unit {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) :
    K.incl h ≫ K.unit n a = K.incl h := by
  rw [← K.proj_incl h, K.incl_proj_assoc h]

/-- The idempotent fixes the projection. -/
@[reassoc]
theorem unit_proj {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) :
    K.unit n a ≫ K.proj h = K.proj h := by
  rw [← K.proj_incl h, Category.assoc, K.incl_proj, Category.comp_id]

/-- A morphism between objects of a level is the corner of an endomorphism of the power. -/
theorem eq_corner {n : ℕ} {a b : Γ.V} (h : Γ.AtLevel n a) (h' : Γ.AtLevel n b)
    (f : K.obj h ⟶ K.obj h') :
    f = K.incl h ≫ (K.unit n a ≫ (K.proj h ≫ f ≫ K.incl h') ≫ K.unit n b) ≫ K.proj h' := by
  simp [K.incl_unit_assoc, K.unit_proj]

/-- Different vertices of one level have no morphisms between their objects. -/
theorem hom_eq_zero {n : ℕ} {a b : Γ.V} (h : Γ.AtLevel n a) (h' : Γ.AtLevel n b) (hab : a ≠ b)
    (f : K.obj h ⟶ K.obj h') : f = 0 := by
  have h1 := K.corner_ne h' h (Ne.symm hab) (K.proj h ≫ f ≫ K.incl h')
  rw [K.eq_corner h h' f]
  refine (congrArg (K.incl h ≫ · ≫ K.proj h') h1).trans ?_
  exact (congrArg (K.incl h ≫ ·) zero_comp).trans comp_zero

/-- The endomorphisms of the object of a vertex are scalars. -/
theorem exists_eq_smul_id {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) (f : End (K.obj h)) :
    ∃ l : k, f = l • 𝟙 (K.obj h) := by
  obtain ⟨l, hl⟩ := K.corner h (K.proj h ≫ f ≫ K.incl h)
  have hl' : K.unit n a ≫ (K.proj h ≫ f ≫ K.incl h) ≫ K.unit n a = l • K.unit n a := hl
  refine ⟨l, (K.eq_corner h h f).trans ?_⟩
  rw [hl', Linear.smul_comp, Linear.comp_smul, K.unit_proj, K.incl_proj]

/-- The object of a vertex is not zero. -/
theorem id_ne_zero {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) : 𝟙 (K.obj h) ≠ 0 := fun h0 =>
  K.ne_zero h (by
    rw [← K.proj_incl h, ← Category.id_comp (K.incl h), h0, zero_comp, comp_zero])

/-- In a semisimple category the object of a vertex is simple. -/
theorem simple_obj [TensorCat.IsSemisimple C] {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) :
    Simple (K.obj h) := by
  refine TensorCat.simple_of_exists_bicone_simple_of_bijective k
    (TensorCat.IsSemisimple.isSemisimpleObject _) ⟨fun l l' hl => ?_, fun f => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hl
    exact smul_left_injective k (K.id_ne_zero h) hl
  · obtain ⟨l, hl⟩ := K.exists_eq_smul_id h f
    exact ⟨l, by rw [Algebra.algebraMap_eq_smul_one, hl]; rfl⟩

/-- A nonzero morphism out of a tensor power is nonzero on the object of some vertex. -/
theorem exists_comp_ne_zero {n : ℕ} {Z : C} (r : lpow X n ⟶ Z) (hr : r ≠ 0) :
    ∃ (a : Γ.V) (h : Γ.AtLevel n a) (y : lpow X n ⟶ lpow X n), K.incl h ≫ y ≫ r ≠ 0 := by
  by_contra hne
  push Not at hne
  refine hr ?_
  have key : ∀ t : End (lpow X n), t ∈ Submodule.span k
      {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * K.unit n a * z} → t ≫ r = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, h, y, z, rfl⟩ := hx
      change (z ≫ K.unit n a ≫ y) ≫ r = 0
      rw [← K.proj_incl h, Category.assoc, Category.assoc, Category.assoc, hne a h y, comp_zero,
        comp_zero]
    | zero => exact zero_comp
    | add x y _ _ hx hy => exact (Preadditive.add_comp ..).trans (by rw [hx, hy, add_zero])
    | smul c x _ hx => exact (Linear.smul_comp ..).trans (by rw [hx, smul_zero])
  exact (Category.id_comp r).symm.trans (key _ (K.one_mem_span n))

/-- A simple retract of a tensor power is the object of a vertex. -/
theorem exists_iso_of_simple [HasKernels C] [TensorCat.IsSemisimple C] {n : ℕ} {Z : C}
    (hZ : Simple Z) (R : Retract Z (lpow X n)) :
    ∃ (a : Γ.V) (h : Γ.AtLevel n a), Nonempty (Z ≅ K.obj h) := by
  have hr : R.r ≠ 0 := fun h0 => id_nonzero Z (by rw [← R.retract, h0, comp_zero])
  obtain ⟨a, h, y, hy⟩ := K.exists_comp_ne_zero R.r hr
  have := K.simple_obj h
  have := isIso_of_hom_simple hy
  exact ⟨a, h, ⟨(asIso (K.incl h ≫ y ≫ R.r)).symm⟩⟩

/-- The object of the root at the bottom level is the unit object. -/
noncomputable def rootIso : K.obj (WalkRule.atLevel_root (Γ := Γ)) ≅ 𝟙_ C :=
  ⟨K.incl WalkRule.atLevel_root, K.proj WalkRule.atLevel_root, K.incl_proj _,
    (K.proj_incl WalkRule.atLevel_root).trans K.unit_root⟩

variable [MonoidalPreadditive C] [BraidedCategory C] {p : ExactPairing X X} {γ : k}

omit [MonoidalPreadditive C] in
/-- Tensoring with `X` gives the objects of the neighbours, each once, and the Jucys–Murphy
element acts on each by the eigenvalue of the step. -/
theorem exists_decomposition (hT : T.IsPowerTower p γ) {n : ℕ} {a : Γ.V} (h : Γ.AtLevel n a) :
    ∃ (s : ∀ b : {b // b ∈ Γ.nbr a}, K.obj (h.succ b.2) ⟶ K.obj h ⊗ X)
      (r : ∀ b : {b // b ∈ Γ.nbr a}, K.obj h ⊗ X ⟶ K.obj (h.succ b.2)),
      (∀ b, s b ≫ r b = 𝟙 _) ∧ (∀ b b', b ≠ b' → s b ≫ r b' = 0) ∧
        ∑ b, r b ≫ s b = 𝟙 _ ∧
          ∀ b, s b ≫ K.incl h ▷ X ≫ T.jm n = Γ.val a b • (s b ≫ K.incl h ▷ X) := by
  obtain ⟨u, v, huv, hsum⟩ := K.step h
  have e : T.incl n (K.unit n a) = K.proj h ▷ X ≫ K.incl h ▷ X :=
    (hT.incl_eq n _).trans (by rw [← comp_whiskerRight, K.proj_incl])
  have hu : ∀ b ∈ Γ.nbr a, u b ≫ K.proj h ▷ X ≫ K.incl h ▷ X = u b := fun b hb => by
    have h1 := (huv b hb).2.1
    rwa [e] at h1
  have hid : K.incl h ▷ X ≫ K.proj h ▷ X = 𝟙 _ := by
    rw [← comp_whiskerRight, K.incl_proj, id_whiskerRight]
  refine ⟨fun b => K.incl (h.succ b.2) ≫ u b.1 ≫ K.proj h ▷ X,
    fun b => K.incl h ▷ X ≫ v b.1 ≫ K.proj (h.succ b.2), fun b => ?_, fun b b' hbb => ?_, ?_,
    fun b => ?_⟩
  · have h1 : u b.1 ≫ v b.1 = K.unit (n + 1) b.1 := (huv b.1 b.2).1
    simp only [Category.assoc]
    rw [reassoc_of% hu b.1 b.2, reassoc_of% h1, K.incl_unit_assoc, K.incl_proj]
  · exact K.hom_eq_zero _ _ (fun he => hbb (Subtype.ext he)) _
  · have h1 : ∀ b : {b // b ∈ Γ.nbr a},
        (K.incl h ▷ X ≫ v b.1 ≫ K.proj (h.succ b.2)) ≫
            (K.incl (h.succ b.2) ≫ u b.1 ≫ K.proj h ▷ X) =
          K.incl h ▷ X ≫ (v b.1 ≫ u b.1) ≫ K.proj h ▷ X := fun b => by
      have h2 : v b.1 ≫ K.unit (n + 1) b.1 = v b.1 := (huv b.1 b.2).2.2.1
      simp only [Category.assoc]
      rw [K.proj_incl_assoc, reassoc_of% h2]
    simp only [h1, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
    have h3 : ∑ b : {b // b ∈ Γ.nbr a}, v b.1 ≫ u b.1 = T.incl n (K.unit n a) :=
      (Finset.sum_coe_sort (Γ.nbr a) fun b => v b ≫ u b).trans hsum
    rw [h3, e, Category.assoc, hid, Category.comp_id, hid]
  · have h1 : u b.1 ≫ T.jm n = Γ.val a b.1 • u b.1 := (huv b.1 b.2).2.2.2
    simp only [Category.assoc]
    rw [reassoc_of% hu b.1 b.2, h1, hu b.1 b.2, Linear.comp_smul]

variable [MonoidalLinear k C]

/-- The object of a vertex is the same two levels up. -/
theorem nonempty_iso_obj_add_two (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n : ℕ} {a : Γ.V}
    (h : Γ.AtLevel n a) : Nonempty (K.obj h.add_two ≅ K.obj h) := by
  obtain ⟨u, v, hvu, huv⟩ := K.back h
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  let Q := lpow X n
  let j : K.obj h ⟶ (Q ⊗ X) ⊗ X :=
    K.incl h ≫ (ρ_ Q).inv ≫ Q ◁ p.coevaluation' ≫ (α_ Q X X).inv
  let q : (Q ⊗ X) ⊗ X ⟶ K.obj h :=
    (γ ^ 2 / P.d) • ((α_ Q X X).hom ≫ Q ◁ p.evaluation' ≫ (ρ_ Q).hom ≫ K.proj h)
  have hjq : j ≫ q = 𝟙 _ := by
    simp only [j, q, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, hT.loop, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id]
    simp only [Linear.smul_comp, Category.id_comp, Iso.inv_hom_id_assoc, Linear.comp_smul,
      K.incl_proj, smul_smul]
    rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero P.d_ne hγ2), one_smul]
  have hqj : q ≫ j = v ≫ u := by
    refine Eq.trans ?_ huv.symm
    rw [hT.e_eq, hT.incl_eq, hT.incl_eq, smul_mul_assoc, smul_smul]
    simp only [q, j, Linear.smul_comp, Category.assoc]
    rw [show P.d⁻¹ * γ ^ 2 = γ ^ 2 / P.d by rw [mul_comm, div_eq_mul_inv]]
    refine congrArg ((γ ^ 2 / P.d) • ·) ?_
    change _ = (K.unit n a ▷ X) ▷ X ≫ lastTwo (p.evaluation' ≫ p.coevaluation') Q
    rw [K.proj_incl_assoc, lastTwo, whiskerLeft_comp, associator_naturality_left_assoc,
      Category.assoc, ← whisker_exchange_assoc, rightUnitor_inv_naturality_assoc,
      Iso.hom_inv_id_assoc]
  have hu : u ≫ v = K.unit (n + 2) a := hvu
  refine ⟨⟨K.incl h.add_two ≫ u ≫ q, j ≫ v ≫ K.proj h.add_two, ?_, ?_⟩⟩
  · simp only [Category.assoc]
    rw [reassoc_of% hqj, reassoc_of% hu, reassoc_of% hu, K.unit_comp_unit_assoc h.add_two,
      K.incl_unit_assoc, K.incl_proj]
  · simp only [Category.assoc]
    rw [K.proj_incl_assoc, ← reassoc_of% hu, ← reassoc_of% hqj, ← reassoc_of% hqj, hjq,
      reassoc_of% hjq, reassoc_of% hjq]

/-- The object of a vertex is the one at its degree. -/
theorem nonempty_iso_obj_deg (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {n : ℕ} {a : Γ.V}
    (h : Γ.AtLevel n a) : Nonempty (K.obj h ≅ K.obj (WalkRule.atLevel_deg a)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n (Γ.deg a) with rfl | hne
    · exact ⟨Iso.refl _⟩
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : Γ.AtLevel m a := ⟨by omega, by omega⟩
      obtain ⟨e⟩ := K.nonempty_iso_obj_add_two hT hγ hm
      obtain ⟨e'⟩ := ih m (by omega) hm
      exact ⟨e ≪≫ e'⟩

end TubaWenzl.Tower.CornerRule
