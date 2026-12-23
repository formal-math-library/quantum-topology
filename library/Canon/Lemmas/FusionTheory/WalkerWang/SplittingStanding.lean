/-
An end that moves beside a standing one at a splitting vertex.
-/
import Canon.Lemmas.CategoryTheory.BraidSlideChain
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingWalk

/-!
# A standing end at a splitting vertex

An end with label `s` that stands at the middle of a leg is a junction on that leg outside the
state, so it is absorbed in the letter of the leg, or stands in front of the whole word on the
root. The morphism of an end with label `t` at the vertex, composed with the junction, is then a
morphism into a word with two points (`SplittingVertex.stand`), and moving the end alone is
moving the second of the two points.

## Main definitions

* `FusionTheory.SplittingVertex.Frame`: the labels outside the ends on the three legs.
* `FusionTheory.SplittingVertex.standSlot`: the configuration with a standing end.
* `FusionTheory.SplittingVertex.stand`: the junction of the standing end put outside.

## Main results

* `FusionTheory.SplittingVertex.stand_comp_moveSecond`: moves beside a standing end.
* `FusionTheory.SplittingVertex.stand_comp_adjointHom`: putting a junction outside is isometric.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

namespace SplittingVertex

/-- Labels on the three legs. -/
abbrev Frame (M : Type*) : Type _ := Leg → M

/-- The frame with another label on one leg. -/
def Frame.set {M : Type*} (F : Frame M) : Leg → M → Leg → M
  | .root, e, .root => e
  | .fst, e, .fst => e
  | .snd, e, .snd => e
  | _, _, l => F l

/-- The junctions of a standing end on a leg, with the label `e` of the leg inside the junction. -/
def StandJunction (s : M) : Leg → M → Frame M → Type
  | .root, e, F => T.V s e (F .root)
  | .fst, e, F => T.V s (F .fst) e
  | .snd, e, F => T.V s (F .snd) e

/-- The junctions of a standing end form a finite type. -/
instance (s : M) (d : Leg) (e : M) (F : Frame M) : Fintype (StandJunction T s d e F) := by
  cases d <;> (unfold StandJunction; infer_instance)

/-- The junctions of a standing end have decidable equality. -/
instance (s : M) (d : Leg) (e : M) (F : Frame M) : DecidableEq (StandJunction T s d e F) := by
  cases d <;> (unfold StandJunction; infer_instance)

/-- The junction of a standing end as labelled junction. -/
def StandJunction.toSigma {s : M} : {d : Leg} → {e : M} → {F : Frame M} →
    StandJunction T s d e F → Σ a b c, T.V a b c
  | .root, e, F, j => ⟨s, e, F .root, j⟩
  | .fst, e, F, j => ⟨s, F .fst, e, j⟩
  | .snd, e, F, j => ⟨s, F .snd, e, j⟩

/-- The configuration of an end in the gap `g` beside a standing end on a leg. -/
@[reducible] def standSlot : Leg → ℕ → Slot
  | .root, g => .firstHere g
  | .fst, g => absorbSlot 0 g
  | .snd, g => absorbSlot 1 g

/-- The word of a moving end in a frame. -/
noncomputable abbrev frameWord (S : T.Obj) (F : Frame M) (g : ℕ) : T.Obj :=
  posWord T S (F .fst) (F .snd) g

/-- The word of a standing and a moving end in a frame. -/
noncomputable abbrev standWord (s t : M) (F : Frame M) (p : Slot) : T.Obj :=
  pairWord (simpleObj T s) (simpleObj T t) p [simpleObj T (F .fst), simpleObj T (F .snd)]

variable {T}

/-- The junction of a standing end put outside a morphism of a moving end. -/
noncomputable def stand {s t : M} : ∀ (d : Leg) {e : M} {F : Frame M} (_ : StandJunction T s d e F)
    {g : ℕ} (_ : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) g),
    simpleObj T (F .root) ⟶ standWord T s t F (standSlot d g)
  | .root, _, _, j, _, f => splitting j ≫ simpleObj T s ◁ f
  | .fst, _, F, j, g, f => f ≫ insLetters (simpleObj T t)
      [Arrow.mk (splitting j), Arrow.mk (𝟙 (simpleObj T (F .snd)))] g ≫
        (absorb (simpleObj T s) (simpleObj T t) (simpleObj T (F .fst)) []
          [simpleObj T (F .snd)] g).hom
  | .snd, _, F, j, g, f => f ≫ insLetters (simpleObj T t)
      [Arrow.mk (𝟙 (simpleObj T (F .fst))), Arrow.mk (splitting j)] g ≫
        (absorb (simpleObj T s) (simpleObj T t) (simpleObj T (F .snd)) [simpleObj T (F .fst)]
          [] g).hom

variable (B : T.Braiding)

/-- Moving an end alone is moving the second point beside the standing one. -/
theorem stand_comp_moveSecond (o o' : Bool) {s t : M} : ∀ (d : Leg) {e : M} {F : Frame M}
    (j : StandJunction T s d e F) {g : ℕ}
    (f : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) g) (g' : ℕ),
    letI := B.braidedCategory
    stand d j f ≫ (moveSecond o' o (simpleObj T s) (simpleObj T t)
        [simpleObj T (F .fst), simpleObj T (F .snd)] (standSlot d g) (standSlot d g')).hom =
      stand d j (f ≫ (move B o (simpleObj T t) (F.set d e .fst) (F.set d e .snd) g g').hom)
  | .root, _, F, j, g, f, g' => by
    let _ := B.braidedCategory
    rw [moveSecond_front]
    simp only [stand, Category.assoc, whiskerLeftIso_hom]
    exact congrArg (splitting j ≫ ·) (whiskerLeft_comp _ _ _).symm
  | .fst, _, F, j, g, f, g' => by
    let _ := B.braidedCategory
    refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (movePoint_absorb o' o _ _ _ [] [_] g g').symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (movePoint_naturality_letters o _ _ g g')).trans (Category.assoc _ _ _)))))).trans ?_)
    exact (Category.assoc _ _ _).symm
  | .snd, _, F, j, g, f, g' => by
    let _ := B.braidedCategory
    refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (movePoint_absorb o' o _ _ _ [_] [] g g').symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (movePoint_naturality_letters o _ _ g g')).trans (Category.assoc _ _ _)))))).trans ?_)
    exact (Category.assoc _ _ _).symm

/-- Putting a junction outside is linear. -/
theorem stand_sum {s t : M} {ι : Type*} (r : Finset ι) (c : ι → ℂ) : ∀ (d : Leg) {e : M}
    {F : Frame M} (j : StandJunction T s d e F) {g : ℕ}
    (f : ι → (simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) g)),
    stand d j (∑ i ∈ r, c i • f i) = ∑ i ∈ r, c i • stand d j (f i)
  | .root, _, _, j, _, f =>
    ((congrArg (splitting j ≫ ·) (whiskerLeft_sum _ r fun i => c i • f i)).trans
      (Preadditive.comp_sum _ _ _)).trans (Finset.sum_congr rfl fun _ _ =>
        (congrArg (splitting j ≫ ·) (MonoidalLinear.whiskerLeft_smul _ _ _)).trans
          (Linear.comp_smul _ _ _ _ _ _))
  | .fst, _, _, _, _, _ =>
    (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun _ _ =>
      Linear.smul_comp _ _ _ _ _ _)
  | .snd, _, _, _, _, _ =>
    (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun _ _ =>
      Linear.smul_comp _ _ _ _ _ _)

/-- The adjoint of a product of morphisms is the product of their adjoints. -/
theorem adjointHom_tensorHom {X₁ Y₁ X₂ Y₂ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    adjointHom (f ⊗ₘ g) = adjointHom f ⊗ₘ adjointHom g :=
  adjointHom_tensorMap f g

/-- Inserting a string commutes with composing two letters with their adjoints. -/
theorem insLetters_comp_adjointHom (S : T.Obj) {X X' Y Z Z' W : T.Obj} (g : X ⟶ Y) (g' : X' ⟶ Y)
    (h : Z ⟶ W) (h' : Z' ⟶ W) :
    ∀ i, insLetters S [Arrow.mk g, Arrow.mk h] i ≫
        adjointHom (insLetters S [Arrow.mk g', Arrow.mk h'] i) =
      insLetters S [Arrow.mk (g ≫ adjointHom g'), Arrow.mk (h ≫ adjointHom h')] i
  | 0 | 1 | _ + 2 => by
    simp only [insLetters, wordMap, Arrow.mk_hom, adjointHom_whiskerLeft, adjointHom_tensorHom,
      adjointHom_id, ← whiskerLeft_comp, tensorHom_comp_tensorHom, Category.comp_id]

/-- Scalars in the two factors of a product of morphisms multiply. -/
theorem smul_tensorHom_smul {X₁ Y₁ X₂ Y₂ : T.Obj} (r q : ℂ) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (r • f) ⊗ₘ (q • g) = (r * q) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- Inserting a string into two scalar morphisms gives the product of the scalars. -/
theorem insLetters_smul_id (S : T.Obj) {X Z : T.Obj} (r q : ℂ) :
    ∀ i, insLetters S [Arrow.mk (r • 𝟙 X), Arrow.mk (q • 𝟙 Z)] i =
      (r * q) • 𝟙 (insWord S [X, Z] i)
  | 0 => by
    show S ◁ ((r • 𝟙 X) ⊗ₘ ((q • 𝟙 Z) ⊗ₘ 𝟙 (𝟙_ T.Obj))) = _
    rw [← one_smul ℂ (𝟙 (𝟙_ T.Obj)), smul_tensorHom_smul, id_tensorHom_id, smul_tensorHom_smul,
      id_tensorHom_id, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, mul_one]
  | 1 => by
    show (r • 𝟙 X) ⊗ₘ (S ◁ ((q • 𝟙 Z) ⊗ₘ 𝟙 (𝟙_ T.Obj))) = _
    rw [← one_smul ℂ (𝟙 (𝟙_ T.Obj)), smul_tensorHom_smul, id_tensorHom_id, mul_one,
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, smul_tensorHom_smul, id_tensorHom_id]
  | _ + 2 => by
    show (r • 𝟙 X) ⊗ₘ ((q • 𝟙 Z) ⊗ₘ 𝟙 (S ⊗ 𝟙_ T.Obj)) = _
    rw [← one_smul ℂ (𝟙 (S ⊗ 𝟙_ T.Obj)), smul_tensorHom_smul, id_tensorHom_id, smul_tensorHom_smul,
      id_tensorHom_id, mul_one]

/-- Inserting a string into letters that are scalars gives the product of the scalars. -/
theorem insLetters_eq_smul_id (S : T.Obj) {X Z : T.Obj} {x : X ⟶ X} {y : Z ⟶ Z} {r q : ℂ}
    (hx : x = r • 𝟙 X) (hy : y = q • 𝟙 Z) (i : ℕ) :
    insLetters S [Arrow.mk x, Arrow.mk y] i = (r * q) • 𝟙 (insWord S [X, Z] i) := by
  subst hx hy
  exact insLetters_smul_id S r q i

/-- Inserting a string into letters of which one is zero gives zero. -/
theorem insLetters_zero (S : T.Obj) {X Y Z W : T.Obj} (g : X ⟶ Y) (h : Z ⟶ W)
    (hz : g = 0 ∨ h = 0) : ∀ i, insLetters S [Arrow.mk g, Arrow.mk h] i = 0
  | 0 | 1 | _ + 2 => by
    rcases hz with rfl | rfl <;> simp [insLetters, wordMap, tensorHom_def]

/-- Absorbing a word is a unitary isomorphism. -/
theorem isUnitaryIso_absorbWord (S X : T.Obj) :
    ∀ pre post : List T.Obj, IsUnitaryIso (absorbWord S X pre post)
  | [], _ => isUnitaryIso_associator S X _
  | Y :: pre, post => (isUnitaryIso_absorbWord S X pre post).whiskerLeft Y

/-- Absorbing a word with a string in a gap is a unitary isomorphism. -/
theorem isUnitaryIso_absorb (S S' X : T.Obj) :
    ∀ (pre post : List T.Obj) (g : ℕ), IsUnitaryIso (absorb S S' X pre post g)
  | [], _, 0 => (isUnitaryIso_absorbWord S X [] _).whiskerLeft S'
  | [], _, _ + 1 => isUnitaryIso_associator S X _
  | Y :: pre, _, 0 => (isUnitaryIso_absorbWord S X (Y :: pre) _).whiskerLeft S'
  | Y :: pre, post, g + 1 => (isUnitaryIso_absorb S S' X pre post g).whiskerLeft Y

/-- A common unitary isomorphism at the end does not change a composite with an adjoint. -/
theorem comp_unitary_comp_adjointHom {X X' W V : T.Obj} (m : X ⟶ W) (m' : X' ⟶ W) {e : W ≅ V}
    (he : IsUnitaryIso e) : (m ≫ e.hom) ≫ adjointHom (m' ≫ e.hom) = m ≫ adjointHom m' := by
  rw [adjointHom_comp, Category.assoc, ← Category.assoc e.hom, he.hom_comp_adjoint,
    Category.id_comp]

/-- Scalar inner products multiply under composition. -/
theorem comp_comp_adjointHom {u : M} {W V : T.Obj} (f f' : simpleObj T u ⟶ W) (m m' : W ⟶ V)
    {r c : ℂ} (hf : f ≫ adjointHom f' = c • 𝟙 _) (hm : m ≫ adjointHom m' = r • 𝟙 W) :
    (f ≫ m) ≫ adjointHom (f' ≫ m') = (r * c) • 𝟙 _ := by
  rw [adjointHom_comp, Category.assoc, ← Category.assoc m, hm, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, hf, smul_smul]

/-- Composites with orthogonal second factors are orthogonal. -/
theorem comp_comp_adjointHom_eq_zero {X W W' V : T.Obj} (f : X ⟶ W) (f' : X ⟶ W') (m : W ⟶ V)
    (m' : W' ⟶ V) (hm : m ≫ adjointHom m' = 0) : (f ≫ m) ≫ adjointHom (f' ≫ m') = 0 := by
  rw [adjointHom_comp, Category.assoc, ← Category.assoc m, hm, Limits.zero_comp, Limits.comp_zero]

/-- Splittings followed by morphisms with a scalar inner product have that product times a delta. -/
theorem splitting_whiskerLeft_comp_adjointHom {s e u : M} {X : T.Obj} (j j' : T.V s e u)
    (f f' : simpleObj T e ⟶ X) {c : ℂ} (h : f ≫ adjointHom f' = c • 𝟙 _) :
    (splitting j ≫ simpleObj T s ◁ f) ≫ adjointHom (splitting j' ≫ simpleObj T s ◁ f') =
      ((if j = j' then 1 else 0) * c) • 𝟙 _ := by
  rw [adjointHom_comp, adjointHom_whiskerLeft, Category.assoc, ← whiskerLeft_comp_assoc, h,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, splitting_comp_adjointHom, smul_smul, mul_comm c]

/-- Splittings through different middle labels are orthogonal. -/
theorem splitting_whiskerLeft_comp_adjointHom_of_ne {s e e' u : M} {X : T.Obj} (hne : e ≠ e')
    (j : T.V s e u) (j' : T.V s e' u) (f : simpleObj T e ⟶ X) (f' : simpleObj T e' ⟶ X) :
    (splitting j ≫ simpleObj T s ◁ f) ≫ adjointHom (splitting j' ≫ simpleObj T s ◁ f') = 0 := by
  rw [adjointHom_comp, adjointHom_whiskerLeft, Category.assoc, ← whiskerLeft_comp_assoc,
    hom_simpleObj_eq_zero hne (f ≫ adjointHom f'), MonoidalPreadditive.whiskerLeft_zero,
    Limits.zero_comp, Limits.comp_zero]

/-- The identity has inner product one with itself. -/
theorem id_comp_adjointHom_id (X : T.Obj) : 𝟙 X ≫ adjointHom (𝟙 X) = (1 : ℂ) • 𝟙 X := by
  rw [adjointHom_id, Category.id_comp, one_smul]

/-- Putting a junction outside keeps inner products; different junctions are orthogonal. -/
theorem stand_comp_adjointHom {s t : M} : ∀ (d : Leg) {e : M} {F : Frame M}
    (j j' : StandJunction T s d e F) {g : ℕ}
    (f f' : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) g) (c : ℂ),
    f ≫ adjointHom f' = c • 𝟙 _ →
      stand d j f ≫ adjointHom (stand d j' f') = ((if j = j' then 1 else 0) * c) • 𝟙 _
  | .root, _, _, j, j', _, f, f', _, h => splitting_whiskerLeft_comp_adjointHom j j' f f' h
  | .fst, _, F, j, j', g, f, f', _, h => by
    refine comp_comp_adjointHom f f' _ _ h ?_
    refine (comp_unitary_comp_adjointHom _ _ (isUnitaryIso_absorb (simpleObj T s) (simpleObj T t)
      (simpleObj T (F .fst)) [] [simpleObj T (F .snd)] g)).trans ?_
    refine (insLetters_comp_adjointHom _ _ _ _ _ g).trans
      ((insLetters_eq_smul_id _ (splitting_comp_adjointHom j j') (id_comp_adjointHom_id _) g).trans ?_)
    rw [mul_one]
    rfl
  | .snd, _, F, j, j', g, f, f', _, h => by
    refine comp_comp_adjointHom f f' _ _ h ?_
    refine (comp_unitary_comp_adjointHom _ _ (isUnitaryIso_absorb (simpleObj T s) (simpleObj T t)
      (simpleObj T (F .snd)) [simpleObj T (F .fst)] [] g)).trans ?_
    refine (insLetters_comp_adjointHom _ _ _ _ _ g).trans
      ((insLetters_eq_smul_id _ (id_comp_adjointHom_id _) (splitting_comp_adjointHom j j') g).trans ?_)
    rw [one_mul]
    rfl

/-- Junctions with different labels inside are orthogonal. -/
theorem stand_comp_adjointHom_of_ne {s t : M} : ∀ (d : Leg) {e e' : M} {F : Frame M},
    e ≠ e' → ∀ (j : StandJunction T s d e F) (j' : StandJunction T s d e' F) {g : ℕ}
    (f : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) g)
    (f' : simpleObj T (F.set d e' .root) ⟶ frameWord T (simpleObj T t) (F.set d e') g),
      stand d j f ≫ adjointHom (stand d j' f') = 0
  | .root, _, _, _, hne, j, j', _, f, f' => splitting_whiskerLeft_comp_adjointHom_of_ne hne j j' f f'
  | .fst, _, _, F, hne, _, _, g, f, f' => by
    refine comp_comp_adjointHom_eq_zero f f' _ _ ?_
    refine (comp_unitary_comp_adjointHom _ _ (isUnitaryIso_absorb (simpleObj T s) (simpleObj T t)
      (simpleObj T (F .fst)) [] [simpleObj T (F .snd)] g)).trans ?_
    exact (insLetters_comp_adjointHom _ _ _ _ _ g).trans
      (insLetters_zero _ _ _ (Or.inl (hom_simpleObj_eq_zero hne _)) g)
  | .snd, _, _, F, hne, _, _, g, f, f' => by
    refine comp_comp_adjointHom_eq_zero f f' _ _ ?_
    refine (comp_unitary_comp_adjointHom _ _ (isUnitaryIso_absorb (simpleObj T s) (simpleObj T t)
      (simpleObj T (F .snd)) [simpleObj T (F .fst)] [] g)).trans ?_
    exact (insLetters_comp_adjointHom _ _ _ _ _ g).trans
      (insLetters_zero _ _ _ (Or.inr (hom_simpleObj_eq_zero hne _)) g)

end SplittingVertex

end FusionTheory
