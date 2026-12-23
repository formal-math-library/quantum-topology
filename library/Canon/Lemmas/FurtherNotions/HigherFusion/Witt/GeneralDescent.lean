import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreAtObject

/-!
# 2-morphisms that commute with all exchanges descend

Let the unit of `i` be a condensate of `y' ⊗ y`, and `y ⊗ y'` one of the unit of `o`, in a linear
Gray category.  A 2-morphism `y ⊗ f ⟶ y ⊗ g` that commutes with the exchanges of the endomorphisms
of `y` is the product of `y` with a 2-morphism `f ⟶ g`.

## Main definitions

* `FurtherProofs.Cells.Passes`: elements exchanged by a 1-morphism.

## Main results

* `FurtherProofs.Cells.IsDeterminedAt.exists_left_map`: the descent in a linear Gray category that
  is determined at one object.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.Cells

open ShortProofs.HigherFusion

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {h i j l o : ι}

section

variable {u v : D.hom i j} (f g : u ⟶ v)

/-- Elements `x` and `x'`, of 2-morphisms `w ⊗ f ⟶ w ⊗ g` and `w' ⊗ f ⟶ w' ⊗ g`, are exchanged by
`p : w ⟶ w'`. -/
def Passes {w w' : D.hom o i} (p : w ⟶ w') (x x' : Cells (D.hom o j)) : Prop :=
  left (((D.right u).map w w').obj p) x' * cross D p g =
    cross D p f * right (((D.right v).map w w').obj p) x

variable {f g} {w w' w'' : D.hom o i}

/-- The elements exchanged by a composite. -/
theorem Passes.comp {p : w ⟶ w'} {q : w' ⟶ w''} {x x' x'' : Cells (D.hom o j)}
    (hp : Passes f g p x x') (hq : Passes f g q x' x'') : Passes f g (p ≫ q) x x'' := by
  unfold Passes at *
  rw [(D.right u).map_comp, (D.right v).map_comp, left_comp_apply, right_comp_apply,
    cross_comp_left, cross_comp_left, ← mul_assoc, ← map_mul, hq, map_mul, mul_assoc, mul_assoc,
    ← map_mul, ← hp, map_mul, left_right_apply]

/-- Summands of a 1-morphism exchange what it exchanges. -/
theorem Passes.of_retract {p q : w ⟶ w'} {s : q ⟶ p} {r : p ⟶ q} (h : s ≫ r = 𝟙 q)
    {η : ((D.left w).map u v).obj f ⟶ ((D.left w).map u v).obj g}
    {η' : ((D.left w').map u v).obj f ⟶ ((D.left w').map u v).obj g}
    (hp : Passes f g p (cell η) (cell η')) : Passes f g q (cell η) (cell η') := by
  unfold Passes at *
  have h₁ := cross_natural_left D r g
  have h₂ := cross_natural_left D s f
  have e₁ := exchange (((D.right u).map w w').map r) η'
  have e₂ := exchange η (((D.right v).map w w').map r)
  have h₀ (z : D.hom i j) : cell (((D.right z).map w w').map s) *
      cell (((D.right z).map w w').map r) = 1 := by
    rw [← cell_comp, ← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id, cell_id]
  simp only [mapFun_cell] at h₁ h₂
  calc left (((D.right u).map w w').obj q) (cell η') * cross D q g
    _ = right (((D.left w').map u v).obj f) (cell (((D.right u).map w w').map s) *
          cell (((D.right u).map w w').map r)) *
          (left (((D.right u).map w w').obj q) (cell η') * cross D q g) := by
      rw [h₀, map_one, one_mul]
    _ = right (((D.left w').map u v).obj f) (cell (((D.right u).map w w').map s)) *
          (left (((D.right u).map w w').obj p) (cell η') * cross D p g) *
          left (((D.left w).map u v).obj g) (cell (((D.right v).map w w').map r)) := by
      rw [map_mul, mul_assoc, mul_assoc, mul_assoc, ← h₁, ← mul_assoc (left _ _) (right _ _), e₁,
        mul_assoc]
    _ = cross D q f * (left (((D.left w).map u v).obj f) (cell (((D.right v).map w w').map s) *
          cell (((D.right v).map w w').map r)) *
          right (((D.right v).map w w').obj q) (cell η)) := by
      rw [hp, mul_assoc, mul_assoc, ← e₂, ← mul_assoc, h₂, map_mul, mul_assoc, mul_assoc]
    _ = _ := by rw [h₀, map_one, one_mul]

end

/-- The interchange does not depend on the names of the ends of the first 1-morphism. -/
theorem cross_heq {a b a' b' : D.hom i j} {p : a ⟶ b} {p' : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (h : HEq p p') {u v : D.hom j l} (f : u ⟶ v) : cross D p f = cross D p' f := by
  subst ha; subst hb; rw [eq_of_heq h]

section

variable {u v : D.hom i j} {f g : u ⟶ v} {y : D.hom o i}

/-- The product of `y` with a 2-morphism is exchanged by the products of 1-morphisms with `y`. -/
theorem passes_right {a b : D.hom h o} (p : a ⟶ b)
    (η : ((D.left y).map u v).obj f ⟶ ((D.left y).map u v).obj g) :
    Passes f g (((D.right y).map a b).obj p) (tensorLeft D a (cell η))
      (tensorLeft D b (cell η)) := by
  have h₁ := cross_natural_right D p η
  unfold Passes
  have e (z : D.hom i j) : HEq (((D.right z).map _ _).obj (((D.right y).map a b).obj p))
      (((D.right (D.tensor y z)).map a b).obj p) :=
    heq_obj (D.tensor_assoc a y z) (D.tensor_assoc b y z) (D.right_tensor y z a b) p
  rwa [cross_middle, cross_middle, left_heq (D.tensor_assoc a y u) (D.tensor_assoc b y u) (e u),
    right_heq (D.tensor_assoc a y v) (D.tensor_assoc b y v) (e v)]

/-- A 2-morphism may be given new names of its ends. -/
theorem exists_cell_eq {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') (η : f ⟶ g) :
    ∃ η' : f' ⟶ g', cell η' = cell η := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; exact ⟨η, rfl⟩

variable {y' : D.hom i o}

/-- If `y ⊗ y'` is a condensate of the unit, then what the endomorphisms of `y` exchange is
exchanged by all 1-morphisms `y ⊗ (y' ⊗ y) ⟶ y`. -/
theorem passes_of_condensate {p : D.tensor y y' ⟶ D.unit o} {q : D.unit o ⟶ D.tensor y y'}
    {η₀ : 𝟙 (D.tensor y y') ⟶ p ≫ q} {θ₀ : p ≫ q ⟶ 𝟙 (D.tensor y y')} (hq : η₀ ≫ θ₀ = 𝟙 _)
    {η : ((D.left y).map u v).obj f ⟶ ((D.left y).map u v).obj g}
    (hη : ∀ c : y ⟶ y, Passes f g c (cell η) (cell η))
    (G : D.tensor (D.tensor y y') y ⟶ D.tensor (D.unit o) y) :
    Passes f g G (tensorLeft D (D.tensor y y') (cell η)) (cell η) := by
  have hη' (c : D.tensor (D.unit o) y ⟶ D.tensor (D.unit o) y) :
      Passes f g c (cell η) (cell η) := by
    generalize cell η = x at hη ⊢
    revert c
    rw [D.unit_tensor]
    exact hη
  have h₁ := passes_right p η
  rw [tensorLeft_unit] at h₁
  have h₂ := h₁.comp (hη' (((D.right y).map _ _).obj q ≫ G))
  obtain ⟨η₁, h₃⟩ : ∃ η₁ : ((D.left (D.tensor (D.tensor y y') y)).map u v).obj f ⟶
      ((D.left (D.tensor (D.tensor y y') y)).map u v).obj g,
      cell η₁ = tensorLeft D (D.tensor y y') (cell η) :=
    exists_cell_eq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
        (D.left_tensor (D.tensor y y') y u v) f)
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
        (D.left_tensor (D.tensor y y') y u v) g) (((D.left (D.tensor y y')).map _ _).map η)
  obtain ⟨η₂, h₄⟩ : ∃ η₂ : ((D.left (D.tensor (D.unit o) y)).map u v).obj f ⟶
      ((D.left (D.tensor (D.unit o) y)).map u v).obj g, cell η₂ = cell η := by
    rw [D.unit_tensor]; exact ⟨η, rfl⟩
  rw [← h₃, ← h₄] at h₂ ⊢
  obtain ⟨a, b, hab⟩ : ∃ (a : 𝟙 (D.tensor (D.tensor y y') y) ⟶
      ((D.right y).map _ _).obj p ≫ ((D.right y).map _ _).obj q) (b : _ ⟶ _), a ≫ b = 𝟙 _ :=
    ⟨eqToHom ((D.right y).map_id _).symm ≫ ((D.right y).map _ _).map η₀ ≫
      eqToHom ((D.right y).map_comp p q), eqToHom ((D.right y).map_comp p q).symm ≫
      ((D.right y).map _ _).map θ₀ ≫ eqToHom ((D.right y).map_id _), by
        simp [← CategoryTheory.Functor.map_comp_assoc, hq]⟩
  refine h₂.of_retract (s := (λ_ G).inv ≫ a ▷ G ≫ (α_ _ _ _).hom)
    (r := (α_ _ _ _).inv ≫ b ▷ G ≫ (λ_ G).hom) ?_
  simp [← comp_whiskerRight_assoc, hab]

/-- A 2-morphism between images is an image if its whiskering with a 1-morphism of a condensation
is one. -/
theorem exists_map_of_retract {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    {a b c : B} {s : a ⟶ b} {r : b ⟶ a} {S : 𝟙 a ⟶ s ≫ r} {R : s ≫ r ⟶ 𝟙 a} (hS : S ≫ R = 𝟙 _)
    {f g : a ⟶ c} (m : r ≫ f ⟶ r ≫ g) {η : (Φ.map a c).obj f ⟶ (Φ.map a c).obj g}
    (hm : mapFun Φ (cell m) = left ((Φ.map b a).obj r) (cell η)) :
    ∃ θ : f ⟶ g, (Φ.map a c).map θ = η := by
  refine ⟨(λ_ f).inv ≫ S ▷ f ≫ (α_ _ _ _).hom ≫ s ◁ m ≫ (α_ _ _ _).inv ≫ R ▷ g ≫ (λ_ g).hom,
    cell_injective ?_⟩
  have h₁ := exchange (eqToHom (Φ.map_comp s r).symm ≫ (Φ.map a a).map R ≫ eqToHom (Φ.map_id a)) η
  have h₂ : cell ((Φ.map a a).map S) * cell ((Φ.map a a).map R) = 1 := by
    rw [← cell_comp, ← CategoryTheory.Functor.map_comp, hS, CategoryTheory.Functor.map_id, cell_id]
  simp only [cell_comp, cell_eqToHom, one_mul, mul_one, left_comp_apply, left_id_cell] at h₁
  rw [← mapFun_cell]
  simp only [cell_comp, cell_leftUnitor_hom, cell_leftUnitor_inv, cell_associator_hom,
    cell_associator_inv, one_mul, mul_one, ← left_cell, ← right_cell, map_mul, mapFun_left,
    mapFun_right]
  rw [← mapFun_cell Φ m, hm, h₁, ← mul_assoc, ← map_mul, h₂, map_one, one_mul]

/-- **Descent**: a 2-morphism `y ⊗ f ⟶ y ⊗ g` that commutes with all exchanges is the product of `y`
with a 2-morphism `f ⟶ g`. -/
theorem exists_left_map_of_condensate {p : D.tensor y y' ⟶ D.unit o} {q : D.unit o ⟶ D.tensor y y'}
    {η₀ : 𝟙 (D.tensor y y') ⟶ p ≫ q} {θ₀ : p ≫ q ⟶ 𝟙 (D.tensor y y')} (hq : η₀ ≫ θ₀ = 𝟙 _)
    {s : D.unit i ⟶ D.tensor y' y} {r : D.tensor y' y ⟶ D.unit i} {S : 𝟙 (D.unit i) ⟶ s ≫ r}
    {R : s ≫ r ⟶ 𝟙 (D.unit i)} (hS : S ≫ R = 𝟙 _)
    {η : ((D.left y).map u v).obj f ⟶ ((D.left y).map u v).obj g}
    (hη : ∀ c : y ⟶ y, Passes f g c (cell η) (cell η)) :
    ∃ θ : f ⟶ g, ((D.left y).map u v).map θ = η := by
  -- the 1-morphism `y ⊗ r`
  obtain ⟨G, hG⟩ : ∃ G : D.tensor (D.tensor y y') y ⟶ D.tensor (D.unit o) y,
      HEq G (((D.left y).map _ _).obj r) := by
    rw [D.unit_tensor, D.tensor_assoc]
    have e := D.tensor_unit y
    exact ⟨cast (congrArg (D.tensor y (D.tensor y' y) ⟶ ·) e) (((D.left y).map _ _).obj r),
      cast_heq _ _⟩
  have h₁ := passes_of_condensate hq hη G
  unfold Passes at h₁
  obtain ⟨η', h₂⟩ : ∃ η' : ((D.left (D.tensor y' y)).map u v).obj f ⟶
      ((D.left (D.tensor y' y)).map u v).obj g, cell η' = tensorLeft D y' (cell η) :=
    exists_cell_eq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor y' y u v) f)
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor y' y u v) g)
      (((D.left y').map _ _).map η)
  have e (f : u ⟶ v) : HEq (((D.left (D.unit i)).map u v).obj f) f :=
    heq_obj (D.unit_tensor u) (D.unit_tensor v) (D.left_unit u v) f
  obtain ⟨η₁, h₃⟩ : ∃ η₁ : ((D.left y).map _ _).obj (((D.left (D.unit i)).map u v).obj f) ⟶
      ((D.left y).map _ _).obj (((D.left (D.unit i)).map u v).obj g), cell η₁ = cell η :=
    exists_cell_eq (by rw [D.unit_tensor]) (by rw [D.unit_tensor])
      (map_obj_heq (D.left y) (D.unit_tensor u) (D.unit_tensor v) (e f)).symm
      (map_obj_heq (D.left y) (D.unit_tensor u) (D.unit_tensor v) (e g)).symm η
  have h₄ : mapFun (D.left y) (cell ((D.interchange r f).hom ≫ η' ▷ ((D.right v).map _ _).obj r ≫
      (D.interchange r g).inv)) =
      left (((D.left y).map _ _).obj (((D.right u).map _ _).obj r)) (cell η₁) := by
    have h₅ : D.tensor y (D.tensor y' y) = D.tensor (D.tensor y y') y := (D.tensor_assoc _ _ _).symm
    have h₆ : D.tensor y (D.unit i) = D.tensor (D.unit o) y := by rw [D.unit_tensor, D.tensor_unit]
    have e₁ (f : u ⟶ v) : cross D (((D.left y).map _ _).obj r) f = cross D G f :=
      cross_heq h₅ h₆ hG.symm f
    have e₂ (z : D.hom i j) : HEq (((D.left y).map _ _).obj (((D.right z).map _ _).obj r))
        (((D.right z).map _ _).obj G) :=
      (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right y z _ _)
        r).trans (map_obj_heq (D.right z) h₅ h₆ hG.symm)
    have e₃ (z : D.hom i j) : right (((D.left y).map _ _).obj (((D.right z).map _ _).obj r)) =
        right (((D.right z).map _ _).obj G) :=
      right_heq ((D.tensor_assoc _ _ _).symm.trans (congrArg (D.tensor · z) h₅))
        ((D.tensor_assoc _ _ _).symm.trans (congrArg (D.tensor · z) h₆)) (e₂ z)
    have e₄ (z : D.hom i j) : left (((D.left y).map _ _).obj (((D.right z).map _ _).obj r)) =
        left (((D.right z).map _ _).obj G) :=
      left_heq ((D.tensor_assoc _ _ _).symm.trans (congrArg (D.tensor · z) h₅))
        ((D.tensor_assoc _ _ _).symm.trans (congrArg (D.tensor · z) h₆)) (e₂ z)
    rw [cell_comp, cell_comp, ← right_cell, map_mul, map_mul, mapFun_right, ← mapFun_cell _ η', h₂,
      ← tensorLeft_tensor]
    change tensorLeft D y (cross D r f) * (_ * tensorLeft D y (crossInv D r g)) = _
    rw [tensorLeft_cross, tensorLeft_crossInv, e₁, e₃, e₄, ← mul_assoc, ← h₁, ← e₁, mul_assoc,
      cross_mul_crossInv, mul_one, h₃]
  obtain ⟨θ, hθ⟩ := exists_map_of_retract (D.left y) (s := ((D.right u).map _ _).obj s)
    (r := ((D.right u).map _ _).obj r)
    (S := eqToHom ((D.right u).map_id _).symm ≫ ((D.right u).map _ _).map S ≫
      eqToHom ((D.right u).map_comp s r)) (R := eqToHom ((D.right u).map_comp s r).symm ≫
      ((D.right u).map _ _).map R ≫ eqToHom ((D.right u).map_id _))
    (by simp [← CategoryTheory.Functor.map_comp_assoc, hS]) _ h₄
  obtain ⟨θ', h₅⟩ := exists_cell_eq (D.unit_tensor u) (D.unit_tensor v) (e f) (e g) θ
  refine ⟨θ', cell_injective ?_⟩
  rw [← mapFun_cell, h₅, mapFun_cell, hθ, h₃]

/-- **Descent** in a linear Gray category that is determined at `o`: a 2-morphism `x ⊗ f ⟶ x ⊗ g`
that commutes with the exchanges of all endomorphisms of `x` is the product of `x` with a 2-morphism
`f ⟶ g`. -/
theorem IsDeterminedAt.exists_left_map (hD : IsDeterminedAt D o) {x : D.hom o i} {x' : D.hom i o}
    (hx : (D.hom i i).IsCondensate (fun _ : PUnit.{1} => D.tensor x' x) (D.unit i))
    {η : ((D.left x).map u v).obj f ⟶ ((D.left x).map u v).obj g}
    (hη : ∀ c : x ⟶ x, right (((D.right v).map x x).obj c) (cell η) * crossInv D c g =
      crossInv D c f * left (((D.right u).map x x).obj c) (cell η)) :
    ∃ θ : f ⟶ g, ((D.left x).map u v).map θ = η := by
  have hfin (a b : ι) (u v : D.hom a b) : IsSemisimpleCategory (u ⟶ v) :=
    (hD.isFiniteSemisimple a b u v).1
  have := hfin o o (D.tensor x x') (D.unit o)
  have := hfin o o (D.unit o) (D.tensor x x')
  have := hfin i i (D.tensor x' x) (D.unit i)
  have := hfin i i (D.unit i) (D.tensor x' x)
  obtain ⟨p, q, η₀, θ₀, hq⟩ := ShortProofs.WeakEquivalence.isCondensate_const_iff.1
    (hD.generates_unit (D.tensor x x'))
  obtain ⟨s, r, S, R, hS⟩ := ShortProofs.WeakEquivalence.isCondensate_const_iff.1 hx
  refine exists_left_map_of_condensate hq hS fun c => ?_
  have h₁ := congrArg (fun t => cross D c f * t * cross D c g) (hη c)
  simp only [mul_assoc, crossInv_mul_cross, mul_one] at h₁
  rw [← mul_assoc (cross D c f) (crossInv D c f), cross_mul_crossInv, one_mul] at h₁
  exact h₁.symm

end

end FurtherProofs.Cells
