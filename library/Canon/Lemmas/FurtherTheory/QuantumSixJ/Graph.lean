/-
The tetrahedral graph as a composite, and its matrix entries.
-/
import Canon.QuantumSl2.Tensor
import Canon.TensorCat.Shadow.TetrahedralSymbol

/-!
# The theta graph and the tetrahedral graph as composites

The pairing of two opposite vectors and the 6j-symbol of four are vectors bent by caps, composed
round a triangle and closed.  The three operations are natural, so that the objects of the legs may
be replaced by isomorphic ones, and for weight modules of quantum `sl₂` they are sums of matrix
entries.

## Main definitions

* `FurtherTheory.QuantumSixJ.bend`, `FurtherTheory.QuantumSixJ.triangle`,
  `FurtherTheory.QuantumSixJ.closeUp`

## Main results

* `FurtherTheory.QuantumSixJ.multiplicityPairing_eq_closeUp`
* `FurtherTheory.QuantumSixJ.normalisedSixJ_eq_closeUp`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory.QuantumSixJ

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A cap before a further factor. -/
def capBefore {X X' : C} (c : X ⊗ X' ⟶ 𝟙_ C) (T : C) : X ⊗ (X' ⊗ T) ⟶ T :=
  (α_ X X' T).inv ≫ c ▷ T ≫ (λ_ T).hom

/-- A vector with its first factor bent down by a cap. -/
def bend {X X' W : C} (c : X ⊗ X' ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X' ⊗ W) : X ⟶ W :=
  (ρ_ X).inv ≫ X ◁ g ≫ capBefore c W

/-- Three maps round a triangle. -/
def triangle {M D D' E N A B : C} (c : D ⊗ D' ⟶ 𝟙_ C) (p : M ⟶ D ⊗ E) (r : E ⟶ N ⊗ A)
    (t : N ⟶ D' ⊗ B) : M ⟶ B ⊗ A :=
  p ≫ D ◁ (r ≫ t ▷ A ≫ (α_ D' B A).hom) ≫ capBefore c (B ⊗ A)

/-- A vector closed by a map and two caps. -/
def closeUp {A A' B B' M : C} (cA : A ⊗ A' ⟶ 𝟙_ C) (cB : B ⊗ B' ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ A ⊗ (B ⊗ M)) (t : M ⟶ B' ⊗ A') : 𝟙_ C ⟶ 𝟙_ C :=
  f ≫ A ◁ (B ◁ t ≫ capBefore cB A') ≫ cA

/-- Caps before a factor are natural. -/
theorem capBefore_natural {X X' Y Y' T U : C} (c : X ⊗ X' ⟶ 𝟙_ C) (x : Y ⟶ X) (x' : Y' ⟶ X')
    (t : U ⟶ T) :
    (x ⊗ₘ (x' ⊗ₘ t)) ≫ capBefore c T = capBefore ((x ⊗ₘ x') ≫ c) U ≫ t := by
  have h : ((x ⊗ₘ x') ⊗ₘ t) ≫ c ▷ T = ((x ⊗ₘ x') ≫ c) ▷ U ≫ 𝟙_ C ◁ t := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, tensorHom_def]
  rw [capBefore, capBefore, associator_inv_naturality_assoc, reassoc_of% h,
    leftUnitor_naturality, Category.assoc, Category.assoc]

/-- Bending is natural. -/
theorem bend_natural {X X' Y Y' T U : C} (c : X ⊗ X' ⟶ 𝟙_ C) (x : Y ⟶ X) (x' : Y' ⟶ X')
    (t : U ⟶ T) (g : 𝟙_ C ⟶ Y' ⊗ U) :
    x ≫ bend c (g ≫ (x' ⊗ₘ t)) = bend ((x ⊗ₘ x') ≫ c) g ≫ t := by
  have h : x ≫ (ρ_ X).inv ≫ X ◁ (g ≫ (x' ⊗ₘ t)) = (ρ_ Y).inv ≫ Y ◁ g ≫ (x ⊗ₘ (x' ⊗ₘ t)) := by
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  rw [bend, bend, reassoc_of% h, capBefore_natural, Category.assoc, Category.assoc]

/-- The composite round a triangle is natural. -/
theorem triangle_natural {M D D' E N A B M₁ D₁ D₁' E₁ N₁ A₁ B₁ : C} (c : D ⊗ D' ⟶ 𝟙_ C)
    {p : M ⟶ D ⊗ E} {r : E ⟶ N ⊗ A} {t : N ⟶ D' ⊗ B} {p₁ : M₁ ⟶ D₁ ⊗ E₁} {r₁ : E₁ ⟶ N₁ ⊗ A₁}
    {t₁ : N₁ ⟶ D₁' ⊗ B₁} {m : M₁ ⟶ M} {d : D₁ ⟶ D} {d' : D₁' ⟶ D'} {e : E₁ ⟶ E} {n : N₁ ⟶ N}
    {a : A₁ ⟶ A} {b : B₁ ⟶ B} (hp : m ≫ p = p₁ ≫ (d ⊗ₘ e)) (hr : e ≫ r = r₁ ≫ (n ⊗ₘ a))
    (ht : n ≫ t = t₁ ≫ (d' ⊗ₘ b)) :
    m ≫ triangle c p r t = triangle ((d ⊗ₘ d') ≫ c) p₁ r₁ t₁ ≫ (b ⊗ₘ a) := by
  have h : (d ⊗ₘ e) ≫ D ◁ (r ≫ t ▷ A ≫ (α_ D' B A).hom) =
      D₁ ◁ (r₁ ≫ t₁ ▷ A₁ ≫ (α_ D₁' B₁ A₁).hom) ≫ (d ⊗ₘ (d' ⊗ₘ (b ⊗ₘ a))) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    congr 1
    rw [reassoc_of% hr, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, ht, Category.comp_id,
      Category.assoc, Category.assoc, ← associator_naturality, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [triangle, triangle, reassoc_of% hp, reassoc_of% h, capBefore_natural, Category.assoc,
    Category.assoc]

/-- Closing a vector is natural. -/
theorem closeUp_natural {A A' B B' M A₁ A₁' B₁ B₁' M₁ : C} (cA : A ⊗ A' ⟶ 𝟙_ C)
    (cB : B ⊗ B' ⟶ 𝟙_ C) {t : M ⟶ B' ⊗ A'} {t₁ : M₁ ⟶ B₁' ⊗ A₁'} {m : M₁ ⟶ M} {a : A₁ ⟶ A}
    {a' : A₁' ⟶ A'} {b : B₁ ⟶ B} {b' : B₁' ⟶ B'} (ht : m ≫ t = t₁ ≫ (b' ⊗ₘ a'))
    (f : 𝟙_ C ⟶ A₁ ⊗ (B₁ ⊗ M₁)) :
    closeUp cA cB (f ≫ (a ⊗ₘ (b ⊗ₘ m))) t =
      closeUp ((a ⊗ₘ a') ≫ cA) ((b ⊗ₘ b') ≫ cB) f t₁ := by
  have h : (a ⊗ₘ (b ⊗ₘ m)) ≫ A ◁ (B ◁ t ≫ capBefore cB A') =
      A₁ ◁ (B₁ ◁ t₁ ≫ capBefore ((b ⊗ₘ b') ≫ cB) A₁') ≫ (a ⊗ₘ a') := by
    rw [← id_tensorHom A, ← id_tensorHom A₁, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    congr 1
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, ht, Category.comp_id, Category.assoc,
      ← capBefore_natural, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [closeUp, closeUp, Category.assoc, reassoc_of% h]

section Legs

open TensorCat

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} (V : ι → C)
  (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The pairing of opposite germs as a vector closed by a bent one. -/
theorem multiplicityPairing_eq_closeUp {x y z : ι × Bool} (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V f g =
      endScalar k (closeUp (legPairing θ V x) (legPairing θ V y) f
        (bend (legPairing θ V z) g)) := by
  simp only [closeUp, whiskerLeft_comp, Category.assoc]
  rfl

/-- The 6j-symbol as a vector closed by three bent ones round a triangle. -/
theorem normalisedSixJ_eq_closeUp {a b c d e f : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V f₀ f₁ f₂ f₃ =
      endScalar k (closeUp (legPairing θ V a) (legPairing θ V b) f₀
        (triangle (legPairing θ V d) (bend (legPairing θ V c) f₁) (bend (legPairing θ V e) f₂)
          (bend (legPairing θ V f) f₃))) := by
  simp only [closeUp, triangle, whiskerLeft_comp, Category.assoc, normalisedSixJ]
  rfl

end Legs

section Entries

open QuantumSl2 QuantumSl2.WeightModuleB

open scoped Kronecker

variable {k : Type u} [Field k] {q : kˣ} {X X' Y Z T : WeightModuleB q}

/-- The entries of a map on a second factor after another map. -/
theorem comp_whiskerLeft_val (f : Z ⟶ X ⊗ Y) (g : Y ⟶ T) (i : X.ι) (t : T.ι) (l : Z.ι) :
    (f ≫ X ◁ g).1 (i, t) l = ∑ j, g.1 t j * f.1 (i, j) l := by
  change (((1 : Matrix X.ι X.ι k) ⊗ₖ g.1) * f.1) (i, t) l = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-- The entries of a map on a first factor after another map. -/
theorem comp_whiskerRight_val (f : Z ⟶ Y ⊗ X) (g : Y ⟶ T) (i : X.ι) (t : T.ι) (l : Z.ι) :
    (f ≫ g ▷ X).1 (t, i) l = ∑ j, g.1 t j * f.1 (j, i) l := by
  change ((g.1 ⊗ₖ (1 : Matrix X.ι X.ι k)) * f.1) (t, i) l = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-- The entries of a map followed by the associativity constraint. -/
theorem comp_associator_val (f : Z ⟶ (X ⊗ Y) ⊗ T) (i : X.ι) (j : Y.ι) (t : T.ι) (l : Z.ι) :
    (f ≫ (α_ X Y T).hom).1 (i, (j, t)) l = f.1 ((i, j), t) l := by
  change ((1 : Matrix (X.ι × Y.ι × T.ι) (X.ι × Y.ι × T.ι) k).submatrix id
    (Equiv.prodAssoc X.ι Y.ι T.ι) * f.1) (i, (j, t)) l = _
  rw [submatrix_one_mul]
  rfl

/-- The entries of a map followed by a cap. -/
theorem comp_capBefore_val (c : X ⊗ X' ⟶ 𝟙_ (WeightModuleB q)) (f : Z ⟶ X ⊗ (X' ⊗ T)) (t : T.ι)
    (l : Z.ι) :
    (f ≫ capBefore c T).1 t l = ∑ i, ∑ i', c.1 () (i, i') * f.1 (i, (i', t)) l := by
  have h : (f ≫ capBefore c T).1 t l = ((f ≫ (α_ X X' T).inv) ≫ c ▷ T).1 ((), t) l := by
    rw [capBefore, ← Category.assoc, ← Category.assoc]
    change ((1 : Matrix T.ι T.ι k).submatrix id (Equiv.punitProd T.ι) *
      ((f ≫ (α_ X X' T).inv) ≫ c ▷ T).1) t l = _
    rw [submatrix_one_mul]
    rfl
  have h1 (i : X.ι) (i' : X'.ι) : (f ≫ (α_ X X' T).inv).1 ((i, i'), t) l = f.1 (i, (i', t)) l := by
    have := comp_associator_val (f ≫ (α_ X X' T).inv) i i' t l
    rw [← this, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, comp_whiskerRight_val]
  exact Fintype.sum_prod_type _ |>.trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by rw [h1])

/-- The entries of a bent vector. -/
theorem bend_val (c : X ⊗ X' ⟶ 𝟙_ (WeightModuleB q)) (g : 𝟙_ (WeightModuleB q) ⟶ X' ⊗ T)
    (t : T.ι) (i : X.ι) : (bend c g).1 t i = ∑ i', c.1 () (i, i') * g.1 (i', t) () := by
  rw [bend, ← Category.assoc, comp_capBefore_val]
  have h (j : X.ι) (i' : X'.ι) : ((ρ_ X).inv ≫ X ◁ g).1 (j, (i', t)) i =
      if j = i then g.1 (i', t) () else 0 := by
    rw [comp_whiskerLeft_val]
    change ∑ u : Unit, g.1 (i', t) u * (1 : Matrix (X.ι × Unit) (X.ι × Unit) k) (j, u) (i, ()) = _
    simp [Matrix.one_apply]
  simp [h]

/-- The entries of a composite round a triangle. -/
theorem triangle_val {M D D' E N A B : WeightModuleB q} (c : D ⊗ D' ⟶ 𝟙_ (WeightModuleB q))
    (p : M ⟶ D ⊗ E) (r : E ⟶ N ⊗ A) (t : N ⟶ D' ⊗ B) (b : B.ι) (a : A.ι) (m : M.ι) :
    (triangle c p r t).1 (b, a) m = ∑ d, ∑ d', c.1 () (d, d') *
      ∑ e, (∑ n, t.1 (d', b) n * r.1 (n, a) e) * p.1 (d, e) m := by
  rw [triangle, ← Category.assoc, comp_capBefore_val]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
  rw [comp_whiskerLeft_val]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Category.assoc, comp_associator_val, comp_whiskerRight_val]

/-- The entries of a vector partly closed by a map and a cap. -/
theorem comp_whiskerLeft_cap_val {A A' B B' M : WeightModuleB q} (c : B ⊗ B' ⟶ 𝟙_ (WeightModuleB q))
    (f : 𝟙_ (WeightModuleB q) ⟶ A ⊗ (B ⊗ M)) (t : M ⟶ B' ⊗ A') (a : A.ι) (a' : A'.ι) :
    (f ≫ A ◁ (B ◁ t ≫ capBefore c A')).1 (a, a') () = ∑ b, ∑ b', c.1 () (b, b') *
      ∑ m, t.1 (b', a') m * f.1 (a, (b, m)) () := by
  have h : f ≫ A ◁ (B ◁ t ≫ capBefore c A') =
      (f ≫ A ◁ (B ◁ t)) ≫ A ◁ capBefore c A' := by
    rw [Category.assoc, ← whiskerLeft_comp]
  have h1 (j : B.ι × B'.ι × A'.ι) : (f ≫ A ◁ (B ◁ t)).1 (a, j) () =
      ∑ m, t.1 j.2 m * f.1 (a, (j.1, m)) () := by
    rw [comp_whiskerLeft_val]
    change ∑ x : B.ι × M.ι, ((1 : Matrix B.ι B.ι k) ⊗ₖ t.1) j x * f.1 (a, x) () = _
    rw [Fintype.sum_prod_type]
    simp [Matrix.one_apply]
  have h2 (b : B.ι) (b' : B'.ι) (x : A'.ι) : (capBefore c A').1 a' (b, (b', x)) =
      if a' = x then c.1 () (b, b') else 0 := by
    rw [← Category.id_comp (capBefore c A'), comp_capBefore_val]
    change ∑ i, ∑ i', c.1 () (i, i') * (1 : Matrix (B.ι × B'.ι × A'.ι) (B.ι × B'.ι × A'.ι) k)
      (i, (i', a')) (b, (b', x)) = _
    rw [Finset.sum_eq_single b (fun i _ hi => Finset.sum_eq_zero fun i' _ => by
        rw [Matrix.one_apply_ne (by simp [hi]), mul_zero]) (by simp),
      Finset.sum_eq_single b' (fun i _ hi => by rw [Matrix.one_apply_ne (by simp [hi]), mul_zero])
        (by simp), Matrix.one_apply]
    simp
  rw [h, comp_whiskerLeft_val]
  change ∑ x : B.ι × B'.ι × A'.ι, (capBefore c A').1 a' x * (f ≫ A ◁ (B ◁ t)).1 (a, x) () = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp [h1, h2]

/-- The entry of a closed vector. -/
theorem closeUp_val {A A' B B' M : WeightModuleB q} (cA : A ⊗ A' ⟶ 𝟙_ (WeightModuleB q))
    (cB : B ⊗ B' ⟶ 𝟙_ (WeightModuleB q)) (f : 𝟙_ (WeightModuleB q) ⟶ A ⊗ (B ⊗ M))
    (t : M ⟶ B' ⊗ A') :
    (closeUp cA cB f t).1 () () = ∑ a, ∑ a', cA.1 () (a, a') *
      (f ≫ A ◁ (B ◁ t ≫ capBefore cB A')).1 (a, a') () := by
  rw [closeUp, ← Category.assoc]
  change (cA.1 * (f ≫ A ◁ (B ◁ t ≫ capBefore cB A')).1) () () = _
  rw [Matrix.mul_apply]
  exact Fintype.sum_prod_type _

end Entries

end FurtherTheory.QuantumSixJ
