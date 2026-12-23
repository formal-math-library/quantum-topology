import Canon.Lemmas.Bicategory.InvertibleMate
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Universal
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Coherence
import Canon.Lemmas.FurtherProofs.UniversalMonoid.Mates

/-!
# Adjoints of 1-morphisms of coherent sections

The squares of the adjoints of the components of a 1-morphism of coherent sections are the mates of
its squares. They are invertible, since the comparisons of coherent sections are equivalences.

* `TwoDiagram.Section.adjunctionOfMates`: adjunctions between 1-morphisms of coherent sections.
* `TwoDiagram.Section.hasAdjoints`: a 1-morphism of coherent sections has adjoints if its components
  have them.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

section

variable {p q : P} (u : p ⟶ q) {a b c d : D.cat p}

/-- The names of the ends of a 2-morphism do not matter. -/
private theorem cell_eqToHom_comp_eqToHom {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b}
    (h : f = f') (θ : f' ⟶ g') (h' : g' = g) : cell (eqToHom h ≫ θ ≫ eqToHom h') = cell θ := by
  rw [cell_comp, cell_comp, cell_eqToHom, cell_eqToHom, one_mul, mul_one]

variable (D) in
/-- The image of an adjunction. -/
def actAdjunction {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) : D.act u f ⊣ D.act u g :=
  MultifusionClassification.mapAdjunction (D.fn u) adj

theorem cell_actAdjunction_unit {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    cell (D.actAdjunction u adj).unit = cell (D.act₂ u adj.unit) :=
  cell_eqToHom_comp_eqToHom _ _ _

theorem cell_actAdjunction_counit {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    cell (D.actAdjunction u adj).counit = cell (D.act₂ u adj.counit) :=
  cell_eqToHom_comp_eqToHom _ _ _

variable {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
  {s : a ⟶ c} {t : b ⟶ d}

/-- The image of a mate. -/
theorem cell_act₂_mateEquiv (σ : s ≫ l₂ ⟶ l₁ ≫ t) :
    cell (D.act₂ u (Bicategory.mateEquiv adj₁ adj₂ σ)) =
      cell (Bicategory.mateEquiv (D.actAdjunction u adj₁) (D.actAdjunction u adj₂)
        (eqToHom (D.act_comp u _ _).symm ≫ D.act₂ u σ ≫ eqToHom (D.act_comp u _ _))) := by
  rw [← mapFun_fn_cell, cell_mateEquiv, cell_mateEquiv]
  simp only [map_mul, left_cell, right_cell, mapFun_fn_cell, cell_act₂_whiskerLeft,
    cell_act₂_whiskerRight, cell_comp, cell_eqToHom, one_mul, mul_one, cell_actAdjunction_unit,
    cell_actAdjunction_counit]

/-- The image of a 2-morphism with a given mate. -/
theorem cell_act₂_mateEquiv_symm (σ : r₁ ≫ s ⟶ t ≫ r₂) :
    cell (D.act₂ u ((Bicategory.mateEquiv adj₁ adj₂).symm σ)) =
      cell ((Bicategory.mateEquiv (D.actAdjunction u adj₁) (D.actAdjunction u adj₂)).symm
        (eqToHom (D.act_comp u _ _).symm ≫ D.act₂ u σ ≫ eqToHom (D.act_comp u _ _))) := by
  rw [← mapFun_fn_cell, cell_mateEquiv_symm, cell_mateEquiv_symm]
  simp only [map_mul, left_cell, right_cell, mapFun_fn_cell, cell_act₂_whiskerLeft,
    cell_act₂_whiskerRight, cell_comp, cell_eqToHom, one_mul, mul_one, cell_actAdjunction_unit,
    cell_actAdjunction_counit]

end

section Monoid

variable {M : Type*} [Monoid M] {a b b' c c' d d' z : M}

private theorem mul_mul_eq_of_mul_eq (h : a * b = d * c') (hc : c' * c = 1) : a * (b * c) = d := by
  rw [← mul_assoc, h, mul_assoc, hc, mul_one]

private theorem eq_mul_mul_of_mul_eq (h : c * d = b' * a) (hb : b * b' = 1) : a = b * c * d := by
  rw [mul_assoc, h, ← mul_assoc, hb, one_mul]

private theorem mul_eq_of_mul_eq (h : a * b = c * d * z) (hc : c' * c = 1) (hd : d' * d = 1)
    (hb : b * b' = 1) : z * b' = d' * c' * a := by
  have h' : d' * c' * (c * d * z) = z := by
    rw [mul_assoc c, mul_assoc, ← mul_assoc c', hc, one_mul, ← mul_assoc, hd, one_mul]
  rw [← h', ← h, mul_assoc, mul_assoc a, hb, mul_one]

end Monoid

namespace Section

variable {x y : D.Section}

/-- Adjunctions of the components whose squares are mates. -/
def adjunctionOfMates {f : x ⟶ y} {g : y ⟶ x} (adj : ∀ p, f.app p ⊣ g.app p)
    (h : ∀ {p q : P} (u : p ⟶ q), Bicategory.mateEquiv (D.actAdjunction u (adj p)) (adj q)
      (f.naturality u).inv = (g.naturality u).hom) : f ⊣ g where
  unit := Hom₂.ofCells (fun p => (adj p).unit) fun {p q} u => by
    have e := right_unit_mul_left_mateEquiv (D.actAdjunction u (adj p)) (adj q) (f.naturality u).inv
    rw [cell_actAdjunction_unit, h] at e
    refine (congrArg (_ * ·) (Hom.cell_comp₁ f g u)).trans
      (Eq.trans ?_ ((congrArg (· * _) (Hom.cell_id x u)).trans (one_mul _)).symm)
    exact mul_mul_eq_of_mul_eq e (by rw [← map_mul, cell_inv_hom, map_one])
  counit := Hom₂.ofCells (fun p => (adj p).counit) fun {p q} u => by
    have e := right_mateEquiv_mul_left_counit (D.actAdjunction u (adj p)) (adj q)
      (f.naturality u).inv
    rw [cell_actAdjunction_counit, h] at e
    refine ((congrArg (_ * ·) (Hom.cell_id y u)).trans (mul_one _)).trans
      (Eq.trans ?_ (congrArg (· * _) (Hom.cell_comp₁ g f u)).symm)
    exact eq_mul_mul_of_mul_eq e (by rw [← map_mul, cell_hom_inv, map_one])
  left_triangle := hom₂_ext fun p => (adj p).left_triangle
  right_triangle := hom₂_ext fun p => (adj p).right_triangle

/-- A 1-morphism of coherent sections has a right adjoint if its components have them. -/
theorem exists_rightAdjoint (f : x ⟶ y)
    (h : ∀ p, ∃ g : y.obj p ⟶ x.obj p, Nonempty (f.app p ⊣ g)) : ∃ g : y ⟶ x, Nonempty (f ⊣ g) := by
  choose g adj using h
  replace adj p := (adj p).some
  let m {p q : P} (u : p ⟶ q) : D.act u (g p) ≫ x.map u ⟶ y.map u ≫ g q :=
    Bicategory.mateEquiv (D.actAdjunction u (adj p)) (adj q) (f.naturality u).inv
  have hm {p q : P} (u : p ⟶ q) : IsIso (m u) :=
    isIso_mateEquiv _ _ (x.isEquivalence u) (y.isEquivalence u) _
  let G : PreHom y x := { app := g, naturality := fun {p q} u => have := hm u; asIso (m u) }
  have hG : G.IsCoherent := fun p q r u v => by
    have e₁ : right (f.app r) (cell (x.comp u v).hom) * cell (f.naturality (u ≫ v)).inv =
        left (D.act v (x.map u)) (cell (f.naturality v).inv) *
          right (y.map v) (cell (eqToHom (D.act_comp v _ _).symm ≫ D.act₂ v (f.naturality u).inv ≫
            eqToHom (D.act_comp v _ _))) *
              left (D.act v (D.act u (f.app p))) (cell (y.comp u v).hom) := by
      refine mul_eq_of_mul_eq (f.comp u v) ?_ ?_ (cell_hom_inv _)
      · rw [cell_eqToHom_comp_eqToHom, ← map_mul, ← mapFun_fn_cell, ← mapFun_fn_cell, ← map_mul,
          cell_inv_hom, map_one, map_one]
      · rw [← map_mul, cell_inv_hom, map_one]
    have e₂ := left_mul_mateEquiv (D.actAdjunction v (D.actAdjunction u (adj p)))
      (D.actAdjunction v (adj q)) (adj r) e₁
    change left (D.act v (D.act u (g p))) (cell (x.comp u v).hom) * cell (m (u ≫ v)) =
      right (x.map v) (cell (D.act₂ v (m u))) * left (D.act v (y.map u)) (cell (m v)) *
        right (g r) (cell (y.comp u v).hom)
    rw [cell_act₂_mateEquiv, ← e₂, cell_mateEquiv]
    have e₃ : cell (D.act₂ v (D.actAdjunction u (adj p)).counit) =
        cell (D.act₂ v (D.act₂ u (adj p).counit)) :=
      congrArg (mapFun (D.fn v)) (cell_actAdjunction_counit u (adj p))
    simp only [cell_actAdjunction_counit, left_eqToHom_comp, right_eqToHom_comp, left_act,
      cell_act₂, e₃]
  exact ⟨G.toHom hG, ⟨adjunctionOfMates adj fun _ => rfl⟩⟩

/-- A 1-morphism of coherent sections has a left adjoint if its components have them. -/
theorem exists_leftAdjoint (f : x ⟶ y)
    (h : ∀ p, ∃ g : y.obj p ⟶ x.obj p, Nonempty (g ⊣ f.app p)) : ∃ g : y ⟶ x, Nonempty (g ⊣ f) := by
  choose g adj using h
  replace adj p := (adj p).some
  let m {p q : P} (u : p ⟶ q) : y.map u ≫ g q ⟶ D.act u (g p) ≫ x.map u :=
    (Bicategory.mateEquiv (D.actAdjunction u (adj p)) (adj q)).symm (f.naturality u).hom
  have hm {p q : P} (u : p ⟶ q) :
      Bicategory.mateEquiv (D.actAdjunction u (adj p)) (adj q) (m u) = (f.naturality u).hom :=
    Equiv.apply_symm_apply _ _
  have hi {p q : P} (u : p ⟶ q) : IsIso (m u) := by
    have : IsIso (Bicategory.mateEquiv (D.actAdjunction u (adj p)) (adj q) (m u)) := by
      rw [hm]; infer_instance
    exact isIso_of_isIso_mateEquiv (D.actAdjunction u (adj p)) (adj q) (y.isEquivalence u)
      (x.isEquivalence u) _
  let G : PreHom y x := { app := g, naturality := fun {p q} u => have := hi u; (asIso (m u)).symm }
  have hG {p q : P} (u : p ⟶ q) : cell (G.naturality u).hom * cell (m u) = 1 :=
    cell_hom_inv (G.naturality u)
  have hG' {p q : P} (u : p ⟶ q) : cell (m u) * cell (G.naturality u).hom = 1 :=
    cell_inv_hom (G.naturality u)
  have hc : G.IsCoherent := fun p q r u v => by
    have e₁ : left (D.act v (D.act u (f.app p))) (cell (y.comp u v).hom) *
        cell (f.naturality (u ≫ v)).hom =
          right (y.map v) (cell (eqToHom (D.act_comp v _ _).symm ≫ D.act₂ v (f.naturality u).hom ≫
            eqToHom (D.act_comp v _ _))) * left (D.act v (x.map u)) (cell (f.naturality v).hom) *
              right (f.app r) (cell (x.comp u v).hom) := by
      rw [cell_eqToHom_comp_eqToHom]
      exact f.comp u v
    have e₂ := right_mul_mateEquiv_symm (D.actAdjunction v (D.actAdjunction u (adj p)))
      (D.actAdjunction v (adj q)) (adj r) e₁
    have e₃ : cell (D.act₂ v (D.actAdjunction u (adj p)).unit) =
        cell (D.act₂ v (D.act₂ u (adj p).unit)) :=
      congrArg (mapFun (D.fn v)) (cell_actAdjunction_unit u (adj p))
    have e₄ : right (g r) (cell (y.comp u v).hom) * cell (m (u ≫ v)) =
        left (D.act v (y.map u)) (cell (m v)) * right (x.map v) (cell (D.act₂ v (m u))) *
          left (D.act v (D.act u (g p))) (cell (x.comp u v).hom) := by
      rw [cell_act₂_mateEquiv_symm, ← e₂, cell_mateEquiv_symm]
      simp only [cell_actAdjunction_unit, left_eqToHom_comp, right_eqToHom_comp, left_act,
        cell_act₂, e₃]
    refine mul_eq_of_mul_eq e₄ ?_ ?_ (hG' _)
    · rw [← map_mul, hG, map_one]
    · rw [← map_mul, ← mapFun_fn_cell, ← mapFun_fn_cell, ← map_mul, hG, map_one, map_one]
  exact ⟨G.toHom hc, ⟨adjunctionOfMates adj hm⟩⟩

variable (D) in
/-- A 1-morphism of coherent sections has adjoints if its components have them. -/
theorem hasAdjoints (f : x ⟶ y) (h : ∀ p, Bicategory.HasAdjoints (f.app p)) :
    Bicategory.HasAdjoints f :=
  ⟨exists_rightAdjoint f fun p => (h p).1, exists_leftAdjoint f fun p => (h p).2⟩

end Section

end TwoDiagram

end FurtherProofs.CoherentSections
