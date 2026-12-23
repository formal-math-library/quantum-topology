/-
Lines of a foam with strands, some of them missing.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.PointLabel
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.UnitFilling
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Weights
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Legs

/-!
# Lines with missing strands

A line without a strand is a summand of the line with a strand of the unit colour.  So the label of
a point with missing strands is the one with these strands in the unit colour, which are added below
and left out above.  The weights `ψ` on the regions beside the lines become powers of `ψ` at the
edges of the tetrahedron.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.dropStrand`: a strand of the unit colour is left out.
* `FurtherTheorems.GeneralisedOrbifolds.lineRegion`: the weight `ψ` on a region beside a line.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.addStrand_dropStrand`: what is added is left out again.
* `FurtherTheorems.GeneralisedOrbifolds.exists_strandPoint_eq`: the label of a point with weights on
  its lines.
-/

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold

/-- A central element acting from the left after the action. -/
theorem actLeft_comp_actLeftBy {C : Type*} [Category* C] [MonoidalCategory C] {A M : C} [MonObj A]
    {f : A ⟶ A} {l : A ⊗ M ⟶ M} (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l)
    (hf : IsCentralEnd f) : l ≫ actLeftBy l f = f ▷ M ≫ l := by
  calc
    _ = 𝟙 (A ⊗ M) ⊗≫ (𝟙_ C ◁ l ≫ (η[A] ≫ f) ▷ M) ≫ l := by
      unfold actLeftBy; monoidal
    _ = 𝟙 (A ⊗ M) ⊗≫ (η[A] ▷ A ≫ f ▷ A) ▷ M ⊗≫ ((α_ A A M).hom ≫ A ◁ l ≫ l) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 (A ⊗ M) ⊗≫ ((η[A] ▷ A ≫ f ▷ A ≫ μ[A]) ▷ M ≫ l) := by
      rw [← mul_l]; monoidal
    _ = _ := by rw [← hf.mul_right, MonObj.one_mul_assoc]; monoidal

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

/-- A morphism of `C` that represents one of `C_A` is its coupon of two strands. -/
theorem Represents.eq_strandCoupon {P Q P' Q' : D.CrossingObject} {f : P ⊗ Q ⟶ P' ⊗ Q'}
    {g : P.X ⊗ Q.X ⟶ P'.X ⊗ Q'.X} (h : Represents laxForget f g) : g = strandCoupon f := by
  have h1 : g ≫ pairProj P' Q' = pairProj P Q ≫ f.1 := h.1
  rw [← h.2, ← pairProj_incl, reassoc_of% h1, strandCoupon]

/-! ### Strands of the unit colour -/

/-- A strand of the unit colour beside a line is left out: the line absorbs it. -/
def dropStrand : ∀ x : Option D.CrossingObject, (x.getD (𝟙_ _)).X ⊗ D.T ⟶ lineWith x
  | none => (D.bimodule.actLeft : D.A ⊗ D.T ⟶ D.T)
  | some X => 𝟙 (X.X ⊗ D.T)

/-- A missing strand is added by the coaction of `A`. -/
theorem addStrand_laxForget_none :
    addStrand (D := D) laxForget none = coLeft D.bimodule.actLeft := by
  have h := addStrand_none (D := D) (L := laxForget) (e := Iso.refl D.A) (Category.comp_id _) ?_
  · exact h.trans ((congrArg _ (id_whiskerRight _ _)).trans (Category.comp_id _))
  · exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- What is added is left out again. -/
@[reassoc]
theorem addStrand_dropStrand (x : Option D.CrossingObject) :
    addStrand laxForget x ≫ dropStrand x = 𝟙 _ := by
  cases x with
  | none =>
    refine (congrArg (· ≫ _) addStrand_laxForget_none).trans ?_
    exact coLeft_act D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft
  | some X => exact Category.id_comp _

/-- What is left out and added again is absorbed below a line. -/
theorem dropStrand_addStrand_below (x : Option D.CrossingObject) :
    (dropStrand x ≫ addStrand laxForget x) ≫ (x.getD (𝟙_ _)).below = (x.getD (𝟙_ _)).below := by
  cases x with
  | none =>
    have h : dropStrand (D := D) none ≫ addStrand laxForget none =
        (𝟙_ D.CrossingObject : D.CrossingObject).below :=
      (congrArg (dropStrand (D := D) none ≫ ·) addStrand_laxForget_none).trans
        (act_coLeft (A := D.A) D.bimodule.mul_actLeft)
    exact (congrArg (· ≫ _) h).trans (below_below _)
  | some X => exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)

/-- **The label of a point absorbs strands of the unit colour** below it. -/
theorem dropStrand_addStrand_strandLabel {x y : Option D.CrossingObject} {X' Y' : D.CrossingObject}
    (i : Fin 2) (f : x.getD (𝟙_ _) ⊗ y.getD (𝟙_ _) ⟶ X' ⊗ Y') :
    ((dropStrand x ≫ addStrand laxForget x) ⊗ₘ (dropStrand y ≫ addStrand laxForget y)) ≫
      strandLabel i f = strandLabel i f := by
  conv_lhs => rw [← below_strandLabel]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, dropStrand_addStrand_below,
    dropStrand_addStrand_below, below_strandLabel]

/-! ### Weights -/

/-- The weight `ψ` on one of the regions beside a line with the strand `x`, which may be missing:
`0` is the region on the left, `1` and `2` are the two sheets, the upper one first. -/
def lineRegion : ∀ x : Option D.CrossingObject, Fin 3 → Aut (lineWith x)
  | none => (![D.leftWeight, D.sheetWeight 1, D.sheetWeight 0] : Fin 3 → (D.T ≅ D.T))
  | some X => strandRegion X

/-- The automorphisms of a line with a strand, which may be missing, with those of the line with a
strand of the unit colour that they give. -/
def lineAut (x : Option D.CrossingObject) :
    Submonoid (Aut (lineWith x) × Aut ((x.getD (𝟙_ _)).X ⊗ D.T)) where
  carrier := {p | p.1.hom ≫ addStrand laxForget x = addStrand laxForget x ≫ p.2.hom ∧
    p.2.hom ≫ dropStrand x = dropStrand x ≫ p.1.hom}
  one_mem' := by
    constructor
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  mul_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · show (q.1.hom ≫ p.1.hom) ≫ _ = _ ≫ q.2.hom ≫ p.2.hom
      rw [Category.assoc, hp.1, reassoc_of% hq.1]
    · show (q.2.hom ≫ p.2.hom) ≫ _ = _ ≫ q.1.hom ≫ p.1.hom
      rw [Category.assoc, hp.2, reassoc_of% hq.2]

/-- The weights on the regions are such automorphisms. -/
theorem lineRegion_mem_lineAut (x : Option D.CrossingObject) (a : Fin 3) :
    (lineRegion x a, strandRegion (x.getD (𝟙_ _)) a) ∈ lineAut x := by
  cases x with
  | some X => exact ⟨(Category.comp_id _).trans (Category.id_comp _).symm,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | none =>
    have key : ∀ {u : D.T ≅ D.T} {w : D.A ⊗ D.T ≅ D.A ⊗ D.T},
        u.hom ≫ coLeft D.bimodule.actLeft = coLeft D.bimodule.actLeft ≫ w.hom →
          w.hom ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ u.hom →
            ((u, w) : Aut (lineWith (none : Option D.CrossingObject)) × Aut (D.A ⊗ D.T)) ∈
              lineAut none := fun h1 h2 =>
      ⟨(congrArg (_ ≫ ·) addStrand_laxForget_none).trans
        (h1.trans (congrArg (· ≫ _) addStrand_laxForget_none.symm)), h2⟩
    have hψ : actLeftBy μ[D.A] D.psi.hom = D.psi.hom := actLeftBy_mul D.isCentralEnd_psi
    have hsheet : ∀ i, ((D.sheetWeight i, whiskerLeftIso D.A (D.sheetWeight i)) :
        Aut (lineWith (none : Option D.CrossingObject)) × Aut (D.A ⊗ D.T)) ∈ lineAut none :=
      fun i => key (coLeft_natural (D.actLeft_sheetWeight i)) (D.actLeft_sheetWeight i)
    fin_cases a
    · refine key
        (w := whiskerRightIso (𝟙_ D.CrossingObject : D.CrossingObject).leftWeight D.T) ?_ ?_
      · refine (coLeft_natural D.actLeft_leftWeight).trans
          ((D.coLeft_actLeftBy D.isCentralEnd_psi).trans ?_)
        exact congrArg (fun u => coLeft D.bimodule.actLeft ≫ u ▷ D.T) hψ.symm
      · refine Eq.trans ?_
          (actLeft_comp_actLeftBy D.bimodule.mul_actLeft D.isCentralEnd_psi).symm
        exact congrArg (fun u => u ▷ D.T ≫ D.bimodule.actLeft) hψ
    · exact hsheet 1
    · exact hsheet 0

/-- **The label of a point** with automorphisms of its lines, read with strands of the unit
colour. -/
theorem dropStrand_comp_addStrand {x y x' y' : Option D.CrossingObject} {i : Fin 2}
    {f : x.getD (𝟙_ _) ⊗ y.getD (𝟙_ _) ⟶ x'.getD (𝟙_ _) ⊗ y'.getD (𝟙_ _)}
    {a : lineWith x ⊗ lineWith y ⟶ lineWith x' ⊗ lineWith y'}
    (ha : a ≫ (addStrand laxForget x' ⊗ₘ addStrand laxForget y') =
      (addStrand laxForget x ⊗ₘ addStrand laxForget y) ≫ strandLabel i f)
    {φ ψ φ' ψ'} (hφ : φ ∈ lineAut x) (hψ : ψ ∈ lineAut y) (hφ' : φ' ∈ lineAut x')
    (hψ' : ψ' ∈ lineAut y') :
    (dropStrand x ⊗ₘ dropStrand y) ≫ ((φ.1.hom ⊗ₘ ψ.1.hom) ≫ a ≫ (φ'.1.hom ⊗ₘ ψ'.1.hom)) ≫
        (addStrand laxForget x' ⊗ₘ addStrand laxForget y') =
      (φ.2.hom ⊗ₘ ψ.2.hom) ≫ strandLabel i f ≫ (φ'.2.hom ⊗ₘ ψ'.2.hom) := by
  rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hφ'.1, hψ'.1,
    ← MonoidalCategory.tensorHom_comp_tensorHom, reassoc_of% ha,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, ← hφ.2, ← hψ.2,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc φ.2.hom]
  rw [reassoc_of% dropStrand_addStrand_strandLabel i f]

/-- **The label of a point with missing strands**, with weights on its lines, is the one with these
strands in the unit colour and with powers of `ψ` at the edges. -/
theorem exists_strandPoint_eq {o : ℤˣ} {x : Fin 4 → Option D.CrossingObject}
    {f : Arrow D.CrossingObject} {a : Arrow C} (h : IsPointLabel laxForget o x f a)
    {φ : ∀ i, Aut (lineWith (x i))} {n : Fin 4 → Fin 3 → ℤ}
    (hφ : ∀ i, (φ i, strandWeight ((x i).getD (𝟙_ _)) (n i.rev)) ∈ lineAut (x i)) :
    let q top i := (cellPort (o == -1) top i).rev
    ∃ (c : (x (q false 0)).getD (𝟙_ _) ⊗ (x (q false 1)).getD (𝟙_ _) ⟶
        (x (q true 0)).getD (𝟙_ _) ⊗ (x (q true 1)).getD (𝟙_ _))
      (a₀ : lineWith (x (q false 0)) ⊗ lineWith (x (q false 1)) ⟶
        lineWith (x (q true 0)) ⊗ lineWith (x (q true 1))),
      IsUnitFilling o x f (Arrow.mk c) ∧ a = Arrow.mk a₀ ∧
      strandPoint c (o == -1) (legTotal n) = (dropStrand _ ⊗ₘ dropStrand _) ≫
        (((φ _).hom ⊗ₘ (φ _).hom) ≫ a₀ ≫ ((φ _).hom ⊗ₘ (φ _).hom)) ≫
          (addStrand laxForget _ ⊗ₘ addStrand laxForget _) := by
  have key : ∀ {X Y X' Y' : D.CrossingObject} (p : Bool) (c : X ⊗ Y ⟶ X' ⊗ Y'),
      strandPoint c p (legTotal n) = strandLegs p n (bareLabel p c) := fun p c => by
    rw [← strandPoint_zero, strandLegs_strandPoint, zero_add]
  intro q
  rcases Int.units_eq_one_or o with rfl | rfl
  · rw [IsPointLabel, if_pos rfl] at h
    obtain ⟨f₀, g, a₀, hf, hg, rfl, h⟩ := h
    obtain rfl := hg.eq_strandCoupon
    refine ⟨f₀, a₀, ?_, rfl, (key false f₀).trans
      (dropStrand_comp_addStrand (i := 1) h (hφ 2) (hφ 0) (hφ 1) (hφ 3)).symm⟩
    rw [IsUnitFilling, if_pos rfl]
    exact ⟨f₀, rfl, hf⟩
  · rw [IsPointLabel, if_neg (by decide)] at h
    obtain ⟨f₀, g, a₀, hf, hg, rfl, h⟩ := h
    obtain rfl := hg.eq_strandCoupon
    refine ⟨f₀, a₀, ?_, rfl, (key true f₀).trans
      (dropStrand_comp_addStrand (i := 0) h (hφ 1) (hφ 3) (hφ 2) (hφ 0)).symm⟩
    rw [IsUnitFilling, if_neg (by decide)]
    exact ⟨f₀, rfl, hf⟩

end FurtherTheorems.GeneralisedOrbifolds

end
