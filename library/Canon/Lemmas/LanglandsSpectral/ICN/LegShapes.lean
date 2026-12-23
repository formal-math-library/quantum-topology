import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.LanglandsSpectral.ICN.ColimitClasses
import Canon.Lemmas.LanglandsSpectral.ICN.LiftShape

/-!
# Filtered diagrams on isomorphic shapes

Along an isomorphism of shapes the homology conditions on the legs of a cocone carry over, and so
does the weak equivalence of the points at the start with all of them.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_of_shapeIso`
* `LanglandsSpectral.LegsGenerate.whiskerRight`, `LanglandsSpectral.LegsSeparate.whiskerRight`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat
open SSet (ι₀ ι₁)

attribute [local instance] uliftCategory

noncomputable section

namespace LanglandsSpectral

/-- Weak equivalence at the start carries over along an isomorphism of shapes. -/
theorem isWeakEquivalence_start_of_shapeIso {K' K Y S : SSet.{u}} (f : K' ⟶ K) [IsIso f]
    (p : Y ⟶ S) (h : K ⊗ Δ[1] ⟶ S)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K' ▷ Δ[1] ≫ f ▷ Δ[1] ≫ h)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  let h₀ := snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h
  let h₀' := snd (Δ[0] : SSet.{u}) K' ▷ Δ[1] ≫ f ▷ Δ[1] ≫ h
  have w : h₀' = ((Δ[0] : SSet.{u}) ◁ f) ▷ Δ[1] ≫ h₀ := by
    simp only [h₀, h₀', ← Category.assoc, ← comp_whiskerRight, whiskerLeft_snd]
  let r := pullback.map p h₀' p h₀ (𝟙 Y) (((Δ[0] : SSet.{u}) ◁ f) ▷ Δ[1]) (𝟙 S) (by simp)
    (by rw [Category.comp_id, w])
  have : IsIso r := pullback.map_isIso _ _ _ _ _ _ _ _ _
  let z := pullback.snd p h₀
  let z' := pullback.snd p h₀'
  let ψ := pullback.map z' ι₀ z ι₀ r ((Δ[0] : SSet.{u}) ◁ f) (((Δ[0] : SSet.{u}) ◁ f) ▷ Δ[1])
    (pullback.lift_snd _ _ _).symm (SSet.ι₀_comp _)
  have : IsIso ψ := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have e : pullback.fst z ι₀ = inv ψ ≫ pullback.fst z' ι₀ ≫ r := by
    rw [IsIso.eq_inv_comp, pullback.lift_fst]
  change HigherCat.IsWeakEquivalence (pullback.fst z ι₀)
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (hw.comp (HigherCat.isWeakEquivalence_of_isIso _))

section Legs

variable {k : Type u} [CommRing k] {K' K : SSet.{u + 1}} (χ : K' ≅ K)
  {g : K ⊗ Δ[1] ⟶ DGAlgebra k} {R : (DGAlgebra k).obj (op ⦋0⦌)} {hg : ι₁ ≫ g = SSet.const R}

/-- The end of a restricted cocone. -/
theorem ι₁_whiskerRight (hg : ι₁ ≫ g = SSet.const R) :
    ι₁ ≫ χ.hom ▷ Δ[1] ≫ g = SSet.const R := by
  rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hg, SSet.comp_const]

/-- The leg of a restricted cocone. -/
theorem cylinderLeg_whiskerRight (v : K' _⦋0⦌) :
    (cylinderLeg (χ.hom ▷ Δ[1] ≫ g) (ι₁_whiskerRight χ hg) v).edge =
      (cylinderLeg g hg (χ.hom.app _ v)).edge :=
  InfinityCat.HoCat.component_whiskerRight g χ.hom v

variable {p : ℕ}

/-- A class at an edge with a given image is one at an equal edge. -/
theorem exists_class_of_eq {σ σ' : (DGAlgebra k).obj (op ⦋1⦌)} (h : σ = σ') {A : Type u} (y : A) :
    (∃ x, CommDGAlgCat.homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (p : ℤ) x ≍ y) →
      ∃ x, CommDGAlgCat.homologyModuleMap (simplexMap σ' (Fin.zero_le (1 : Fin 2))) (p : ℤ) x
        ≍ y := by
  subst h
  exact id

/-- The leg of a restricted cocone at the vertex over one of the shape. -/
theorem cylinderLeg_whiskerRight_inv (v : K _⦋0⦌) :
    (cylinderLeg (χ.hom ▷ Δ[1] ≫ g) (ι₁_whiskerRight χ hg) (χ.inv.app _ v)).edge =
      (cylinderLeg g hg v).edge :=
  (cylinderLeg_whiskerRight χ (g := g) (hg := hg) (χ.inv.app _ v)).trans
    (congrArg (fun t => (cylinderLeg g hg t).edge)
      (congrArg (fun φ : K ⟶ K => φ.app (op ⦋0⦌) v) χ.inv_hom_id))

/-- Generating legs restrict to generating legs. -/
theorem LegsGenerate.whiskerRight (h : LegsGenerate g hg p) :
    LegsGenerate (χ.hom ▷ Δ[1] ≫ g) (ι₁_whiskerRight χ hg) p := fun y =>
  (h y).elim fun v hv => ⟨χ.inv.app _ v,
    exists_class_of_eq (cylinderLeg_whiskerRight_inv χ (g := g) (hg := hg) v).symm y hv⟩

/-- Classes at an edge with one image are classes at an equal edge. -/
theorem exists_classes_leg_of_eq {σ σ' : (DGAlgebra k).obj (op ⦋1⦌)} (h : σ = σ')
    (x x' : (simplexAlgebra σ' (0 : Fin 2)).1.homologyModule (p : ℤ))
    (hx : CommDGAlgCat.homologyModuleMap (simplexMap σ' (Fin.zero_le (1 : Fin 2))) (p : ℤ) x =
      CommDGAlgCat.homologyModuleMap (simplexMap σ' (Fin.zero_le (1 : Fin 2))) (p : ℤ) x') :
    ∃ y y', y ≍ x ∧ y' ≍ x' ∧
      CommDGAlgCat.homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (p : ℤ) y =
        CommDGAlgCat.homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (p : ℤ) y' := by
  subst h
  exact ⟨x, x', HEq.rfl, HEq.rfl, hx⟩

/-- Classes at an edge with one image are classes at an equal edge, with the same images. -/
theorem exists_classes_edge_of_eq {τ τ' : (DGAlgebra k).obj (op ⦋1⦌)} (h : τ = τ') {A A' : Type u}
    {x : A} {x' : A'} :
    (∃ z z', z ≍ x ∧ z' ≍ x' ∧
      CommDGAlgCat.homologyModuleMap (simplexMap τ (Fin.zero_le (1 : Fin 2))) (p : ℤ) z =
        CommDGAlgCat.homologyModuleMap (simplexMap τ (Fin.zero_le (1 : Fin 2))) (p : ℤ) z') →
    ∃ z z', z ≍ x ∧ z' ≍ x' ∧
      CommDGAlgCat.homologyModuleMap (simplexMap τ' (Fin.zero_le (1 : Fin 2))) (p : ℤ) z =
        CommDGAlgCat.homologyModuleMap (simplexMap τ' (Fin.zero_le (1 : Fin 2))) (p : ℤ) z' := by
  subst h
  exact id

/-- An edge of the shape, moved to the isomorphic one, has the same value. -/
theorem exists_edge_whiskerRight (v : K' _⦋0⦌) {w : K _⦋0⦌} (e : SSet.Edge (χ.hom.app _ v) w) :
    ∃ (w' : K' _⦋0⦌) (e' : SSet.Edge v w'),
      (e.map (ι₀ ≫ g)).edge = (e'.map (ι₀ ≫ χ.hom ▷ Δ[1] ≫ g)).edge := by
  refine ⟨χ.inv.app _ w, (e.map χ.inv).ofEq
    (congrArg (fun φ : K' ⟶ K' => φ.app _ v) χ.hom_inv_id) rfl, ?_⟩
  refine Eq.symm ((congrArg (fun φ : K' ⟶ DGAlgebra k => φ.app (op ⦋1⦌) (χ.inv.app _ e.edge))
    (show ι₀ ≫ χ.hom ▷ Δ[1] ≫ g = χ.hom ≫ ι₀ ≫ g by
      rw [← Category.assoc, SSet.ι₀_comp, Category.assoc])).trans ?_)
  exact congrArg (fun z => (ι₀ ≫ g).app (op ⦋1⦌) z)
    (congrArg (fun φ : K ⟶ K => φ.app _ e.edge) χ.inv_hom_id)

/-- Separating legs restrict to separating legs. -/
theorem LegsSeparate.whiskerRight (h : LegsSeparate g hg p) :
    LegsSeparate (χ.hom ▷ Δ[1] ≫ g) (ι₁_whiskerRight χ hg) p := fun v x x' hx => by
  refine (exists_classes_leg_of_eq (cylinderLeg_whiskerRight χ (g := g) (hg := hg) v).symm
    x x' hx).elim fun y hy => hy.elim fun y' hy' => ?_
  refine (h (χ.hom.app _ v) y y' hy'.2.2).elim fun w hw => hw.elim fun e he => ?_
  refine (exists_edge_whiskerRight χ (g := g) v e).elim fun w' hw' => hw'.elim fun e' he' => ?_
  refine (exists_classes_edge_of_eq he' he).elim fun z hz => hz.elim fun z' hz' => ?_
  exact ⟨w', e', z, z', hz'.1.trans hy'.1, hz'.2.1.trans hy'.2.1, hz'.2.2⟩

end Legs

end LanglandsSpectral

end
