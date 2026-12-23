import Canon.AGS.Monodromy
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Algebra
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PatternCrossing

/-!
# The algebra of a gluing pattern

The proofs characterise the algebra of a gluing pattern: it is an algebra with maps of algebras from
the coend algebra, one for each handle, whose product in increasing order is invertible and which
exchange by the crossings of the pattern.  The official algebra is constructed on a tensor power of
the coend algebra.  An algebra with such maps has the property of the proofs exactly when it is
isomorphic to the official one in such a way that the maps become the embeddings of the factors.

## Main results

* `Published2.Links.FactorizationHomology.isPatternAlgebra_iff`.
-/

open CategoryTheory MonoidalCategory MonObj
open Canon.OrderedProduct FactorizationHomology.Bridge
open AGS (factorIncl)
open Published2.Links.Category (toCoendAlgebra)

universe v u

namespace Published2.Links.FactorizationHomology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A factor of a tensor power, followed by the increasing product of unital maps. -/
theorem incl_leftProd {X : C} {a : Mon C} (u : 𝟙_ C ⟶ X) : ∀ {n : ℕ} (e : Fin n → (X ⟶ a.X)),
    (∀ i, u ≫ e i = η[a.X]) → ∀ i, factorIncl u n i ≫ leftProd a e = e i
  | 0, _, _, i => i.elim0
  | n + 1, e, hu, i => by
    induction i using Fin.lastCases with
    | last =>
      simp only [factorIncl, Fin.lastCases_last]
      show ((λ_ X).inv ≫ _) ≫ (leftProd a (fun i => e i.castSucc) ⊗ₘ e (Fin.last n)) ≫ μ[a.X] = _
      rw [Category.assoc, whiskerRight_comp_tensorHom_assoc,
        tensorPowUnit_leftProd u _ fun i => hu _, unit_mul, Iso.inv_hom_id_assoc]
    | cast i =>
      simp only [factorIncl, Fin.lastCases_castSucc]
      show ((ρ_ X).inv ≫ _) ≫ (leftProd a (fun i => e i.castSucc) ⊗ₘ e (Fin.last n)) ≫ μ[a.X] = _
      rw [Category.assoc, tensorHom_comp_tensorHom_assoc, incl_leftProd u _ fun i => hu _, hu,
        mul_unit, Iso.inv_hom_id_assoc]

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ}
  {P : Canon.GluingPattern n} {F : Canon.CoendAlgebra C} {a : Mon C} {e : Fin n → (F.toMon ⟶ a)}

/-- The embedding of a factor into the official algebra of a gluing pattern. -/
def factor (P : Canon.GluingPattern n) (F : Canon.CoendAlgebra C) (i : Fin n) :
    F.pt ⟶ ((patternEquiv P).algebra (toCoendAlgebra F)).X :=
  factorIncl (toCoendAlgebra F).one n i

/-- An algebra with the property of the proofs is isomorphic to the official one. -/
theorem exists_iso_of_isPatternAlgebra (h : Canon.IsPatternAlgebra P F a e) :
    ∃ φ : (patternEquiv P).algebra (toCoendAlgebra F) ≅ a,
      ∀ i, factor P F i ≫ φ.hom.hom = (e i).hom := by
  have hone : ∀ i, F.monObj.one ≫ (e i).hom = η[a.X] := fun i => (e i).isMonHom_hom.one_hom
  have hmul : ∀ i, ((e i).hom ⊗ₘ (e i).hom) ≫ μ[a.X] = F.monObj.mul ≫ (e i).hom := fun i =>
    (e i).isMonHom_hom.mul_hom.symm
  have hex : ∀ i j : Fin n, i < j → ((e j).hom ⊗ₘ (e i).hom) ≫ μ[a.X] =
      (patternEquiv P).crossing (toCoendAlgebra F).linkedCrossing
        (toCoendAlgebra F).nestedCrossing i j ≫
          ((e i).hom ⊗ₘ (e j).hom) ≫ μ[a.X] := fun i j hij => by
    obtain ⟨X, hX, hXe⟩ := h.exchange i j hij
    obtain ⟨_, rfl⟩ | ⟨h', _⟩ := (isCrossing_iff P F i j X).1 hX
    · exact hXe
    · exact absurd h' hij.not_gt
  have := isIso_leftProd h.isIso_orderedProd
  let L := asIso (leftProd a fun i => (e i).hom)
  exact ⟨Mon.mkIso (M := (patternEquiv P).algebra (toCoendAlgebra F)) L
    (tensorPowUnit_leftProd _ _ hone) (tensorPowMul_leftProd _ _ _ hmul hex),
    incl_leftProd _ _ hone⟩

/-- **The algebra of a gluing pattern.**  An algebra with maps from the coend algebra is the algebra
of a gluing pattern, in the sense of the proofs, exactly when it is isomorphic to the official one
and the maps are the embeddings of the factors. -/
theorem isPatternAlgebra_iff : Canon.IsPatternAlgebra P F a e ↔
    ∃ φ : (patternEquiv P).algebra (toCoendAlgebra F) ≅ a,
      ∀ i, factor P F i ≫ φ.hom.hom = (e i).hom := by
  refine ⟨exists_iso_of_isPatternAlgebra, fun ⟨φ, hφ⟩ => ?_⟩
  obtain ⟨b, f, h⟩ := Canon.exists_isPatternAlgebra P F
  obtain ⟨ψ, hψ⟩ := exists_iso_of_isPatternAlgebra h
  let θ : b ≅ a := ψ.symm ≪≫ φ
  have hθ : ∀ i, (f i).hom ≫ θ.hom.hom = (e i).hom := fun i => by
    rw [← hψ, ← hφ, Category.assoc]
    congr 1
    exact congrArg Mon.Hom.hom (ψ.hom_inv_id_assoc φ.hom)
  refine ⟨?_, fun i j hij => ?_⟩
  · have h₁ := orderedProd_comp θ.hom.hom fun i => (f i).hom
    simp only [hθ] at h₁
    have := h.isIso_orderedProd
    have : IsIso θ.hom.hom := inferInstanceAs (IsIso ((Mon.forget C).mapIso θ).hom)
    exact h₁ ▸ inferInstance
  · obtain ⟨X, hX, hXe⟩ := h.exchange i j hij
    refine ⟨X, hX, ?_⟩
    have h₁ := congrArg (· ≫ θ.hom.hom) hXe
    simpa only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, hθ] using h₁

end Published2.Links.FactorizationHomology
