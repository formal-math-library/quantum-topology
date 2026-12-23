/-
Universal properties and edges of the fibres of categories of operators.
-/
import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.DerivedGeometry.FamilyComparison
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Fibres of categories of operators

The simplices over an object form the strict fibre, and the pairs of a chain and dg points the
strict fibre product, of simplicial sets.  A map of tuples on one scheme is an edge of the fibre
exactly when it lies over the identity of the scheme.  The edges of the base of a family are
counted.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open AlgebraicGeometry AlgebraicGeometry.Scheme DerivedGeometry

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u v w

/-- A map factors through a fibre, and then uniquely, exactly when it lies over the vertex. -/
theorem existsUnique_fibre_iff {K X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) (f : K ⟶ X) :
    (∃! g : K ⟶ (fibre p s : SSet.{u}), g ≫ (fibre p s).ι = f) ↔ f ≫ p = SSet.const s := by
  refine ⟨?_, fun h => ⟨Subcomplex.lift f (range_le_fibre p s f h), Subcomplex.lift_ι _ _,
    fun g hg => (cancel_mono (fibre p s).ι).1 (hg.trans (Subcomplex.lift_ι _ _).symm)⟩⟩
  rintro ⟨g, rfl, -⟩
  rw [Category.assoc, fibre_ι_comp, SSet.comp_const]

/-- A pair of maps factors through a fibre product, and then uniquely, exactly when the two
composites agree. -/
theorem existsUnique_fibreProduct_iff {K X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (a : K ⟶ X)
    (b : K ⟶ Z) :
    (∃! h : K ⟶ (fibreProduct f g : SSet.{u}), h ≫ (fibreProduct f g).ι = lift a b) ↔
      a ≫ f = b ≫ g := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨h, hh, -⟩
    ext d x
    have hx := congrArg (fun t => t.app d x) hh
    exact (congrArg (fun t => f.app d t.1) hx).symm.trans
      ((h.app d x).2.trans (congrArg (fun t => g.app d t.2) hx))
  · have hr : Subcomplex.range (lift a b) ≤ fibreProduct f g := by
      rintro d _ ⟨y, rfl⟩
      exact congrArg (fun t => t.app d y) h
    exact ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, fun k hk =>
      (cancel_mono (fibreProduct f g).ι).1 (hk.trans (Subcomplex.lift_ι _ _).symm)⟩

/-- The simplices of a fibre over an object of a category are those with constant image. -/
theorem mem_fibre_nerve_iff {C : Type u} [Category.{v} C] {K : SSet.{max u v}} (p : K ⟶ nerve C)
    (c : C) {n : ℕ} (x : K _⦋n⦌) :
    x ∈ (fibre p (nerveEquiv.symm c)).obj (op ⦋n⦌) ↔
      (show ComposableArrows C n from p.app _ x) = (Functor.const _).obj c := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).trans
    ⟨?_, fun h => ⟨SimplexCategory.const _ _ 0, h.symm⟩⟩
  rintro ⟨θ, h⟩
  obtain rfl := Subsingleton.elim θ (SimplexCategory.const _ _ 0)
  exact h.symm

/-- A map lies over an object exactly when its image in the base is an identity of it. -/
theorem mk₁_mem_operatorFibre_iff {C T : Type (u + 1)} [Category.{u} C] [Category.{u} T]
    (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C) {A B : T} (f : A ⟶ B) :
    ComposableArrows.mk₁ f ∈ (operatorFibre pr c).obj (op ⦋1⦌) ↔
      ∃ (hA : (pr.obj A).1 = op c) (hB : op c = (pr.obj B).1),
        (pr.map f).1 = eqToHom (hA.trans hB) := by
  refine (mem_fibre_nerve_iff _ _ _).trans ⟨fun h => ?_, fun ⟨hA, hB, h⟩ => ?_⟩
  · have h' := Functor.congr_hom h (homOfLE (Fin.zero_le 1))
    exact ⟨congrArg (fun t : ComposableArrows Cᵒᵖ 1 => t.obj 0) h,
      (congrArg (fun t : ComposableArrows Cᵒᵖ 1 => t.obj 1) h).symm,
      h'.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))⟩
  · refine ComposableArrows.ext₁ hA hB.symm (h.trans ?_)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- A map between tuples on one scheme lies over the scheme exactly when it is over the
identity. -/
theorem mk₁_mem_kFlatFibre_iff {X : P.FullSubcategory} {m n : ℕ}
    {K : Fin m → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (f : (⟨X, m, K⟩ : KFlatTuple P) ⟶ ⟨X, n, L⟩) :
    ComposableArrows.mk₁ f ∈ (operatorFibre (KFlatTuple.proj (P := P)) X).obj (op ⦋1⦌) ↔
      f.base = 𝟙 X.obj := by
  refine (mk₁_mem_operatorFibre_iff _ _ _).trans ⟨fun ⟨_, _, h⟩ => ?_, fun h => ⟨rfl, rfl, ?_⟩⟩
  · exact congrArg (fun t : op X ⟶ op X => t.unop.hom) h
  · exact congrArg (fun t : X.obj ⟶ X.obj => (ObjectProperty.homMk t : X ⟶ X).op) h

/-- The map of empty tuples over an endomorphism of a scheme. -/
def emptyMap {X : P.FullSubcategory} (g : X.obj ⟶ X.obj) :
    (⟨X, 0, Fin.elim0⟩ : KFlatTuple P) ⟶ ⟨X, 0, Fin.elim0⟩ where
  base := g
  index := Fin.elim0
  map j := Fin.elim0 j

/-- A map over an endomorphism of the scheme other than the identity is not over the scheme,
though its ends are. -/
theorem mk₁_emptyMap_notMem {X : P.FullSubcategory} {g : X.obj ⟶ X.obj} (hg : g ≠ 𝟙 X.obj) :
    ComposableArrows.mk₁ (emptyMap g) ∉
      (operatorFibre (KFlatTuple.proj (P := P)) X).obj (op ⦋1⦌) := fun h =>
  hg ((mk₁_mem_kFlatFibre_iff _).1 h)

/-- The edges of the base are pairs of a morphism of schemes, backwards, and a map of pointed sets:
there are `(n + 1) ^ m` maps from the pointed set with `m` points to that with `n` points. -/
theorem card_edge_operatorBase (X Y : P.FullSubcategory) (m n : ℕ) :
    Nat.card (SSet.Edge (operatorBase.pt X m) (operatorBase.pt Y n)) =
      Nat.card (Y.obj ⟶ X.obj) * (n + 1) ^ m := by
  have e : (Y.obj ⟶ X.obj) ≃ (op X ⟶ op Y) :=
    ⟨fun f => (ObjectProperty.homMk f : Y ⟶ X).op, fun f => f.unop.hom, fun _ => rfl, fun _ => rfl⟩
  have h : Nat.card (FinPtd.of.{u + 1} m ⟶ FinPtd.of n) = (n + 1) ^ m := by
    change Nat.card (Fin m → Option (Fin n)) = (n + 1) ^ m
    simp
  refine (Nat.card_congr nerve.homEquiv).trans ((Nat.card_prod (op X ⟶ op Y)
    (FinPtd.of.{u + 1} m ⟶ FinPtd.of n)).trans ?_)
  rw [h, Nat.card_congr e]

end FurtherNotions.KFlatTuples

end
