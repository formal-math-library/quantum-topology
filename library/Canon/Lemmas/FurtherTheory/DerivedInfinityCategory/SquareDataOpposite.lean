import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SquareDataTail
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Opposite
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# Squares and their data in the opposite category

Reversed squares have the transposed data in the opposite differential graded category.  So if
morphisms into the first corner of square data are the five families into the last corner, its two
neighbours and the two cells, a second square with the same last sides has a comparison cycle
between the first corners, and it is a pullback square when the edge of this cycle is invertible.

## Main definitions and results

* `FurtherTheory.DerivedInfinityCategory.objectsInOpIso`: full subcategories in the opposite.
* `FurtherTheory.DerivedInfinityCategory.SquareData.op`: the transposed data.
* `FurtherTheory.DerivedInfinityCategory.SquareData.exists_cotail`.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory Simplex

variable (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The opposite of a full subcategory of the nerve is one of the nerve of the opposite. -/
def objectsInOpIso (P : Set C) :
    (objectsIn k P : SSet.{max u v}).op ≅ (objectsIn k (unop ⁻¹' P) : SSet.{max u v}) :=
  NatIso.ofComponents (fun Δ => Equiv.toIso
    (Equiv.subtypeEquiv (p := fun x => x ∈ (objectsIn k P).obj Δ)
      (q := fun y => y ∈ (objectsIn k (unop ⁻¹' P)).obj Δ)
      ((dgNerveOpIso k C).app Δ).toEquiv fun x => by
        obtain ⟨⟨n⟩⟩ := Δ
        refine (mem_objectsIn_iff x).trans (Iff.trans ?_ (mem_objectsIn_iff _).symm)
        refine ⟨fun h w => h w.rev, fun h w => ?_⟩
        have hw : x.obj w.rev.rev ∈ P := h w.rev
        rwa [Fin.rev_rev] at hw))
    fun {Δ Δ'} θ => by
      ext x
      exact Subtype.ext ((toOpposite k C).simplex_map _ _ _ fun i => by
        simp [SimplexCategory.rev_map_apply])

variable {k} {P : Set C}

/-- Composition in the opposite. -/
theorem comp_op_apply {X Y Z : C} (p q n : ℤ) (h : p + q = n) (g : (hom (k := k) Y X).X p)
    (f : (hom (k := k) Z Y).X q) :
    comp (k := k) (X := Opposite.op X) (Y := Opposite.op Y) (Z := Opposite.op Z) q p n
        (by omega) f g = (q * p).negOnePow • comp (k := k) p q n h g f :=
  rfl

/-- Composition with a cycle of degree zero in the opposite. -/
theorem comp_op_eq {X Y Z : C} {p q n : ℤ} (hpq : p = 0 ∨ q = 0) (h : p + q = n)
    (g : (hom (k := k) Y X).X p) (f : (hom (k := k) Z Y).X q) :
    comp (k := k) (X := Opposite.op X) (Y := Opposite.op Y) (Z := Opposite.op Z) q p n
        (by omega) f g = comp (k := k) p q n h g f := by
  rw [comp_op_apply p q n h]
  rcases hpq with rfl | rfl <;> simp

namespace SquareData

variable {a b c d a₀ : C}

/-- The transposed data. -/
def op (D : SquareData k a b c d) :
    SquareData k (Opposite.op d) (Opposite.op b) (Opposite.op c) (Opposite.op a) where
  top := D.right
  left := D.bottom
  right := D.top
  bottom := D.left
  diag := D.diag
  upperCell := D.upperCell
  lowerCell := D.lowerCell
  d_top := D.d_right
  d_left := D.d_bottom
  d_right := D.d_top
  d_bottom := D.d_left
  d_diag := D.d_diag
  d_upperCell := D.d_upperCell.trans
    (congrArg (· - D.diag) (comp_op_eq (Or.inl rfl) _ D.right D.top).symm)
  d_lowerCell := D.d_lowerCell.trans
    (congrArg (· - D.diag) (comp_op_eq (Or.inl rfl) _ D.bottom D.left).symm)

variable {D : SquareData k a b c d}
  {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})}

/-- A triangle read backwards. -/
theorem simplex_triangle {φ : (hom (k := k) a b).X 0} {ψ : (hom (k := k) b c).X 0}
    {χ : (hom (k := k) a c).X 0} {H : (hom (k := k) a c).X 1}
    (hφ : ((hom (k := k) a b).d 0 (-1)).hom φ = 0) (hψ : ((hom (k := k) b c).d 0 (-1)).hom ψ = 0)
    (hχ : ((hom (k := k) a c).d 0 (-1)).hom χ = 0)
    (hH : ((hom (k := k) a c).d 1 0).hom H = comp (k := k) 0 0 0 (add_zero 0) ψ φ - χ)
    (hH' : ((hom (k := k) (Opposite.op c) (Opposite.op a)).d 1 0).hom H =
      comp (k := k) (Y := Opposite.op b) 0 0 0 (add_zero 0) φ ψ - χ) :
    (toOpposite k C).simplex (triangle φ ψ χ H hφ hψ hχ hH) =
      triangle (C := Cᵒᵖ) (a := Opposite.op c) (b := Opposite.op b) (c := Opposite.op a)
        ψ φ χ H hψ hφ hχ hH' := by
  have h01 : IsChain (n := 2) 0 1 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h12 : IsChain (n := 2) 1 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h02 : IsChain (n := 2) 0 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h012 : IsChain (n := 2) 0 2 (fun _ : Fin 1 => (1 : Fin 3)) :=
    ⟨by decide, fun _ _ _ => le_rfl, fun _ => by decide, fun _ => by decide⟩
  let T : Simplex k Cᵒᵖ 2 := triangle (C := Cᵒᵖ) (a := Opposite.op c) (b := Opposite.op b)
    (c := Opposite.op a) ψ φ χ H hψ hφ hχ hH'
  refine triangle_ext (funext fun i => by fin_cases i <;> rfl) ?_ ?_ ?_ ?_
  · exact (heq_of_eq (rawValue_eq _ h01)).trans ((heq_of_eq (one_smul ℤˣ ψ)).trans
      (heq_of_eq (rawValue_eq T h01).symm))
  · exact (heq_of_eq (rawValue_eq _ h12)).trans ((heq_of_eq (one_smul ℤˣ φ)).trans
      (heq_of_eq (rawValue_eq T h12).symm))
  · exact (heq_of_eq (rawValue_eq _ h02)).trans ((heq_of_eq (one_smul ℤˣ χ)).trans
      (heq_of_eq (rawValue_eq T h02).symm))
  · exact (heq_of_eq (rawValue_eq _ h012)).trans ((heq_of_eq (one_smul ℤˣ H)).trans
      (heq_of_eq (rawValue_eq T h012).symm))

/-- The reversed square has the transposed data. -/
theorem IsValuesOf.op (h : D.IsValuesOf z) :
    D.op.IsValuesOf (opSquare z ≫ (objectsInOpIso k P).hom) := by
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (simplex_triangle D.d_top D.d_right D.d_diag D.d_upperCell
      D.op.d_upperCell)
    refine congrArg (toOpposite k C).simplex (Eq.trans ?_ h.upper_eq)
    refine congrArg (fun x => (z.app (Opposite.op ⦋2⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl
  · refine Eq.trans ?_ (simplex_triangle D.d_left D.d_bottom D.d_diag D.d_lowerCell
      D.op.d_lowerCell)
    refine congrArg (toOpposite k C).simplex (Eq.trans ?_ h.lower_eq)
    refine congrArg (fun x => (z.app (Opposite.op ⦋2⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl

/-- Invertible edges of the opposite. -/
theorem isInvertibleEdge_op_iff {X : SSet.{t}} [Quasicategory X] (e : X _⦋1⦌) :
    X.op.IsInvertibleEdge (opObjEquiv.symm e) ↔ X.IsInvertibleEdge e := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  exact ((isInvertibleEdge_iff_edge (opEdge (Edge.mk' e))).symm.trans
    (isInvertibleEdge_opEdge_iff _)).trans (isInvertibleEdge_iff_edge (Edge.mk' e))

/-- Invertible edges along an isomorphism. -/
theorem isInvertibleEdge_app_iff {X Y : SSet.{t}} (F : X ≅ Y) (e : X _⦋1⦌) :
    Y.IsInvertibleEdge (F.hom.app _ e) ↔ X.IsInvertibleEdge e := by
  refine ⟨fun ⟨I⟩ => ?_, fun ⟨I⟩ => ⟨(I.map F.hom).ofEq rfl⟩⟩
  exact ⟨(I.map F.inv).ofEq (ConcreteCategory.congr_hom (F.app _).hom_inv_id e)⟩

/-- **The comparison of data with the same last sides as data universal at the first corner.** -/
theorem exists_cotail [Quasicategory (objectsIn k P : SSet.{max u v})] (hb : b ∈ P) (hc : c ∈ P)
    (hd : d ∈ P) (ha₀ : a₀ ∈ P) {D₀ : SquareData k a₀ b c d}
    (hD₀ : D₀.op.IsUniversal (unop ⁻¹' P)) (h : D.IsValuesOf z)
    (hright : D₀.right = D.right) (hbottom : D₀.bottom = D.bottom) :
    ∃ (θ : (hom (k := k) a a₀).X 0) (e : (objectsIn k P : SSet.{max u v}) _⦋1⦌)
      (h₀ : Simplex.obj e.1 0 = a) (h₁ : Simplex.obj e.1 1 = a₀),
      e.1.valueAt 0 h₀ h₁ Fin.elim0 = θ ∧
      comp (k := k) 0 0 0 (add_zero _) D₀.diag θ = D.diag ∧
      comp (k := k) 0 0 0 (add_zero _) D₀.top θ = D.top ∧
      comp (k := k) 0 0 0 (add_zero _) D₀.left θ = D.left ∧
      comp (k := k) 1 0 1 (add_zero _) D₀.upperCell θ = D.upperCell ∧
      comp (k := k) 1 0 1 (add_zero _) D₀.lowerCell θ = D.lowerCell ∧
      (SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v})) e →
        IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) := by
  let X : SSet.{max u v} := objectsIn k P
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (objectsIn k (unop ⁻¹' P) : SSet.{max u v}) :=
    quasicategory_of_iso (objectsInOpIso k P)
  obtain ⟨θ, e', g₀, g₁, hval, q₀, q₁, q₂, q₃, q₄, hpo⟩ :=
    exists_tail (P := unop ⁻¹' P) hd hb hc ha₀ hD₀ h.op hright hbottom
  let e : X _⦋1⦌ := opObjEquiv ((objectsInOpIso k P).inv.app _ e')
  have g₀' : Simplex.obj e.1 0 = a := congrArg unop g₁
  have g₁' : Simplex.obj e.1 1 = a₀ := congrArg unop g₀
  refine ⟨θ, e, g₀', g₁', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hch : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin (1 + 1)) :=
      isChain_elim0 (Fin.zero_le _)
    refine eq_of_heq ((valueAt_heq _ _ _ _).trans ?_)
    refine HEq.trans ?_ (heq_of_eq hval)
    refine HEq.trans ?_ (valueAt_heq _ _ _ _).symm
    exact (heq_of_eq (rawValue_eq _ hch)).trans ((heq_of_eq (one_smul ℤˣ _)).trans
      (heq_of_eq (rawValue_eq e'.1 hch.rev).symm |>.trans
        (rawValue_heq rfl rfl rfl rfl fun t => t.elim0)))
  · exact (comp_op_eq (Or.inr rfl) _ D₀.diag θ).symm.trans q₀
  · exact (comp_op_eq (Or.inr rfl) _ D₀.top θ).symm.trans q₁
  · exact (comp_op_eq (Or.inr rfl) _ D₀.left θ).symm.trans q₂
  · exact (comp_op_eq (Or.inr rfl) _ D₀.upperCell θ).symm.trans q₃
  · exact (comp_op_eq (Or.inr rfl) _ D₀.lowerCell θ).symm.trans q₄
  · intro he
    rw [isPullbackSquare_iff_opSquare, ← isPushoutSquare_comp_iso_iff _ (objectsInOpIso k P).hom]
    refine hpo ?_
    rw [← isInvertibleEdge_op_iff e, ← isInvertibleEdge_app_iff (objectsInOpIso k P)] at he
    convert he
    exact (ConcreteCategory.congr_hom ((objectsInOpIso k P).app _).inv_hom_id e').symm

end SquareData

end FurtherTheory.DerivedInfinityCategory
